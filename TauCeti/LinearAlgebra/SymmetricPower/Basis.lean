/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.NatCard
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# A basis of a symmetric tensor power

A basis $`b : \operatorname{Basis}(\kappa, R, M)` induces a basis of every symmetric tensor power
$`\operatorname{Sym}[R]^n M`, indexed by the *unordered* $`n`-tuples $`\operatorname{Sym} \kappa n`
of basis indices: the basis vector at $`s` is the pure symmetric tensor of the basis vectors listed
by $`s`. This is the symmetric counterpart of {name}`Basis.piTensorProduct`, whose index type is the
ordered tuples {forward_lean}`Fin n → κ`, and of
{name (scope := "TauCeti.LinearAlgebra.ExteriorPower.Basis")}`Module.Basis.exteriorPower`, whose
index type is the $`n`-element subsets.

The coordinate map is built from the tensor-power basis: reading a pure tensor of basis vectors as
the unordered tuple of its indices is invariant under permuting the factors, so it descends to the
symmetric power by {name}`SymmetricPower.lift`. Its inverse sends an unordered tuple to the pure
symmetric tensor of the corresponding basis vectors, which is well defined because any two
orderings of an unordered tuple differ by a permutation.

## Main definitions

* {forward}`SymmetricPower.tprodOfSym`: the pure symmetric tensor whose factors are listed, without
  order, by a point of $`\operatorname{Sym} \kappa n`.
* {forward}`Module.Basis.symmetricPower`: the induced basis of $`\operatorname{Sym}[R]^n M`.

## Main results

* {forward}`Module.Basis.map_symmetricPower_of_apply`: an endomorphism diagonal in a basis is
  diagonal in the induced basis of the symmetric power, with eigenvalue the product of the
  eigenvalues listed by the index.
* {forward}`Module.Basis.map_symmetricPower_apply_eq_symmetricPower_map`: a linear map sending basis
  vectors to basis vectors sends the induced basis vectors of the symmetric powers to induced basis
  vectors, the index $`s` going to its image $`\operatorname{map}(\pi, s)`.
* {forward}`SymmetricPower.finrank_eq`: for free $`M`, the rank of $`\operatorname{Sym}[R]^n M` is
  {name}`Nat.multichoose` of $`\operatorname{finrank}(R, M)` and $`n`; for finite free $`M` this
  counts the unordered $`n`-tuples of basis indices.
* {forward}`SymmetricPower.finrank_eq_choose`: the same rank as the binomial coefficient
  $`\operatorname{binom}(\operatorname{finrank}(R, M) + n - 1, n)`.
* {forward}`Module.Basis.trace_map_symmetricPower_of_apply`: the trace on
  $`\operatorname{Sym}[R]^n M` of an endomorphism that is diagonal in a basis is the sum, over the
  unordered $`n`-tuples of basis indices, of the product of the corresponding eigenvalues. This is
  the complete homogeneous symmetric polynomial in the eigenvalues, and is the symmetric counterpart
  of
  {name (scope := "TauCeti.LinearAlgebra.ExteriorPower.Basis")}`Module.Basis.trace_map_exteriorPower_of_apply`.
-/

public section

open Module
open scoped TensorProduct

universe u v w

variable {R : Type u} {M : Type v} {κ : Type w} {n : ℕ}

namespace SymmetricPower

/-- A choice of ordering of an unordered tuple: an arbitrary section of {name}`Sym.ofFn`, used
only to write down a pure symmetric tensor with prescribed factors. Any two orderings of the same
unordered tuple differ by a permutation, by {name}`Sym.ofFn_eq_ofFn_iff`, so the choice never
escapes into the API below. -/
private noncomputable def orderOfSym (s : Sym κ n) : Fin n → κ :=
  Function.surjInv Sym.ofFn_surjective s

private theorem ofFn_orderOfSym (s : Sym κ n) : Sym.ofFn (orderOfSym s) = s :=
  Function.surjInv_eq Sym.ofFn_surjective s

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-! ### Pure symmetric tensors indexed by unordered tuples -/

variable (R) in
/-- The pure symmetric tensor whose factors are the members of a family $`v : \kappa \to M` listed,
with multiplicity but without order, by a point of {lean}`Sym κ n`. -/
noncomputable def tprodOfSym (v : κ → M) (s : Sym κ n) : Sym[R]^n M :=
  ⨂ₛ[R] i, v (orderOfSym s i)

/-- Reading off an ordered tuple of factors gives the pure symmetric tensor of those factors: the
choice of ordering hidden in the definition of {name}`tprodOfSym` does not matter. -/
@[simp]
theorem tprodOfSym_ofFn (v : κ → M) (f : Fin n → κ) :
    tprodOfSym R v (Sym.ofFn f) = ⨂ₛ[R] i, v (f i) := by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1 (ofFn_orderOfSym (Sym.ofFn f))
  conv_rhs => rw [← hσ]
  exact (tprod_equiv (R := R) σ fun i => v (orderOfSym (Sym.ofFn f) i)).symm

/-! ### The coordinate map in a basis -/

variable (b : Basis κ R M)

/-- Reading a pure tensor of basis vectors as the unordered tuple of its indices, on the tensor
power. -/
private noncomputable def toFinsuppAux : (⨂[R] (_ : Fin n), M) →ₗ[R] (Sym κ n →₀ R) :=
  (Basis.piTensorProduct fun _ : Fin n => b).constr R
    fun f => Finsupp.single (Sym.ofFn f) 1

private theorem toFinsuppAux_tprod_basis (f : Fin n → κ) :
    toFinsuppAux b (⨂ₜ[R] i, b (f i)) = Finsupp.single (Sym.ofFn f) 1 := by
  rw [toFinsuppAux, ← Basis.piTensorProduct_apply, Basis.constr_basis]

/-- Permuting the factors of a pure tensor does not change the unordered tuple of its indices. -/
private theorem toFinsuppAux_reindex (e : Equiv.Perm (Fin n)) :
    (toFinsuppAux b) ∘ₗ (PiTensorProduct.reindex R (fun _ : Fin n => M) e).toLinearMap =
      toFinsuppAux b := by
  refine (Basis.piTensorProduct fun _ : Fin n => b).ext fun f => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.piTensorProduct_apply,
    PiTensorProduct.reindex_tprod, toFinsuppAux_tprod_basis b fun i => f (e.symm i),
    toFinsuppAux_tprod_basis b f]
  exact congrArg (Finsupp.single · (1 : R)) (Sym.ofFn_comp_perm e.symm f)

/-- The multilinear form of the coordinate map, before descending to the symmetric power. -/
private noncomputable def toFinsuppMultilinear :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) (Sym κ n →₀ R) :=
  (toFinsuppAux b).compMultilinearMap (PiTensorProduct.tprod R)

private theorem toFinsuppMultilinear_domDomCongr (e : Equiv.Perm (Fin n)) :
    (toFinsuppMultilinear b).domDomCongr e = toFinsuppMultilinear b := by
  refine MultilinearMap.ext fun m => ?_
  have h := congrFun (congrArg DFunLike.coe (toFinsuppAux_reindex b e.symm)) (⨂ₜ[R] i, m i)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod] at h
  simpa [toFinsuppMultilinear] using h

variable (n) in
/-- The coordinates of a symmetric tensor in the basis induced by {lean}`b`: a pure tensor of basis
vectors is sent to the unordered tuple of its indices. -/
private noncomputable def toFinsupp : Sym[R]^n M →ₗ[R] (Sym κ n →₀ R) :=
  lift (toFinsuppMultilinear b) (toFinsuppMultilinear_domDomCongr b)

private theorem toFinsupp_tprod_basis (f : Fin n → κ) :
    toFinsupp n b (⨂ₛ[R] i, b (f i)) = Finsupp.single (Sym.ofFn f) 1 := by
  rw [toFinsupp, lift_tprod, toFinsuppMultilinear, LinearMap.compMultilinearMap_apply,
    toFinsuppAux_tprod_basis]

variable (n) in
/-- The symmetric power of a free module is free on the unordered {lean}`n`-tuples of basis indices.
-/
private noncomputable def linearEquivFinsupp : Sym[R]^n M ≃ₗ[R] (Sym κ n →₀ R) :=
  LinearEquiv.ofLinearMap (toFinsupp n b) (Finsupp.linearCombination R (tprodOfSym R b))
    (by
      refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
      rw [Finsupp.linearCombination_single, one_smul, ← ofFn_orderOfSym s, tprodOfSym_ofFn,
        toFinsupp_tprod_basis, ofFn_orderOfSym])
    (by
      apply (LinearMap.cancel_right (LinearMap.range_eq_top.1 (range_mk R (Fin n) M))).1
      refine (Basis.piTensorProduct fun _ : Fin n => b).ext fun f => ?_
      -- `⨂ₛ` is the quotient map applied to `⨂ₜ`.
      have hmk : mk R (Fin n) M (⨂ₜ[R] i, b (f i)) = ⨂ₛ[R] i, b (f i) := by
        rw [tprod, LinearMap.compMultilinearMap_apply]
      simp [hmk, toFinsupp_tprod_basis, tprodOfSym_ofFn])

private theorem linearEquivFinsupp_symm_single (s : Sym κ n) :
    (linearEquivFinsupp n b).symm (Finsupp.single s 1) = tprodOfSym R b s := by
  rw [linearEquivFinsupp, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Finsupp.linearCombination_single, one_smul]

variable (n) in
/-- *A basis of the symmetric tensor power*: a basis of {lean}`M` induces a basis of
$`\operatorname{Sym}[R]^n M` indexed by the unordered {lean}`n`-tuples of basis indices. -/
noncomputable def _root_.Module.Basis.symmetricPower : Basis (Sym κ n) R (Sym[R]^n M) :=
  Basis.ofRepr (linearEquivFinsupp n b)

/-- The basis vector of $`\operatorname{Sym}[R]^n M` indexed by an unordered tuple
{lean}`s : Sym κ n` of basis indices is the pure symmetric tensor
{lean}`SymmetricPower.tprodOfSym R b s` of the corresponding basis vectors. -/
@[simp]
theorem _root_.Module.Basis.symmetricPower_apply (s : Sym κ n) :
    b.symmetricPower n s = tprodOfSym R b s :=
  linearEquivFinsupp_symm_single b s

/-- *An endomorphism diagonal in a basis is diagonal in the induced basis of the symmetric
power*: the basis vector indexed by {lean}`s` is an eigenvector, with eigenvalue the product of the
eigenvalues listed by {lean}`s`.  Summing these eigenvalues gives the trace,
{forward}`Module.Basis.trace_map_symmetricPower_of_apply`. -/
theorem _root_.Module.Basis.map_symmetricPower_of_apply (f : M →ₗ[R] M) (a : κ → R)
    (hf : ∀ i, f (b i) = a i • b i) (s : Sym κ n) :
    map (ι := Fin n) f (b.symmetricPower n s) =
      ((s : Multiset κ).map a).prod • b.symmetricPower n s := by
  obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s
  simp [hf, (tprod R).map_smul_univ, List.prod_ofFn]

/-- *A linear map sending basis vectors to basis vectors does so on the symmetric power*: if
{lean}`∀ i, f (b i) = b' (π i)` for every $`i`, then {lean}`f` sends the basis vector of
$`\operatorname{Sym}[R]^n M` indexed by {lean}`s` to the basis vector of
$`\operatorname{Sym}[R]^n N` indexed by the image {lean}`s.map π`. In particular an endomorphism
permuting a basis permutes the induced basis of the symmetric power. -/
theorem _root_.Module.Basis.map_symmetricPower_apply_eq_symmetricPower_map {N : Type*}
    [AddCommMonoid N] [Module R N] {κ' : Type*} (b' : Basis κ' R N) (f : M →ₗ[R] N)
    (π : κ → κ') (hf : ∀ i, f (b i) = b' (π i)) (s : Sym κ n) :
    map (ι := Fin n) f (b.symmetricPower n s) = b'.symmetricPower n (s.map π) := by
  obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s
  simp [hf, Sym.map_ofFn]

/-! ### Freeness and rank -/

/-- A symmetric power of a free module is free, on the unordered tuples of basis indices. -/
instance free [Module.Free R M] : Module.Free R (Sym[R]^n M) :=
  Module.Free.of_basis ((Module.Free.chooseBasis R M).symmetricPower n)

/-- The rank of a symmetric power of a free module is {lean}`Nat.multichoose (finrank R M) n`. When
{lean}`M` is finite this is the number of unordered {lean}`n`-tuples of basis indices. When
{lean}`M` is not finite, {lean}`finrank R M = 0` and both sides are $`0` for $`n > 0` and $`1` for
$`n = 0`. -/
theorem finrank_eq [StrongRankCondition R] [Module.Free R M] :
    Module.finrank R (Sym[R]^n M) = Nat.multichoose (Module.finrank R M) n := by
  rw [Module.finrank_eq_nat_card_basis ((Module.Free.chooseBasis R M).symmetricPower n),
    Sym.natCard_sym_eq_multichoose, Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis R M)]

/-- The rank of a symmetric power of a free module, as a binomial coefficient:
$`\operatorname{Sym}[R]^n M` has rank
$`\operatorname{binom}(\operatorname{finrank}(R, M) + n - 1, n)`. -/
theorem finrank_eq_choose [StrongRankCondition R] [Module.Free R M] :
    Module.finrank R (Sym[R]^n M) = (Module.finrank R M + n - 1).choose n := by
  rw [finrank_eq, Nat.multichoose_eq]

/-! ### Traces -/

/-- If an endomorphism of a semimodule over a commutative semiring is diagonal in a finite basis,
then its trace on the {lean}`n`th symmetric power is the sum, over the unordered {lean}`n`-tuples of
basis indices, of the product of the corresponding eigenvalues. -/
theorem _root_.Module.Basis.trace_map_symmetricPower_of_apply [Fintype κ] [DecidableEq κ]
    (b : Basis κ R M) (f : M →ₗ[R] M) (a : κ → R) (n : ℕ) (hf : ∀ i, f (b i) = a i • b i) :
    LinearMap.trace R (Sym[R]^n M) (map (ι := Fin n) f) =
      ∑ s : Sym κ n, ((s : Multiset κ).map a).prod := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (b.symmetricPower n), Matrix.trace]
  simp_rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
    Basis.map_symmetricPower_of_apply b f a hf]
  simp only [map_smul, smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

end CommSemiring

end SymmetricPower
