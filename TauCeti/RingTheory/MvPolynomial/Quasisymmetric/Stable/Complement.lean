/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Complement
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Shuffle
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import Mathlib.LinearAlgebra.Basis.Bilinear
import TauCeti.LinearAlgebra.Basis.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The complementation involution of the quasisymmetric functions

Over a commutative ring $`R`, the fundamental quasisymmetric functions $`F_{\alpha}` form a basis of
the ring $`\operatorname{QSym}_R` of quasisymmetric functions. The *complementation* $`\kappa` is
the linear automorphism of $`\operatorname{QSym}_R` sending $`F_{\alpha}` to $`F_{\alpha^c}`, where
$`\alpha^c` is the complement of the composition $`\alpha` ({name}`Composition.complement`): the
composition whose interior boundaries are the interior points that are not boundaries of $`\alpha`.
For instance $`\kappa(F_{2,1}) = F_{1,2}`, and $`\kappa(F_n) = F_{1, \ldots, 1}` for $`n > 0`. It
preserves the degree, and in degree $`n` it is the linear automorphism
{forward}`TauCeti.stableQuasisymmetricComplement` for $`R` and $`n`.

The complementation is an involutive algebra automorphism
{forward}`TauCeti.QuasisymmetricFunction.complement` for $`R` of $`\operatorname{QSym}_R`, and it
restricts to the involution $`\omega` on the symmetric functions, along the inclusion
$`\iota : \Lambda_R \to \operatorname{QSym}_R`. Unlike the reversal $`\rho`
({name (scope := "TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Reverse")}`TauCeti.QuasisymmetricFunction.reverse`),
which reverses the order of the variables in every finite alphabet and fixes the symmetric
functions, $`\kappa` is defined on the fundamental basis, and it does not fix the symmetric
functions: $`\kappa(\iota h_2) = \iota e_2`.

## Main definitions

* {forward}`TauCeti.stableQuasisymmetricComplement` for $`R` and $`n`: the complementation of the
  quasisymmetric functions of degree $`n`, as a linear automorphism.
* {forward}`TauCeti.QuasisymmetricFunction.complement` for $`R`: the complementation $`\kappa` of
  the ring of quasisymmetric functions, as an algebra automorphism.

## Main results

* {forward}`TauCeti.stableQuasisymmetricComplement_stableFundamentalQuasisymmetric`:
  $`\kappa(F_{\alpha}) = F_{\alpha^c}`.
* {forward}`TauCeti.QuasisymmetricFunction.complement_complement`: $`\kappa` is an involution.
* {forward}`TauCeti.QuasisymmetricFunction.complement_toQuasisymmetricFunction`: $`\kappa` restricts
  to $`\omega` on the symmetric functions, $`\kappa(\iota(f)) = \iota(\omega(f))`.

## Implementation notes

Multiplicativity comes from the product rule for the $`F_{\alpha}` over shuffles, in
{module}`TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Shuffle`: $`F_{\alpha} F_{\beta}` is
the sum of the $`F_{\operatorname{comp}(w)}` over the shuffles $`w` of two words $`u` and $`v` with
distinct letters and descent compositions $`\alpha` and $`\beta`. Reversing the order of the letters
of an injective word complements its descent composition
({name}`Composition.ofDescentSet_descentSet_toDual_comp`), and reversing the order of the letters of
$`u` and $`v` reverses it in each of their shuffles, so $`F_{\alpha^c} F_{\beta^c}` is the sum of
the $`F_{\operatorname{comp}(w)^c}`.

## References

* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Proposition 5.2.15, formula
  (5.2.6): the product rule for the $`F_{\alpha}` as a sum over shuffles.
* K. Luoto, S. Mykytiuk and S. van Willigenburg, *An Introduction to Quasisymmetric Schur
  Functions*, §3.6, where the complementation is one of the automorphisms of $`\operatorname{QSym}`.
-/

public section

namespace TauCeti

open Function

section Degree

variable (R : Type*) [CommRing R] (n : ℕ)

/-- *The complementation of the quasisymmetric functions of degree {lean}`n`*: the linear
automorphism sending each fundamental quasisymmetric function $`F_{\alpha}` to $`F_{\alpha^c}`
({forward}`TauCeti.stableQuasisymmetricComplement_stableFundamentalQuasisymmetric`). It is its own
inverse ({forward}`TauCeti.stableQuasisymmetricComplement_symm`). -/
noncomputable def stableQuasisymmetricComplement :
    stableQuasisymmetricSubmodule R n ≃ₗ[R] stableQuasisymmetricSubmodule R n :=
  (stableFundamentalQuasisymmetricBasis R n).equiv (stableFundamentalQuasisymmetricBasis R n)
    (Composition.complement_involutive.toPerm _)

variable {R n}

/-- *The complementation sends $`F_{\alpha}` to $`F_{\alpha^c}`*, for the complement $`\alpha^c` of
the composition {lean}`α`. -/
@[simp]
theorem stableQuasisymmetricComplement_stableFundamentalQuasisymmetric (α : Composition n) :
    stableQuasisymmetricComplement R n (stableFundamentalQuasisymmetric R α) =
      stableFundamentalQuasisymmetric R α.complement := by
  rw [← stableFundamentalQuasisymmetricBasis_apply, stableQuasisymmetricComplement,
    Module.Basis.equiv_apply, Involutive.coe_toPerm, stableFundamentalQuasisymmetricBasis_apply]

/-- *The fundamental coordinates of a complementation*: the coordinate of $`\kappa f` at
$`F_{\alpha}` is the coordinate of {lean}`f` at $`F_{\alpha^c}`. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableQuasisymmetricComplement
    (f : stableQuasisymmetricSubmodule R n) (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableQuasisymmetricComplement R n f) α =
      (stableFundamentalQuasisymmetricBasis R n).repr f α.complement := by
  simp only [stableQuasisymmetricComplement, Module.Basis.repr_equiv_apply,
    Finsupp.equivMapDomain_apply, Involutive.toPerm_symm, Involutive.coe_toPerm]

/-- The complementation of the quasisymmetric functions of degree {lean}`n` is an involution. -/
@[simp]
theorem stableQuasisymmetricComplement_stableQuasisymmetricComplement
    (f : stableQuasisymmetricSubmodule R n) :
    stableQuasisymmetricComplement R n (stableQuasisymmetricComplement R n f) = f :=
  (stableFundamentalQuasisymmetricBasis R n).ext_elem fun α => by simp

variable (R n) in
/-- The complementation of the quasisymmetric functions of degree {lean}`n` is its own inverse. -/
@[simp]
theorem stableQuasisymmetricComplement_symm :
    (stableQuasisymmetricComplement R n).symm = stableQuasisymmetricComplement R n :=
  LinearEquiv.ext fun f => (LinearEquiv.symm_apply_eq _).mpr
    (stableQuasisymmetricComplement_stableQuasisymmetricComplement f).symm

end Degree

namespace QuasisymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The complementation of $`\operatorname{QSym}_R`, as a linear automorphism acting on each degree.
-/
private noncomputable abbrev complementLinearEquiv :
    QuasisymmetricFunction R ≃ₗ[R] QuasisymmetricFunction R :=
  DirectSum.congrLinearEquiv (stableQuasisymmetricComplement R)

private theorem complementLinearEquiv_of (f : stableQuasisymmetricSubmodule R n) :
    complementLinearEquiv (DirectSum.of _ n f) =
      DirectSum.of _ n (stableQuasisymmetricComplement R n f) := by
  rw [complementLinearEquiv, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of,
    LinearEquiv.coe_toLinearMap]

open Classical in
/-- *The complementation of a product of two fundamental quasisymmetric functions*: for words
{lean}`u` and {lean}`v` whose letters are all distinct, it is the product of the fundamental
quasisymmetric functions of the descent compositions of {lean}`u` and {lean}`v` with the order of
the letters reversed. -/
private theorem complementLinearEquiv_of_mul_of {L : Type*} [LinearOrder L] {m : ℕ}
    {u : Fin m → L} {v : Fin n → L} (h : Injective (Sum.elim u v)) :
    complementLinearEquiv (R := R)
        (DirectSum.of _ m
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet m (descentSet u))) *
          DirectSum.of _ n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet v)))) =
      DirectSum.of _ m (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet m (descentSet (OrderDual.toDual ∘ u)))) *
        DirectSum.of _ n (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet n (descentSet (OrderDual.toDual ∘ v)))) := by
  have hdual : Sum.elim (OrderDual.toDual ∘ u) (OrderDual.toDual ∘ v) =
      OrderDual.toDual ∘ Sum.elim u v :=
    (Sum.comp_elim _ _ _).symm
  rw [of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric h,
    of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric
      (hdual ▸ OrderDual.toDual.injective.comp h), map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [complementLinearEquiv_of, stableQuasisymmetricComplement_stableFundamentalQuasisymmetric,
    hdual, comp_assoc, Composition.ofDescentSet_descentSet_toDual_comp (h.comp w.val.injective)]

/-- *The complementation is multiplicative on the fundamental quasisymmetric functions*:
$`\kappa(F_{\alpha} F_{\beta}) = F_{\alpha^c} F_{\beta^c}`. -/
private theorem complementLinearEquiv_of_stableFundamentalQuasisymmetric_mul {m : ℕ}
    (α : Composition m) (β : Composition n) :
    complementLinearEquiv (R := R)
        (DirectSum.of _ m (stableFundamentalQuasisymmetric R α) *
          DirectSum.of _ n (stableFundamentalQuasisymmetric R β)) =
      DirectSum.of _ m (stableFundamentalQuasisymmetric R α.complement) *
        DirectSum.of _ n (stableFundamentalQuasisymmetric R β.complement) := by
  -- Realize `α` and `β` as the descent compositions of the permutations `u` and `v`, and shift
  -- the letters of `v` past those of `u` so that the letters of the two words are distinct.
  obtain ⟨u, rfl⟩ := Composition.exists_perm_ofDescentSet_descentSet_eq α
  obtain ⟨v, rfl⟩ := Composition.exists_perm_ofDescentSet_descentSet_eq β
  have hu := (Fin.castAdd_injective m n).comp u.injective
  have hv := (Fin.natAdd_injective n m).comp v.injective
  have hinj : Injective (Sum.elim (Fin.castAdd n ∘ u) (Fin.natAdd m ∘ v)) :=
    hu.sumElim hv fun a b hab => by
        have := congrArg Fin.val hab
        simp only [comp_apply, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
  have key := complementLinearEquiv_of_mul_of (R := R) hinj
  rwa [Composition.ofDescentSet_descentSet_toDual_comp hu,
    Composition.ofDescentSet_descentSet_toDual_comp hv,
    (Fin.strictMono_castAdd n).descentSet_comp, (Fin.strictMono_natAdd m).descentSet_comp] at key

/-- *The complementation of $`\operatorname{QSym}_R` is multiplicative*, as it is on the fundamental
basis. -/
private theorem complementLinearEquiv_mul (x y : QuasisymmetricFunction R) :
    complementLinearEquiv (x * y) = complementLinearEquiv x * complementLinearEquiv y := by
  -- Instance synthesis does not find these two instances for `QSym_R` by itself (although it finds
  -- `Algebra R (QuasisymmetricFunction R)`); `LinearMap.mul` needs them.
  have : SMulCommClass R (QuasisymmetricFunction R) (QuasisymmetricFunction R) :=
    Algebra.to_smulCommClass (A := QuasisymmetricFunction R)
  have : IsScalarTower R (QuasisymmetricFunction R) (QuasisymmetricFunction R) :=
    IsScalarTower.right (A := QuasisymmetricFunction R)
  refine (LinearMap.map_mul_iff complementLinearEquiv.toLinearMap).mpr
    (LinearMap.ext_basis (fundamentalBasis R) (fundamentalBasis R) fun α β => ?_) x y
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply,
    LinearMap.mul_apply', LinearEquiv.coe_toLinearMap, fundamentalBasis_apply,
    complementLinearEquiv_of_stableFundamentalQuasisymmetric_mul, complementLinearEquiv_of,
    stableQuasisymmetricComplement_stableFundamentalQuasisymmetric]

variable (R) in
/-- *The complementation $`\kappa` of the ring of quasisymmetric functions*: over a commutative
ring, the algebra automorphism of $`\operatorname{QSym}_R` sending each fundamental quasisymmetric
function $`F_{\alpha}` to $`F_{\alpha^c}` ({forward}`TauCeti.QuasisymmetricFunction.complement_of`
and {name}`TauCeti.stableQuasisymmetricComplement_stableFundamentalQuasisymmetric`). It is its own
inverse ({forward}`TauCeti.QuasisymmetricFunction.complement_symm`). -/
noncomputable def complement : QuasisymmetricFunction R ≃ₐ[R] QuasisymmetricFunction R :=
  .ofLinearEquiv complementLinearEquiv complementLinearEquiv_mul

/-- $`\kappa` acts on each degree by {name}`TauCeti.stableQuasisymmetricComplement`. -/
@[simp]
theorem complement_apply (x : QuasisymmetricFunction R) (n : ℕ) :
    complement R x n = stableQuasisymmetricComplement R n (x n) := by
  rw [complement, AlgEquiv.ofLinearEquiv_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]

/-- $`\kappa` sends a quasisymmetric function of degree {lean}`n` to its complementation in degree
{lean}`n`. -/
@[simp]
theorem complement_of (f : stableQuasisymmetricSubmodule R n) :
    complement R (DirectSum.of _ n f) =
      DirectSum.of _ n (stableQuasisymmetricComplement R n f) := by
  rw [complement, AlgEquiv.ofLinearEquiv_apply, complementLinearEquiv_of]

/-- *$`\kappa` is an involution.* -/
@[simp]
theorem complement_complement (x : QuasisymmetricFunction R) : complement R (complement R x) = x :=
  DirectSum.ext fun n => by simp

variable (R) in
/-- $`\kappa` is its own inverse. -/
@[simp]
theorem complement_symm : (complement R).symm = complement R :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).mpr (complement_complement x).symm

/-- *$`\kappa` restricts to $`\omega` on the symmetric functions*:
$`\kappa(\iota(f)) = \iota(\omega(f))` for the inclusion
$`\iota : \Lambda_R \to \operatorname{QSym}_R`. -/
@[simp]
theorem complement_toQuasisymmetricFunction (f : SymmetricFunction R) :
    complement R (SymmetricFunction.toQuasisymmetricFunction R f) =
      SymmetricFunction.toQuasisymmetricFunction R (SymmetricFunction.omega R f) :=
  -- Both sides are algebra homomorphisms in `f`, and `κ(F_(n)) = F_(1, …, 1)` on `h_n = F_(n)`.
  AlgHom.congr_fun
    (φ₁ := (complement R).toAlgHom.comp (SymmetricFunction.toQuasisymmetricFunction R))
    (φ₂ := (SymmetricFunction.toQuasisymmetricFunction R).comp
      (SymmetricFunction.omega R).toAlgHom)
    (SymmetricFunction.algHom_ext_of_stableHsymm fun n => by simp) f

end QuasisymmetricFunction

end TauCeti
