/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic
public import TauCeti.RingTheory.DividedPowerAlgebra.TensorPower
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Sym.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Projective
import TauCeti.Logic.Function.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homogeneous divided powers and symmetric tensors

For a module $`M` over a commutative semiring $`R` and $`d \in \mathbb{N}`, Roby's natural
$`R`-linear map {name}`DividedPowerAlgebra.toTensorPower` of $`d`,
$`\Gamma^d_R(M) \to \bigotimes_R^d M`, sends the divided power
{name}`DividedPowerAlgebra.dp` $`\operatorname{dp}_d(m)` to $`m \otimes \cdots \otimes m`.
On a product of divided powers $`\prod_j \operatorname{dp}_{l_j}(m_j)` it takes the value
$`\sum_w m_{w(0)} \otimes \cdots \otimes m_{w(d - 1)}`, the sum over all words $`w` of length
$`d` in which each letter $`j` occurs exactly $`l_j` times
({name}`DividedPowerAlgebra.toTensorPower_prod_dp_eq_sum_tprod`). Its values are symmetric
tensors.

For a projective module $`M` the map is an isomorphism onto the symmetric tensors. The free
case is Roby, Theorem IV.2 and Proposition IV.5, and the projective case follows by taking
a direct summand. No factorial is inverted: over $`\mathbb{F}_p` the divided power
$`\operatorname{dp}_p(e)` of a basis vector goes to the nonzero symmetric tensor
$`e \otimes \cdots \otimes e`, although $`e ^ p = p! \cdot \operatorname{dp}_p(e)` vanishes in
the full divided power algebra; for $`M = \mathbb{Z} e \oplus \mathbb{Z} f`, the product
$`\operatorname{dp}_1(e) \cdot \operatorname{dp}_1(f)` goes to $`e \otimes f + f \otimes e`,
with no factor $`1/2`.

## Main declarations

* {forward}`DividedPowerAlgebra.toTensorPower_mem_symmetricTensors`: its values are symmetric
  tensors.
* {forward}`DividedPowerAlgebra.symmetricTensorMap` of $`R`, $`M`, $`d`: the corestriction
  $`\Gamma^d_R(M) \to` {name}`TensorPower.symmetricTensors` of $`R`, $`M`, $`d`, natural in $`M`
  ({forward}`DividedPowerAlgebra.symmetricTensorMap_comp_mapHomogeneousSubmodule`).
* {forward}`DividedPowerAlgebra.symmetricTensorMap_bijective`: for a projective module it is
  bijective, and {forward}`DividedPowerAlgebra.symmetricTensorEquiv` of $`R`, $`M`, $`d` is the
  resulting linear equivalence.
* {forward}`TensorPower.exists_leftInverse_symmetricTensors_subtype`: for a projective module,
  the inclusion of symmetric tensors into the tensor power splits.
* {forward}`TensorPower.projective_symmetricTensors`: symmetric tensors of a projective module
  are projective.

## Implementation notes

For a basis $`b` of $`M`, words $`w : \mathrm{Fin}\ d \to \kappa` index the product basis of
$`\bigotimes_R^d M`, and two words have the same letter counts exactly when they differ by a
permutation of the positions ({name}`Sym.ofFn_eq_ofFn_iff`). Choosing one word in each class,
the coordinates of a symmetric tensor at the chosen words give a linear map back to
$`\Gamma^d_R(M)`, sending the chosen word with letter counts $`l` to
$`\prod_j \operatorname{dp}_{l_j}(b_j)`. It is a left inverse of
{name}`DividedPowerAlgebra.toTensorPower`: by Roby representability this is an identity of
polynomial laws, which is checked on $`\sum_j s_j \otimes b_j` after every scalar extension by
expanding the divided powers and the tensor power. It is a right inverse on symmetric tensors,
since their coordinates are constant on each class.

## References

* N. Roby, _Lois polynômes et lois formelles en théorie des modules_ (1963), IV §5,
  Théorème IV.2 and Proposition IV.5 \[Roby-1963\]
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.1](https://arxiv.org/abs/0809.0415)
* The ambient {name}`DividedPowerAlgebra` and the {name}`PolynomialLaw`s are the Mathlib
  formalizations by Antoine Chambert-Loir and María Inés de Frutos-Fernández.
-/

public section

noncomputable section

universe u

open TensorProduct PiTensorProduct Module
open scoped Finset

namespace DividedPowerAlgebra

variable {R : Type u} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The values of {name}`toTensorPower` are symmetric tensors. -/
theorem toTensorPower_mem_symmetricTensors (d : ℕ)
    (x : homogeneousSubmodule (R := R) (M := M) d) :
    toTensorPower d x ∈ TensorPower.symmetricTensors R M d := by
  classical
  refine TensorPower.mem_symmetricTensors.mpr fun σ ↦ ?_
  -- by representability, it suffices that permuting the factors fixes the tensor power law
  suffices h : (reindex R (fun _ ↦ M) σ).toLinearMap ∘ₗ toTensorPower (R := R) (M := M) d =
      toTensorPower d
    from LinearMap.congr_fun h x
  apply homogeneousLawMap_injective (R := R) (M := M) d
  rw [Subtype.ext_iff, homogeneousLawMap_comp, coe_homogeneousLawMap_apply,
    toPolynomialLaw_toTensorPower_comp_gamma]
  ext S _ _ y
  simp only [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun]
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq y
  rw [TensorPower.diagonalLaw_toFun_sum_tmul, map_sum, Fintype.piFinset_univ]
  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, reindex_tprod]
  -- reindex the words by `σ`
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun w ↦ ?_
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.coe_refl, id_eq]
  rw [Equiv.prod_comp σ.symm fun t ↦ s (w t)]

variable (R M) in
/-- {name}`toTensorPower` as a linear map to the symmetric tensors. For a projective module it is a
linear equivalence ({forward}`symmetricTensorEquiv`). -/
def symmetricTensorMap (d : ℕ) :
    homogeneousSubmodule (R := R) (M := M) d →ₗ[R] TensorPower.symmetricTensors R M d :=
  (toTensorPower (R := R) (M := M) d).codRestrict _ (toTensorPower_mem_symmetricTensors d)

@[simp]
theorem coe_symmetricTensorMap_apply (d : ℕ) (x : homogeneousSubmodule (R := R) (M := M) d) :
    (symmetricTensorMap R M d x : ⨂[R]^d M) = toTensorPower d x :=
  (rfl)

/-- A divided power maps to the diagonal symmetric tensor with coefficient one. -/
@[simp]
theorem symmetricTensorMap_dp (d : ℕ) (x : M) :
    symmetricTensorMap R M d ⟨dp R d x, dp_mem_homogeneousSubmodule d x⟩ =
      ⟨tprod R (fun _ ↦ x), TensorPower.tprod_const_mem_symmetricTensors x⟩ := by
  apply Subtype.ext
  simp

/-- Forgetting symmetry recovers the ordinary tensor-power comparison. -/
@[simp]
theorem subtype_comp_symmetricTensorMap (d : ℕ) :
    (TensorPower.symmetricTensors R M d).subtype ∘ₗ symmetricTensorMap R M d =
      toTensorPower d := by
  ext x
  exact coe_symmetricTensorMap_apply d x

/-- The comparison with symmetric tensors is natural: it intertwines the map induced by a linear
map {lean}`f` on homogeneous divided powers with the map {lean}`f` induces on symmetric tensors. -/
theorem symmetricTensorMap_comp_mapHomogeneousSubmodule {N : Type*} [AddCommMonoid N]
    [Module R N] (d : ℕ) (f : M →ₗ[R] N) :
    symmetricTensorMap R N d ∘ₗ mapHomogeneousSubmodule f d =
      TensorPower.mapSymmetricTensors f d ∘ₗ symmetricTensorMap R M d := by
  ext x
  simpa using congr($(toTensorPower_comp_mapHomogeneousSubmodule d f) x)

/-- The symmetric-tensor comparison sends the divided-power action of a linear map
to its action on symmetric tensors. -/
@[simp]
theorem mapSymmetricTensors_symmetricTensorMap {N : Type*} [AddCommMonoid N]
    [Module R N] (d : ℕ) (f : M →ₗ[R] N)
    (v : homogeneousSubmodule (R := R) (M := M) d) :
    TensorPower.mapSymmetricTensors f d (symmetricTensorMap R M d v) =
      symmetricTensorMap R N d (mapHomogeneousSubmodule f d v) :=
  (LinearMap.congr_fun (symmetricTensorMap_comp_mapHomogeneousSubmodule d f) v).symm

/-! # Free modules -/

section Free

variable {d : ℕ} {κ : Type*}

/-- The chosen word with the same letters as {lean}`w`. -/
private def canonWord (w : Fin d → κ) : Fin d → κ :=
  Function.surjInv Sym.ofFn_surjective (Sym.ofFn w)

private theorem ofFn_canonWord (w : Fin d → κ) :
    Sym.ofFn (canonWord w) = Sym.ofFn w :=
  Function.surjInv_eq _ _

private theorem canonWord_eq_canonWord_iff {v w : Fin d → κ} :
    canonWord v = canonWord w ↔ Sym.ofFn v = Sym.ofFn w :=
  ⟨fun h ↦ by rw [← ofFn_canonWord v, h, ofFn_canonWord],
    fun h ↦ congrArg (Function.surjInv Sym.ofFn_surjective) h⟩

private theorem canonWord_canonWord (w : Fin d → κ) : canonWord (canonWord w) = canonWord w :=
  canonWord_eq_canonWord_iff.mpr (ofFn_canonWord w)

/-- A word is the chosen word of {lean}`w` exactly when it is a chosen word with the same letters.
-/
private theorem canonWord_eq_iff {v w : Fin d → κ} :
    canonWord w = v ↔ canonWord v = v ∧ Sym.ofFn w = Sym.ofFn v := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, h⟩ ↦ ?_⟩
  · subst h
    exact ⟨canonWord_canonWord w, (ofFn_canonWord w).symm⟩
  · rw [← hv, canonWord_eq_canonWord_iff, h]

variable (b : Basis κ R M)

variable [DecidableEq κ]

/-- The product $`\prod_j \operatorname{dp}(R, l_j, b(j))` of divided powers of basis vectors, where
$`l_j` is the number of occurrences of the letter $`j` in the word {lean}`w`. -/
private def basisProd (w : Fin d → κ) : homogeneousSubmodule (R := R) (M := M) d :=
  ⟨∏ j ∈ Finset.univ.image w, dp R ((∑ t, Finsupp.single (w t) 1 : κ →₀ ℕ) j) (b j),
    prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq _ _ _
      ((Finsupp.sum_sum_single_one_apply fun t _ ↦
        Finset.mem_image_of_mem w (Finset.mem_univ t)).trans (by simp))⟩

/-- The value of {name}`toTensorPower` on {lean}`basisProd b w` is the sum of the product basis
vectors over all words with the same letters as {lean}`w`. -/
private theorem toTensorPower_basisProd (w : Fin d → κ) :
    toTensorPower d (basisProd b w) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.univ.image w) with
        Sym.ofFn v = Sym.ofFn w, Basis.piTensorProduct (fun _ ↦ b) v := by
  have hF : (∑ t, Finsupp.single (w t) 1 : κ →₀ ℕ).support ⊆ Finset.univ.image w := fun j hj ↦ by
    obtain ⟨t, -, rfl⟩ :=
      Finsupp.sum_single_one_apply_ne_zero_iff.mp (Finsupp.mem_support_iff.mp hj)
    exact Finset.mem_image_of_mem w (Finset.mem_univ t)
  rw [basisProd, toTensorPower_prod_dp_eq_sum_tprod d _ b _ hF
    ((Finsupp.sum_sum_single_one_apply fun t _ ↦
      Finset.mem_image_of_mem w (Finset.mem_univ t)).trans (by simp))]
  simp only [Sym.sum_single_eq_sum_single_iff, Basis.piTensorProduct_apply]

/-- The map back from tensors to divided powers: the product basis vector of a chosen word goes to
$`\operatorname{basisProd}(b, w)`, and every other product basis vector goes to $`0`. -/
private def fromTensorPower : ⨂[R]^d M →ₗ[R] homogeneousSubmodule (R := R) (M := M) d :=
  (Basis.piTensorProduct fun _ : Fin d ↦ b).constr R fun w ↦
    if canonWord w = w then basisProd b w else 0

private theorem fromTensorPower_tprod (w : Fin d → κ) :
    fromTensorPower b (tprod R fun t ↦ b (w t)) = if canonWord w = w then basisProd b w else 0 := by
  rw [fromTensorPower, ← Basis.piTensorProduct_apply, Basis.constr_basis]

/-- {lean}`fromTensorPower b` is a left inverse of {name}`toTensorPower`. -/
private theorem fromTensorPower_comp_toTensorPower :
    fromTensorPower b ∘ₗ toTensorPower (R := R) (M := M) d = LinearMap.id := by
  -- by representability, compare the laws `fromTensorPower b ∘ (m ↦ m ⊗ ⋯ ⊗ m)` and `γ_d`
  apply homogeneousLawMap_injective (R := R) (M := M) d
  rw [Subtype.ext_iff, homogeneousLawMap_comp, coe_homogeneousLawMap_apply,
    toPolynomialLaw_toTensorPower_comp_gamma, coe_homogeneousLawMap_apply,
    LinearMap.toPolynomialLaw_id, PolynomialLaw.id_comp]
  ext S _ _ x
  simp only [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun]
  obtain ⟨s, rfl⟩ := TensorProduct.eq_repr_basis_right b x
  rw [Finsupp.sum, TensorPower.diagonalLaw_toFun_sum_tmul, gamma_toFun_sum_tmul, map_sum]
  simp only [LinearMap.baseChange_tmul, fromTensorPower_tprod, TensorProduct.tmul_ite]
  rw [← Finset.sum_filter]
  -- a chosen word with letters in `s.support` corresponds to its letter counts, an exponent vector
  -- supported in `s.support` of total degree `d`
  refine Finset.sum_bij (fun w _ ↦ ∑ t, Finsupp.single (w t) 1) (fun w hw ↦ ?_)
    (fun v hv w hw h ↦ ?_) (fun l hl ↦ ?_) (fun w hw ↦ ?_)
  · rw [Finset.mem_filter, Fintype.mem_piFinset] at hw
    refine Finset.mem_finsuppAntidiag.mpr
      ⟨(Finsupp.sum_sum_single_one_apply fun t _ ↦ hw.1 t).trans (by simp), fun j hj ↦ ?_⟩
    obtain ⟨t, -, rfl⟩ :=
      Finsupp.sum_single_one_apply_ne_zero_iff.mp (Finsupp.mem_support_iff.mp hj)
    exact hw.1 t
  · rw [← (Finset.mem_filter.mp hv).2, ← (Finset.mem_filter.mp hw).2,
      canonWord_eq_canonWord_iff, ← Sym.sum_single_eq_sum_single_iff, h]
  · rw [Finset.mem_finsuppAntidiag] at hl
    obtain ⟨w₀, hw₀⟩ := (Finsupp.exists_sum_single_eq_iff (ι := Fin d) l).2 <| by
      rw [Finsupp.degree_apply, Finset.sum_subset hl.2 fun _ _ ↦ Finsupp.notMem_support_iff.1,
        hl.1, Fintype.card_fin]
    have hcount : ∑ t, Finsupp.single (canonWord w₀ t) 1 = l := by
      rw [Sym.sum_single_eq_sum_single_iff.mpr (ofFn_canonWord w₀), hw₀]
    refine ⟨canonWord w₀, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ hl.2 ?_,
      canonWord_canonWord w₀⟩, hcount⟩
    rw [Finsupp.mem_support_iff, ← hcount]
    exact Finsupp.sum_single_one_apply_ne_zero_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩
  · rw [Finset.mem_filter, Fintype.mem_piFinset] at hw
    have hmaps : ∀ t ∈ Finset.univ, w t ∈ s.support := fun t _ ↦ hw.1 t
    congr 1
    · rw [← Finset.prod_fiberwise_of_maps_to' hmaps]
      simp [Finsupp.single_apply, eq_comm]
    · apply Subtype.ext
      rw [DirectSum.decompose_of_mem_same _ (prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq _ b _
        ((Finsupp.sum_sum_single_one_apply fun t _ ↦ hw.1 t).trans (by simp))), basisProd]
      -- letters of `s.support` outside the word have exponent zero
      refine Finset.prod_subset_one_on_sdiff (Finset.image_subset_iff.mpr hmaps)
        (fun j hj ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_sdiff, Finset.mem_image] at hj
      rw [not_ne_iff.mp (mt Finsupp.sum_single_one_apply_ne_zero_iff.mp hj.2), dp_zero]

/-- On product basis vectors, {lean}`toTensorPower (R := R) (M := M) d ∘ₗ fromTensorPower b`
followed by the coordinate at a word {lean}`w` is the coordinate at the chosen word of {lean}`w`. -/
private theorem lapply_repr_toTensorPower_fromTensorPower (w : Fin d → κ) :
    FunLike.evalLinearMap _ _ w ∘ₗ (Basis.piTensorProduct fun _ : Fin d ↦ b).repr.toLinearMap ∘ₗ
        toTensorPower (R := R) (M := M) d ∘ₗ fromTensorPower b =
      FunLike.evalLinearMap _ _ (canonWord w) ∘ₗ
        (Basis.piTensorProduct fun _ : Fin d ↦ b).repr.toLinearMap := by
  refine (Basis.piTensorProduct fun _ : Fin d ↦ b).ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
      Basis.repr_self,
    Finsupp.single_apply]
  simp only [canonWord_eq_iff (v := v) (w := w)]
  rw [Basis.piTensorProduct_apply, fromTensorPower_tprod]
  by_cases hv : canonWord v = v
  · -- the words with the same letters as `v` all have their letters among those of `v`
    have key : (∀ t, w t ∈ Finset.univ.image v) ∧ Sym.ofFn w = Sym.ofFn v ↔
        canonWord v = v ∧ Sym.ofFn w = Sym.ofFn v := by
      refine ⟨fun h ↦ ⟨hv, h.2⟩, fun h ↦ ⟨fun t ↦ ?_, h.2⟩⟩
      obtain ⟨u, hu⟩ := Sym.mem_ofFn.mp (h.2 ▸ Sym.mem_ofFn.mpr ⟨t, rfl⟩)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim, toTensorPower_basisProd, map_sum,
      sum_apply]
    simp only [Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_filter,
      Fintype.mem_piFinset, key]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim, ite_eq_right_iff.mpr fun h ↦ (hv h.1).elim,
      map_zero, map_zero, FunLike.coe_zero, Pi.zero_apply]

omit [DecidableEq κ] in
include b in
/-- For a basis {lean}`b` of {lean}`M`, {name}`toTensorPower` is injective and its range is the
symmetric tensors. -/
private theorem symmetricTensorMap_bijective_of_basis :
    Function.Bijective (symmetricTensorMap R M d) := by
  classical
  refine ⟨fun x y h ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨fromTensorPower b t, Subtype.ext ?_⟩⟩
  · have h' := congrArg
      (fun z : TensorPower.symmetricTensors R M d ↦ fromTensorPower b (z : ⨂[R]^d M)) h
    simpa only [coe_symmetricTensorMap_apply, ← LinearMap.comp_apply,
      fromTensorPower_comp_toTensorPower, LinearMap.id_apply] using h'
  · rw [coe_symmetricTensorMap_apply]
    refine (Basis.piTensorProduct fun _ : Fin d ↦ b).repr.injective (Finsupp.ext fun w ↦ ?_)
    have h := LinearMap.congr_fun (lapply_repr_toTensorPower_fromTensorPower b w) t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply] at h
    rw [h]
    -- the coordinates of a symmetric tensor are constant on words with the same letters
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp (ofFn_canonWord w).symm
    rw [← hσ, (TensorPower.mem_symmetricTensors_iff_repr b).mp ht]

omit [DecidableEq κ] in
/-- The inclusion of symmetric tensors of a free module splits over the base ring. -/
private theorem exists_leftInverse_symmetricTensors_subtype_of_free (d : ℕ)
    [Module.Free R M] :
    ∃ r : (⨂[R]^d M) →ₗ[R] TensorPower.symmetricTensors R M d,
      r ∘ₗ (TensorPower.symmetricTensors R M d).subtype = LinearMap.id := by
  classical
  refine ⟨symmetricTensorMap R M d ∘ₗ fromTensorPower (Module.Free.chooseBasis R M), ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := (symmetricTensorMap_bijective_of_basis (Module.Free.chooseBasis R M)).2 x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_symmetricTensorMap_apply,
    ← LinearMap.comp_apply (fromTensorPower (Module.Free.chooseBasis R M)),
    fromTensorPower_comp_toTensorPower, LinearMap.id_apply]

end Free

open TensorPower in
/-- The inclusion of symmetric tensors of a projective module splits over the base ring. -/
theorem _root_.TensorPower.exists_leftInverse_symmetricTensors_subtype (d : ℕ)
    [Module.Projective R M] :
    ∃ r : (⨂[R]^d M) →ₗ[R] symmetricTensors R M d,
      r ∘ₗ (symmetricTensors R M d).subtype = LinearMap.id := by
  obtain ⟨i, hi⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  let p := Finsupp.linearCombination R (id : M → M)
  obtain ⟨r, hr⟩ := exists_leftInverse_symmetricTensors_subtype_of_free (R := R) (M := M →₀ R) d
  refine ⟨mapSymmetricTensors p d ∘ₗ r ∘ₗ PiTensorProduct.map (fun _ ↦ i), ?_⟩
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← subtype_comp_mapSymmetricTensors,
    ← LinearMap.comp_assoc _ _ r, hr, LinearMap.id_comp, mapSymmetricTensors_comp, hi,
    mapSymmetricTensors_id]

open TensorPower in
/-- Symmetric tensors of a projective module are projective as a direct summand of the
tensor power. -/
instance _root_.TensorPower.projective_symmetricTensors [Module.Projective R M] (d : ℕ) :
    Module.Projective R (symmetricTensors R M d) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_symmetricTensors_subtype (R := R) (M := M) d
  exact Module.Projective.of_split _ r hr

/-- For a projective module, Roby's comparison with symmetric tensors is bijective. -/
theorem symmetricTensorMap_bijective [Module.Projective R M] (d : ℕ) :
    Function.Bijective (symmetricTensorMap R M d) := by
  obtain ⟨F, _, _, _, i, p, hp⟩ := Module.Projective.iff_split.mp
    (inferInstance : Module.Projective R M)
  have hF := symmetricTensorMap_bijective_of_basis (d := d) (Module.Free.chooseBasis R F)
  have hΓ : Function.LeftInverse (mapHomogeneousSubmodule p d) (mapHomogeneousSubmodule i d) :=
    fun x ↦ by
      rw [← LinearMap.comp_apply, mapHomogeneousSubmodule_comp, hp, mapHomogeneousSubmodule_id,
        LinearMap.id_apply]
  have hT : Function.LeftInverse (TensorPower.mapSymmetricTensors p d)
      (TensorPower.mapSymmetricTensors i d) := fun x ↦ by
    rw [← LinearMap.comp_apply, TensorPower.mapSymmetricTensors_comp, hp,
      TensorPower.mapSymmetricTensors_id, LinearMap.id_apply]
  exact Function.bijective_of_retract hF
    (fun x ↦ (mapSymmetricTensors_symmetricTensorMap d i x).symm)
    (fun x ↦ (mapSymmetricTensors_symmetricTensorMap d p x).symm) hΓ hT

variable (R M) in
/-- For a projective module {lean}`M`, Roby's linear equivalence between the homogeneous divided
powers $`\Gamma^d_R(M)` and the symmetric tensors of degree {lean}`d`, sending
$`\operatorname{dp}(R, d, m)` to $`m \otimes \cdots \otimes m`. -/
def symmetricTensorEquiv [Module.Projective R M] (d : ℕ) :
    homogeneousSubmodule (R := R) (M := M) d ≃ₗ[R] TensorPower.symmetricTensors R M d :=
  LinearEquiv.ofBijective (symmetricTensorMap R M d) (symmetricTensorMap_bijective d)

/-- The underlying linear map of Roby's equivalence is the symmetric tensor comparison. -/
@[simp]
theorem toLinearMap_symmetricTensorEquiv [Module.Projective R M] (d : ℕ) :
    (symmetricTensorEquiv R M d).toLinearMap = symmetricTensorMap R M d :=
  (rfl)

@[simp]
theorem symmetricTensorEquiv_apply [Module.Projective R M] (d : ℕ)
    (x : homogeneousSubmodule (R := R) (M := M) d) :
    symmetricTensorEquiv R M d x = symmetricTensorMap R M d x :=
  (rfl)

end DividedPowerAlgebra
