/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.RCLike.ContinuousMap
import Mathlib.Topology.ContinuousMap.StarOrdered
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.CStarAlgebra.GelfandDuality
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive maps with commutative domain or commutative codomain are completely positive

A positive linear map $`\varphi : A \to B` between C⋆-algebras is completely positive as soon as
$`A` is commutative, or $`B` is commutative.

_Commutative codomain_ ($`B` commutative, possibly nonunital). Positivity in $`B` is tested by
characters ({name}`TauCeti.nonneg_iff_forall_characterSpace_nonneg`, in
{module}`TauCeti.Analysis.CStarAlgebra.GelfandDuality`). For a character $`\chi` of $`B`, the
quadratic form $`\sum_{i,j} z_i^\star \varphi(a_{ij}) z_j` of $`[\varphi(a_{ij})]` maps to the
quadratic form $`\sum_{i,j} \xi_i^\star \omega(a_{ij}) \xi_j` of the positive functional
$`\omega = \chi \circ \varphi`, with $`\xi_i = \chi(z_i)`, and positive functionals are completely
positive ({name}`PositiveLinearMap.toCompletelyPositiveMap`).

_Commutative unital domain_ ($`A` commutative and unital; Stinespring 1955, Theorem 4). Through the
Gelfand transform, $`A = C(X)` for the compact character space $`X`. Given a positive matrix
$`[a_{ij}]` and $`\varepsilon > 0`, cover $`X` by finitely many sets on which every $`a_{ij}` varies
by less than $`\varepsilon` around its value at a point $`x_k`, and take a subordinate partition of
unity $`g_k`. Then $`[\sum_k a_{ij}(x_k) g_k]` is within $`\varepsilon` of $`[a_{ij}]` entrywise,
and its image $`\sum_k [a_{ij}(x_k)] \otimes \varphi(g_k)` is a sum of Kronecker products of
positive scalar matrices with positive elements, which are positive
({name}`CStarMatrix.ofMatrix_smul_nonneg`). Letting $`\varepsilon \to 0` gives the positivity of
$`[\varphi(a_{ij})]`.

_Commutative domain_ ($`A` commutative, possibly nonunital). For $`h \ge 0` in $`A`, the compression
$`x \mapsto \varphi(h x h)` is a positive map on the commutative unital unitization of $`A`, hence
completely positive by the unital case, so $`[\varphi(h a_{ij} h)]` is positive for every positive
$`[a_{ij}]`. Along an increasing approximate unit $`h a_{ij} h \to a_{ij}`
({name}`Filter.IsIncreasingApproximateUnit.tendsto_mul_self`), and the positive cone is closed.

## Main declarations

* {forward}`TauCeti.isNPositive_of_commCodomain` and
  {forward}`PositiveLinearMap.toCompletelyPositiveMapOfCommCodomain`: a positive map into a
  commutative C⋆-algebra is completely positive.
* {forward}`TauCeti.isNPositive_of_commDomain` and
  {forward}`PositiveLinearMap.toCompletelyPositiveMapOfCommDomain`: a positive map on a commutative,
  possibly nonunital, C⋆-algebra is completely positive.

## References

* W. F. Stinespring, _Positive functions on C⋆-algebras_, Proc. Amer. Math. Soc. 6 (1955),
  211–216, Theorem 4.
* V. Paulsen, _Completely Bounded Maps and Operator Algebras_, Chapter 3.
-/

public section

open Filter Topology WeakDual
open scoped CStarAlgebra ComplexOrder


namespace TauCeti

section CommCodomain

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive map into a commutative C⋆-algebra is {lean}`n`-positive for every {lean}`n`. -/
theorem isNPositive_of_commCodomain [NonUnitalCommCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {φ : A →ₗ[ℂ] B} (hφ : ∀ a, 0 ≤ a → 0 ≤ φ a) (n : ℕ) :
    IsNPositive n φ := by
  refine isNPositive_iff.mpr fun M hM => CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun z => ?_
  rw [nonneg_iff_forall_characterSpace_nonneg]
  intro χ
  let ω : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((CharacterSpace.toCLM χ : B →ₗ[ℂ] ℂ) ∘ₗ φ)
    fun a ha => nonneg_iff_forall_characterSpace_nonneg.mp (hφ a ha) χ
  have hχ := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
    ((ω.toCompletelyPositiveMap.isNPositive n).map_cstarMatrix_nonneg hM) fun i => χ (z i)
  convert hχ using 1
  simp only [map_sum, map_mul, map_star, CStarMatrix.map_apply,
    CompletelyPositiveMap.coe_toLinearMap, PositiveLinearMap.toCompletelyPositiveMap_apply]
  -- `ω a = χ (φ a)`: `PositiveLinearMap.mk₀` keeps the underlying linear map.
  rfl

end CommCodomain

section UnitalCommDomain

variable {A B : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A matrix over a commutative unital C⋆-algebra is approximated entrywise, to within {lean}`ε`, by
a matrix $`[\sum_k a_{ij}(x_k) g_k]` for finitely many characters $`x_k` and positive $`g_k`. -/
private theorem exists_sum_smul_approx {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) A) {ε : ℝ}
    (hε : 0 < ε) : ∃ (t : Finset (characterSpace ℂ A)) (g : t → A), (∀ k, 0 ≤ g k) ∧
      ∀ i j, ‖M i j - ∑ k : t, (k : characterSpace ℂ A) (M i j) • g k‖ ≤ ε := by
  classical
  let U : characterSpace ℂ A → Set (characterSpace ℂ A) :=
    fun x => {y | ∀ i j, ‖y (M i j) - x (M i j)‖ < ε}
  have hcont (a : A) : Continuous fun y : characterSpace ℂ A => y a :=
    map_continuous (gelfandTransform ℂ A a)
  have hUo (x) : IsOpen (U x) := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_norm.comp ((hcont _).sub continuous_const)) continuous_const
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun x _ => Set.mem_iUnion.mpr ⟨x, fun i j => by simpa using hε⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun k : t => U k)
    (fun k => hUo k) fun y hy => by
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hyx⟩
  let g : t → A := fun k => (gelfandStarTransform A).symm ((ρ k).realToRCLike ℂ)
  have hg (k : t) (y : characterSpace ℂ A) : y (g k) = ρ k y := by
    simp only [g]
    rw [characterSpace_apply_gelfandStarTransform_symm, ContinuousMap.realToRCLike_apply,
      RCLike.ofReal_eq_complex_ofReal]
  refine ⟨t, g, fun k => ?_, fun i j => ?_⟩
  · rw [← map_le_map_iff (gelfandStarTransform A), map_zero, ContinuousMap.le_def]
    intro y
    simp only [g, StarAlgEquiv.apply_symm_apply, ContinuousMap.realToRCLike_apply,
      zero_apply]
    exact Complex.zero_le_real.mpr (ρ.nonneg k y)
  have hsum (y : characterSpace ℂ A) : ∑ k, (ρ k y : ℂ) = 1 := by
    have h := ρ.sum_eq_one (Set.mem_univ y)
    rw [finsum_eq_sum_of_fintype] at h
    exact_mod_cast h
  rw [← (gelfandTransform_isometry A).norm_map_of_map_zero (map_zero _),
    ContinuousMap.norm_le _ hε.le]
  intro y
  simp only [map_sub, map_sum, map_smul, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, gelfandTransform_apply_apply, hg, smul_eq_mul]
  calc ‖y (M i j) - ∑ k : t, (k : characterSpace ℂ A) (M i j) * ρ k y‖
      = ‖∑ k, (ρ k y : ℂ) * (y (M i j) - (k : characterSpace ℂ A) (M i j))‖ := by
        rw [Finset.sum_congr rfl fun k _ => mul_sub (ρ k y : ℂ) _ _, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hsum, one_mul]
        simp only [mul_comm]
    _ ≤ ∑ k, ρ k y * ε := by
        refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg k y)]
        by_cases h : ρ k y = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left (hρ k (subset_tsupport _ h) i j).le (ρ.nonneg k y)
    _ = ε := by
        rw [← Finset.sum_mul, show ∑ k, ρ k y = 1 by exact_mod_cast hsum y, one_mul]

/-- A positive map on a commutative unital C⋆-algebra is {lean}`n`-positive for every {lean}`n`
(Stinespring). -/
private theorem isNPositive_of_commDomain_of_unital [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {φ : A →ₗ[ℂ] B} (hφ : ∀ a, 0 ≤ a → 0 ≤ φ a) (n : ℕ) : IsNPositive n φ := by
  refine isNPositive_iff.mpr fun M hM => ?_
  have hcont : Continuous φ := map_continuous (PositiveLinearMap.mk₀ φ hφ)
  have hN (k : ℕ) : ∃ N : CStarMatrix (Fin n) (Fin n) A,
      0 ≤ N.map φ ∧ ∀ i j, ‖M i j - N i j‖ ≤ 1 / (k + 1) := by
    obtain ⟨t, g, hg, hle⟩ := exists_sum_smul_approx M (ε := 1 / (k + 1)) (by positivity)
    refine ⟨CStarMatrix.ofMatrix
      (Matrix.of fun i j => ∑ l : t, (l : characterSpace ℂ A) (M i j) • g l), ?_,
      fun i j => by simpa using hle i j⟩
    have h : (CStarMatrix.ofMatrix (Matrix.of fun i j =>
        ∑ l : t, (l : characterSpace ℂ A) (M i j) • g l)).map φ =
        ∑ l : t, CStarMatrix.ofMatrix (Matrix.of fun i j =>
          (M.map (l : characterSpace ℂ A)) i j • φ (g l)) := by
      ext i j
      simp [CStarMatrix.sum_apply, map_sum, map_smul]
    rw [h]
    exact Finset.sum_nonneg fun l _ => CStarMatrix.ofMatrix_smul_nonneg
      (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' (l : characterSpace ℂ A) n M hM)
      (hφ _ (hg l))
  choose N hN0 hNle using hN
  refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
  have hlim : Tendsto (fun k => ∑ i, ∑ j, star (w i) * (N k).map φ i j * w j) atTop
      (𝓝 (∑ i, ∑ j, star (w i) * M.map φ i j * w j)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    refine ((hcont.tendsto _).comp ?_ |>.const_mul _).mul_const _
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [norm_sub_rev] using hNle k i j
  exact ge_of_tendsto' hlim fun k => CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hN0 k) w

end UnitalCommDomain

section CommDomain

variable {A B : Type*} [NonUnitalCommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

open Unitization in
/-- For $`h \ge 0`, the compressions $`[\varphi(h a_{ij} h)]` of a positive matrix $`[a_{ij}]` over
a commutative C⋆-algebra are positive. -/
private theorem map_mul_mul_nonneg {φ : A →ₗ[ℂ] B} (hφ : ∀ a, 0 ≤ a → 0 ≤ φ a) {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) A} (hM : 0 ≤ M) {h : A} (hh : 0 ≤ h) :
    0 ≤ M.map fun a => φ (h * a * h) := by
  let c : Unitization ℂ A →ₗ[ℂ] A :=
    sndHom ℂ ℂ A ∘ₗ LinearMap.mulLeftRight ℂ ((h : Unitization ℂ A), (h : Unitization ℂ A))
  have hc (x : Unitization ℂ A) :
      ((c x : A) : Unitization ℂ A) = (h : Unitization ℂ A) * x * h := by
    rw [← inl_fst_add_inr_snd_eq ((h : Unitization ℂ A) * x * (h : Unitization ℂ A))]
    simp [c]
  have hψ : ∀ x, 0 ≤ x → 0 ≤ (φ ∘ₗ c) x := fun x hx => hφ _ <| (inr_nonneg_iff ℂ).mp <| by
    rw [hc]
    exact conjugate_nonneg_of_nonneg hx ((inr_nonneg_iff ℂ).mpr hh)
  -- The unitization's `StarOrderedRing` instance is stated for its own ring structure, while this
  -- argument is for the ring structure of its `CommCStarAlgebra` instance; the two agree up to
  -- unfolding, so the instance is supplied with `exact`.
  have hinr := @CompletelyPositiveMapClass.map_cstarMatrix_nonneg' _ _ (Unitization ℂ A) _ _ _ _ _
    (by exact (inferInstance : StarOrderedRing (Unitization ℂ A))) _ _
    (inrNonUnitalStarAlgHom ℂ A) n M hM
  convert (isNPositive_of_commDomain_of_unital hψ n).map_cstarMatrix_nonneg hinr using 1
  ext i j
  simp [c, ← inr_mul]

/-- A positive map on a commutative, possibly nonunital, C⋆-algebra is {lean}`n`-positive for every
{lean}`n` (Stinespring). -/
theorem isNPositive_of_commDomain {φ : A →ₗ[ℂ] B} (hφ : ∀ a, 0 ≤ a → 0 ≤ φ a)
    (n : ℕ) : IsNPositive n φ := by
  refine isNPositive_iff.mpr fun M hM => CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
  have hcont : Continuous φ := map_continuous (PositiveLinearMap.mk₀ φ hφ)
  have hl := _root_.CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hlim : Tendsto (fun h => ∑ i, ∑ j, star (w i) * φ (h * M i j * h) * w j)
      (_root_.CStarAlgebra.approximateUnit A) (𝓝 (∑ i, ∑ j, star (w i) * M.map φ i j * w j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (((hcont.tendsto _).comp (hl.tendsto_mul_self _)).const_mul _).mul_const _
  refine ge_of_tendsto hlim (hl.eventually_nonneg.mono fun h hh => ?_)
  simpa using CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (map_mul_mul_nonneg hφ hM hh) w

end CommDomain

end TauCeti

namespace PositiveLinearMap

open TauCeti

variable {A B : Type*}

/-- A positive linear map into a commutative C⋆-algebra, as a completely positive map. -/
def toCompletelyPositiveMapOfCommCodomain [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →ₚ[ℂ] B) : A →CP B :=
  CompletelyPositiveMap.ofIsNPositive φ.toLinearMap
    (isNPositive_of_commCodomain fun _ ha => map_nonneg φ ha)

@[simp]
theorem coe_toCompletelyPositiveMapOfCommCodomain [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →ₚ[ℂ] B) : ⇑φ.toCompletelyPositiveMapOfCommCodomain = φ :=
  CompletelyPositiveMap.coe_ofIsNPositive _ _

/-- A positive linear map on a commutative, possibly nonunital, C⋆-algebra, as a completely
positive map. -/
noncomputable def toCompletelyPositiveMapOfCommDomain [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (φ : A →ₚ[ℂ] B) : A →CP B :=
  CompletelyPositiveMap.ofIsNPositive φ.toLinearMap
    (isNPositive_of_commDomain fun _ ha => map_nonneg φ ha)

@[simp]
theorem coe_toCompletelyPositiveMapOfCommDomain [NonUnitalCommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (φ : A →ₚ[ℂ] B) : ⇑φ.toCompletelyPositiveMapOfCommDomain = φ :=
  CompletelyPositiveMap.coe_ofIsNPositive _ _

end PositiveLinearMap
