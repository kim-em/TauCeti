/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.Category.Monoidal
public import TauCeti.CategoryTheory.Dagger.SignedCup
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.QuantumGroups.FreeOrthogonal.Admissible
import scripts.DocRoles

set_option doc.verso true

/-!
# The signed cup of a free orthogonal quantum group

Let $`F` be an $`n \times n` matrix with $`F \overline{F} = c \cdot 1` for a real $`c \ne 0`, where
$`\overline{F}` is the entrywise conjugate of $`F`. These are the matrices for which the free
orthogonal quantum group $`O_F^+` is defined, and its fundamental representation on $`\mathbb{C}^n`
is self-conjugate through the vector

$`E(1) = \sum_{i,j} F_{ji} e_i \otimes e_j`.

This file studies $`E` as a morphism {forward}`Matrix.cup`
$`F : \mathbb{1} \longrightarrow X \otimes X` in the category of finite-dimensional Hilbert spaces,
for {forward_lean}`X = EuclideanSpace 𝕜 n`. Inserting $`E` to the right of $`X` and contracting the
first two factors against $`E^\dagger` acts on $`X` as the matrix $`F \overline{F}`
({forward}`Matrix.whiskerLeft_cup_comp_dagger_cup`); so when $`F \overline{F} = c \cdot 1` this
zigzag is $`c` times the identity, $`(E^* \otimes 1)(1 \otimes E) = c 1`. Consequently the
normalized cup $`E / \sqrt{|}c|` is a signed cup whose zigzag sign is the sign of $`c`
({forward}`Matrix.isSignedCup_smul_cup`). It is the coevaluation of the self-duality
{name (full := TauCeti.IsSignedCup.exactPairing)}`IsSignedCup.exactPairing`, whose norm product is
$`\|E\|^2 / |c|`; in the representation category of $`O_F^+`, where $`E` is an intertwiner, this
bounds the intrinsic dimension of the fundamental representation. This bound is at least $`n`, with
equality exactly when $`F` is a scalar multiple of a unitary matrix
({forward}`Matrix.card_le_norm_smul_cup_sq`, {forward}`Matrix.norm_smul_cup_sq_eq_card_iff`).

For example $`F = [[0, 1], [-2, 0]]` has $`F \overline{F} = -2 \cdot 1`, so its cup
$`-2 e_0 \otimes e_1 + e_1 \otimes e_0` has squared norm $`5`, and the normalized cup has zigzag
sign $`-1` and norm product $`5 / 2 > 2`.

## Main declarations

* {forward}`Matrix.cupVector`, {forward}`Matrix.cup`: the vector $`E(1)` and the morphism $`E`.
* {forward}`Matrix.whiskerLeft_cup_comp_dagger_cup`: the zigzag of $`E` is the operator of
  $`F \overline{F}`.
* {forward}`Matrix.isSignedCup_smul_cup`: $`E / \sqrt{|}c|` has zigzag sign the sign of $`c`.
* {forward}`Matrix.norm_cup_sq`: $`\|E\|^2 = \sum_{i,j} \|F_{ij}\|^2`.
* {forward}`Matrix.card_le_norm_smul_cup_sq`, {forward}`Matrix.norm_smul_cup_sq_eq_card_iff`: the
  norm product of the normalized cup is at least $`n`, with equality exactly for scalar multiples of
  unitaries.

## References

* T. Banica, _Théorie des représentations du groupe quantique compact libre O(n)_,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244, Proposition 1 and Lemma 1.
* S. Malacarne, _Woronowicz's Tannaka–Krein duality and free orthogonal quantum groups_,
  Math. Scand. 122 (2018), 151–160, §2 and Lemma 2.1.
* S. Neshveyev and L. Tuset, _Compact Quantum Groups and Their Representation Categories_, §2.5.
  Their sign parameter for a self-conjugate object is the negative of the zigzag sign used here.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct TauCeti

universe u

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The vector $`\sum_{i,j} F_{ji} e_i \otimes e_j` in $`\mathbb{k}^n \otimes \mathbb{k}^n` attached
to a square matrix {lean}`F`. When $`F \overline{F} = c \cdot 1` for real $`c \ne 0`, this is the
vector $`E(1)` through which the fundamental representation of the free orthogonal quantum group
$`O_F^+` is self-conjugate. -/
def cupVector (F : Matrix n n 𝕜) : EuclideanSpace 𝕜 n ⊗[𝕜] EuclideanSpace 𝕜 n :=
  ∑ i, ∑ j, EuclideanSpace.single i (F j i) ⊗ₜ EuclideanSpace.single j 1

/-- The cup vector is the double sum of the matrix coefficients in the tensor basis. -/
theorem cupVector_def (F : Matrix n n 𝕜) :
    F.cupVector = ∑ i, ∑ j, EuclideanSpace.single i (F j i) ⊗ₜ EuclideanSpace.single j 1 := (rfl)

/-- The inner product of {lean}`Matrix.cupVector F` with an elementary tensor $`x \otimes y` is
$`\sum_{i,j} \overline{F_{ji}} x_i y_j`. -/
theorem inner_cupVector_tmul (F : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    inner 𝕜 F.cupVector (x ⊗ₜ y) = ∑ i, ∑ j, star (F j i) * x i * y j := by
  simp only [cupVector, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.inner_single_left, mul_assoc]

/-- The squared norm of {lean}`Matrix.cupVector F` is the squared Hilbert–Schmidt norm of {lean}`F`.
-/
theorem norm_cupVector_sq (F : Matrix n n 𝕜) :
    ‖F.cupVector‖ ^ 2 = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner 𝕜, Finset.sum_comm]
  nth_rw 2 [cupVector]
  simp only [inner_sum, inner_cupVector_tmul, PiLp.single_apply]
  simp [RCLike.star_def, RCLike.conj_mul]

variable {𝕜 : Type u} [RCLike 𝕜] {n : Type u} [Fintype n] [DecidableEq n]

/-- The cup $`E : 𝟙 \longrightarrow X \otimes X` of a square matrix {lean}`F`, for
$`X = \mathbb{k}^n` in the category of finite-dimensional Hilbert spaces: it sends $`1` to
$`\operatorname{cupVector}(F) = \sum_{i,j} F_{ji} e_i \otimes e_j`. -/
def cup (F : Matrix n n 𝕜) :
    𝟙_ (FDHilbertCat.{u, u} 𝕜) ⟶
      FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ⊗ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) :=
  ObjectProperty.homMk (ContinuousLinearMap.toSpanSingleton 𝕜 F.cupVector)

/-- The cup of {lean}`F` is the map {lean}`fun t : 𝕜 ↦ t • Matrix.cupVector F`. -/
@[simp] theorem cup_hom (F : Matrix n n 𝕜) :
    F.cup.hom = ContinuousLinearMap.toSpanSingleton 𝕜 F.cupVector := (rfl)

/-- The adjoint of the cup of {lean}`F` is the inner product with {lean}`Matrix.cupVector F`. -/
@[simp high] theorem dagger_cup_hom (F : Matrix n n 𝕜) :
    (dagger F.cup).hom = innerSL 𝕜 F.cupVector := by
  have := FiniteDimensional.completeSpace 𝕜 (EuclideanSpace 𝕜 n ⊗[𝕜] EuclideanSpace 𝕜 n)
  rw [ObjectProperty.dagger_hom, HilbertCat.dagger_eq_adjoint, cup_hom,
    ContinuousLinearMap.adjoint_toSpanSingleton]

/-- The norm of the cup of {lean}`F` is the norm of {lean}`Matrix.cupVector F`. -/
@[simp] theorem norm_cup (F : Matrix n n 𝕜) : ‖F.cup‖ = ‖F.cupVector‖ := by
  rw [ObjectProperty.norm_def, cup_hom]
  exact ContinuousLinearMap.norm_toSpanSingleton _

/-- The squared norm of the cup of {lean}`F` is the squared Hilbert–Schmidt norm of {lean}`F`. -/
theorem norm_cup_sq (F : Matrix n n 𝕜) : ‖F.cup‖ ^ 2 = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  rw [norm_cup, norm_cupVector_sq]

/-- The zigzag of the cup of {lean}`F`, evaluated at $`x \otimes 1`. -/
private theorem rTensor_innerSL_cupVector_assocIsometry_symm (F : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    (innerSL 𝕜 F.cupVector).rTensor (EuclideanSpace 𝕜 n)
        ((assocIsometry 𝕜 _ _ _).symm
          ((ContinuousLinearMap.toSpanSingleton 𝕜 F.cupVector).lTensor _ (x ⊗ₜ (1 : 𝕜)))) =
      (1 : 𝕜) ⊗ₜ toEuclideanCLM (n := n) (𝕜 := 𝕜) (F * F.map star) x := by
  apply (TensorProduct.lid 𝕜 _).injective
  simp only [ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, ContinuousLinearMap.rTensor_apply, assocIsometry_symm_apply]
  nth_rw 2 [cupVector]
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul]
  ext m
  -- Both sides are `∑ⱼₖ F_mj conj (F_jk) x_k`.
  simp [inner_cupVector_tmul, mulVec, dotProduct, Finset.mul_sum, Pi.single_apply, mul_left_comm,
    PiLp.single_apply, mul_comm]

/-- Inserting the cup $`E` of {lean}`F` to the right of $`X = \mathbb{k}^n` and contracting the
first two factors against $`E^\dagger` acts on $`X` as the matrix {lean}`F * F.map star`, up to the
unitors.
-/
theorem whiskerLeft_cup_comp_dagger_cup (F : Matrix n n 𝕜) :
    FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ◁ F.cup ≫ (α_ _ _ _).inv ≫
        dagger F.cup ▷ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) =
      (ρ_ _).hom ≫ ObjectProperty.homMk (toEuclideanCLM (n := n) (𝕜 := 𝕜) (F * F.map star)) ≫
        (λ_ _).inv := by
  rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id_assoc]
  ext1
  ext x
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp,
    FDHilbertCat.whiskerRight_hom, FDHilbertCat.whiskerLeft_hom, FDHilbertCat.associator_inv_hom,
    FDHilbertCat.leftUnitor_inv_hom, FDHilbertCat.rightUnitor_inv_hom, dagger_cup_hom, cup_hom,
    ObjectProperty.homMk_hom, HilbertCat.hom_eq, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'', TensorProduct.lidIsometry_symm_apply,
    TensorProduct.symm_ridIsometry_apply]
  exact rTensor_innerSL_cupVector_assocIsometry_symm F x

/-- If {lean}`F * F.map star = c • 1`, the cup $`E` of {lean}`F` satisfies
$`(E^* \otimes 1)(1 \otimes E) = c 1`, with the associator and unitors inserted. -/
theorem whiskerLeft_cup_comp_dagger_cup_of_mul_map_star_eq (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) :
    FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ◁ F.cup ≫ (α_ _ _ _).inv ≫
        dagger F.cup ▷ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) =
      (c : 𝕜) • ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [whiskerLeft_cup_comp_dagger_cup, hF, map_smul, map_one]
  have : (ObjectProperty.homMk ((c : 𝕜) • (1 : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)) :
      FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ⟶ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n)) =
      (c : 𝕜) • 𝟙 _ := by
    ext1
    rw [ObjectProperty.smul_hom,
      ObjectProperty.FullSubcategory.id_hom, HilbertCat.id_eq_id, ObjectProperty.homMk_hom,
      ContinuousLinearMap.one_def]
  rw [this, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

/-- If {lean}`F * F.map star = c • 1` with $`c \ne 0`, the normalized cup $`E / \sqrt{|}c|` of
{lean}`F` is a signed cup whose zigzag sign {lean}`s` is the sign of {lean}`c`, so it is the
coevaluation of a signed self-duality of $`\mathbb{k}^n`. -/
theorem isSignedCup_smul_cup (F : Matrix n n 𝕜) {c : ℝ} (hF : F * F.map star = (c : 𝕜) • 1)
    (hc : c ≠ 0) {s : ℤˣ} (hs : ((s : ℤ) : ℝ) * |c| = c) :
    IsSignedCup s ((((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup) := by
  rw [isSignedCup_iff, dagger_smul, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    smul_smul, whiskerLeft_cup_comp_dagger_cup_of_mul_map_star_eq F hF, smul_smul,
    ← Int.cast_smul_eq_zsmul 𝕜]
  refine congrArg (· • _) ?_
  have hc' : 0 < |c| := abs_pos.2 hc
  have h : (Real.sqrt |c|)⁻¹ * (Real.sqrt |c|)⁻¹ * c = ((s : ℤ) : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt hc'.le, inv_mul_eq_div, div_eq_iff hc'.ne']
    exact hs.symm
  rw [RCLike.star_def, RCLike.conj_ofReal]
  exact_mod_cast h

/-- The squared norm of the normalized cup $`E / \sqrt{|}c|` of {lean}`F` is
$`\sum_{i,j} \|F_{ij}\|^2 / |c|`. When {lean}`F * F.map star = c • 1` for real $`c \ne 0`, the
evaluation of the signed self-duality has the same norm, so this is its norm product. -/
theorem norm_smul_cup_sq (F : Matrix n n 𝕜) (c : ℝ) :
    ‖(((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup‖ ^ 2 = (∑ i, ∑ j, ‖F i j‖ ^ 2) / |c| := by
  rw [norm_smul, mul_pow, norm_cup_sq, RCLike.norm_ofReal, abs_inv, inv_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg c), inv_mul_eq_div]

/-- If {lean}`F * F.map star = c • 1` with $`c \ne 0`, the squared norm of the normalized cup
$`E / \sqrt{|}c|` of {lean}`F` is at least {lean}`n`. -/
theorem card_le_norm_smul_cup_sq (F : Matrix n n 𝕜) {c : ℝ} (hF : F * F.map star = (c : 𝕜) • 1)
    (hc : c ≠ 0) :
    (Fintype.card n : ℝ) ≤ ‖(((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup‖ ^ 2 := by
  rw [norm_smul_cup_sq, le_div_iff₀ (abs_pos.2 hc)]
  exact F.card_mul_abs_le_sum_norm_sq hF

/-- If {lean}`F * F.map star = c • 1` with $`c \ne 0`, the squared norm of the normalized cup
$`E / \sqrt{|}c|` of {lean}`F` is {lean}`n` exactly when {lean}`F` is a scalar multiple of a unitary
matrix. -/
theorem norm_smul_cup_sq_eq_card_iff (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0) :
    ‖(((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup‖ ^ 2 = Fintype.card n ↔
      ∃ r : 𝕜, ∃ U ∈ Matrix.unitaryGroup n 𝕜, F = r • U := by
  rw [norm_smul_cup_sq, div_eq_iff (abs_ne_zero.2 hc)]
  exact F.sum_norm_sq_eq_card_mul_abs_iff hF

end Matrix
