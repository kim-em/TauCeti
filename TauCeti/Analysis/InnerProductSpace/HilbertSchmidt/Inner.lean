/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hilbert–Schmidt inner product

For two linear maps $`A, B : W \to V` out of a finite-dimensional real inner product space, the
*Hilbert–Schmidt inner product* is
$`\langle A, B\rangle_{\mathrm{HS}} = \sum_i \langle A(e_i), B(e_i)\rangle` for any orthonormal
basis $`e_i` of the source. It is defined as the metric trace {name}`LinearMap.BilinMap.metricTrace`
of the bilinear form $`(u, v) \mapsto \langle A(u), B(v)\rangle`, so it does not depend on a basis.
It is symmetric and bilinear, and on the diagonal it is the square of the Frobenius seminorm
{name}`TauCeti.UnitarilyInvariantSeminorm.frobenius` and of the Hilbert–Schmidt norm
{name}`ContinuousLinearMap.hilbertSchmidtNorm`.

## Main definitions

* {forward}`ContinuousLinearMap.hilbertSchmidtInner`: the Hilbert–Schmidt inner product
  $`\langle A, B\rangle_{\mathrm{HS}}`.
* {forward}`ContinuousLinearMap.hilbertSchmidtInnerL`: the continuous linear functional
  $`B \mapsto \langle A, B\rangle_{\mathrm{HS}}`.
* {forward}`ContinuousLinearMap.hilbertSchmidtInnerSL`: the continuous bilinear map
  $`(A, B) \mapsto \langle A, B\rangle_{\mathrm{HS}}`.

## Main statements

* {forward}`ContinuousLinearMap.hilbertSchmidtInner_eq_sum`:
  $`\langle A, B\rangle_{\mathrm{HS}} = \sum_i \langle A(e_i), B(e_i)\rangle` in any orthonormal
  basis.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner`: the sum of products
  of matrix coefficients in independently chosen source and target orthonormal bases.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_comm`: symmetry.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_add_left`,
  {forward}`ContinuousLinearMap.hilbertSchmidtInner_sub_left`,
  {forward}`ContinuousLinearMap.hilbertSchmidtInner_neg_left`,
  {forward}`ContinuousLinearMap.hilbertSchmidtInner_smul_left` and their right-hand versions:
  bilinearity.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_frobenius` and
  {forward}`ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm`:
  $`\langle A, A\rangle_{\mathrm{HS}} = \|A\|_F^2` and
  $`\langle A, A\rangle_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}^2`.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_adjoint_right`:
  $`\langle A, B^\dagger\rangle_{\mathrm{HS}} = \operatorname{tr}(B \circ A)`.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_rankOne_left` and
  {forward}`ContinuousLinearMap.hilbertSchmidtInner_rankOne_right`:
  $`\langle x \otimes y, A\rangle_{\mathrm{HS}} = \langle x, A(y)\rangle` for the rank-one map
  $`x \otimes y = \operatorname{rankOne}_{\mathbb{R}}(x, y)`, and its mirror image.
* {forward}`ContinuousLinearMap.hilbertSchmidtInner_self_nonneg` and
  {forward}`ContinuousLinearMap.hilbertSchmidtInner_self_eq_zero_iff`: positive definiteness.
* {forward}`ContinuousLinearMap.continuous_hilbertSchmidtInner`: joint continuity.
* {forward}`ContinuousLinearMap.abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm`:
  $`|\langle A, B\rangle_{\mathrm{HS}}| \le d\,\|A\|\,\|B\|` with $`d` the dimension of the source.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The *Hilbert–Schmidt inner product*
$`\langle A, B\rangle_{\mathrm{HS}} = \sum_i \langle A(e_i), B(e_i)\rangle` of two linear maps out
of a finite-dimensional real inner product space, for any orthonormal basis $`e_i` of the source
({forward}`ContinuousLinearMap.hilbertSchmidtInner_eq_sum`): the metric trace of the bilinear form
$`(u, v) \mapsto \langle A(u), B(v)\rangle`, so it does not depend on a basis. -/
noncomputable def hilbertSchmidtInner (A B : W →L[ℝ] V) : ℝ :=
  LinearMap.BilinMap.metricTrace ((innerₗ V).compl₁₂ (A : W →ₗ[ℝ] V) (B : W →ₗ[ℝ] V))

/-- The Hilbert–Schmidt inner product is the metric trace of
$`(u, v) \mapsto \langle A(u), B(v)\rangle`. -/
theorem hilbertSchmidtInner_def (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner B =
      LinearMap.BilinMap.metricTrace ((innerₗ V).compl₁₂ (A : W →ₗ[ℝ] V) (B : W →ₗ[ℝ] V)) :=
  (rfl)

/-- The Hilbert–Schmidt inner product in an orthonormal basis:
$`\langle A, B\rangle_{\mathrm{HS}} = \sum_i \langle A(e_i), B(e_i)\rangle`. -/
theorem hilbertSchmidtInner_eq_sum (A B : W →L[ℝ] V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) : A.hilbertSchmidtInner B = ∑ i, ⟪A (b i), B (b i)⟫_ℝ := by
  simp only [hilbertSchmidtInner_def, LinearMap.BilinMap.metricTrace_eq_sum _ b,
    LinearMap.compl₁₂_apply, innerₗ_apply_apply, coe_coe]

/-- The Hilbert–Schmidt inner product is the sum of products of matrix coefficients. -/
theorem hilbertSchmidtInner_eq_sum_sum_inner_mul_inner (A B : W →L[ℝ] V)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ V) :
    A.hilbertSchmidtInner B =
      ∑ i, ∑ j, inner ℝ (A (b i)) (c j) * inner ℝ (B (b i)) (c j) := by
  rw [hilbertSchmidtInner_eq_sum A B b]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [real_inner_comm (B (b i))] using
    (c.sum_inner_mul_inner (A (b i)) (B (b i))).symm

/-- The Hilbert–Schmidt inner product is symmetric. -/
theorem hilbertSchmidtInner_comm (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner B = B.hilbertSchmidtInner A := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), real_inner_comm (A _)]

/-- The Hilbert–Schmidt inner product vanishes when its left argument is zero. -/
@[simp]
theorem hilbertSchmidtInner_zero_left (B : W →L[ℝ] V) :
    (0 : W →L[ℝ] V).hilbertSchmidtInner B = 0 := by
  simp [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W)]

/-- The Hilbert–Schmidt inner product vanishes when its right argument is zero. -/
@[simp]
theorem hilbertSchmidtInner_zero_right (A : W →L[ℝ] V) : A.hilbertSchmidtInner 0 = 0 := by
  simp [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W)]

/-- The Hilbert–Schmidt inner product is additive in its left argument. -/
theorem hilbertSchmidtInner_add_left (A₁ A₂ B : W →L[ℝ] V) :
    (A₁ + A₂).hilbertSchmidtInner B = A₁.hilbertSchmidtInner B + A₂.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), add_apply, inner_add_left,
    Finset.sum_add_distrib]

/-- The Hilbert–Schmidt inner product is additive in its right argument. -/
theorem hilbertSchmidtInner_add_right (A B₁ B₂ : W →L[ℝ] V) :
    A.hilbertSchmidtInner (B₁ + B₂) = A.hilbertSchmidtInner B₁ + A.hilbertSchmidtInner B₂ := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), add_apply, inner_add_right,
    Finset.sum_add_distrib]

/-- The Hilbert–Schmidt inner product is homogeneous in its left argument. -/
theorem hilbertSchmidtInner_smul_left (c : ℝ) (A B : W →L[ℝ] V) :
    (c • A).hilbertSchmidtInner B = c * A.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), smul_apply,
    real_inner_smul_left, Finset.mul_sum]

/-- The Hilbert–Schmidt inner product is homogeneous in its right argument. -/
theorem hilbertSchmidtInner_smul_right (c : ℝ) (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner (c • B) = c * A.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), smul_apply,
    real_inner_smul_right, Finset.mul_sum]

/-- The Hilbert–Schmidt inner product is subtractive in its left argument. -/
theorem hilbertSchmidtInner_sub_left (A₁ A₂ B : W →L[ℝ] V) :
    (A₁ - A₂).hilbertSchmidtInner B = A₁.hilbertSchmidtInner B - A₂.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), sub_apply, inner_sub_left,
    Finset.sum_sub_distrib]

/-- The Hilbert–Schmidt inner product is subtractive in its right argument. -/
theorem hilbertSchmidtInner_sub_right (A B₁ B₂ : W →L[ℝ] V) :
    A.hilbertSchmidtInner (B₁ - B₂) = A.hilbertSchmidtInner B₁ - A.hilbertSchmidtInner B₂ := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]

/-- The Hilbert–Schmidt inner product changes sign with its left argument. -/
theorem hilbertSchmidtInner_neg_left (A B : W →L[ℝ] V) :
    (-A).hilbertSchmidtInner B = -A.hilbertSchmidtInner B := by
  simpa using hilbertSchmidtInner_smul_left (-1) A B

/-- The Hilbert–Schmidt inner product changes sign with its right argument. -/
theorem hilbertSchmidtInner_neg_right (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner (-B) = -A.hilbertSchmidtInner B := by
  simpa using hilbertSchmidtInner_smul_right (-1) A B

/-- The Hilbert–Schmidt inner product $`(A, B) \mapsto \langle A, B\rangle_{\mathrm{HS}}` as a
continuous bilinear map. -/
noncomputable def hilbertSchmidtInnerSL : (W →L[ℝ] V) →L[ℝ] (W →L[ℝ] V) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (E := V)).bilinearComp (apply ℝ V (stdOrthonormalBasis ℝ W i))
    (apply ℝ V (stdOrthonormalBasis ℝ W i))

/-- The Hilbert–Schmidt inner product $`B \mapsto \langle A, B\rangle_{\mathrm{HS}}` with a fixed
left argument, as a continuous linear functional. -/
noncomputable def hilbertSchmidtInnerL (A : W →L[ℝ] V) : (W →L[ℝ] V) →L[ℝ] ℝ :=
  hilbertSchmidtInnerSL A

@[simp]
theorem hilbertSchmidtInnerSL_apply (A : W →L[ℝ] V) :
    hilbertSchmidtInnerSL A = A.hilbertSchmidtInnerL :=
  (rfl)

@[simp]
theorem hilbertSchmidtInnerL_apply (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInnerL B = A.hilbertSchmidtInner B := by
  simp [hilbertSchmidtInnerL, hilbertSchmidtInnerSL,
    hilbertSchmidtInner_eq_sum A B (stdOrthonormalBasis ℝ W)]

/-- The Hilbert–Schmidt inner product is jointly continuous for the operator norm. -/
theorem continuous_hilbertSchmidtInner :
    Continuous fun A : (W →L[ℝ] V) × (W →L[ℝ] V) ↦ A.1.hilbertSchmidtInner A.2 := by
  simpa using (hilbertSchmidtInnerSL (W := W) (V := V)).isBoundedBilinearMap.continuous

/-- The Hilbert–Schmidt inner product is controlled by the operator norms:
$`|\langle A, B\rangle_{\mathrm{HS}}| \le d\,\|A\|\,\|B\|`, where $`d` is the dimension of the
source. -/
theorem abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm (A B : W →L[ℝ] V) :
    |A.hilbertSchmidtInner B| ≤ Module.finrank ℝ W * ‖A‖ * ‖B‖ := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, mul_assoc]
  calc |∑ i, ⟪A (b i), B (b i)⟫_ℝ| ≤ ∑ _i : Fin (Module.finrank ℝ W), ‖A‖ * ‖B‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖A (b i)‖ * ‖B (b i)‖ ≤ (‖A‖ * ‖b i‖) * (‖B‖ * ‖b i‖) := by
              gcongr <;> exact le_opNorm _ _
          _ = ‖A‖ * ‖B‖ := by rw [b.orthonormal.1 i]; ring
    _ = _ := by simp

/-- On the diagonal, the Hilbert–Schmidt inner product is the square of the Frobenius seminorm:
$`\langle A, A\rangle_{\mathrm{HS}} = \|A\|_F^2`. -/
theorem hilbertSchmidtInner_self_eq_sq_frobenius (A : W →L[ℝ] V) :
    A.hilbertSchmidtInner A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ W V A.toLinearMap ^ 2 := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  simp

/-- On the diagonal, the Hilbert–Schmidt inner product is the square of the Hilbert–Schmidt norm:
$`\langle A, A\rangle_{\mathrm{HS}} = \|A\|_{\mathrm{HS}}^2`. -/
theorem hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (A : W →L[ℝ] V) :
    A.hilbertSchmidtInner A = A.hilbertSchmidtNorm ^ 2 := by
  rw [hilbertSchmidtInner_self_eq_sq_frobenius, hilbertSchmidtNorm_eq_frobenius]

/-- The Hilbert–Schmidt inner product is nonnegative on the diagonal. -/
theorem hilbertSchmidtInner_self_nonneg (A : W →L[ℝ] V) : 0 ≤ A.hilbertSchmidtInner A := by
  rw [hilbertSchmidtInner_self_eq_sq_frobenius]
  exact sq_nonneg _

/-- Pairing with a rank-one map:
$`\langle x \otimes y, A\rangle_{\mathrm{HS}} = \langle x, A(y)\rangle`, where
{lean}`InnerProductSpace.rankOne ℝ x y` $`= \langle y, \cdot\rangle\, x` has the matrix coefficients
$`x_j y_k`. -/
@[simp]
theorem hilbertSchmidtInner_rankOne_left (x : V) (y : W) (A : W →L[ℝ] V) :
    (InnerProductSpace.rankOne ℝ x y).hilbertSchmidtInner A = ⟪x, A y⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ W
  conv_rhs => rw [← b.sum_repr' y]
  simp [hilbertSchmidtInner_eq_sum _ _ b, inner_smul_left, inner_sum, inner_smul_right,
    real_inner_comm]

/-- Pairing with a rank-one map:
$`\langle A, x \otimes y\rangle_{\mathrm{HS}} = \langle A(y), x\rangle`, where
{lean}`InnerProductSpace.rankOne ℝ x y` $`= \langle y, \cdot\rangle\, x`. -/
@[simp]
theorem hilbertSchmidtInner_rankOne_right (A : W →L[ℝ] V) (x : V) (y : W) :
    A.hilbertSchmidtInner (InnerProductSpace.rankOne ℝ x y) = ⟪A y, x⟫_ℝ := by
  rw [hilbertSchmidtInner_comm, hilbertSchmidtInner_rankOne_left, real_inner_comm]

/-- The Hilbert–Schmidt inner product is positive definite: $`\langle A, A\rangle_{\mathrm{HS}} = 0`
exactly when $`A = 0`. -/
@[simp]
theorem hilbertSchmidtInner_self_eq_zero_iff (A : W →L[ℝ] V) :
    A.hilbertSchmidtInner A = 0 ↔ A = 0 := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_self_eq_sq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity]
  simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, norm_eq_zero, coe_coe]
  refine ⟨fun h ↦ ext fun v ↦ ?_, fun h i ↦ by simp [h]⟩
  rw [← b.sum_repr' v]
  simp [h]

section Adjoint

variable [CompleteSpace V]

/-- Pairing with an adjoint is a trace:
$`\langle A, B^\dagger\rangle_{\mathrm{HS}} = \operatorname{tr}(B \circ A)`. -/
theorem hilbertSchmidtInner_adjoint_right (A : W →L[ℝ] V) (B : V →L[ℝ] W) :
    A.hilbertSchmidtInner (adjoint B) = LinearMap.trace ℝ W (B ∘L A).toLinearMap := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_inner_right, real_inner_comm, coe_coe, comp_apply]

end Adjoint

end ContinuousLinearMap
