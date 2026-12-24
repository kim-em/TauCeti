/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison bound on a growing plane wave

On the slab $`[0, T] \times \mathbb{R}^n` let
$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`. For coefficients
with $`0 \le \xi^T a \xi`, $`\operatorname{tr} a \le \Lambda (1 + \|x\|^2)`,
$`\|b\| \le \beta (1 + \|x\|)` and $`c \le \gamma` for $`0 < t < T`, where $`0 \le \gamma`, a
classical solution, bounded above, of $`P u \le F` with $`u(\cdot, 0) \le M`, where $`0 \le M` and
$`0 \le F`, satisfies $`u \le \exp(\gamma(t), M + t(F))`
({name}`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`).
This file tests the bound on the explicit function

$`u(t, x) = e^t \cos \langle \xi, x \rangle`

for the heat operator $`P = \partial_t - \Delta` ($`a = 1`, $`b = 0`, $`c = 0`), for a fixed
frequency $`\xi`.

* Since $`\Delta \cos \langle \xi, \cdot \rangle = -\|\xi\|^2 \cos \langle \xi, \cdot \rangle`, the
  function is not a solution of the heat equation: $`P u = (1 + \|\xi\|^2) u`
  ({forward (full := TauCeti.Examples.ParabolicComparison.deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner)}`deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner`).
  On the line, with $`\xi = 1`, this is $`P u = 2 e^t \cos x`.
* So $`P u \le F` with $`F = (1 + \|\xi\|^2) e^T` on $`[0, T] \times \mathbb{R}^n`, and
  $`u(\cdot, 0) \le 1`, and the comparison bound with $`\gamma = 0` gives
  $`u(t, x) \le 1 + t (1 + \|\xi\|^2) e^T`
  ({forward (full := TauCeti.Examples.ParabolicComparison.exp_mul_cos_inner_le_one_add_mul)}`exp_mul_cos_inner_le_one_add_mul`).
* The supremum of $`u` over the slab is $`e^T`, attained at $`(T, 0)`
  ({forward (full := TauCeti.Examples.ParabolicComparison.isGreatest_exp_mul_cos_inner)}`isGreatest_exp_mul_cos_inner`).
  The bound is consistent with it: $`e^T \le 1 + T (1 + \|\xi\|^2) e^T`
  ({forward (full := TauCeti.Examples.ParabolicComparison.exp_le_one_add_mul_mul_exp)}`exp_le_one_add_mul_mul_exp`).

## Main declarations

All declarations are in the namespace TauCeti.Examples.ParabolicComparison.

* {forward (full := TauCeti.Examples.ParabolicComparison.deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner)}`deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner`:
  $`P u = (1 + \|\xi\|^2) u`.
* {forward (full := TauCeti.Examples.ParabolicComparison.exp_mul_cos_inner_le_one_add_mul)}`exp_mul_cos_inner_le_one_add_mul`:
  the comparison bound for $`u`.
* {forward (full := TauCeti.Examples.ParabolicComparison.isGreatest_exp_mul_cos_inner)}`isGreatest_exp_mul_cos_inner`:
  the supremum of $`u` on the slab is $`e^T`.
* {forward (full := TauCeti.Examples.ParabolicComparison.exp_le_one_add_mul_mul_exp)}`exp_le_one_add_mul_mul_exp`:
  the comparison bound at the point where the supremum is attained.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2, Section 4.
* G. M. Lieberman, _Second Order Parabolic Differential Equations_, World Scientific, 1996,
  Chapter 2.
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicComparison

open Set Real InnerProductSpace Laplacian
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι] in
/-- *The heat operator on the growing plane wave.* For $`u(t, x) = e^t \cos \langle \xi, x \rangle`
and the heat operator $`P = \partial_t - \Delta`, written with the coefficient matrix $`a = 1`,
$`P u = (1 + \|\xi\|^2) u`. -/
theorem deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner (ξ : EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ exp s * cos ⟪ξ, x⟫) t -
        ∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j *
          fderiv ℝ (fderiv ℝ fun y ↦ exp t * cos ⟪ξ, y⟫) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) =
      (1 + ‖ξ‖ ^ 2) * (exp t * cos ⟪ξ, x⟫) := by
  -- The principal part with `a = 1` is the Laplacian, and `cos ⟪ξ, ·⟫` is a Laplace eigenfunction.
  have hΔ : ∑ i, ∑ j, (1 : Matrix ι ι ℝ) i j *
      fderiv ℝ (fderiv ℝ fun y ↦ exp t * cos ⟪ξ, y⟫) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = -‖ξ‖ ^ 2 * (exp t * cos ⟪ξ, x⟫) := by
    have hfun : (fun y ↦ exp t * cos ⟪ξ, y⟫) = exp t • fun y ↦ cos ⟪ξ, y⟫ := by
      ext
      simp
    have h := laplacian_eq_sum_fderiv_fderiv_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)
      (exp t • fun y ↦ cos ⟪ξ, y⟫) x
    simp only [EuclideanSpace.basisFun_apply] at h
    rw [laplacian_smul (f := fun y ↦ cos ⟪ξ, y⟫) (exp t)
      (contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id)).contDiffAt] at h
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [hfun, ← h, smul_eq_mul, laplacian_cos_inner]
    ring
  rw [hΔ, ((hasDerivAt_exp t).mul_const (cos ⟪ξ, x⟫)).deriv]
  ring

/-- *The comparison bound for the growing plane wave.* For $`T \ge 0`, the comparison bound with
$`\gamma = 0`, $`M = 1` and $`F = (1 + \|\xi\|^2) e^T` gives
$`e^t \cos \langle \xi, x \rangle \le 1 + t (1 + \|\xi\|^2) e^T` on $`[0, T] \times \mathbb{R}^n`.
-/
theorem exp_mul_cos_inner_le_one_add_mul (ξ : EuclideanSpace ℝ ι) {T : ℝ} :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x : EuclideanSpace ℝ ι,
      exp t * cos ⟪ξ, x⟫ ≤ 1 + t * ((1 + ‖ξ‖ ^ 2) * exp T) := by
  have hu : ∀ t x, exp t * cos ⟪ξ, x⟫ ≤ exp t := fun t x ↦
    mul_le_of_le_one_right (exp_pos t).le (cos_le_one _)
  classical
  intro t ht x
  have h := PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (u := fun t x ↦ exp t * cos ⟪ξ, x⟫) (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ 0)
    (Lam := Fintype.card ι) (β := 0) (γ := 0) (T := T) (M := 1) (F := (1 + ‖ξ‖ ^ 2) * exp T)
    (fun _ _ _ v ↦ ?_) (fun _ _ x ↦ ?_) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl) le_rfl
    zero_le_one (by positivity) (by fun_prop : Continuous _).continuousOn
    ⟨exp T, ?_⟩ (fun _ _ _ ↦
      (contDiff_const.mul (contDiff_cos.comp (contDiff_const.inner ℝ contDiff_id))).contDiffAt)
    (fun _ _ _ ↦ by fun_prop) (fun s hs y ↦ ?_) (fun y ↦ by simpa using cos_le_one _) ht x
  · simpa using h
  · simp
  · rw [Matrix.trace_one]
    nlinarith [sq_nonneg ‖x‖, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  · rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    exact (hu s y).trans (exp_le_exp.2 hs.2)
  · have hP := deriv_sub_sum_one_mul_fderiv_fderiv_exp_mul_cos_inner ξ s y
    have hle : (1 + ‖ξ‖ ^ 2) * (exp s * cos ⟪ξ, y⟫) ≤ (1 + ‖ξ‖ ^ 2) * exp T :=
      mul_le_mul_of_nonneg_left ((hu s y).trans (exp_le_exp.2 hs.2.le)) (by positivity)
    simp only [ContinuousLinearMap.map_zero, zero_mul, add_zero]
    linarith

/-- *The supremum of the growing plane wave.* For $`T \ge 0`, the largest value of
$`e^t \cos \langle \xi, x \rangle` on $`[0, T] \times \mathbb{R}^n` is $`e^T`, attained at
$`(T, 0)`. -/
theorem isGreatest_exp_mul_cos_inner (ξ : EuclideanSpace ℝ ι) {T : ℝ} (hT : 0 ≤ T) :
    IsGreatest ((fun p : ℝ × EuclideanSpace ℝ ι ↦ exp p.1 * cos ⟪ξ, p.2⟫) '' Icc 0 T ×ˢ univ)
      (exp T) := by
  refine ⟨⟨(T, 0), ⟨⟨hT, le_rfl⟩, mem_univ _⟩, by simp⟩, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
  exact (mul_le_of_le_one_right (exp_pos t).le (cos_le_one _)).trans (exp_le_exp.2 ht.2)

/-- *The comparison bound is consistent with the supremum.* For $`T \ge 0`, evaluating the
comparison bound {name}`exp_mul_cos_inner_le_one_add_mul` at $`(T, 0)`, where the growing plane wave
attains its supremum $`e^T`, gives $`e^T \le 1 + T (1 + \|\xi\|^2) e^T`. -/
theorem exp_le_one_add_mul_mul_exp (ξ : EuclideanSpace ℝ ι) {T : ℝ} (hT : 0 ≤ T) :
    exp T ≤ 1 + T * ((1 + ‖ξ‖ ^ 2) * exp T) := by
  simpa using exp_mul_cos_inner_le_one_add_mul ξ ⟨hT, le_rfl⟩ 0

end TauCeti.Examples.ParabolicComparison
