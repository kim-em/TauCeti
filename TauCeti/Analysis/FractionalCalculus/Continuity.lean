/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity and the elementary bound of the Riemann–Liouville integral

For the Riemann–Liouville fractional integral
$`I^{\mu} f(x) = \Gamma(\mu)^{-1} \int_0^x (x - t)^{\mu - 1} f(t)\, dt`
({name}`TauCeti.fractionalIntegral`), the substitution $`t = x - x v` gives
$`I^{\mu} f(x) = x^{\mu} \Gamma(\mu)^{-1} \int_0^1 v^{\mu - 1} f(x - x v)\, dv` for $`x \ge 0`. The
kernel $`v^{\mu - 1}` no longer depends on $`x`, so for $`\mu > 0` dominated convergence with the
integrable majorant $`M v^{\mu - 1}` gives the continuity of $`I^{\mu} f`, and the same majorant,
with $`\int_0^1 v^{\mu - 1}\, dv = 1/\mu` and $`\mu \Gamma(\mu) = \Gamma(\mu + 1)`, gives the bound
$`M x^{\mu} / \Gamma(\mu + 1)`. The bound is attained by $`f = 1`.

## Main results

* {forward}`TauCeti.fractionalIntegral_eq_rpow_smul_integral`: the substitution formula above, for
  every $`x` and every order $`\mu`.
* {forward}`TauCeti.norm_fractionalIntegral_le`: for $`\mu > 0` and $`x \ge 0`, if $`\|f\| \le M` on
  $`(0, x)`, then $`\|I^{\mu} f(x)\| \le M x^{\mu} / \Gamma(\mu + 1)`.
* {forward}`TauCeti.continuousOn_fractionalIntegral`: for $`\mu \ge 0` and $`f` continuous on
  $`[0, T]`, $`I^{\mu} f` is continuous on $`[0, T]` (for $`\mu = 0` through Mathlib's
  $`\Gamma(0)^{-1} = 0`, which makes $`I^0 f` vanish).

## References

* K. Diethelm, _The Analysis of Fractional Differential Equations_, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 2.2, p. 14, proof p. 15.
-/

public section

open Set MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution $`t = x - x v` in the fractional integral: for every {lean}`x` and every order
{lean}`μ`, $`I^{\mu} f(x) = x^{\mu} \Gamma(\mu)^{-1} \int_0^1 v^{\mu - 1} f(x - x v)\, dv`. For
$`x < 0` both sides use Mathlib's real power of a negative base. -/
theorem fractionalIntegral_eq_rpow_smul_integral (μ : ℝ) (f : ℝ → E) (x : ℝ) :
    fractionalIntegral μ f x =
      x ^ μ • (Real.Gamma μ)⁻¹ • ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v) := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- at `x = 0` both sides vanish: through `0 ^ μ = 0` for `μ ≠ 0`, through `Γ(0)⁻¹ = 0` else
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · simp [fractionalIntegral_def, Real.zero_rpow hμ]
  have hsub : ∫ t in (0 : ℝ)..x, (x - t) ^ (μ - 1) • f t =
      x • ∫ v in (0 : ℝ)..1, (x * v) ^ (μ - 1) • f (x - x * v) := by
    have h := intervalIntegral.integral_comp_sub_mul (fun t ↦ (x - t) ^ (μ - 1) • f t) hx
      (a := 0) (b := 1) (d := x)
    simp only [mul_zero, mul_one, sub_zero, sub_self, sub_sub_cancel] at h
    rw [h, smul_inv_smul₀ hx]
  have hfac : ∫ v in (0 : ℝ)..1, (x * v) ^ (μ - 1) • f (x - x * v) =
      x ^ (μ - 1) • ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    rw [mul_comm x v, Real.mul_rpow_of_nonneg_left hv.1, mul_smul]
    exact smul_comm _ _ _
  have hpow : x * x ^ (μ - 1) = x ^ μ := by
    rw [mul_comm, ← Real.rpow_add_one hx, sub_add_cancel]
  simp only [fractionalIntegral_def, hsub, hfac, smul_smul, ← hpow]
  congr 1
  ring

/-- The elementary bound of the fractional integral: for $`\mu > 0` and $`x \ge 0`, if
$`\|f t\| \le M` for $`0 < t < x`, then $`\|I^{\mu} f(x)\| \le M x^{\mu} / \Gamma(\mu + 1)`. No
measurability of {lean}`f` is needed. -/
theorem norm_fractionalIntegral_le {μ x M : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) {f : ℝ → E}
    (hf : ∀ t ∈ Ioo 0 x, ‖f t‖ ≤ M) :
    ‖fractionalIntegral μ f x‖ ≤ M * x ^ μ / Real.Gamma (μ + 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [fractionalIntegral_def, Real.zero_rpow hμ.ne']
  have hint : ‖∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)‖ ≤ M / μ := by
    calc _ ≤ ∫ v in (0 : ℝ)..1, v ^ (μ - 1) * M := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const M)
          -- the endpoint `v = 1`, where `x - x v = 0`, is a null set
          filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with v hv1 hv
          have hv1 : v < 1 := lt_of_le_of_ne hv.2 hv1
          rw [norm_smul_of_nonneg (Real.rpow_nonneg hv.1.le _)]
          refine mul_le_mul_of_nonneg_left (hf _ ⟨?_, ?_⟩) (Real.rpow_nonneg hv.1.le _)
          · nlinarith
          · nlinarith [hv.1]
      _ = M / μ := by
          rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow hμ.ne', div_eq_inv_mul]
  have hΓ := Real.Gamma_pos_of_pos hμ
  rw [fractionalIntegral_eq_rpow_smul_integral μ f x, norm_smul_of_nonneg
    (Real.rpow_nonneg hx.le _), norm_smul_of_nonneg (inv_nonneg.2 hΓ.le), Real.Gamma_add_one hμ.ne']
  calc x ^ μ * ((Real.Gamma μ)⁻¹ * ‖∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)‖)
      ≤ x ^ μ * ((Real.Gamma μ)⁻¹ * (M / μ)) := by gcongr
    _ = M * x ^ μ / (μ * Real.Gamma μ) := by field_simp

/-- The fractional integral of order $`\mu \ge 0` of a function continuous on $`[0, T]` is
continuous on $`[0, T]`. For $`\mu = 0` this holds because $`I^0 f` vanishes identically, through
Mathlib's $`\Gamma(0)^{-1} = 0`. -/
theorem continuousOn_fractionalIntegral {μ T : ℝ} (hμ : 0 ≤ μ) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) : ContinuousOn (fractionalIntegral μ f) (Icc 0 T) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · exact (continuousOn_const (c := (0 : E))).congr fun x _ ↦ fractionalIntegral_zero f x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  -- `x - x v` stays in `[0, T]` for `x ∈ [0, T]` and `v ∈ [0, 1]`
  have hmem : ∀ x ∈ Icc 0 T, MapsTo (fun v : ℝ ↦ x - x * v) (Icc 0 1) (Icc 0 T) :=
    fun x hx v hv ↦ ⟨by nlinarith [hx.1, hv.2], by nlinarith [hx.1, hx.2, hv.1]⟩
  have hG : ContinuousOn (fun x ↦ ∫ v in (0 : ℝ)..1, v ^ (μ - 1) • f (x - x * v)) (Icc 0 T) := by
    intro x hx
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun v ↦ v ^ (μ - 1) * M) ?_ ?_
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [uIoc_of_le zero_le_one]
      refine (Measurable.aestronglyMeasurable (by fun_prop)).smul ?_
      exact ((hf.comp (by fun_prop) (hmem y hy)).aestronglyMeasurable measurableSet_Icc).mono_set
        Ioc_subset_Icc_self
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine ae_of_all _ fun v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hv
      rw [norm_smul_of_nonneg (Real.rpow_nonneg hv.1.le _)]
      exact mul_le_mul_of_nonneg_left (hM _ (hmem y hy (Ioc_subset_Icc_self hv)))
        (Real.rpow_nonneg hv.1.le _)
    · refine ae_of_all _ fun v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hv
      exact continuousWithinAt_const.smul ((hf _ (hmem x hx (Ioc_subset_Icc_self hv))).comp
        (f := fun y ↦ y - y * v) (by fun_prop) fun y hy ↦ hmem y hy (Ioc_subset_Icc_self hv))
  exact ((Real.continuous_rpow_const hμ.le).continuousOn.smul (continuousOn_const.smul hG)).congr
    fun x _ ↦ fractionalIntegral_eq_rpow_smul_integral μ f x

end TauCeti
