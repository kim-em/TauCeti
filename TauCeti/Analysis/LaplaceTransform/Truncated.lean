/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.MeasureTheory.Integral.Exp.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Truncated Laplace transforms of bounded functions

For $`f : \mathbb{R} \to \mathbb{C}`, this file studies the Laplace transform
$`G(z) = \int_{[0, \infty)} f(t) \exp(-z t) \, dt` and its truncations
$`G_T(z) = \int_0^T f(t) \exp(-z t) \, dt`:

* each truncation is entire
  ({forward (full := TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul)}`differentiable_intervalIntegral_mul_cexp_neg_mul`),
  and, for $`f` bounded on $`[0, \infty)`, the full transform is holomorphic on
  $`0 < \operatorname{re} z`
  ({forward (full := TauCeti.differentiableOn_integral_mul_cexp_neg_mul)}`differentiableOn_integral_mul_cexp_neg_mul`);
* if $`\|f\| \le M` on $`[0, \infty)`, the tail bound $`\|G z - G_T z\| \le M \exp (-T re z) / re z`
  holds for $`0 < \operatorname{re} z`
  ({forward (full := TauCeti.norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le)}`norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le`),
  and if $`\|f\| \le M` on $`[0, T]`, then $`\|G_T z\| \le M \exp (-T re z) / (-re z)` for
  $`\operatorname{re} z < 0`
  ({forward (full := TauCeti.norm_intervalIntegral_mul_cexp_neg_mul_le_of_re_neg)}`norm_intervalIntegral_mul_cexp_neg_mul_le_of_re_neg`).

By
{name (full := TauCeti.intervalIntegral_ofReal_cpow_neg_sub_one)}`intervalIntegral_ofReal_cpow_neg_sub_one`,
the substitution $`x = \exp t` identifies $`\int_u^v x^{-z - 1} \, dx` with the truncated Laplace
transform $`\int_{\log u}^{\log v} \exp(-z t) \, dt` of the constant function $`1`; this links
Dirichlet series, via integrals against $`x^{-z - 1}`, to Laplace transforms of step functions
$`t \mapsto a \lfloor\exp t\rfloor_+`.

These are the analytic inputs of Newman's contour argument for his Tauberian theorem.
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology Complex Interval

namespace TauCeti

variable {f : ℝ → ℂ} {M T : ℝ}

/-- Multiplying by the exponential kernel $`\operatorname{cexp}(-z(t))` does not change
almost-everywhere strong measurability. -/
theorem aestronglyMeasurable_mul_cexp_neg_mul_iff {μ : Measure ℝ} (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ f t * cexp (-z * t)) μ ↔ AEStronglyMeasurable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul (g := fun t : ℝ ↦ cexp (-z * t))
    (by fun_prop : Continuous _).aestronglyMeasurable⟩
  have := h.mul (g := fun t : ℝ ↦ cexp (z * t)) (by fun_prop : Continuous _).aestronglyMeasurable
  simpa [Pi.mul_def, mul_assoc, ← Complex.exp_add] using this

/-- *Truncated Laplace transforms are entire.* The function
$`z \mapsto \int_a^b f(t) \exp(-z t) \, dt` is complex differentiable everywhere. If {lean}`f` is
not interval integrable on $`[a, b]`, it is identically $`0`. -/
theorem differentiable_intervalIntegral_mul_cexp_neg_mul {a b : ℝ} :
    Differentiable ℂ fun z : ℂ ↦ ∫ t in a..b, f t * cexp (-z * t) := by
  by_cases hf : IntervalIntegrable f volume a b
  swap
  · have : (fun z : ℂ ↦ ∫ t in a..b, f t * cexp (-z * t)) = fun _ ↦ 0 :=
      funext fun z ↦ intervalIntegral.integral_undef
        (by simpa only [smul_eq_mul, mul_comm] using
          (intervalIntegrable_cexp_neg_mul_smul_iff (g := f) z).not.mpr hf)
    rw [this]
    exact differentiable_const _
  intro z₀
  -- On `Ι a b` we have `|t| ≤ C` and, for `z` within distance `1` of `z₀`, `‖exp (-z t)‖ ≤ K`;
  -- so the `z`-derivative `-t f t exp (-z t)` of the integrand is dominated by `C * K * ‖f t‖`.
  set C := max |a| |b|
  set K := Real.exp ((‖z₀‖ + 1) * C)
  have habs : ∀ t ∈ Ι a b, |t| ≤ C := by
    intro t ht
    rcases le_total a b with hab | hab
    · rw [uIoc_of_le hab] at ht
      exact abs_le_max_abs_abs ht.1.le ht.2
    · rw [uIoc_of_ge hab] at ht
      exact (abs_le_max_abs_abs ht.1.le ht.2).trans_eq (max_comm _ _)
  have hexp : ∀ t ∈ Ι a b, ∀ z ∈ ball z₀ 1, ‖cexp (-z * t)‖ ≤ K := by
    intro t ht z hz
    rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    refine Real.exp_le_exp.mpr ?_
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_sub_norm_le z z₀
      rw [mem_ball_iff_norm] at hz
      linarith
    calc -z.re * t ≤ |z.re| * |t| := (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
      _ ≤ (‖z₀‖ + 1) * C :=
          mul_le_mul ((Complex.abs_re_le_norm z).trans hz') (habs t ht) (abs_nonneg _)
            (by positivity)
  have hcont : ∀ z : ℂ, Continuous fun t : ℝ ↦ cexp (-z * t) := fun z ↦ by fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z t ↦ f t * (cexp (-z * t) * (-(t : ℂ))))
    (bound := fun t ↦ C * K * ‖f t‖) (ball_mem_nhds z₀ one_pos)
    (.of_forall fun z ↦ hf.def'.aestronglyMeasurable.mul (hcont z).aestronglyMeasurable)
    (hf.mul_continuousOn (hcont z₀).continuousOn)
    (hf.def'.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ ↦
      cexp (-z₀ * t) * (-(t : ℂ))).aestronglyMeasurable)
    (.of_forall fun t ht z hz ↦ ?_) (hf.norm.const_mul _)
    (.of_forall fun t _ z _ ↦ ?_)).2.differentiableAt
  · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖f t‖ * (‖cexp (-z * t)‖ * |t|) ≤ ‖f t‖ * (K * C) := by
          gcongr
          exacts [hexp t ht z hz, habs t ht]
      _ = C * K * ‖f t‖ := by ring
  · have h := ((hasDerivAt_id' z).neg.mul_const (t : ℂ)).cexp.const_mul (f t)
    simpa using h

/-- Pointwise bound on the Laplace integrand: if $`\|w\| \le M`, then
{lean}`‖w * cexp (-z * t)‖ ≤ M * Real.exp (-z.re * t)` for real {lean}`t`. -/
theorem norm_mul_cexp_neg_mul_le {w z : ℂ} {t : ℝ} (h : ‖w‖ ≤ M) :
    ‖w * cexp (-z * t)‖ ≤ M * Real.exp (-z.re * t) := by
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- For $`0 < \operatorname{re} z`, the Laplace integrand of a function bounded on $`[0, \infty)` is
integrable there. -/
theorem integrableOn_mul_cexp_neg_mul (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ f t * cexp (-z * t)) (Ici 0) := by
  refine Integrable.mono' (((integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (exp_neg_integrableOn_Ioi 0 hz)).const_mul M)
    (hf.mul (by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
  exact norm_mul_cexp_neg_mul_le (hbound t ht)

/-- *Tail bound.* For $`0 < \operatorname{re} z` and $`0 \le T`, the Laplace transform of a function
bounded by {lean}`M` on $`[0, \infty)` differs from its truncation at {lean}`T` by at most
{lean}`M * Real.exp (-z.re * T) / z.re`. -/
theorem norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) (hT : 0 ≤ T) :
    ‖(∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) - ∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hint := integrableOn_mul_cexp_neg_mul hf hbound hz
  rw [integral_Ici_eq_integral_Ioi, ← intervalIntegral.integral_interval_add_Ioi
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hint) (hint.mono_set (Ioi_subset_Ici hT)),
    add_sub_cancel_left]
  calc ‖∫ t in Ioi T, f t * cexp (-z * t)‖ ≤ ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
        refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by linarith) T).const_mul M)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            norm_mul_cexp_neg_mul_le (hbound t (hT.trans (le_of_lt ht))))
    _ = M * Real.exp (-z.re * T) / z.re := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq, mul_div_assoc]

/-- *Left half-plane bound.* For $`\operatorname{re} z < 0` and $`0 \le T`, the truncated Laplace
transform of a function bounded by {lean}`M` on $`[0, T]` is at most
{lean}`M * Real.exp (-z.re * T) / -z.re`. -/
theorem norm_intervalIntegral_mul_cexp_neg_mul_le_of_re_neg
    (hbound : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M) {z : ℂ} (hz : z.re < 0) (hT : 0 ≤ T) :
    ‖∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖ ≤ M * Real.exp (-z.re * T) / -z.re := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hT⟩)
  have hg : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-z.re * t)) (Iic T) :=
    (integrableOn_exp_mul_Iic (by linarith) T).const_mul M
  calc ‖∫ t in (0 : ℝ)..T, f t * cexp (-z * t)‖
      ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hT (.of_forall fun t ht ↦
          norm_mul_cexp_neg_mul_le (hbound t (Ioc_subset_Icc_self ht)))
          ((by fun_prop : Continuous fun t : ℝ ↦ M * Real.exp (-z.re * t)).intervalIntegrable _ _)
    _ ≤ ∫ t in Iic T, M * Real.exp (-z.re * t) := by
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set hg (.of_forall fun t ↦ by positivity)
          (.of_forall fun t ht ↦ (Ioc_subset_Iic_self ht : t ∈ Iic T))
    _ = M * Real.exp (-z.re * T) / -z.re := by
        rw [integral_const_mul, integral_exp_mul_Iic (by linarith), mul_div_assoc]

/-- *Holomorphy of the Laplace transform.* If {lean}`f` is bounded on $`[0, \infty)`, its Laplace
transform $`z \mapsto \int_{[0, \infty)} f(t) \exp(-z t) \, dt` is complex differentiable on the
half-plane $`0 < \operatorname{re} z`. -/
theorem differentiableOn_integral_mul_cexp_neg_mul
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) {z | 0 < z.re} := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict (Ici 0))
  swap
  · have : (fun z : ℂ ↦ ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) = fun _ ↦ 0 :=
      funext fun z ↦ integral_undef fun h ↦
        hf ((aestronglyMeasurable_mul_cexp_neg_mul_iff z).1 h.aestronglyMeasurable)
    rw [this]
    exact differentiableOn_const _
  refine differentiableOn_of_hasLaplace_re_gt (f := f) (a := 0) fun z (hz : 0 < z.re) ↦ ?_
  rw [← hasLaplace_restrict_Ici_iff]
  refine HasLaplace.intro ?_ ?_
  · simpa only [IntegrableOn, smul_eq_mul, mul_comm (cexp _) (f _)] using
      integrableOn_mul_cexp_neg_mul hf hbound hz
  · simp only [smul_eq_mul, mul_comm (cexp _) (f _)]

end TauCeti
