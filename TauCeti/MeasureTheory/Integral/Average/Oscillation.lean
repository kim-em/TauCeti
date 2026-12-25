/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean oscillation about the average

Measuring the mean oscillation of a function about its own average rather than about a constant $`c`
costs at most a factor $`2`: $`\mathop{⨍}_s \|f - f_s\| \le 2 \mathop{⨍}_s \|f - c\|`. So a bound on
the oscillation about any convenient constant gives one about the average, the form used by the
John–Nirenberg inequality. The same factor-$`2` comparison holds for the $`L^p` deviation on a set
of finite measure ($`1 \le p \le \infty`), and for the $`L^{\gamma}` ($`1 \le \gamma`) Bochner and
lower integrals: $`\int_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \int_s \|f - c\|^{\gamma}` and
$`\mathop{⨍}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \mathop{⨍}_s \|f - c\|^{\gamma}`. In square mean
this reads $`\int_s \|f - f_s\|^2 \le 4 \int_s \|f - c\|^2` on a set of finite measure; in a real
inner product space the factor $`4` drops to $`1`
({module}`TauCeti.MeasureTheory.Integral.Average.InnerProduct`), and this also holds for the
averaged square deviation: $`\mathop{⨍}_s \|f - f_s\|^2 \le \mathop{⨍}_s \|f - c\|^2`.

Taking for $`c` the average $`f'_s` of $`f` under a larger measure $`\nu' \ge \mu`, and enlarging
the measure on the right, compares the mean oscillations under the two measures:
$`\int^{-}_s \|f - f_s\|_e^{\gamma} \, d\mu \le 2^{\gamma} \int^{-}_s \|f - f'_s\|_e^{\gamma} \, d\nu'`,
with no integrability assumption.

In a real inner product space, the square mean oscillation about the average on a subset
$`t \subseteq s` is at most the $`L^2` mass on $`s`: $`\int_t \|f - f_t\|^2 \le \int_s \|f\|^2`. On
balls of a finite-dimensional space with an additive Haar measure, the averaged form is
$`\mathop{⨍}_{B(c, t)} \|g - g_{B(c, t)}\|^2 \le (R / t)^d \mathop{⨍}_{B(c, R)} \|g\|^2` for
$`t \le R`, with $`d` the dimension, and in any normed space of values the $`\gamma`-th powers
satisfy the same bound up to the factor $`2^{\gamma}`. If $`H = \mathit{Hh} + \mathit{Hw}` on
$`B(c, R)`, the $`L^{\gamma}` mean oscillation of $`H` on $`B(c, t)` is controlled by that of
$`\mathit{Hh}` and by $`(R / t)^d \mathop{⨍}_{B(c, R)} \|\mathit{Hw}\|^{\gamma}`.

## Main results

* {forward}`TauCeti.setLAverage_enorm_sub_setAverage_le`: the mean oscillation of $`f` about its
  average is at most twice its mean oscillation about any constant.
* {forward}`TauCeti.eLpNorm_sub_setAverage_le`: the same factor-$`2` comparison for the $`L^p`
  deviation on a set of finite measure, $`1 \le p \le \infty`.
* {forward}`TauCeti.eLpNorm_top_sub_setAverage_le_of_ae_dist_le`: if $`f` varies by at most $`K`
  almost everywhere on $`\Omega`, then $`\|f - f_s\|_{L^{\infty}(\Omega)} \le K` for every
  $`s \subseteq \Omega` of positive finite measure.
* {forward}`TauCeti.setLAverage_enorm_sub_const_eq_top`,
  {forward}`TauCeti.setLAverage_enorm_add_const_sub` and
  {forward}`TauCeti.setLAverage_enorm_add_sub_le`: the mean oscillation is infinite off
  integrability on a set of finite measure, ignores constants and is subadditive.
  {forward}`TauCeti.setLAverage_enorm_sub_const_rpow_eq_top` is the infinite case for the $`p`-th
  order oscillation, $`1 \le p`.
* {forward}`TauCeti.setLAverage_enorm_sub_setAverage_le_add_two_mul`: the mean oscillation on a set
  is Lipschitz for the $`L^1` distance on that set.
* {forward}`TauCeti.setLAverage_enorm_sub_setAverage_congr_ae`,
  {forward}`TauCeti.setLAverage_enorm_const_smul_sub_setAverage`: the mean oscillation depends only
  on the a.e. class of $`f` and is homogeneous.
* {forward}`TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero`: on a set
  of finite measure, a function with zero mean oscillation is a.e. equal to its average there.
* {forward}`TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage`,
  {forward}`TauCeti.setLAverage_setLAverage_enorm_sub_le`: the mean oscillation of $`f` on $`s` and
  the average of $`\|f(x) - f(y)\|_e` over pairs of points of $`s` agree up to a factor $`2`.
* {forward}`TauCeti.setIntegral_norm_sub_setAverage_sq_le`: the square mean oscillation of $`f`
  about its average is at most four times its square mean oscillation about any constant.
* {forward}`TauCeti.setIntegral_norm_sub_setAverage_le_two_mul`:
  $`\int_s \|f - f_s\| \le 2 \int_s \|f - c\|`.
* {forward}`TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul`,
  {forward}`TauCeti.setLIntegral_enorm_sub_setAverage_le_two_mul`:
  $`\int^{-}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \int^{-}_s \|f - c\|^{\gamma}` for
  $`1 \le \gamma`, and its case $`\gamma = 1`, for measurable $`f`.
* {forward}`TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul`:
  $`\int_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \int_s \|f - c\|^{\gamma}` for $`1 \le \gamma`.
* {forward}`TauCeti.setLIntegral_restrict_enorm_sub_setAverage_le_two_mul`: restricting the measure
  to any set $`\Omega` costs at most a factor $`2`,
  $`\int_{s \cap \Omega} \|f - f_{s \cap \Omega}\| \le 2 \int_s \|f - f_s\|`, with no integrability
  or finiteness assumption.
* {forward}`TauCeti.setLIntegral_enorm_sub_setAverage_rpow_le_of_le`: for $`1 \le p` and measures
  $`\nu \le \nu'`,
  $`\int^{-}_s \|f - f_{s,\nu}\|_e^p \, d\nu \le 2^p \int^{-}_s \|f - f_{s,\nu'}\|_e^p \, d\nu'`,
  with no integrability assumption.
* {forward}`TauCeti.rpow_setAverage_norm_le_setAverage_norm_rpow`: Jensen's inequality
  $`\left(\mathop{⨍}_s \|g\|\right)^{\gamma} \le \mathop{⨍}_s \|g\|^{\gamma}` for $`\gamma \ge 1`.
* {forward}`TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_eq_zero`:
  $`\mathop{⨍}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \mathop{⨍}_s \|f - c\|^{\gamma}` for
  $`\gamma \ge 1`, with no completeness or measurability assumption when $`c = 0` whenever the
  codomain is incomplete or $`f` is not a.e. strongly measurable on $`s`.
* {forward}`TauCeti.setAverage_norm_sub_setAverage_rpow_le`:
  $`\mathop{⨍}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \mathop{⨍}_s \|f - c\|^{\gamma}` for
  $`\gamma \ge 1` and a.e. strongly measurable $`f` on $`s`.
* {forward}`TauCeti.setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq`:
  $`\mathop{⨍}_s \|f - f_s\|^2 \le \mathop{⨍}_s \|f - c\|^2` in a real inner product space.
* {forward}`TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset`:
  $`\int_t \|f - f_t\|^2 \le \int_s \|f\|^2` for $`t \subseteq s`.
* {forward}`TauCeti.setAverage_norm_sub_setAverage_sq_le_mul`:
  $`\mathop{⨍}_{B(c, t)} \|g - g_{B(c, t)}\|^2 \le (R / t)^d \mathop{⨍}_{B(c, R)} \|g\|^2` for
  $`\|g\|^2` integrable on $`B(c, R)` and $`0 \le t \le R`.
* {forward}`TauCeti.setAverage_norm_sub_setAverage_rpow_le_mul`: for $`1 \le \gamma`,
  $`\|g\|^{\gamma}` integrable on $`B(c, R)` and $`0 \le t \le R`,
  $`\mathop{⨍}_{B(c, t)} \|g - g_{B(c, t)}\|^{\gamma} \le 2^{\gamma} (R / t)^d \mathop{⨍}_{B(c, R)} \|g\|^{\gamma}`.
* {forward}`TauCeti.setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add`: the $`L^{\gamma}` mean
  oscillation of a sum $`H = \mathit{Hh} + \mathit{Hw}` on $`B(c, t)` is at most
  $`2^{\gamma} 2^{\gamma - 1}` times that of $`\mathit{Hh}` plus
  $`(R / t)^d \mathop{⨍}_{B(c, R)} \|\mathit{Hw}\|^{\gamma}`, for $`0 \le t \le R`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {s : Set X}

/-- The mean oscillation of {lean}`f` on {lean}`s` about its own average is at most twice its mean
oscillation about any constant {lean}`c`: $`\mathop{⨍}_s \|f - f_s\| \le 2 \mathop{⨍}_s \|f - c\|`.
-/
theorem setLAverage_enorm_sub_setAverage_le (hf : IntegrableOn f s μ) (c : F) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hf (integrableOn_const htop), setAverage_const h0 htop]
  calc ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ x in s, (‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ) ∂μ := by
        refine setLAverage_mono_ae s (.of_forall fun x => ?_)
        calc ‖f x - ⨍ y in s, f y ∂μ‖ₑ = ‖(f x - c) - ((⨍ y in s, f y ∂μ) - c)‖ₑ := by
              congr 1; abel
          _ ≤ ‖f x - c‖ₑ + ‖(⨍ y in s, f y ∂μ) - c‖ₑ := eNorm_sub_le
          _ ≤ ‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
            rw [heq]
            gcongr
            exact enorm_setAverage_le_setLAverage μ _ s
    _ = 2 * ⨍⁻ x in s, ‖f x - c‖ₑ ∂μ := by
        rw [setLAverage_eq μ (fun x => ‖f x - c‖ₑ + ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ) s,
          lintegral_add_right _ measurable_const, setLIntegral_const,
          ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, ← setLAverage_eq, two_mul]

/-- The $`L^p` deviation of {lean}`f` from its average over a set {lean}`s` of finite measure is at
most twice its $`L^p` deviation from any constant {lean}`c`:
$`\|f - f_s\|_{L^p(s)} \le 2 \|f - c\|_{L^p(s)}` for $`1 \le p \le \infty`. -/
theorem eLpNorm_sub_setAverage_le (hs : μ s ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (c : F) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s) ≤
      2 * eLpNorm (fun x ↦ f x - c) p (μ.restrict s) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  set N := eLpNorm (fun x ↦ f x - c) p (μ.restrict s)
  rcases eq_or_ne N ∞ with hN | hN
  · simp [hN]
  -- A finite `Lᵖ` deviation from `c` makes `f` integrable on `s`, so `f_s - c` is the average of
  -- `f - c`, which Hölder's inequality bounds by `N`.
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hg : MemLp (fun x ↦ f x - c) p (μ.restrict s) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (lt_top_iff_ne_top.2 hN)
  have hfi : IntegrableOn f s μ :=
    ((hg.integrable hp).add (integrable_const c)).congr (.of_forall fun x ↦ by simp)
  have heq : (⨍ y in s, f y ∂μ) - c = ⨍ y in s, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hfi (integrableOn_const hs), setAverage_const h0 hs]
  have hcancel : μ s ^ (-(p.toReal)⁻¹) * μ s ^ (1 / p.toReal) = 1 := by
    rw [← ENNReal.rpow_add _ _ h0 hs, one_div, neg_add_cancel, ENNReal.rpow_zero]
  calc eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) p (μ.restrict s)
      = eLpNorm ((fun x ↦ f x - c) - fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := by
        congr 1
        ext x
        simp [← heq]
    _ ≤ N + eLpNorm (fun _ ↦ ⨍ y in s, (f y - c) ∂μ) p (μ.restrict s) := eLpNorm_sub_le hp
    _ = N + ‖⨍ y in s, (f y - c) ∂μ‖ₑ * μ s ^ (1 / p.toReal) := by
        rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by simpa using h0),
          Measure.restrict_apply_univ]
    _ ≤ N + μ s ^ (-(p.toReal)⁻¹) * N * μ s ^ (1 / p.toReal) := by
        gcongr
        exact enorm_setAverage_le hp
    _ = 2 * N := by rw [mul_comm _ N, mul_assoc, hcancel, mul_one, two_mul]

/-- *From oscillation to the $`L^{\infty}` deviation from a mean.* If {lean}`f` varies by at most
{lean}`K` almost everywhere on {lean}`Ω`, then it deviates from its average over any set
$`s \subseteq \Omega` of positive finite measure by at most {lean}`K`, almost everywhere on
{lean}`Ω`: $`\|f - f_s\|_{L^{\infty}(\Omega)} \le K`. -/
theorem eLpNorm_top_sub_setAverage_le_of_ae_dist_le {Ω : Set X} {K : ℝ}
    (hK : ∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂μ.restrict Ω, dist (f x) (f y) ≤ K)
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) (hsΩ : s ⊆ Ω) (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) :
    eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) ∞ (μ.restrict Ω) ≤ ENNReal.ofReal K := by
  -- Some value `f x₀` is within `K` of `f` almost everywhere on `s`, so `f` is integrable there.
  have : (ae (μ.restrict Ω)).NeBot :=
    ae_restrict_neBot.2 fun h ↦ hs0 (measure_mono_null hsΩ h)
  obtain ⟨x₀, hx₀⟩ := hK.exists
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hfs : IntegrableOn f s μ :=
    Integrable.of_bound (hf.mono_measure (Measure.restrict_mono hsΩ le_rfl)) (‖f x₀‖ + K)
      ((ae_restrict_of_ae_restrict_of_subset hsΩ hx₀).mono fun y hy ↦
        norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 hy))
  refine (eLpNorm_exponent_top (hf.sub aestronglyMeasurable_const)).trans_le
    (eLpNormEssSup_le_of_ae_bound (hK.mono fun x hx ↦ ?_))
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm, ← Metric.mem_closedBall]
  exact (convex_closedBall _ _).set_average_mem Metric.isClosed_closedBall hs0 hs
    ((ae_restrict_of_ae_restrict_of_subset hsΩ hx).mono fun y hy ↦
      Metric.mem_closedBall'.2 hy) hfs

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On a set of finite measure, the average of $`\|f - b\|_e` is infinite for an {lean}`f` that is
a.e. strongly measurable but not integrable there, whatever the constant {lean}`b`. -/
theorem setLAverage_enorm_sub_const_eq_top (hf : AEStronglyMeasurable f (μ.restrict s))
    (hs : μ s ≠ ∞)
    (hfs : ¬IntegrableOn f s μ) (b : F) :
    ⨍⁻ y in s, ‖f y - b‖ₑ ∂μ = ∞ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : ∫⁻ y in s, ‖f y - b‖ₑ ∂μ = ∞ := by
    by_contra h
    have hsub : IntegrableOn (fun y => f y - b) s μ :=
      ⟨hf.sub aestronglyMeasurable_const,
        hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h)⟩
    simp_rw [sub_eq_add_neg] at hsub
    exact hfs (integrable_add_const_iff.1 hsub)
  rw [setLAverage_eq, hint, ENNReal.top_div_of_ne_top hs]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- For $`1 \le p`, on a set of finite measure, the average of $`\|f - b\|_e^p` is infinite for an
{lean}`f` that is a.e. strongly measurable but not integrable there, whatever the constant
{lean}`b`: by Jensen's inequality it dominates the {lean}`p`-th power of the average of
$`\|f - b\|_e`, which is infinite. -/
theorem setLAverage_enorm_sub_const_rpow_eq_top {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (hs : μ s ≠ ∞) (hfs : ¬IntegrableOn f s μ)
    (b : F) : ⨍⁻ y in s, ‖f y - b‖ₑ ^ p ∂μ = ∞ := by
  have h := rpow_laverage_le_laverage_rpow (μ := μ.restrict s) (u := fun y => ‖f y - b‖ₑ) hp
  rwa [setLAverage_enorm_sub_const_eq_top hf hs hfs, ENNReal.top_rpow_of_pos (by linarith),
    top_le_iff] at h

/-- The mean oscillation of $`f + b` on a set is that of {lean}`f`, for a constant {lean}`b`. -/
theorem setLAverage_enorm_add_const_sub (hf : AEStronglyMeasurable f (μ.restrict s)) (b : F) :
    ⨍⁻ y in s, ‖f y + b - ⨍ z in s, (f z + b) ∂μ‖ₑ ∂μ =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 htop
  by_cases hfs : IntegrableOn f s μ
  · have havg : ⨍ z in s, (f z + b) ∂μ = ⨍ z in s, f z ∂μ + b := by
      have h := average_add hfs (integrable_const b)
      simp only [Pi.add_apply] at h
      rw [h, setAverage_const h0 htop]
    simp_rw [havg, add_sub_add_right_eq_sub]
  · have hfbs : ¬IntegrableOn (fun y => f y + b) s μ := fun h =>
      hfs (integrable_add_const_iff.1 h)
    rw [setLAverage_enorm_sub_const_eq_top hf htop hfs,
      setLAverage_enorm_sub_const_eq_top (f := fun y => f y + b)
        (hf.add aestronglyMeasurable_const) htop hfbs]

omit [CompleteSpace F] in
/-- The mean oscillation of $`f + g` on a set is at most the sum of those of {lean}`f` and
{lean}`g`. -/
theorem setLAverage_enorm_add_sub_le {g : X → F} (hf : AEStronglyMeasurable f (μ.restrict s))
    (hg : AEStronglyMeasurable g (μ.restrict s)) :
    ⨍⁻ y in s, ‖f y + g y - ⨍ z in s, (f z + g z) ∂μ‖ₑ ∂μ ≤
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ + ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ := by
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  -- Off integrability, one of the oscillations on the right is already infinite.
  by_cases hfs : IntegrableOn f s μ
  swap
  · simp [setLAverage_enorm_sub_const_eq_top hf htop hfs]
  by_cases hgs : IntegrableOn g s μ
  swap
  · simp [setLAverage_enorm_sub_const_eq_top hg htop hgs]
  have havg : ⨍ z in s, (f z + g z) ∂μ = ⨍ z in s, f z ∂μ + ⨍ z in s, g z ∂μ :=
    average_add hfs hgs
  rw [havg, setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div]
  gcongr
  calc ∫⁻ y in s, ‖f y + g y - (⨍ z in s, f z ∂μ + ⨍ z in s, g z ∂μ)‖ₑ ∂μ
      ≤ ∫⁻ y in s, (‖f y - ⨍ z in s, f z ∂μ‖ₑ + ‖g y - ⨍ z in s, g z ∂μ‖ₑ) ∂μ :=
        lintegral_mono fun y => by
          rw [add_sub_add_comm]
          exact eNorm_add_le _ _
    _ = _ := lintegral_add_left' (hf.sub aestronglyMeasurable_const).eNorm _

/-- The mean oscillation of {lean}`g` on a set is at most that of {lean}`f` plus twice the mean of
$`\|g - f\|`: the mean oscillation on a set is Lipschitz for the $`L^1` distance on that set. -/
theorem setLAverage_enorm_sub_setAverage_le_add_two_mul {g : X → F} (hf : IntegrableOn f s μ)
    (hg : IntegrableOn g s μ) :
    ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ ≤
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ + 2 * ⨍⁻ y in s, ‖g y - f y‖ₑ ∂μ := by
  have h := setLAverage_enorm_add_sub_le (μ := μ) (s := s) hf.aestronglyMeasurable
    (hg.sub hf).aestronglyMeasurable
  simp only [Pi.sub_apply, add_sub_cancel] at h
  refine h.trans (add_le_add le_rfl ?_)
  simpa using setLAverage_enorm_sub_setAverage_le (hg.sub hf) 0

omit [CompleteSpace F] in
/-- The mean oscillation of {lean}`f` on a set depends only on the a.e. class of {lean}`f`. -/
theorem setLAverage_enorm_sub_setAverage_congr_ae {g : X → F} (h : f =ᵐ[μ] g) (s : Set X) :
    ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ = ⨍⁻ y in s, ‖g y - ⨍ z in s, g z ∂μ‖ₑ ∂μ := by
  have hs : f =ᵐ[μ.restrict s] g := ae_restrict_of_ae h
  rw [average_congr hs]
  exact laverage_congr (hs.mono fun y hy => by simp only [hy])

omit [CompleteSpace F] in
/-- The mean oscillation of $`k \cdot f` on a set is {lean}`‖k‖ₑ` times that of {lean}`f`. -/
theorem setLAverage_enorm_const_smul_sub_setAverage {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 F] [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (k : 𝕜) (s : Set X) :
    ⨍⁻ y in s, ‖k • f y - ⨍ z in s, k • f z ∂μ‖ₑ ∂μ =
      ‖k‖ₑ * ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  have havg : ⨍ z in s, k • f z ∂μ = k • ⨍ z in s, f z ∂μ := integral_smul k f
  simp_rw [havg, ← smul_sub, eNorm_smul, setLAverage_eq,
    lintegral_const_mul' _ _ eNorm_ne_top, mul_div_assoc]

omit [CompleteSpace F] in
/-- On a set of finite measure, an a.e. strongly measurable {lean}`f` with zero mean oscillation
agrees a.e. on the set with its average. -/
theorem ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
    (hf : AEStronglyMeasurable f (μ.restrict s)) (hs : μ s ≠ ∞)
    (h : ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ = 0) :
    ∀ᵐ y ∂μ.restrict s, f y = ⨍ z in s, f z ∂μ := by
  rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at h
  refine h.elim (fun h => ?_) fun h => absurd h hs
  filter_upwards [(lintegral_eq_zero_iff' (hf.sub aestronglyMeasurable_const).eNorm).1 h] with y hy
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hy)

/-- The mean oscillation of {lean}`f` on {lean}`s` is at most the average of $`\|f(x) - f(y)\|_e`
over pairs of points of {lean}`s`. No integrability is assumed. -/
theorem setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
    (hf : AEStronglyMeasurable f (μ.restrict s)) :
    ⨍⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  refine setLAverage_mono_ae s (ae_of_all _ fun x => ?_)
  dsimp only
  rw [eNorm_sub_rev, laverage_congr (ae_of_all _ fun y => eNorm_sub_rev (f x) (f y))]
  exact enorm_setAverage_sub_le_setLAverage hf h0 htop (f x)

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The average of $`\|f(x) - f(y)\|_e` over pairs of points of {lean}`s` is at most twice the mean
deviation of {lean}`f` from any constant {lean}`m` on {lean}`s`; for {lean}`m` the average of
{lean}`f`, twice the mean oscillation of {lean}`f` on {lean}`s`. -/
theorem setLAverage_setLAverage_enorm_sub_le (m : F) :
    ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ ≤ 2 * ⨍⁻ x in s, ‖f x - m‖ₑ ∂μ := by
  set A := ⨍⁻ x in s, ‖f x - m‖ₑ ∂μ with hA
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (μ s) ⊤ with htop | htop
  · simp [setLAverage_eq, htop]
  have hadd (c : ℝ≥0∞) : ⨍⁻ x in s, (c + ‖f x - m‖ₑ) ∂μ = c + A := by
    rw [setLAverage_eq, lintegral_add_left' aemeasurable_const, setLIntegral_const,
      ENNReal.add_div, ENNReal.mul_div_cancel_right h0 htop, hA, setLAverage_eq]
  calc ⨍⁻ x in s, ⨍⁻ y in s, ‖f x - f y‖ₑ ∂μ ∂μ
      ≤ ⨍⁻ x in s, (‖f x - m‖ₑ + A) ∂μ := by
        refine setLAverage_mono_ae s (ae_of_all _ fun x => ?_)
        dsimp only
        rw [← hadd]
        refine setLAverage_mono_ae s (ae_of_all _ fun y => ?_)
        dsimp only
        rw [← sub_sub_sub_cancel_right (f x) (f y) m]
        exact eNorm_sub_le
    _ = A + A := by simp_rw [add_comm _ A, hadd]
    _ = 2 * A := (two_mul A).symm

/-- The square mean oscillation of {lean}`f` on a set {lean}`s` of finite measure about its own
average is at most four times its square mean oscillation about any constant {lean}`c`:
$`\int_s \|f - f_s\|^2 \le 4 \int_s \|f - c\|^2`. -/
theorem setIntegral_norm_sub_setAverage_sq_le (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ) {c : F}
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ 2) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ ≤ 4 * ∫ x in s, ‖f x - c‖ ^ 2 ∂μ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hm : 0 < μ.real s := ENNReal.toReal_pos h0 hs
  set a := ‖(⨍ y in s, f y ∂μ) - c‖
  set J := ∫ x in s, ‖f x - c‖ ^ 2 ∂μ
  -- The average lies within the mean of `‖f - c‖` of `c`, and Jensen's inequality bounds the
  -- square of that mean by the mean of `‖f - c‖²`, so `μ s * a² ≤ J`.
  have ha : a ≤ ⨍ x in s, ‖f x - c‖ ∂μ := by
    simpa [div_self hm.ne'] using norm_setAverage_sub_le_of_subset subset_rfl h0 hs hf c
  have hJ : (⨍ x in s, ‖f x - c‖ ∂μ) ^ 2 ≤ ⨍ x in s, ‖f x - c‖ ^ 2 ∂μ :=
    sq_setAverage_norm_le_setAverage_norm_sq hfc
  have haJ : μ.real s * a ^ 2 ≤ J := by
    calc μ.real s * a ^ 2 ≤ μ.real s * ⨍ x in s, ‖f x - c‖ ^ 2 ∂μ := by
          gcongr
          exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans hJ
      _ = J := by rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  -- Pointwise, `‖f x - f_s‖² ≤ 2 ‖f x - c‖² + 2 a²`.
  calc ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ 2 ∂μ
      ≤ ∫ x in s, (2 * ‖f x - c‖ ^ 2 + 2 * a ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          ((hfc.const_mul 2).add (integrableOn_const hs)) (ae_of_all _ fun x ↦ ?_)
        have htri : ‖f x - ⨍ y in s, f y ∂μ‖ ≤ ‖f x - c‖ + a := by
          calc ‖f x - ⨍ y in s, f y ∂μ‖ = ‖(f x - c) - ((⨍ y in s, f y ∂μ) - c)‖ := by
                congr 1; abel
            _ ≤ ‖f x - c‖ + a := norm_sub_le _ _
        have h0' : 0 ≤ ‖f x - ⨍ y in s, f y ∂μ‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖f x - c‖ - a)]
    _ = 2 * J + 2 * (μ.real s * a ^ 2) := by
        rw [integral_add (hfc.const_mul 2) (integrableOn_const hs), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 4 * J := by linarith

/-- *The $`L^{\gamma}` mean oscillation about the average.* On a set {lean}`s` of finite measure,
for $`1 \le \gamma`, $`\int_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \int_s \|f - c\|^{\gamma}` for
every constant {lean}`c` with $`\|f - c\|^{\gamma}` integrable on {lean}`s`, where $`f_s` is the
average of {lean}`f` over {lean}`s`. -/
theorem setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ} (hγ : 1 ≤ γ)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F)
    (hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ) :
    ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ∫ x in s, ‖f x - c‖ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫_s ‖g‖^γ` is the real part of `‖g‖_{L^γ(s)}^γ`, the `L¹` norm of `‖g‖^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      eLpNorm (fun x ↦ ‖g x‖ ^ γ) 1 (μ.restrict s) =
          eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ ∧
        ∫ x in s, ‖g x‖ ^ γ ∂μ = (eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ).toReal :=
    fun g hg ↦ by
      have h := eLpNorm_norm_rpow (p := 1) g hg hγ0
      rw [one_mul] at h
      refine ⟨h, ?_⟩
      have hm := (hg.norm.aemeasurable.pow_const γ).aestronglyMeasurable
      rw [← h, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)]
  have ha := hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const)
  have hc := hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const)
  -- The `Lᵖ` comparison at `p = γ`, raised to the power `γ`.
  have h := ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le (μ := μ) (f := f) hs
    (p := ENNReal.ofReal γ) (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hγ0.le] at h
  have hfin : eLpNorm (fun x ↦ f x - c) (ENNReal.ofReal γ) (μ.restrict s) ^ γ ≠ ⊤ := by
    rw [← hc.1]
    exact (memLp_one_iff_integrable.2 hfc).eLpNorm_ne_top
  rw [ha.2, hc.2]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  simp

/-- *The $`L^{\gamma}` mean oscillation about the average, in lower integrals.* On a set {lean}`s`
of finite measure, for $`1 \le \gamma` and every constant {lean}`c`,
$`\int^{-}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \int^{-}_s \|f - c\|^{\gamma}`, where $`f_s` is the
average of {lean}`f` over {lean}`s`. Only measurability of {lean}`f` is needed: when {lean}`f` is
not integrable on {lean}`s`, the right side is infinite. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul (hs : μ s ≠ ⊤) {γ : ℝ}
    (hγ : 1 ≤ γ) (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ^ γ ∂μ ≤ 2 ^ γ * ∫⁻ x in s, ‖f x - c‖ₑ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- `∫⁻_s ‖g‖^γ` is `‖g‖_{L^γ(s)}^γ`.
  have hconv : ∀ g : X → F, AEStronglyMeasurable g (μ.restrict s) →
      ∫⁻ x in s, ‖g x‖ₑ ^ γ ∂μ = eLpNorm g (ENNReal.ofReal γ) (μ.restrict s) ^ γ := fun g hg ↦ by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hγ0).ne' ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hγ0.le, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hγ0]
  rw [hconv (fun x ↦ f x - ⨍ y in s, f y ∂μ) (hf.sub aestronglyMeasurable_const),
    hconv (fun x ↦ f x - c) (hf.sub aestronglyMeasurable_const),
    ← ENNReal.mul_rpow_of_nonneg _ _ hγ0.le]
  exact ENNReal.rpow_le_rpow (eLpNorm_sub_setAverage_le hs
    (by simpa using ENNReal.ofReal_le_ofReal hγ) c) hγ0.le

/-- *The $`L^1` mean oscillation about the average, in lower integrals.* On a set {lean}`s` of
finite measure, $`\int^{-}_s \|f - f_s\| \le 2 \int^{-}_s \|f - c\|` for every constant {lean}`c`,
where $`f_s` is the average of {lean}`f` over {lean}`s`. Only measurability of {lean}`f` is needed.
-/
theorem setLIntegral_enorm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (c : F) :
    ∫⁻ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ₑ ∂μ ≤ 2 * ∫⁻ x in s, ‖f x - c‖ₑ ∂μ := by
  simpa using setLIntegral_enorm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf c

/-- *The $`L^1` mean oscillation about the average.* On a set {lean}`s` of finite measure,
$`\int_s \|f - f_s\| \le 2 \int_s \|f - c\|` for every constant {lean}`c`, where $`f_s` is the
average of {lean}`f` over {lean}`s`. -/
theorem setIntegral_norm_sub_setAverage_le_two_mul (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ)
    (c : F) : ∫ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ∂μ ≤ 2 * ∫ x in s, ‖f x - c‖ ∂μ := by
  simpa using setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs le_rfl hf.aestronglyMeasurable
    c (by simp_rw [Real.rpow_one]; exact (hf.sub (integrableOn_const hs)).norm)

omit [CompleteSpace F] in
/-- *Restricting the measure costs at most a factor $`2` in the mean oscillation.* For any set
{lean}`Ω`, the oscillation of {lean}`f` on {lean}`s` for {lean}`μ.restrict Ω`, about its average for
{lean}`μ.restrict Ω`, is at most twice its oscillation on {lean}`s` for {lean}`μ`, about its average
for {lean}`μ`: $`\int_{s \cap \Omega} \|f - f_{s \cap \Omega}\| \le 2 \int_s \|f - f_s\|`. -/
theorem setLIntegral_restrict_enorm_sub_setAverage_le_two_mul (Ω : Set X) :
    ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω ≤
      2 * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ := by
  by_cases hint : (CompleteSpace F ∧ IntegrableOn f s μ) ∧ μ.restrict Ω s ≠ ⊤
  · -- The average over `s` for `μ.restrict Ω` is at least as good a constant as the one for `μ`.
    obtain ⟨⟨_, hint⟩, hfin⟩ := hint
    have hle : (μ.restrict Ω).restrict s ≤ μ.restrict s :=
      Measure.restrict_mono subset_rfl Measure.restrict_le_self
    have hm : AEStronglyMeasurable f ((μ.restrict Ω).restrict s) :=
      hint.restrict.aestronglyMeasurable
    have h := eLpNorm_sub_setAverage_le (f := f) hfin le_rfl (⨍ z in s, f z ∂μ)
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y - _) (hm.sub aestronglyMeasurable_const),
      eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y - _)
        (hm.sub aestronglyMeasurable_const)] at h
    exact h.trans (by gcongr)
  · -- Otherwise the average over `s` for `μ` vanishes, and the one for `μ.restrict Ω` is at most
    -- the mean of `‖f‖` there.
    have hc : ⨍ z in s, f z ∂μ = 0 := by
      rcases not_and_or.1 hint with h | h
      · exact (not_and_or.1 h).elim average_of_not_completeSpace average_undef
      · have hs : μ s = ⊤ :=
          top_unique ((not_ne_iff.1 h).symm.trans_le (Measure.restrict_apply_le _ _))
        simp [setAverage_eq, measureReal_def, hs]
    rw [hc]
    simp only [sub_zero]
    calc ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω
        ≤ ∫⁻ y in s, (‖f y‖ₑ + ‖⨍ z in s, f z ∂μ.restrict Ω‖ₑ) ∂μ.restrict Ω :=
          lintegral_mono fun _ ↦ eNorm_sub_le
      _ = ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω +
            ‖⨍ z in s, f z ∂μ.restrict Ω‖ₑ * μ.restrict Ω s := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω + ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω := by
          rw [mul_comm]
          gcongr
          exact measure_mul_enorm_setAverage_le _ _ _
      _ = 2 * ∫⁻ y in s, ‖f y‖ₑ ∂μ.restrict Ω := (two_mul _).symm
      _ ≤ 2 * ∫⁻ y in s, ‖f y‖ₑ ∂μ := by
          gcongr
          exact Measure.restrict_le_self

/-- *The {lean}`p`-th power mean oscillation under a larger measure.* For $`p \ge 1` and measures
$`\nu \le \nu'`,
$`\int^{-}_s \|f - f_{s,\nu}\|_e^p \, d\nu \le 2^p \int^{-}_s \|f - f_{s,\nu'}\|_e^p \, d\nu'`,
where $`f_{s,\nu}` is the average of {lean}`f` over {lean}`s` with respect to {lean}`ν`: the average
is within a factor $`2^p` of the best constant, and the deviation from a fixed constant only grows
under the larger measure. No measurability of {lean}`f` or {lean}`s` and no finiteness of the
measures is needed. -/
theorem setLIntegral_enorm_sub_setAverage_rpow_le_of_le {ν ν' : Measure X} (hν : ν ≤ ν') {p : ℝ}
    (hp : 1 ≤ p) (s : Set X) :
    ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν ≤
      2 ^ p * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν'‖ₑ ^ p ∂ν' := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmono : ν.restrict s ≤ ν'.restrict s := Measure.restrict_mono subset_rfl hν
  set c := ⨍ z in s, f z ∂ν'
  -- The deviation from the constant `c` only grows under the larger measure.
  refine le_trans ?_ (by gcongr : 2 ^ p * ∫⁻ y in s, ‖f y - c‖ₑ ^ p ∂ν ≤ _)
  -- If both averages vanish, the factor `2 ^ p ≥ 1` suffices.
  have hzero (h0 : ⨍ z in s, f z ∂ν = 0) (hc0 : c = 0) :
      ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν ≤ 2 ^ p * ∫⁻ y in s, ‖f y - c‖ₑ ^ p ∂ν := by
    rw [h0, hc0]
    exact le_mul_of_one_le_left' (ENNReal.one_le_rpow one_le_two hp0)
  by_cases hm : AEStronglyMeasurable f (ν.restrict s)
  swap
  · -- `f` is integrable on `s` for neither measure, so both averages vanish.
    exact hzero (average_undef fun h ↦ hm h.aestronglyMeasurable)
      (average_undef fun h ↦ hm (h.aestronglyMeasurable.mono_measure hmono))
  by_cases hfin : ν s = ⊤
  · -- Averages over sets of infinite measure vanish.
    have hfin' : ν' s = ⊤ := top_unique (hfin ▸ Measure.le_iff'.1 hν _)
    exact hzero (by simp [setAverage_eq, measureReal_def, hfin])
      (by simp [c, setAverage_eq, measureReal_def, hfin'])
  -- The `Lᵖ` comparison with the constant `c`, raised to the power `p`.
  have hpow (g : X → F) (hg : AEStronglyMeasurable g (ν.restrict s)) :
      eLpNorm g (.ofReal p) (ν.restrict s) ^ p = ∫⁻ y in s, ‖g y‖ₑ ^ p ∂ν := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := p.toNNReal) (by simpa using hp0) hg
    rwa [Real.coe_toNNReal _ hp0.le] at h
  rw [← hpow (fun y ↦ f y - ⨍ z in s, f z ∂ν) (hm.sub aestronglyMeasurable_const),
    ← hpow (fun y ↦ f y - c) (hm.sub aestronglyMeasurable_const),
    ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  gcongr
  exact eLpNorm_sub_setAverage_le hfin (ENNReal.one_le_ofReal.2 hp) c

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- *Jensen's inequality for a power of a mean.* For $`\gamma \ge 1`, if $`\|g\|^{\gamma}` is
integrable on {lean}`s`, then
$`\left(\mathop{⨍}_s \|g\|\right)^{\gamma} \le \mathop{⨍}_s \|g\|^{\gamma}`. If {lean}`μ s` is $`0`
or $`\infty`, both averages are $`0`. -/
theorem rpow_setAverage_norm_le_setAverage_norm_rpow {g : X → F} {γ : ℝ} (hγ : 1 ≤ γ)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) s μ) :
    (⨍ x in s, ‖g x‖ ∂μ) ^ γ ≤ ⨍ x in s, ‖g x‖ ^ γ ∂μ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have ha : 0 ≤ ⨍ x in s, ‖g x‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  have h1 := ENNReal.rpow_le_rpow (enorm_setAverage_le_setLAverage μ (fun x ↦ ‖g x‖) s) hγ0
  simp only [eNorm_norm, Real.eNorm_of_nonneg ha] at h1
  have h := h1.trans ((rpow_laverage_le_laverage_rpow (μ := μ.restrict s)
    (u := fun x ↦ ‖g x‖ₑ) hγ).trans_eq (ofReal_setAverage_norm_rpow hγ0 hg).symm)
  rw [ENNReal.ofReal_rpow_of_nonneg ha hγ0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (average_nonneg fun _ ↦ by positivity)).1 h

omit [CompleteSpace F] in
/-- *The $`L^{\gamma}` mean oscillation about the average, without completeness or measurability.*
For $`1 \le \gamma` and any constant {lean}`c` that vanishes whenever the codomain is incomplete or
{lean}`f` is not a.e. strongly measurable on {lean}`s`,
$`\mathop{⨍}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \mathop{⨍}_s \|f - c\|^{\gamma}`.
-/
theorem setAverage_norm_sub_setAverage_rpow_le_of_eq_zero {γ : ℝ} (hγ : 1 ≤ γ) (c : F)
    (h0 : ¬ (CompleteSpace F ∧ AEStronglyMeasurable f (μ.restrict s)) → c = 0) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ := by
  by_cases h : CompleteSpace F ∧ AEStronglyMeasurable f (μ.restrict s)
  · obtain ⟨_, hf⟩ := h
    rcases eq_or_ne (μ s) ⊤ with hs | hs
    · simp [setAverage_eq, measureReal_def, hs]
    by_cases hfc : IntegrableOn (fun x ↦ ‖f x - c‖ ^ γ) s μ
    · rw [setAverage_eq (f := fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ),
        setAverage_eq (f := fun x ↦ ‖f x - c‖ ^ γ), smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul hs hγ
        hf c hfc) (inv_nonneg.2 measureReal_nonneg)
    -- Since `f - c = (f - f_s) + (f_s - c)` on a finite-measure set, `‖f - f_s‖ ^ γ` is not
    -- integrable either, so the left-hand average vanishes.
    have hfa : ¬ IntegrableOn (fun x ↦ ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ) s μ := fun hfa ↦ hfc <|
      Integrable.mono'
        ((hfa.add (integrableOn_const (C := ‖(⨍ y in s, f y ∂μ) - c‖ ^ γ) hs)).const_mul
          (2 ^ (γ - 1)))
        ((hf.sub aestronglyMeasurable_const).norm.aemeasurable.pow_const
          γ).aestronglyMeasurable (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact (Real.rpow_le_rpow (norm_nonneg _)
              (by simpa only [sub_add_sub_cancel] using
                norm_add_le (f x - ⨍ y in s, f y ∂μ) ((⨍ y in s, f y ∂μ) - c))
              (zero_le_one.trans hγ)).trans
              (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
    rw [average_undef hfa]
    exact mul_nonneg (by positivity) (average_nonneg fun _ ↦ by positivity)
  · rw [(not_and_or.1 h).elim average_of_not_completeSpace
        (fun hm ↦ average_undef fun hi ↦ hm hi.aestronglyMeasurable), h0 h]
    exact le_mul_of_one_le_left (average_nonneg fun _ ↦ by positivity)
      (Real.one_le_rpow one_le_two (zero_le_one.trans hγ))

/-- *The $`L^{\gamma}` mean oscillation about the average.* For $`\gamma \ge 1`, an a.e. strongly
measurable function {lean}`f` on {lean}`s`, and every constant {lean}`c`,
$`\mathop{⨍}_s \|f - f_s\|^{\gamma} \le 2^{\gamma} \mathop{⨍}_s \|f - c\|^{\gamma}`, where $`f_s` is
the average of {lean}`f` over {lean}`s`. -/
theorem setAverage_norm_sub_setAverage_rpow_le (hf : AEStronglyMeasurable f (μ.restrict s))
    {γ : ℝ} (hγ : 1 ≤ γ) (c : F) :
    ⨍ x in s, ‖f x - ⨍ y in s, f y ∂μ‖ ^ γ ∂μ ≤ 2 ^ γ * ⨍ x in s, ‖f x - c‖ ^ γ ∂μ :=
  setAverage_norm_sub_setAverage_rpow_le_of_eq_zero hγ c fun h ↦ absurd ⟨‹_›, hf⟩ h

/-- In a real inner product space, the average of {lean}`g` over a set {lean}`s` of finite measure
minimizes the averaged square deviation: $`\mathop{⨍}_s \|g - g_s\|^2 \le \mathop{⨍}_s \|g - c\|^2`
for every constant {lean}`c`. -/
theorem setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} (hs : μ s ≠ ⊤)
    (hg : IntegrableOn g s μ) {c : E} (hgc : IntegrableOn (fun x ↦ ‖g x - c‖ ^ 2) s μ) :
    ⨍ x in s, ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2 ∂μ ≤ ⨍ x in s, ‖g x - c‖ ^ 2 ∂μ := by
  rw [setAverage_eq (f := fun x ↦ ‖g x - ⨍ y in s, g y ∂μ‖ ^ 2),
    setAverage_eq (f := fun x ↦ ‖g x - c‖ ^ 2), smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq hs hg hgc) (by positivity)

/-- *The square mean oscillation on a subset is at most the $`L^2` mass.* In a real inner product
space, for $`f` square integrable on a set {lean}`s` and $`t \subseteq s` of finite measure, the
square mean oscillation of $`f` about its average over {lean}`t` is at most the $`L^2` mass of $`f`
over {lean}`s`: $`\int_t \|f - f_t\|^2 \le \int_s \|f\|^2`. -/
theorem setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sq_of_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : X → E} {t : Set X}
    (hg : MemLp g 2 (μ.restrict s)) (hts : t ⊆ s) (ht : μ t ≠ ⊤) :
    ∫ x in t, ‖g x - ⨍ y in t, g y ∂μ‖ ^ 2 ∂μ ≤ ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  have h := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq ht
    (hg.integrableOn_of_subset one_le_two hts ht) (hg.integrableOn_norm_sub_sq_of_subset hts ht 0)
  simp only [sub_zero] at h
  exact h.trans (setIntegral_mono_set (hg.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hts))

open Metric Module in
/-- *The trivial bound for the mean oscillation on a smaller ball.* In a finite-dimensional real
normed space with an additive Haar measure {lean}`μ`, the square mean oscillation of a function
{lean}`g` with values in a real inner product space, with $`\|g\|^2` integrable on $`B(c, R)`, on
$`B(c, t)` is at most $`(R / t)^d` times the average of $`\|g\|^2` over $`B(c, R)`, for
$`0 \le t \le R` and $`d` the dimension. -/
theorem setAverage_norm_sub_setAverage_sq_le_mul {Y E : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Y → E} {c : Y} {t R : ℝ} (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (ball c R) μ)
    (ht : 0 ≤ t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ 2 ∂μ := by
  have hsub : ball c t ⊆ ball c R := ball_subset_ball htR
  have hle : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ 2 ∂μ ≤
      ⨍ x in ball c t, ‖g x‖ ^ 2 ∂μ := by
    by_cases h : CompleteSpace E ∧ IntegrableOn g (ball c t) μ
    · obtain ⟨_, hgt⟩ := h
      simpa only [sub_zero] using
        setAverage_norm_sub_setAverage_sq_le_setAverage_norm_sub_sq measure_ball_lt_top.ne hgt
          (c := 0) (by simpa only [sub_zero] using hg.mono_set hsub)
    · simp [(not_and_or.1 h).elim average_of_not_completeSpace average_undef]
  exact hle.trans (μ.setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall fun _ ↦ by positivity) ht hsub hg)

omit [CompleteSpace F] in
open Metric Module in
/-- *The trivial bound for the $`L^{\gamma}` mean oscillation on a smaller ball.* In a
finite-dimensional real normed space with an additive Haar measure {lean}`μ`, for $`1 \le \gamma`
and $`\|g\|^{\gamma}` integrable on $`B(c, R)`, the $`L^{\gamma}` mean oscillation of {lean}`g` on
$`B(c, t)` is at most $`2^{\gamma} (R / t)^d` times the average of $`\|g\|^{\gamma}` over
$`B(c, R)`, for $`0 \le t \le R` and $`d` the dimension. -/
theorem setAverage_norm_sub_setAverage_rpow_le_mul {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {g : Y → F} {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {t R : ℝ}
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ γ) (ball c R) μ) (ht : 0 ≤ t) (htR : t ≤ R) :
    ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * (R / t) ^ finrank ℝ Y * ⨍ x in ball c R, ‖g x‖ ^ γ ∂μ := by
  have hle : ⨍ x in ball c t, ‖g x - ⨍ y in ball c t, g y ∂μ‖ ^ γ ∂μ ≤
      2 ^ γ * ⨍ x in ball c t, ‖g x‖ ^ γ ∂μ := by
    simpa only [sub_zero] using
      setAverage_norm_sub_setAverage_rpow_le_of_eq_zero hγ 0 fun _ ↦ rfl
  refine hle.trans ?_
  rw [mul_assoc]
  gcongr
  exact μ.setAverage_ball_le_div_pow_mul_setAverage_ball (.of_forall fun _ ↦ by positivity) ht
    (ball_subset_ball htR) hg

omit [CompleteSpace F] in
open Metric Module in
/-- *Comparison of mean oscillations in $`L^{\gamma}` for a sum.* In a finite-dimensional real
normed space with an additive Haar measure {lean}`μ`, let {lean}`H = Hh + Hw` almost everywhere on
$`B(c, r)`, with {lean}`Hh` and {lean}`Hw` in $`L^{\gamma}(B(c, r))` and $`\gamma \ge 1`. Then for
$`0 \le \rho \le r` the mean oscillation of {lean}`H` in $`L^{\gamma}` on $`B(c, \rho)` is at most
$`2^{\gamma} 2^{\gamma - 1}` times the sum of that of {lean}`Hh` and of
$`(r / \rho)^d \mathop{⨍}_{B(c, r)} \|\mathit{Hw}\|^{\gamma}`, with $`d` the dimension, and
$`\mathop{⨍}_{B(c, r)} \|\mathit{Hh}\|^{\gamma} \le 2^{\gamma - 1} \left(\mathop{⨍}_{B(c, r)} \|H\|^{\gamma} + \mathop{⨍}_{B(c, r)} \|\mathit{Hw}\|^{\gamma}\right)`.
-/
theorem setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [μ.IsAddHaarMeasure] {γ : ℝ} (hγ : 1 ≤ γ) {c : Y} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    {H Hh Hw : Y → F} (hHh : MemLp Hh (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hHw : MemLp Hw (ENNReal.ofReal γ) (μ.restrict (ball c r)))
    (hsplit : ∀ᵐ x ∂μ.restrict (ball c r), H x = Hh x + Hw x) :
    ⨍ y in ball c ρ, ‖H y - ⨍ z in ball c ρ, H z ∂μ‖ ^ γ ∂μ ≤
        2 ^ γ * (2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - ⨍ z in ball c ρ, Hh z ∂μ‖ ^ γ ∂μ) +
          (r / ρ) ^ finrank ℝ Y * ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ)) ∧
      ⨍ y in ball c r, ‖Hh y‖ ^ γ ∂μ ≤
        2 ^ (γ - 1) * ((⨍ y in ball c r, ‖H y‖ ^ γ ∂μ) + ⨍ y in ball c r, ‖Hw y‖ ^ γ ∂μ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hH : MemLp H (ENNReal.ofReal γ) (μ.restrict (ball c r)) :=
    (hHh.add hHw).ae_eq (hsplit.mono fun _ h ↦ h.symm)
  have : IsFiniteMeasure (μ.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hrp : ∀ {g : Y → F}, MemLp g (ENNReal.ofReal γ) (μ.restrict (ball c r)) →
      IntegrableOn (fun x => ‖g x‖ ^ γ) (ball c r) μ := fun hg =>
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hg.aestronglyMeasurable).1 hg
  have hρsub : ball c ρ ⊆ ball c r := ball_subset_ball hρr
  set m := ⨍ y in ball c ρ, Hh y ∂μ
  -- Compare with the constant `m`, then split `H - m = (Hh - m) + Hw`.
  have hA1 := setAverage_norm_sub_setAverage_rpow_le_of_eq_zero (μ := μ) (s := ball c ρ) (f := H)
    hγ m fun h ↦ average_of_not_completeSpace fun hC ↦
      h ⟨hC, hH.aestronglyMeasurable.mono_measure (Measure.restrict_mono hρsub le_rfl)⟩
  have hB1 : ⨍ y in ball c ρ, ‖H y - m‖ ^ γ ∂μ ≤
      2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - m‖ ^ γ ∂μ) + ⨍ y in ball c ρ, ‖Hw y‖ ^ γ ∂μ) :=
    setAverage_le_mul_add_of_ae_le ((hrp (hHh.sub (memLp_const m))).mono_set hρsub)
      ((hrp hHw).mono_set hρsub) (ae_of_all _ fun x => by positivity) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hsplit] with x hx
        have htri : ‖H x - m‖ ≤ ‖Hh x - m‖ + ‖Hw x‖ := by
          rw [hx]
          calc ‖Hh x + Hw x - m‖ = ‖(Hh x - m) + Hw x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
          (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
  have hC1 := μ.setAverage_ball_le_div_pow_mul_setAverage_ball (.of_forall fun x => by positivity)
    hρ hρsub (hrp hHw)
  refine ⟨hA1.trans (by gcongr; exact hB1.trans (by gcongr)),
    setAverage_le_mul_add_of_ae_le (hrp hH) (hrp hHw) (ae_of_all _ fun x => by positivity) ?_⟩
  filter_upwards [hsplit] with x hx
  have htri : ‖Hh x‖ ≤ ‖H x‖ + ‖Hw x‖ := by
    rw [hx]
    calc ‖Hh x‖ = ‖(Hh x + Hw x) - Hw x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
    (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ)

end TauCeti
