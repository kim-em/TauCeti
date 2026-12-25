/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Campanato space at the endpoint $`\lambda = n` is BMO

Let $`\mu` be an additive Haar measure on a finite-dimensional real normed space $`E` of dimension
$`n`. The Campanato space $`\mathcal{L}^{1,\lambda}(\Omega)`
({name}`TauCeti.MeasureTheory.campanatoSeminormPow`) collects the functions whose mean oscillation
$`r^{-\lambda} \int_{B(x, r) \cap \Omega} \|f - f_{x,r}\|` is bounded over the balls centred in
$`\Omega`. For $`\lambda = n + \alpha` with $`\alpha > 0`, on a set with the measure density
property (for instance the whole space), its locally integrable members are, up to null sets, the
$`\alpha`-Hölder functions
({name}`TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`). At the
endpoint $`\lambda = n` the factor $`r^{-n}` is, up to the constant $`\mu(B(0, 1))`, the reciprocal
of the measure of the ball, so the quantity is a mean oscillation and $`\mathcal{L}^{1,n}` is the
space of functions of bounded mean oscillation ({name}`TauCeti.bmoSeminorm`):

* on the whole space the two seminorms agree up to that constant,
  $`[f]_{1,n} = \mu(B(0, 1)) \|f\|_{BMO}`
  ({forward}`TauCeti.MeasureTheory.campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm`), so a
  locally integrable function lies in $`\mathcal{L}^{1,n}(E)` exactly when it has bounded mean
  oscillation
  ({forward}`TauCeti.MeasureTheory.memBMO_iff_campanatoSeminormPow_univ_one_finrank_ne_top`). On a
  single closed ball $`\operatorname{closedBall}(x, r)` with $`r > 0`, the normalization $`r^{-n}`
  turns $`\int_{\operatorname{closedBall}(x, r)} \|f - f_{x,r}\|` into $`\mu(B(0, 1))` times the
  mean oscillation of $`f` on the ball
  ({forward}`TauCeti.MeasureTheory.ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball`);
* on every set $`\Omega`, $`[f]_{1,n} \le 2 \mu(B(0, 1)) \|f\|_{BMO}`
  ({forward}`TauCeti.MeasureTheory.campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm`), so a
  function of bounded mean oscillation on $`E` lies in $`\mathcal{L}^{1,n}(\Omega)`
  ({forward}`TauCeti.MemBMO.campanatoSeminormPow_ne_top`). No regularity of $`\Omega` is needed:
  averaging over $`B(x, r) \cap \Omega` instead of $`B(x, r)` costs at most the factor $`2`, since
  the mean oscillation about the average is at most twice the mean oscillation about any constant.

Functions of bounded mean oscillation need not be bounded, for instance $`\log \|x\|`
({name (scope := "TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log")}`TauCeti.memBMO_log_norm`,
{name (scope := "TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log")}`TauCeti.not_memLp_top_log_norm`),
so Campanato's identification of $`\mathcal{L}^{1,n+\alpha}` with the Hölder space $`C^{0,\alpha}`
fails at $`\alpha = 0`; the examples are in {module -checked}`TauCeti.Analysis.Holder.Examples`.

## References

* S. Campanato, _Proprietà di hölderianità di alcune classi di funzioni_, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Section 5.1.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- On a closed ball of radius $`r > 0`, the quantity
$`r^{-n} \int_{\operatorname{closedBall}(x, r)} \|f - f_{x,r}\|` of the Campanato seminorm with
exponents $`p = 1` and $`\lambda = n` is $`\mu(B(0, 1))` times the mean oscillation of {lean}`f` on
the open ball $`B(x, r)`. -/
theorem ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball (f : E → F) (x : E)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
        ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ∂μ =
      μ (ball 0 1) * ⨍⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z ∂μ‖ₑ ∂μ := by
  have hae := μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne'
  rw [setAverage_congr hae, setLIntegral_congr hae,
    ← measure_mul_setLAverage _ measure_ball_lt_top.ne, ← measure_congr hae, ← mul_assoc,
    ofReal_rpow_neg_finrank_mul_addHaar_closedBall x hr,
    measure_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero 0 1 one_ne_zero)]

/-- *The Campanato space $`\mathcal{L}^{1,n}` on the whole space is BMO.* For an additive Haar
measure on a space of dimension $`n`, the Campanato seminorm $`[f]_{1,n}` on the whole space is
$`\mu(B(0, 1)) \|f\|_{BMO}`: the factor $`r^{-n}` in its definition is $`\mu(B(0, 1))` divided by
the measure of the ball of radius $`r`, and closed and open balls differ by a null set. -/
theorem campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm (f : E → F) :
    campanatoSeminormPow μ univ 1 (finrank ℝ E) f = μ (ball 0 1) * bmoSeminorm f μ := by
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine le_antisymm (campanatoSeminormPow_le_iff.2 fun x _ r hr ↦ ?_) ?_
  · simp only [Measure.restrict_univ, ENNReal.rpow_one]
    rw [ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr]
    gcongr
    exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x r
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  refine bmoSeminorm_le fun x r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have h := le_campanatoSeminormPow (μ := μ) (f := f) (p := 1) (lam := finrank ℝ E) (mem_univ x) hr
  simp only [Measure.restrict_univ, ENNReal.rpow_one] at h
  rw [ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr] at h
  rwa [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop), mul_comm]

/-- On the whole space, the Campanato seminorm $`[f]_{1,n}` is finite exactly when the BMO seminorm
is, where $`n` is the dimension. -/
theorem campanatoSeminormPow_univ_one_finrank_ne_top_iff :
    campanatoSeminormPow μ univ 1 (finrank ℝ E) f ≠ ⊤ ↔ bmoSeminorm f μ ≠ ⊤ := by
  simp [campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm, ENNReal.mul_eq_top,
    (measure_ball_pos μ (0 : E) one_pos).ne', measure_ball_lt_top.ne]

/-- *A locally integrable function has bounded mean oscillation exactly when it lies in the
Campanato space $`\mathcal{L}^{1,n}` of the whole space*, where $`n` is the dimension. -/
theorem memBMO_iff_campanatoSeminormPow_univ_one_finrank_ne_top (hf : LocallyIntegrable f μ) :
    MemBMO f μ ↔ campanatoSeminormPow μ univ 1 (finrank ℝ E) f ≠ ⊤ := by
  rw [campanatoSeminormPow_univ_one_finrank_ne_top_iff, memBMO_iff, lt_top_iff_ne_top,
    and_iff_right hf]

/-- *Functions of bounded mean oscillation lie in the Campanato space $`\mathcal{L}^{1,n}` of every
set.* For an additive Haar measure on a space of dimension $`n` and any set {lean}`Ω`, the Campanato
seminorm $`[f]_{1,n}` on {lean}`Ω` is at most $`2 \mu(B(0, 1)) \|f\|_{BMO}`. -/
theorem campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm (Ω : Set E) (f : E → F) :
    campanatoSeminormPow μ Ω 1 (finrank ℝ E) f ≤ 2 * μ (ball 0 1) * bmoSeminorm f μ := by
  refine campanatoSeminormPow_le_iff.2 fun x _ r hr ↦ ?_
  simp only [ENNReal.rpow_one]
  calc ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) * ∫⁻ y in closedBall x r,
        ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω
      ≤ ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
          (2 * ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ‖ₑ ∂μ) := by
        gcongr
        exact setLIntegral_restrict_enorm_sub_setAverage_le_two_mul Ω
    _ = 2 * (μ (ball 0 1) * ⨍⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z ∂μ‖ₑ ∂μ) := by
        rw [← ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball f x hr,
          mul_left_comm]
    _ ≤ 2 * μ (ball 0 1) * bmoSeminorm f μ := by
        rw [mul_assoc]
        gcongr
        exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x r

end MeasureTheory

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- A function of bounded mean oscillation on a space of dimension $`n` lies in the Campanato space
$`\mathcal{L}^{1,n}(\Omega)` of every set {lean}`Ω`. -/
theorem MemBMO.campanatoSeminormPow_ne_top (hf : MemBMO f μ) (Ω : Set E) :
    campanatoSeminormPow μ Ω 1 (finrank ℝ E) f ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    measure_ball_lt_top.ne) hf.bmoSeminorm_ne_top)
    (campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm Ω f)

end TauCeti
