/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.Probability.Process.RunningMax
import TauCeti.Analysis.Normed.Module.Ball.Retraction.Measurable
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial truncation in the Davis decomposition

The Davis decomposition splits a martingale $`f` indexed by $`\mathbb{Z}` by the size of its jumps.
Write $`M_n = \operatorname{runningMax}(f, n)` for the running maximum of the norms. The level
$`f_n` is truncated radially to the closed ball of radius $`M_{n-1}`, giving
$`y_n = \operatorname{davisTruncation}(f, n)`, and the excess $`z_n = f_n - y_n` is the part of the
level that exceeds the previous running maximum. The good part of the decomposition has differences
$`y_n - E_{n-1} y_n`, the other part differences $`z_n - E_{n-1} z_n`.

This file proves the pathwise and one-step facts behind that split:

* the truncation is bounded by $`M_{n-1}` and is strongly measurable at time $`n`;
* the excess has norm $`M_n - M_{n-1}`, so it vanishes when $`\|f_n\| \le M_{n-1}`, in particular
  when $`f_n = f_{n-1}`;
* along a path with a limit $`l` at $`-\infty`, the excesses up to time $`n` and $`\|l\|` add up to
  $`M_n`, so that, after centring the excesses by any $`e_j`, the variation
  $`\|l\| + \sum_{j \le n} \|z_j - e_j\|` is at most $`M_n + \sum_{j \le n} \|e_j\|`;
* centring the truncation by a relative conditional expectation at time $`n - 1` gives a
  difference bounded by the predictable majorant $`2 M_{n-1}`.

Conditional expectations are relative conditional expectations ({name}`TauCeti.IsRelativeCondExp`),
so no level needs to be integrable and the ambient measure may be infinite.

## Main declarations

* {forward}`TauCeti.davisTruncation`: the radial truncation of $`f(n)` to the ball of radius
  $`M_{n-1}`.
* {forward}`TauCeti.stronglyMeasurable_davisTruncation`: for a strongly adapted process it is
  strongly measurable at time $`n`.
* {forward}`TauCeti.norm_davisTruncation_le`: $`\|y_n\| \le M_{n-1}`.
* {forward}`TauCeti.eNorm_sub_davisTruncation`: $`\|f_n - y_n\|_e = M_n - M_{n-1}` when $`M_{n-1}`
  is finite.
* {forward}`TauCeti.davisTruncation_of_eNorm_le`: $`y_n = f_n` when
  $`\|f_n\|_e \le M_{n-1} < \infty`.
* {forward}`TauCeti.eNorm_add_tsum_eNorm_sub_davisTruncation`:
  $`\|l\|_e + \sum_{j \le n} \|f_j - y_j\|_e = M_n`.
* {forward}`TauCeti.eNorm_add_tsum_eNorm_sub_davisTruncation_sub_le`: the variation bound
  $`\|l\|_e + \sum_{j \le n} \|f_j - y_j - e_j\|_e \le M_n + \sum_{j \le n} \|e_j\|_e`.
* {forward}`TauCeti.ae_norm_davisTruncation_sub_le`: $`\|y_n - E_{n-1} y_n\| \le 2 M_{n-1}` almost
  everywhere.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.4.b, pp. 218–220.
* P. Friz and P. Zorin-Kranich, *Rough semimartingales and p-variation estimates for martingale
  transforms*, Ann. Probab. 51 (2023), 397–441, Theorem 2.1.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω E : Type*} {f : ℤ → Ω → E} {n : ℤ} {ω : Ω}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *Davis truncation* of the level {lean}`f n`: its radial retraction onto the closed ball of
radius {lean}`runningMax f (n - 1)`, the running maximum of the norms before time {lean}`n`. Where
that running maximum is infinite the truncation is zero. -/
noncomputable def davisTruncation (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) : E :=
  radialRetraction (runningMax f (n - 1) ω).toReal (f n ω)

theorem davisTruncation_def (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    davisTruncation f n ω = radialRetraction (runningMax f (n - 1) ω).toReal (f n ω) := (rfl)

/-- The Davis truncation of a strongly adapted process is strongly measurable at time {lean}`n`. -/
theorem stronglyMeasurable_davisTruncation {m : MeasurableSpace Ω} {F : Filtration ℤ m}
    (hf : StronglyAdapted F f) (n : ℤ) : StronglyMeasurable[F n] (davisTruncation f n) := by
  simp_rw [funext (davisTruncation_def f n)]
  exact (((measurable_runningMax hf (n - 1)).mono (F.mono (by omega)) le_rfl).ennreal_toReal
    |>.stronglyMeasurable).radialRetraction (hf n)

/-- The Davis truncation at time {lean}`n` is bounded by the running maximum before time {lean}`n`.
-/
theorem norm_davisTruncation_le (f : ℤ → Ω → E) (n : ℤ) (ω : Ω) :
    ‖davisTruncation f n ω‖ ≤ (runningMax f (n - 1) ω).toReal := by
  rw [davisTruncation_def, norm_radialRetraction ENNReal.toReal_nonneg]
  exact min_le_right _ _

/-- The excess of the level {lean}`f n` over its Davis truncation is the increment of the running
maximum at time {lean}`n`, provided the running maximum before time {lean}`n` is finite. -/
theorem eNorm_sub_davisTruncation (h : runningMax f (n - 1) ω ≠ ∞) :
    ‖f n ω - davisTruncation f n ω‖ₑ = runningMax f n ω - runningMax f (n - 1) ω := by
  rw [davisTruncation_def, enorm_sub_radialRetraction ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h, runningMax_eq_max f n]
  rcases le_total (runningMax f (n - 1) ω) ‖f n ω‖ₑ with hle | hle
  · rw [max_eq_right hle]
  · rw [max_eq_left hle, tsub_self, tsub_eq_zero_of_le hle]

/-- Along a path tending to {lean}`l` at $`-\infty`, the limit and the excesses of the levels over
their Davis truncations up to time {lean}`n` add up to the running maximum at time {lean}`n`:
$`\|l\|_e + \sum_{j \le n} \|f(j) - \operatorname{davisTruncation}(f, j)\|_e = \operatorname{runningMax}(f, n)`.
-/
theorem eNorm_add_tsum_eNorm_sub_davisTruncation {l : E}
    (hl : Tendsto (fun n ↦ f n ω) atBot (𝓝 l)) (n : ℤ) :
    ‖l‖ₑ + ∑' j : {k : ℤ // k ≤ n}, ‖f j ω - davisTruncation f j ω‖ₑ = runningMax f n ω := by
  simp_rw [eNorm_sub_davisTruncation (runningMax_ne_top hl _)]
  exact eNorm_add_tsum_runningMax_sub hl n

/-- *Variation of the jump part.* Along a path tending to {lean}`l` at $`-\infty`, centring the
excesses of the levels over their Davis truncations by any $`e(j)` costs at most the sum of the
$`\|e(j)\|_e`:
$`\|l\|_e + \sum_{j \le n} \|f(j) - \operatorname{davisTruncation}(f, j) - e(j)\|_e \le \operatorname{runningMax}(f, n) + \sum_{j \le n} \|e(j)\|_e`.
-/
theorem eNorm_add_tsum_eNorm_sub_davisTruncation_sub_le {l : E}
    (hl : Tendsto (fun n ↦ f n ω) atBot (𝓝 l)) (e : ℤ → Ω → E) (n : ℤ) :
    ‖l‖ₑ + ∑' j : {k : ℤ // k ≤ n}, ‖f j ω - davisTruncation f j ω - e j ω‖ₑ ≤
      runningMax f n ω + ∑' j : {k : ℤ // k ≤ n}, ‖e j ω‖ₑ := by
  calc ‖l‖ₑ + ∑' j : {k : ℤ // k ≤ n}, ‖f j ω - davisTruncation f j ω - e j ω‖ₑ
      ≤ ‖l‖ₑ + ∑' j : {k : ℤ // k ≤ n},
          (‖f j ω - davisTruncation f j ω‖ₑ + ‖e j ω‖ₑ) :=
        add_le_add le_rfl (tsum_le_tsum fun _ ↦ eNorm_sub_le)
    _ = runningMax f n ω + ∑' j : {k : ℤ // k ≤ n}, ‖e j ω‖ₑ := by
        rw [tsum_add, ← add_assoc, eNorm_add_tsum_eNorm_sub_davisTruncation hl]

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Davis truncation leaves the level {lean}`f n` unchanged where its norm does not exceed the
finite running maximum before time {lean}`n`. This applies in particular where
{lean}`f n = f (n - 1)`. -/
theorem davisTruncation_of_eNorm_le (h : runningMax f (n - 1) ω ≠ ∞)
    (hle : ‖f n ω‖ₑ ≤ runningMax f (n - 1) ω) : davisTruncation f n ω = f n ω := by
  rw [davisTruncation_def, radialRetraction_of_norm_le]
  rwa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal h] at hle

/-- *The predictable bound of the good part.* Let {lean}`f` be strongly adapted and let the measure
be σ-finite on {lean}`F (n - 1)`. Centring the Davis truncation at time {lean}`n` by a relative
conditional expectation with respect to {lean}`F (n - 1)` gives a difference bounded almost
everywhere by twice the running maximum before time {lean}`n`. -/
theorem ae_norm_davisTruncation_sub_le [CompleteSpace E] {m : MeasurableSpace Ω} {μ : Measure Ω}
    {F : Filtration ℤ m} [SigmaFinite (μ.trim (F.le (n - 1)))] (hf : StronglyAdapted F f)
    {e : Ω → E} (he : IsRelativeCondExp (F.le (n - 1)) μ (davisTruncation f n) e) :
    ∀ᵐ ω ∂μ, ‖davisTruncation f n ω - e ω‖ ≤ 2 * (runningMax f (n - 1) ω).toReal := by
  have hr : AEStronglyMeasurable[F (n - 1)] (fun ω ↦ (runningMax f (n - 1) ω).toReal) μ :=
    (measurable_runningMax hf (n - 1)).ennreal_toReal.aestronglyMeasurable
  filter_upwards [he.ae_norm_le_of_ae_norm_le
    ((stronglyMeasurable_davisTruncation hf n).mono (F.le n)).aestronglyMeasurable hr
    (ae_of_all _ (norm_davisTruncation_le f n))] with ω hω
  calc ‖davisTruncation f n ω - e ω‖ ≤ ‖davisTruncation f n ω‖ + ‖e ω‖ := norm_sub_le _ _
    _ ≤ (runningMax f (n - 1) ω).toReal + (runningMax f (n - 1) ω).toReal :=
        add_le_add (norm_davisTruncation_le f n ω) hω
    _ = 2 * (runningMax f (n - 1) ω).toReal := (two_mul _).symm

end Normed

end TauCeti
