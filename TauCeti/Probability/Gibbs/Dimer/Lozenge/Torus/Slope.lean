/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Basic
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Measure
import Mathlib.Analysis.SpecificLimits.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The slopes of the torus measures

The uniform measure $`\mu^{(a,b)}_{n_1,n_2}` on the torus tilings with height change $`(a, b)` has
slope $`(a / n_1, b / n_2)` ({forward}`TauCeti.lozengeSlope_torusHeightMeasure`), so $`\mu^{s,t}_n`
has slope $`(\lfloor ns\rfloor / n, \lfloor nt\rfloor / n)`
({forward}`TauCeti.lozengeSlope_torusMeasure`), which tends to $`(s, t)` as $`n \to \infty`
({forward}`TauCeti.tendsto_lozengeSlope_torusMeasure`). With the continuity of the slope this
identifies the slope of a weak limit of the torus measures.

## References

* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, _Dimers and amoebae_, Ann. of Math. 163 (2006),
  Section 2.2.2.
-/

public section

open Filter Topology

namespace TauCeti

/-- *The slope of $`\mu^{(a,b)}_{n_1,n_2}`* is $`(a / n_1, b / n_2)`, for an attainable height
change. -/
theorem lozengeSlope_torusHeightMeasure {n₁ n₂ a b : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    lozengeSlope (torusHeightMeasure n₁ n₂ a b) = ((a : ℝ) / n₁, (b : ℝ) / n₂) := by
  rw [lozengeSlope_def, torusHeightMeasure_real_edge_fst hn₁ hn₂ hab,
    torusHeightMeasure_real_edge_snd hn₁ hn₂ hab]

/-- *The slope of $`\mu^{s,t}_n`* is $`(\lfloor ns\rfloor / n, \lfloor nt\rfloor / n)`, for
$`n \ge 1` and $`(s, t)` in the closed slope triangle. -/
theorem lozengeSlope_torusMeasure {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) :
    lozengeSlope (torusMeasure n s t) = ((⌊n * s⌋₊ : ℝ) / n, (⌊n * t⌋₊ : ℝ) / n) := by
  rw [torusMeasure_def, lozengeSlope_torusHeightMeasure hn hn
    (mul_natFloor_add_mul_natFloor_le_mul_self_of_add_le_one n hs ht hst)]

/-- *The slopes of $`\mu^{s,t}_n` tend to $`(s, t)`* as $`n \to \infty`, for $`(s, t)` in the closed
slope triangle. -/
theorem tendsto_lozengeSlope_torusMeasure {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) :
    Tendsto (fun n : ℕ => lozengeSlope (torusMeasure n s t)) atTop (𝓝 (s, t)) := by
  have hfloor : ∀ {a : ℝ}, 0 ≤ a →
      Tendsto (fun n : ℕ => (⌊n * a⌋₊ : ℝ) / n) atTop (𝓝 a) := fun {a} ha => by
    simpa only [mul_comm a, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ((hfloor hs).prodMk_nhds (hfloor ht)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [lozengeSlope_torusMeasure hn hs ht hst]

end TauCeti
