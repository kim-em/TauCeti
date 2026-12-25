/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.InfinitelyDivisible.Exponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lévy–Khintchine triplet of a Gaussian law

The triplet $`(b, \sigma^2, 0)`, with no jumps, has exponent $`\psi(u) = i b u - \sigma^2 u^2 / 2`,
so a law on $`\mathbb{R}` has this triplet exactly when it is the Gaussian law $`N(b, \sigma^2)`;
for $`\sigma^2 = 0` this is the Dirac mass at $`b`.

## Main definitions

* {forward_lean}`TauCeti.LevyTriplet.gaussian b v`: the triplet $`(b, v, 0)`.

## Main results

* {forward}`TauCeti.hasLevyTriplet_gaussianReal`: $`N(b, v)` has triplet $`(b, v, 0)`.
* {forward}`TauCeti.hasLevyTriplet_gaussian_iff`: a law has triplet $`(b, v, 0)` iff it is
  $`N(b, v)`.
* {forward}`TauCeti.LevyTriplet.eq_gaussian_of_levyMeasure_eq_zero`: a triplet without jumps is
  $`(b, \sigma^2, 0)`.
* {forward}`TauCeti.LevyTriplet.smul_gaussian`: $`c \cdot (b, v, 0) = (c b, c v, 0)`, and
  {forward}`TauCeti.LevyTriplet.zero_smul_eq_gaussian`: $`0 \cdot T = (0, 0, 0)`.
* {forward}`ProbabilityTheory.HasLaw.hasLevyTriplet_map_const_add_const_mul`: if $`Y` has law
  $`N(m, v)`, then $`b + \sigma Y` has triplet $`(b + \sigma m, \sigma^2 v, 0)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace TauCeti

namespace LevyTriplet

/-- The triplet $`(b, v, 0)` without jumps, the triplet of the Gaussian law $`N(b, v)`. -/
def gaussian (b : ℝ) (v : ℝ≥0) : LevyTriplet where
  drift := b
  gaussVar := v
  levyMeasure := 0
  measure_zero := rfl
  lintegral_min_lt_top := by simp

variable (b : ℝ) (v : ℝ≥0)

/-- The drift of $`(b, v, 0)` is {lean}`b`. -/
@[simp]
theorem gaussian_drift : (gaussian b v).drift = b :=
  (rfl)

/-- The Gaussian variance of $`(b, v, 0)` is {lean}`v`. -/
@[simp]
theorem gaussian_gaussVar : (gaussian b v).gaussVar = v :=
  (rfl)

/-- The Lévy measure of $`(b, v, 0)` is $`0`. -/
@[simp]
theorem gaussian_levyMeasure : (gaussian b v).levyMeasure = 0 :=
  (rfl)

/-- The exponent of $`(b, v, 0)` is $`\psi(u) = i b u - v u^2 / 2`. -/
@[simp]
theorem exponent_gaussian (u : ℝ) : (gaussian b v).exponent u = b * u * I - v * u ^ 2 / 2 := by
  simp [exponent_def]

/-- A triplet without jumps is the triplet $`(b, \sigma^2, 0)` of its drift and Gaussian variance.
-/
theorem eq_gaussian_of_levyMeasure_eq_zero {T : LevyTriplet} (h : T.levyMeasure = 0) :
    T = gaussian T.drift T.gaussVar := by
  ext <;> simp [h]

/-- Scaling $`(b, v, 0)` by {lean}`c` gives $`(c b, c v, 0)`. -/
@[simp]
theorem smul_gaussian (c : ℝ≥0) : c • gaussian b v = gaussian (c * b) (c * v) := by
  ext <;> simp

/-- Scaling any triplet by $`0` gives $`(0, 0, 0)`, the triplet of the Dirac mass at $`0`. -/
@[simp]
theorem zero_smul_eq_gaussian (T : LevyTriplet) : (0 : ℝ≥0) • T = gaussian 0 0 := by
  ext <;> simp

end LevyTriplet

/-- The Gaussian law $`N(b, v)` has the triplet $`(b, v, 0)`. -/
theorem hasLevyTriplet_gaussianReal (b : ℝ) (v : ℝ≥0) :
    HasLevyTriplet (gaussianReal b v) (LevyTriplet.gaussian b v) :=
  hasLevyTriplet_iff.2 fun u ↦ by
    rw [charFun_gaussianReal, LevyTriplet.exponent_gaussian]
    ring_nf

/-- A measure on $`\mathbb{R}` has the triplet $`(b, v, 0)` iff it is the Gaussian law $`N(b, v)`.
-/
@[simp]
theorem hasLevyTriplet_gaussian_iff {μ : Measure ℝ} {b : ℝ} {v : ℝ≥0} :
    HasLevyTriplet μ (LevyTriplet.gaussian b v) ↔ μ = gaussianReal b v :=
  ⟨fun h ↦ h.measure_eq (hasLevyTriplet_gaussianReal b v),
    fun h ↦ h ▸ hasLevyTriplet_gaussianReal b v⟩

end TauCeti

open TauCeti in
/-- If {lean}`Y` has the Gaussian law $`N(m, v)`, then the law of $`b + \sigma Y` has the triplet
$`(b + \sigma m, \sigma^2 v, 0)`. -/
theorem ProbabilityTheory.HasLaw.hasLevyTriplet_map_const_add_const_mul {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal m v) P) (b σ : ℝ) :
    HasLevyTriplet (P.map fun ω ↦ b + σ * Y ω)
      (LevyTriplet.gaussian (b + σ * m) (.mk (σ ^ 2) (sq_nonneg σ) * v)) := by
  rw [hasLevyTriplet_gaussian_iff, add_comm b]
  exact (gaussianReal_const_add (gaussianReal_const_mul hY σ) b).map_eq
