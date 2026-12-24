/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.StripMeasure

set_option doc.verso true

/-!
# The billiard lift preserves $`ds \otimes \sin \delta \, d\delta`: checks

Checks for {name}`TauCeti.ConvexTable.measurePreserving_billiardLift`:

* the box $`[0, 1] \times \mathbb{R}` has measure $`1 \cdot \int_0^{\pi} \sin \delta \, d\delta = 2`
  for $`ds \otimes \sin \delta \, d\delta`;
* for every convex table of class $`C^2` (for instance the circle, of class $`C^{\infty}`), the
  states whose next collision lies in $`[0, 1] \times \mathbb{R}` also have measure $`2`.

Checks for {name}`TauCeti.ConvexTable.measurePreserving_billiardLift_negCos`, in the coordinates
$`(s, y)`, $`y = -\cos \delta`, where the invariant measure is Lebesgue measure on
$`\mathbb{R} \times (-1, 1)`:

* $`-\cos` carries $`\sin \delta \, d\delta` to $`dy`: the angles with $`-\cos \delta \in (-1, 0)`
  have mass $`1`, the length of $`(-1, 0)`;
* the box $`[0, 1] \times \mathbb{R}` has measure $`1 \cdot 2 = 2`, and so do the states $`(s, y)`
  whose next collision lies in it, for every table of class $`C^2`.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableStripMeasure

/-- The box $`[0, 1] \times \mathbb{R}` has measure $`2` for $`ds \otimes \sin \delta \, d\delta`.
-/
theorem volume_prod_sinAngleMeasure_Icc_prod_univ :
    (volume : Measure ℝ).prod sinAngleMeasure (Icc 0 1 ×ˢ univ) = 2 := by
  rw [Measure.prod_prod, Real.volume_Icc, sinAngleMeasure_univ]
  simp

/-- On a table of class `C²`, the states whose next collision lies in `[0, 1] × ℝ` have measure
`2` for `ds ⊗ sin δ dδ`. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (hk : 2 ≤ k) :
    (volume : Measure ℝ).prod sinAngleMeasure (T.billiardLift ⁻¹' (Icc 0 1 ×ˢ univ)) = 2 := by
  rw [(T.measurePreserving_billiardLift hk).measure_preimage
    (measurableSet_Icc.prod MeasurableSet.univ).nullMeasurableSet,
    volume_prod_sinAngleMeasure_Icc_prod_univ]

/-- On the circle of radius `R`, the same holds. -/
example (R : ℝ) [Fact (0 < 2 * Real.pi * R)] :
    (volume : Measure ℝ).prod sinAngleMeasure ((circle R).billiardLift ⁻¹' (Icc 0 1 ×ˢ univ)) =
      2 := by
  rw [((circle R).measurePreserving_billiardLift le_top).measure_preimage
    (measurableSet_Icc.prod MeasurableSet.univ).nullMeasurableSet,
    volume_prod_sinAngleMeasure_Icc_prod_univ]

/-- The angles `δ` with `−cos δ ∈ (−1, 0)` have mass `1` for `sin δ dδ`, the length of `(−1, 0)`;
on `(0, π)` these are the angles in `(0, π/2)`, of mass `cos 0 − cos(π/2) = 1`. -/
example : sinAngleMeasure ((fun δ => -Real.cos δ) ⁻¹' Ioo (-1) 0) = 1 := by
  rw [measurePreserving_neg_cos_sinAngleMeasure.measure_preimage
    measurableSet_Ioo.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioo,
    Ioo_inter_Ioo, Real.volume_Ioo]
  norm_num

/-- The box $`[0, 1] \times \mathbb{R}` has measure $`2` for Lebesgue measure on the strip
$`\mathbb{R} \times (-1, 1)`. -/
theorem volume_restrict_strip_Icc_prod_univ :
    (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (-1) 1) (Icc 0 1 ×ˢ univ) = 2 := by
  rw [Measure.restrict_apply (measurableSet_Icc.prod MeasurableSet.univ), prod_inter_prod,
    inter_univ, univ_inter, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Ioo]
  norm_num

/-- On a table of class `C²`, in the coordinates `(s, y)`, the states whose next collision lies in
`[0, 1] × ℝ` have measure `2` for Lebesgue measure on the strip `ℝ × (−1, 1)`. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (hk : 2 ≤ k) :
    (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (-1) 1)
      (((fun p : ℝ × ℝ => (p.1, -Real.cos p.2)) ∘ T.billiardLift ∘
        fun q : ℝ × ℝ => (q.1, Real.arccos (-q.2))) ⁻¹' (Icc 0 1 ×ˢ univ)) = 2 := by
  rw [(T.measurePreserving_billiardLift_negCos hk).measure_preimage
    (measurableSet_Icc.prod MeasurableSet.univ).nullMeasurableSet,
    volume_restrict_strip_Icc_prod_univ]

end TauCeti.Examples.ConvexTableStripMeasure
