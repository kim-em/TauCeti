/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Corner
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the corners of the slope triangle

* $`\delta_{M_1}` has slope $`(1, 0)` (checked in the lozenge slope example module), while the
  mixture $`(\delta_{M_1} + \delta_{M_2}) / 2` has slope $`(1/2, 1/2)`, not a corner
  ({forward (full := TauCeti.Examples.LozengeCorner.lozengeSlope_half_dirac_frozen_add)}`lozengeSlope_half_dirac_frozen_add`).
* Invariance is used: the point mass at the row tiling $`M_{\varepsilon}` with
  $`\varepsilon = 1_{[0,\infty)}` contains the edge $`\langle0, 0\rangle` almost surely but is not
  $`\delta_{M_1}`
  ({forward (full := TauCeti.Examples.LozengeCorner.measure_setOf_apply_zero_eq_one_dirac_step)}`measure_setOf_apply_zero_eq_one_dirac_step`,
  {forward (full := TauCeti.Examples.LozengeCorner.dirac_rowTiling_step_ne_dirac_frozen_zero)}`dirac_rowTiling_step_ne_dirac_frozen_zero`).
* The fibre of $`\mathcal{G}_{\mathrm{inv}}` over the corner $`(1, 0)` is the single point
  $`\delta_{M_1}`
  ({forward (full := TauCeti.Examples.LozengeCorner.setOf_lozengeSlope_eq_one_zero)}`setOf_lozengeSlope_eq_one_zero`),
  which is a face of $`\mathcal{G}_{\mathrm{inv}}`
  ({forward (full := TauCeti.Examples.LozengeCorner.isExtreme_singleton_dirac_frozen)}`isExtreme_singleton_dirac_frozen`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.LozengeCorner

/-- The frozen tiling by lozenges of the single type $`k + 1`: all edges of direction {lean}`k`. -/
abbrev frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

/-- The mixture $`(\delta_{M_1} + \delta_{M_2}) / 2` has slope $`(1/2, 1/2)`, which is not a corner.
-/
theorem lozengeSlope_half_dirac_frozen_add :
    lozengeSlope ((2 : ℝ≥0)⁻¹ • Measure.dirac (frozen 0) + (2 : ℝ≥0)⁻¹ • Measure.dirac (frozen 1)) =
      (1 / 2, 1 / 2) ∧ (1 / 2, 1 / 2) ∉ ({(1, 0), (0, 1), (0, 0)} : Set (ℝ × ℝ)) := by
  refine ⟨?_, by norm_num⟩
  rw [lozengeSlope_add_smul, Prod.ext_iff]
  simp

/-- The step sequence $`1_{[0,\infty)}`. -/
def step (x : ℤ) : Bool :=
  decide (0 ≤ x)

/-- The point mass at $`M_{1_{[0,\infty)}}` contains the edge $`\langle0, 0\rangle` almost surely.
-/
theorem measure_setOf_apply_zero_eq_one_dirac_step :
    Measure.dirac (rowTiling step) {ω | ω ⟨0, 0⟩ = true} = 1 := by
  rw [Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)]
  simp [step]

/-- The point mass at $`M_{1_{[0,\infty)}}` is not $`\delta_{M_1}`: the edge
$`\langle(-1, 0), 0\rangle` is absent from $`M_{1_{[0,\infty)}}`. Its density of the edge
$`\langle0, 0\rangle` is one, so the invariance in {name}`TauCeti.lozengeEdgeDensity_eq_one_iff`
cannot be dropped. -/
theorem dirac_rowTiling_step_ne_dirac_frozen_zero :
    Measure.dirac (rowTiling step) ≠ Measure.dirac (frozen 0) := by
  intro h
  have := congrArg (fun μ : Measure (TriEdge → Bool) => μ {ω | ω ⟨(-1, 0), 0⟩ = true}) h
  simp only [Measure.dirac_apply' _ (measurableSet_setOf_apply_eq_true _)] at this
  simp [step, frozen] at this

/-- The fibre of $`\mathcal{G}_{\mathrm{inv}}` over the corner $`(1, 0)` is the single point
$`\delta_{M_1}`. -/
theorem setOf_lozengeSlope_eq_one_zero :
    {μ | μ ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = (1, 0)} = {Measure.dirac (frozen 0)} := by
  ext μ
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hμ, hs⟩
    obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
    have := hG.isProbabilityMeasure
    exact (lozengeSlope_eq_one_zero_iff hG.ae_isTiling).1 hs
  · rintro rfl
    exact ⟨dirac_decide_k_eq_mem_lozengeGibbsInvariant 0, by simp [Prod.ext_iff]⟩

/-- The single point $`\delta_{M_1}` of the fibre over $`(1, 0)` is a face of
$`\mathcal{G}_{\mathrm{inv}}`. -/
theorem isExtreme_singleton_dirac_frozen :
    IsExtreme ℝ≥0∞ lozengeGibbsInvariant {Measure.dirac (frozen 0)} :=
  isExtreme_singleton.2 (dirac_decide_k_eq_mem_extremePoints_lozengeGibbsInvariant 0)

end TauCeti.Examples.LozengeCorner
