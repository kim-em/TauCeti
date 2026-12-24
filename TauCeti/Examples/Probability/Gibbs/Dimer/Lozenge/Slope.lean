/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Corner
public import TauCeti.Examples.Probability.Gibbs.Dimer.Lozenge.Frozen.Basic
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the slope of lozenge measures

* The point masses at the frozen tilings $`M_1`, $`M_2`, $`M_3` (all edges of direction $`0`, $`1`,
  $`2`) have slopes $`(1, 0)`, $`(0, 1)` and $`(0, 0)`
  ({forward (full := TauCeti.Examples.LozengeSlope.lozengeSlope_dirac_frozen_zero)}`lozengeSlope_dirac_frozen_zero`,
  {forward (full := TauCeti.Examples.LozengeSlope.lozengeSlope_dirac_frozen_one)}`lozengeSlope_dirac_frozen_one`
  and
  {forward (full := TauCeti.Examples.LozengeSlope.lozengeSlope_dirac_frozen_two)}`lozengeSlope_dirac_frozen_two`).
* The rotation $`\rho` carries $`M_1` to $`M_2`, so $`\rho_* \delta_{M_1} = \delta_{M_2}`
  ({forward (full := TauCeti.Examples.LozengeSlope.map_edgePermConfig_rot_dirac_frozen_zero)}`map_edgePermConfig_rot_dirac_frozen_zero`),
  matching the slope $`(1 - 1 - 0, 1) = (0, 1)` that
  {name}`TauCeti.lozengeSlope_map_edgePermConfig_rot` gives for the rotation of $`\delta_{M_1}`
  ({forward (full := TauCeti.Examples.LozengeSlope.lozengeSlope_map_edgePermConfig_rot_dirac_frozen_zero)}`lozengeSlope_map_edgePermConfig_rot_dirac_frozen_zero`).
* Their average $`(\delta_{M_1} + \delta_{M_2} + \delta_{M_3}) / 3` has slope $`(1/3, 1/3)`
  ({forward (full := TauCeti.Examples.LozengeSlope.lozengeSlope_frozenAverage)}`lozengeSlope_frozenAverage`).
* For $`\varepsilon` distributed as $`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}`, the row tiling
  $`M_{\varepsilon}` has law of slope $`(s, 0)`, and the face $`W(0)` lies in a lozenge of type $`3`
  with probability $`1 - s`
  ({forward (full := TauCeti.Examples.LozengeSlope.lozengeSlope_rowTilingLaw)}`lozengeSlope_rowTilingLaw`,
  {forward (full := TauCeti.Examples.LozengeSlope.measureReal_rowTilingLaw_edge_two)}`measureReal_rowTilingLaw_edge_two`).
-/

public section

noncomputable section

open MeasureTheory Set ProbabilityTheory unitInterval
open scoped NNReal

namespace TauCeti.Examples.LozengeSlope

open LozengeFrozen (frozen frozenAverage frozenAverage_def)

/-- $`\delta_{M_{k+1}}` has slope $`([k = 0], [k = 1])`. -/
theorem lozengeSlope_dirac_frozen (k : Fin 3) :
    lozengeSlope (Measure.dirac (frozen k)) =
      (if k = 0 then 1 else 0, if k = 1 then 1 else 0) := by
  unfold frozen
  fin_cases k <;> simp [Prod.ext_iff]

/-- $`\delta_{M_1}` has slope $`(1, 0)`. -/
theorem lozengeSlope_dirac_frozen_zero : lozengeSlope (Measure.dirac (frozen 0)) = (1, 0) := by
  simp [lozengeSlope_dirac_frozen]

/-- $`\delta_{M_2}` has slope $`(0, 1)`. -/
theorem lozengeSlope_dirac_frozen_one : lozengeSlope (Measure.dirac (frozen 1)) = (0, 1) := by
  simp [lozengeSlope_dirac_frozen]

/-- $`\delta_{M_3}` has slope $`(0, 0)`. -/
theorem lozengeSlope_dirac_frozen_two : lozengeSlope (Measure.dirac (frozen 2)) = (0, 0) := by
  simp [lozengeSlope_dirac_frozen]

/-- $`\rho` carries the frozen tiling by lozenges of type $`k + 1` to that of type $`k + 2`. -/
theorem edgePermConfig_rot_frozen (k : Fin 3) :
    edgePermConfig TriEdge.rot (frozen k) = frozen (k + 1) :=
  edgePermConfig_rot_decide_k_eq k

/-- $`\rho_* \delta_{M_1} = \delta_{M_2}`. -/
theorem map_edgePermConfig_rot_dirac_frozen_zero :
    (Measure.dirac (frozen 0)).map (edgePermConfig TriEdge.rot) = Measure.dirac (frozen 1) := by
  rw [Measure.map_dirac' (edgePermConfig TriEdge.rot).measurable, edgePermConfig_rot_frozen,
    zero_add]

/-- The rotation formula $`\operatorname{slope}(\rho_* \mu) = (1 - s - t, s)` at
$`\mu = \delta_{M_1}` gives $`(0, 1)`, the slope of $`\delta_{M_2}`. -/
theorem lozengeSlope_map_edgePermConfig_rot_dirac_frozen_zero :
    lozengeSlope ((Measure.dirac (frozen 0)).map (edgePermConfig TriEdge.rot)) = (0, 1) ∧
      lozengeSlope (Measure.dirac (frozen 1)) = (0, 1) := by
  refine ⟨?_, lozengeSlope_dirac_frozen_one⟩
  have h := lozengeSlope_dirac_frozen_zero
  -- `frozen 0` is the configuration `fun e => decide (e.k = 0)` of the frozen-tiling API.
  unfold frozen at h ⊢
  rw [lozengeSlope_map_edgePermConfig_rot
    (by rw [ae_dirac_eq]; exact (isFrozenTiling_decide_k_eq 0).isTiling), h]
  norm_num

/-- $`(\delta_{M_1} + \delta_{M_2} + \delta_{M_3}) / 3` has slope $`(1/3, 1/3)`. -/
theorem lozengeSlope_frozenAverage : lozengeSlope frozenAverage = (1 / 3, 1 / 3) := by
  rw [frozenAverage_def, lozengeSlope_smul, lozengeSlope_add,
    lozengeSlope_add, lozengeSlope_dirac_frozen_zero, lozengeSlope_dirac_frozen_one,
    lozengeSlope_dirac_frozen_two]
  ext <;> norm_num

/-- The law of the row tiling $`M_{\varepsilon}` for $`\varepsilon` distributed as
$`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}`.
-/
def rowTilingLaw (s : I) : Measure (TriEdge → Bool) :=
  (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).map rowTiling

/-- If membership of {lean}`e` in $`M_{\varepsilon}` is decided by $`\varepsilon 0 \in A`, the
{lean}`rowTilingLaw s`-mass of the configurations containing {lean}`e` is the Bernoulli mass of
{lean}`A`. -/
theorem measureReal_rowTilingLaw_eq (s : I) (e : TriEdge) (A : Set Bool)
    (hA : ∀ ε : ℤ → Bool, rowTiling ε e = true ↔ ε 0 ∈ A) :
    (rowTilingLaw s).real {ω | ω e = true} = (Ber(true, false, s)).real A := by
  have hpre : rowTiling ⁻¹' {ω | ω e = true} = (fun ε : ℤ → Bool => ε 0) ⁻¹' A := by
    ext ε
    exact hA ε
  have h0 := map_measureReal_apply (μ := Measure.infinitePi fun _ : ℤ => Ber(true, false, s))
    (measurable_pi_apply 0) (MeasurableSet.of_discrete (s := A))
  rw [Measure.infinitePi_map_eval] at h0
  rw [rowTilingLaw, map_measureReal_apply continuous_rowTiling.measurable
    (measurableSet_setOf_apply_eq_true e), hpre, h0]

/-- *The Bernoulli row tilings.* For $`\varepsilon` distributed as
$`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}`, the law of the row tiling $`M_{\varepsilon}` has
slope $`(s, 0)`. -/
theorem lozengeSlope_rowTilingLaw (s : I) : lozengeSlope (rowTilingLaw s) = ((s : ℝ), 0) := by
  rw [lozengeSlope_def, measureReal_rowTilingLaw_eq s _ {true} (by simp),
    measureReal_rowTilingLaw_eq s _ ∅ (by simp)]
  simp

/-- For $`\varepsilon` distributed as $`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}`, the face
$`W(0)` lies in a lozenge of type $`3`, the edge $`\langle0, 2\rangle` of the row tiling
$`M_{\varepsilon}`, with probability $`1 - s`. -/
theorem measureReal_rowTilingLaw_edge_two (s : I) :
    (rowTilingLaw s).real {ω | ω (TriFace.edge ⟨0, true⟩ 2) = true} = 1 - s := by
  rw [measureReal_rowTilingLaw_eq s _ {false} (by simp)]
  simp

end TauCeti.Examples.LozengeSlope
