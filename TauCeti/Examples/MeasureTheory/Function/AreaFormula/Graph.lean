/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the area of graphs in every codimension

* _The diagonal plane in $`\mathbb{R}^4`._ The graph of the identity of $`\mathbb{R}^2` is the plane
  $`\{(x, x)\}` in $`\mathbb{R}^2 \times \mathbb{R}^2 = \mathbb{R}^4`. The map $`x \mapsto (x, x)`
  has $`\sqrt{d}et(I + I^* I) = \sqrt{d}et(2 I) = 2`, so it doubles areas: the graph over a
  measurable $`s` has $`H^2` measure $`2 |s|`
  ({forward (full := TauCeti.Examples.AreaFormulaGraph.euclideanHausdorffMeasure_graph_id_image)}`euclideanHausdorffMeasure_graph_id_image`).
  The codimension-one factor $`\sqrt{1 + \|A\|^2}` with the operator norm $`\|I\| = 1` would give
  $`\sqrt{2}` instead
  ({forward (full := TauCeti.Examples.AreaFormulaGraph.sqrt_one_add_norm_id_sq)}`sqrt_one_add_norm_id_sq`).
* _Lipschitz graphs over an interval._ For a Lipschitz $`\varphi : \mathbb{R} \to \mathbb{R}`, the
  graph $`x \mapsto (x, \varphi x)` over $`[a, b]` has $`H^1` measure
  $`\int_{[a, b]} \sqrt{1 + \varphi'(x)^2} \, dx`, the integral over the set $`[a, b]`
  ({forward (full := TauCeti.Examples.AreaFormulaGraph.euclideanHausdorffMeasure_graph_image_Icc)}`euclideanHausdorffMeasure_graph_image_Icc`),
  since on $`\mathbb{R}` the integrand $`\sqrt{d}et(1 + A^* A)`, the Jacobian of
  $`t \mapsto (t, A t)`, is the norm $`\sqrt{1 + (A(1))^2}` of the image of $`1`.
-/

public section

noncomputable section

namespace TauCeti.Examples.AreaFormulaGraph

open MeasureTheory Module Set

open scoped ENNReal NNReal

/-- *The diagonal plane $`\{(x, x)\}` in $`\mathbb{R}^4` doubles areas*: for measurable
$`s \subseteq \mathbb{R}^2`, the graph of the identity over {lean}`s` has two-dimensional Hausdorff
measure $`2 |s|`. -/
theorem euclideanHausdorffMeasure_graph_id_image {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) :
    μHE[2] ((fun x ↦ WithLp.toLp 2 (x, x)) '' s) = 2 * volume s := by
  have h := LipschitzWith.id.euclideanHausdorffMeasure_graph_image (φ := id) hs
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans ?_
  rw [show (2 : ℝ≥0∞) * volume s = ∫⁻ _ in s, 2 by simp]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  rw [fderiv_id, ← ContinuousLinearMap.normDet_graphL,
    ContinuousLinearMap.normDet_graphL_id_of_finrank_eq_two finrank_euclideanSpace_fin]
  simp

/-- The codimension-one factor $`\sqrt{1 + \|A\|^2}` with the operator norm gives $`\sqrt{2}` for
the identity of $`\mathbb{R}^2`, not the area factor $`2`. -/
theorem sqrt_one_add_norm_id_sq :
    Real.sqrt (1 + ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ^ 2) = Real.sqrt 2 := by
  rw [ContinuousLinearMap.norm_id]
  norm_num

/-- *The length of a Lipschitz graph over an interval*: for a Lipschitz
$`\varphi : \mathbb{R} \to \mathbb{R}`, the graph $`x \mapsto (x, \varphi x)` over $`[a, b]` has
one-dimensional Hausdorff measure $`\int_{[a, b]} \sqrt{1 + \varphi'(x)^2} \, dx`, the integral over
the set $`[a, b]` (both sides vanish when $`b < a`). -/
theorem euclideanHausdorffMeasure_graph_image_Icc {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ)
    (a b : ℝ) :
    μHE[1] ((fun x ↦ WithLp.toLp 2 (x, φ x)) '' Icc a b) =
      ∫⁻ x in Icc a b, ENNReal.ofReal (Real.sqrt (1 + deriv φ x ^ 2)) := by
  have h := hφ.euclideanHausdorffMeasure_graph_image (measurableSet_Icc (a := a) (b := b))
  rw [finrank_self] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [← ContinuousLinearMap.normDet_graphL, LinearMap.normDet_eq_norm_apply_one,
    WithLp.prod_norm_eq_of_L2]
  simp

end TauCeti.Examples.AreaFormulaGraph
