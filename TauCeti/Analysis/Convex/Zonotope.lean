/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean width of segments and zonotopes

Let $`E` be a real inner product space of finite dimension $`d`, and let $`m_d` =
{name}`TauCeti.Probability.sphereAbsMean` $`d` be the average of $`|\langle e, u\rangle|` over the
unit sphere for a unit vector $`e`. The width of the segment $`[x, y]` in the direction $`u` is
$`|\langle x - y, u\rangle|` ({name}`Set.widthFunction_segment`), so its mean width is
$`m_d \|x - y\|` ({forward}`Set.meanWidth_segment`). A Minkowski sum $`\sum_{i \in s} [x(i), y(i)]`
of segments over a finite index set $`s` is a Minkowski sum of nonempty bounded sets, so its mean
width is the sum $`m_d \sum_{i \in s} \|x(i) - y(i)\|` of the mean widths of its segments
({forward}`Set.meanWidth_sum_segment`). For the zonotope $`\sum_{i \in s} [-w(i), w(i)]` this is
$`2 m_d \sum_{i \in s} \|w(i)\|` ({forward}`Set.meanWidth_sum_segment_neg`).

For example, the cube $`[-1, 1]^d`, the zonotope of an orthonormal basis, has mean width $`2 d m_d`.

## Main statements

* {forward}`Set.meanWidth_segment`: $`\operatorname{meanWidth}([x, y]) = m_d \|x - y\|`.
* {forward}`Set.meanWidth_sum_segment`:
  $`\operatorname{meanWidth}\left(\sum_{i \in s} [x(i), y(i)]\right) = m_d \sum_{i \in s} \|x(i) - y(i)\|`.
* {forward}`Set.meanWidth_sum_segment_neg`:
  $`\operatorname{meanWidth}\left(\sum_{i \in s} [-w(i), w(i)]\right) = 2 m_d \sum_{i \in s} \|w(i)\|`.

-/

public section

noncomputable section

open Bornology Module TauCeti.Probability
open scoped Pointwise

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean width of the segment $`[x, y]` is $`m_d \|x - y\|`, where
$`d = \operatorname{finrank}(\mathbb{R}, E)` and $`m_d = \operatorname{sphereAbsMean}(d)`. -/
@[simp] theorem meanWidth_segment (x y : E) :
    meanWidth (segment ℝ x y) = sphereAbsMean (finrank ℝ E) * ‖x - y‖ := by
  simp only [meanWidth_def, widthFunction_segment, integral_abs_inner_uniformSphereMeasure]

/-- *Mean width of a Minkowski sum of segments.* The Minkowski sum of the segments $`[x(i), y(i)]`
over a finite index set {lean}`s` has mean width $`m_d \sum_{i \in s} \|x(i) - y(i)\|`, where
$`d = \operatorname{finrank}(\mathbb{R}, E)` and $`m_d = \operatorname{sphereAbsMean}(d)`. -/
theorem meanWidth_sum_segment {ι : Type*} (s : Finset ι) (x y : ι → E) :
    meanWidth (∑ i ∈ s, segment ℝ (x i) (y i)) =
      sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, ‖x i - y i‖ := by
  have hb (i : ι) : IsBounded (segment ℝ (x i) (y i)) :=
    Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)
  rw [meanWidth_sum s (fun i _ ↦ ⟨x i, left_mem_segment ℝ _ _⟩) (fun i _ ↦ hb i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ meanWidth_segment _ _

/-- *Mean width of a zonotope.* The Minkowski sum of the segments $`[-w(i), w(i)]` over a finite
index set {lean}`s` has mean width $`2 m_d \sum_{i \in s} \|w(i)\|`, where
$`d = \operatorname{finrank}(\mathbb{R}, E)` and $`m_d = \operatorname{sphereAbsMean}(d)`. -/
theorem meanWidth_sum_segment_neg {ι : Type*} (s : Finset ι) (w : ι → E) :
    meanWidth (∑ i ∈ s, segment ℝ (-w i) (w i)) =
      2 * sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, ‖w i‖ := by
  have hnorm (i : ι) : ‖-w i - w i‖ = 2 * ‖w i‖ := by
    rw [show -w i - w i = -((2 : ℝ) • w i) by module, norm_neg, norm_smul, Real.norm_two]
  rw [meanWidth_sum_segment, Finset.sum_congr rfl fun i _ ↦ hnorm i, ← Finset.mul_sum]
  ring

end Set
