/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

import TauCeti.Algebra.Order.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The metric projection onto a coordinate box

For $`a \le b` in $`\iota \to \mathbb{R}`, the coordinate box
$`\operatorname{ofLp}^{-1}(\operatorname{Icc}(a, b))` of the real Euclidean space
{forward_lean}`EuclideanSpace ℝ ι`, the points $`y` with $`a i \le y i \le b i` for every $`i`, is
nonempty, closed and convex, and the metric projection onto it clips every coordinate to its
interval:

$`\operatorname{metricProj}(\mathrm{box}, x)(i) = \min(b(i), \max(a(i), x(i)))`.

The Euclidean norm makes the squared distance a sum over the coordinates, so the nearest point
of the box is found one coordinate at a time. This identifies the projected and lazily projected
steps of online gradient descent and of follow the regularized leader on a box.

## Main results

* {forward}`TauCeti.nonempty_preimage_ofLp_Icc`, {forward}`TauCeti.isComplete_preimage_ofLp_Icc`,
  {forward}`TauCeti.convex_preimage_ofLp_Icc`: the coordinate box is nonempty, complete and convex.
* {forward}`TauCeti.metricProj_preimage_ofLp_Icc`: the metric projection onto a coordinate box is
  coordinatewise clipping.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} {a b : ι → ℝ}

/-- For $`a \le b`, the coordinate box {lean}`WithLp.ofLp ⁻¹' Set.Icc a b` of
{lean}`EuclideanSpace ℝ ι` is nonempty: it contains {lean}`a`. -/
theorem nonempty_preimage_ofLp_Icc (hab : a ≤ b) :
    (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨WithLp.toLp 2 a, left_mem_Icc.2 hab⟩

/-- The coordinate box {lean}`WithLp.ofLp ⁻¹' Set.Icc a b` of {lean}`EuclideanSpace ℝ ι` is
complete. -/
theorem isComplete_preimage_ofLp_Icc (a b : ι → ℝ) :
    IsComplete (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)) :=
  (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).isComplete

/-- The coordinate box {lean}`WithLp.ofLp ⁻¹' Set.Icc a b` of {lean}`EuclideanSpace ℝ ι` is convex.
-/
theorem convex_preimage_ofLp_Icc (a b : ι → ℝ) :
    Convex ℝ (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)) :=
  (convex_Icc a b).linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

variable [Fintype ι]

/-- *The metric projection onto a coordinate box.* For $`a \le b`, the metric projection of
{lean}`x` onto the box {lean}`WithLp.ofLp ⁻¹' Set.Icc a b` of {lean}`EuclideanSpace ℝ ι`, the points
whose coordinates satisfy $`a i \le y i \le b i`, clips each coordinate $`x(i)` to $`[a(i), b(i)]`.
-/
theorem metricProj_preimage_ofLp_Icc (hab : a ≤ b) (x : EuclideanSpace ℝ ι) :
    metricProj (WithLp.ofLp ⁻¹' Icc a b) x = WithLp.toLp 2 fun i ↦ min (b i) (max (a i) (x i)) := by
  rw [metricProj_eq_iff (nonempty_preimage_ofLp_Icc hab) (isComplete_preimage_ofLp_Icc a b)
    (convex_preimage_ofLp_Icc a b)]
  refine ⟨⟨fun i ↦ le_min (hab i) (le_max_left _ _), fun i ↦ min_le_left _ _⟩, fun z hz ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
    sub_min_max_mul_sub_min_max_nonpos (hz.1 i) (hz.2 i) (x i)

end TauCeti
