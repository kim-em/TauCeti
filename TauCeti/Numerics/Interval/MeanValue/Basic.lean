/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Numerics.Interval.Box

import TauCeti.Analysis.Calculus.MeanValue.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# Interval mean value theorems for scalar functions

For real-valued functions on a finite coordinate space, the mean value theorem writes a difference
as a sum of derivative values times coordinate differences. On a box, the derivative values form a
point of the derivative-enclosure box.

Let $`\iota` be finite and let $`f : (\iota \to \mathbb{R}) \to \mathbb{R}` have the derivative
$`A(x)` within a convex set $`K` at every $`x \in K`. If the values $`A(x)` applied to
{name}`Pi.single` $`i` $`1` at the points $`x \in K` lie in the intervals $`D(i)`, then for
$`x, y \in K` there are $`a i \in D i` with $`f(x) - f(y) = \sum_i a_i (x_i - y_i)`. When $`f` is
differentiable at $`x` and $`A(x)` is its derivative there, $`A(x)` applied to {name}`Pi.single`
$`i` $`1` is the partial derivative $`\partial_i f(x)`. Only a derivative within $`K` is assumed, so
$`f` need not be differentiable as a map on all of $`\iota \to \mathbb{R}`: on $`K = [0, 1]`, the
absolute value has the derivative $`1` within $`K` at $`0`.

The forms for maps $`(\iota \to \mathbb{R}) \to \kappa \to \mathbb{R}`, with the coefficients in an
interval matrix, and the consequences for nonsingular interval Jacobians are in
{module -checked}`TauCeti.Numerics.Interval.MeanValue.Matrix`.

## Main results

* {forward}`Convex.exists_forall_mem_and_sub_eq_sum_mul`: the scalar mean value theorem on a convex
  set.
* {forward}`TauCeti.exists_mem_box_sub_eq_sum_mul`: its specialization to a box, with the
  coefficients in the derivative-enclosure box.

## References

* S. M. Rump, _Verification methods: rigorous results using floating-point arithmetic_,
  Acta Numerica 19 (2010), 287–449, (13.1), p. 373.
* math-convex-analysis, commit 9b561c9, file ConvexAnalysis/IntervalNewton.lean, the source's
  slope-enclosure theorem for interval matrices of a map with a derivative within a convex set,
  Apache-2.0. Its proof applies the mean value theorem to each component of a map with a derivative
  within a convex set; the scalar theorem here is that step for one component, with the coefficients
  in intervals rather than read from the rows of an interval matrix.
-/

public section

/-- *Mean value theorem on a convex set.* Let {lean}`f` have the derivative {lean}`A x` within a
convex set {lean}`K` at every $`x \in K`, with {lean}`∀ i, A x (Pi.single i 1) ∈ D i` for every
$`x \in K` and every $`i`. Then for $`x, y \in K`, $`f(x) - f(y) = \sum_i a_i (x_i - y_i)` for some
$`a` with $`a i \in D i` for every $`i`. -/
theorem Convex.exists_forall_mem_and_sub_eq_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {K : Set (ι → ℝ)}
    {D : ι → NonemptyInterval ℝ} (hK : Convex ℝ K) (hf : ∀ x ∈ K, HasFDerivWithinAt f (A x) K x)
    (hD : ∀ x ∈ K, ∀ i, A x (Pi.single i 1) ∈ D i) {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ a : ι → ℝ, (∀ i, a i ∈ D i) ∧ f x - f y = ∑ i, a i * (x i - y i) := by
  have hseg := hK.segment_subset hy hx
  obtain ⟨z, hz, h⟩ := TauCeti.exists_mem_segment_sub_eq_sum_apply_single_mul
    fun z hz ↦ (hf z (hseg hz)).mono hseg
  exact ⟨fun i ↦ A z (Pi.single i 1), hD z (hseg hz), h⟩

namespace TauCeti

/-- *Mean value theorem on a box.* Let {lean}`f` have the derivative {lean}`A x` within the box
{lean}`X` at every point {lean}`x` of the box, with {lean}`∀ i, A x (Pi.single i 1) ∈ D i` for every
such {lean}`x` and every $`i`. Then for $`x, y` in the box, $`f(x) - f(y) = \sum_i a_i (x_i - y_i)`
for some $`a` in the box {lean}`D`. -/
theorem exists_mem_box_sub_eq_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {X D : ι → NonemptyInterval ℝ}
    (hf : ∀ x ∈ box X, HasFDerivWithinAt f (A x) (box X) x)
    (hD : ∀ x ∈ box X, ∀ i, A x (Pi.single i 1) ∈ D i) {x y : ι → ℝ}
    (hx : x ∈ box X) (hy : y ∈ box X) :
    ∃ a ∈ box D, f x - f y = ∑ i, a i * (x i - y i) := by
  obtain ⟨a, ha, hfa⟩ := (convex_box X).exists_forall_mem_and_sub_eq_sum_mul hf hD hx hy
  exact ⟨a, mem_box.mpr ha, hfa⟩

end TauCeti
