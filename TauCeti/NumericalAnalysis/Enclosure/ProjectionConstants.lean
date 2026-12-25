/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Fourier.Wirtinger
public import TauCeti.NumericalAnalysis.Galerkin.AubinNitsche
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Constructive projection error constants

Computer-assisted existence proofs for boundary value problems need explicit constants in the
error bounds of the projection onto a finite-dimensional subspace. This file brings together the
abstract duality bound and the constant $`h / \pi` of piecewise linear interpolation on a uniform
partition of an interval.

*Constructive Aubin–Nitsche bounds.* Let $`J : X \to Y` be a continuous linear map of real inner
product spaces and $`A : D \to Y` a map of a subspace $`D` of $`X` onto $`Y` with
$`\langle u, v\rangle = \langle A u, J v\rangle` for $`u \in D` and $`v \in X`. If the orthogonal
projection $`P` onto a subspace of $`X` satisfies $`\|v - P v\| \le C \|A v\|` on $`D` for some
$`C \ge 0`, then $`\|J (v - P v)\| \le C \|v - P v\|` on $`X` and $`\|J (v - P v)\| \le C^2 \|A v\|`
on $`D`. This is the abstract Aubin–Nitsche lemma for the inner product of $`X` as the bilinear
form: the dual problem with data $`g` is solved by the $`z \in D` with $`A z = g`.

*Wirtinger's inequality with zero end values.* A function that vanishes at both ends of
$`[a, b]` and is of class $`C^1` satisfies $`\int e^2 \le ((b - a) / \pi)^2 \int e'^2`.

*The constant $`h / \pi`.* For $`u` of class $`C^2` on $`[a, b]` and the piecewise linear
interpolant $`I_h u` at the nodes of the uniform partition into $`N > 0` cells, of width
$`h = (b - a) / N`, the derivative of the error satisfies $`\|(u - I_h u)'\| \le (h / \pi) \|u''\|`
in $`L^2(a, b)`. On a cell the derivative of the interpolant is the slope of $`u` between the two
nodes, so the left side is written as a sum of integrals over the cells. On each cell the error $`e`
vanishes at both ends, $`\int e'^2 = -\int e u''` by integration by parts, and Wirtinger's
inequality bounds $`\int e^2`. For $`N = 0`, the summed bounds reduce to a trivial empty-sum
inequality.

## Main definitions

* {forward_lean}`TauCeti.uniformNode a b N k`: the node $`a + k(b - a) / N` of the uniform
  partition.

## Main results

* {name}`ContinuousLinearMap.norm_map_sub_starProjection_le`,
  {name}`ContinuousLinearMap.norm_map_sub_starProjection_le_sq_mul`: the constructive
  Aubin–Nitsche bounds.
* {name}`TauCeti.integral_sq_le_of_eq_zero_of_hasDerivAt`,
  {name}`TauCeti.integral_sq_le_of_eq_zero`: Wirtinger's inequality with the constant
  $`(b - a) / \pi` for functions vanishing at both ends.
* {name}`TauCeti.integral_sq_le_of_hasDerivWithinAt_of_eq_zero`:
  $`\int e'^2 \le ((d - c) / \pi)^2 \int e''^2` for $`e` vanishing at both ends of $`[c, d]`.
* {forward}`TauCeti.integral_sq_sub_slope_le_of_hasDerivWithinAt`: on one interval, the derivative
  minus the slope of the chord is bounded in $`L^2` by $`(d - c) / \pi` times the second derivative.
* {forward}`TauCeti.sum_integral_sq_sub_slope_le_of_hasDerivWithinAt`,
  {forward}`TauCeti.sum_integral_sq_deriv_sub_slope_le`: the constant $`h / \pi` for piecewise
  linear interpolation on a uniform partition.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53,
  Springer, 2019: (1.11), p. 5; (1.15), p. 6; Lemma 1.1, p. 7; Theorem 1.5, pp. 15–16.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Real

namespace TauCeti

section Interpolation

/-- The node $`a + k(b - a)/N` of the uniform partition of $`[a, b]` into {lean}`N` cells. -/
noncomputable def uniformNode (a b : ℝ) (N k : ℕ) : ℝ := a + k * ((b - a) / N)

variable {a b : ℝ} {N k : ℕ}

/-- The node of index {lean}`k` is $`a + k(b - a) / N`. -/
theorem uniformNode_def (a b : ℝ) (N k : ℕ) : uniformNode a b N k = a + k * ((b - a) / N) :=
  (rfl)

/-- The node of index $`0` is the left end. -/
@[simp]
theorem uniformNode_zero (a b : ℝ) (N : ℕ) : uniformNode a b N 0 = a := by
  simp [uniformNode_def]

/-- The node of index {lean}`N` is the right end. -/
@[simp]
theorem uniformNode_self (a b : ℝ) (hN : N ≠ 0) : uniformNode a b N N = b := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [uniformNode_def, mul_div_cancel₀ _ hN', add_sub_cancel]

/-- Consecutive nodes differ by the cell width $`(b - a) / N`. -/
theorem uniformNode_succ (a b : ℝ) (N k : ℕ) :
    uniformNode a b N (k + 1) = uniformNode a b N k + (b - a) / N := by
  simp only [uniformNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Every cell of the uniform partition has width $`(b - a) / N`. -/
@[simp]
theorem uniformNode_succ_sub (a b : ℝ) (N k : ℕ) :
    uniformNode a b N (k + 1) - uniformNode a b N k = (b - a) / N := by
  rw [uniformNode_succ, add_sub_cancel_left]

/-- The nodes of the uniform partition of $`[a, b]` with $`a \le b` increase with the index. -/
theorem uniformNode_monotone (hab : a ≤ b) (N : ℕ) : Monotone (uniformNode a b N) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [uniformNode_succ]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hab) N.cast_nonneg)

/-- No node of the uniform partition of $`[a, b]` lies to the left of {lean}`a`. -/
theorem le_uniformNode (hab : a ≤ b) (N k : ℕ) : a ≤ uniformNode a b N k :=
  (uniformNode_zero a b N).symm.trans_le (uniformNode_monotone hab N k.zero_le)

/-- The nodes of index at most {lean}`N` of the uniform partition of $`[a, b]` lie in $`[a, b]`. -/
theorem uniformNode_le (hab : a ≤ b) (hk : k ≤ N) : uniformNode a b N k ≤ b := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [uniformNode_def] using hab
  · exact (uniformNode_monotone hab N hk).trans_eq (uniformNode_self a b hN.ne')

/-- *The interpolation error of the derivative on one cell.* Let {lean}`u` have derivative
{lean}`u'` and {lean}`u'` derivative {lean}`u''` on $`[c, d]`, with {lean}`u''` square integrable.
Then the derivative minus the slope of the chord of {lean}`u` over $`[c, d]`, which is the
derivative of {lean}`u` minus its linear interpolant at {lean}`c` and {lean}`d`, satisfies
$`\int (u' - \operatorname{slope})^2 \le ((d - c) / \pi)^2 \int u''^2`. -/
theorem integral_sq_sub_slope_le_of_hasDerivWithinAt {c d : ℝ} (hcd : c ≤ d) {u u' u'' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc c d, HasDerivWithinAt u (u' x) (Icc c d) x)
    (hd' : ∀ x ∈ Icc c d, HasDerivWithinAt u' (u'' x) (Icc c d) x)
    (hu'' : MemLp u'' 2 (volume.restrict (Ioc c d))) :
    ∫ x in c..d, (u' x - (u d - u c) / (d - c)) ^ 2 ≤
      ((d - c) / π) ^ 2 * ∫ x in c..d, u'' x ^ 2 := by
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  -- The error `e x = u x - u c - s (x - c)` of linear interpolation vanishes at both ends.
  refine integral_sq_le_of_hasDerivWithinAt_of_eq_zero hcd.le
    (e := fun x ↦ u x - u c - (u d - u c) / (d - c) * (x - c)) (fun x hx ↦ ?_)
    (fun x hx ↦ (hd' x hx).sub_const _) hu'' (by simp) ?_
  · simpa only [mul_one] using ((hd x hx).sub_const (u c)).fun_sub
      ((((hasDerivAt_id' x).hasDerivWithinAt).sub_const c).const_mul ((u d - u c) / (d - c)))
  · rw [div_mul_cancel₀ _ (sub_pos.2 hcd).ne', sub_self]

/-- *The constant $`h / \pi` for piecewise linear interpolation*, for a function {lean}`u` with
derivative {lean}`u'` and second derivative {lean}`u''` on $`[a, b]`, with {lean}`u''` square
integrable: with $`h = (b - a) / N`, the derivative of $`u - I_h u` is bounded in $`L^2(a, b)` by
$`(h / \pi) \|u''\|`, written cell by cell for $`N > 0`. For $`N = 0`, this is a trivial empty-sum
inequality. -/
theorem sum_integral_sq_sub_slope_le_of_hasDerivWithinAt (hab : a ≤ b) (N : ℕ)
    {u u' u'' : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hd' : ∀ x ∈ Icc a b, HasDerivWithinAt u' (u'' x) (Icc a b) x)
    (hu'' : MemLp u'' 2 (volume.restrict (Ioc a b))) :
    ∑ k ∈ Finset.range N, ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        (u' x - (u (uniformNode a b N (k + 1)) - u (uniformNode a b N k)) /
          ((b - a) / N)) ^ 2 ≤
      ((b - a) / N / π) ^ 2 * ∫ x in a..b, u'' x ^ 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hcell : ∀ k ∈ Finset.range N,
      ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        (u' x - (u (uniformNode a b N (k + 1)) - u (uniformNode a b N k)) /
          ((b - a) / N)) ^ 2 ≤
      ((b - a) / N / π) ^ 2 * ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        u'' x ^ 2 := fun k hk ↦ by
    have hk' : k + 1 ≤ N := Finset.mem_range.1 hk
    have hIcc : Icc (uniformNode a b N k) (uniformNode a b N (k + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (le_uniformNode hab N k) (uniformNode_le hab hk')
    have h := integral_sq_sub_slope_le_of_hasDerivWithinAt (uniformNode_monotone hab N k.le_succ)
      (fun x hx ↦ (hd x (hIcc hx)).mono hIcc) (fun x hx ↦ (hd' x (hIcc hx)).mono hIcc)
      (hu''.mono_measure (Measure.restrict_mono
        (Ioc_subset_Ioc (le_uniformNode hab N k) (uniformNode_le hab hk')) le_rfl))
    rwa [uniformNode_succ_sub] at h
  refine (Finset.sum_le_sum hcell).trans_eq ?_
  rw [← Finset.mul_sum, sum_integral_adjacent_intervals fun k hk ↦ ?_, uniformNode_zero,
    uniformNode_self a b hN.ne']
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hu''.integrable_sq).mono_set
    (by
      rw [uIcc_of_le hab, uIcc_of_le (uniformNode_monotone hab N k.le_succ)]
      exact Icc_subset_Icc (le_uniformNode hab N k) (uniformNode_le hab hk))

/-- *The constant $`h / \pi` for piecewise linear interpolation.* For {lean}`u` of class $`C^2` on
$`[a, b]` and the uniform partition with $`h = (b - a) / N`, the derivative of $`u - I_h u`
satisfies $`\|(u - I_h u)'\| \le (h / \pi) \|u''\|` in $`L^2(a, b)`, written cell by cell for
$`N > 0`. For $`N = 0`, this is a trivial empty-sum inequality. -/
theorem sum_integral_sq_deriv_sub_slope_le (hab : a ≤ b) (N : ℕ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    ∑ k ∈ Finset.range N, ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        (deriv u x - (u (uniformNode a b N (k + 1)) - u (uniformNode a b N k)) /
          ((b - a) / N)) ^ 2 ≤
      ((b - a) / N / π) ^ 2 * ∫ x in a..b, deriv (deriv u) x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [uniformNode_def]
  have hU' : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
    hu.derivWithin (uniqueDiffOn_Icc hab') (by norm_num)
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x :=
    fun x hx ↦ (hu.differentiableOn two_ne_zero x hx).hasDerivWithinAt
  have hd' : ∀ x ∈ Icc a b, HasDerivWithinAt (derivWithin u (Icc a b))
      (derivWithin (derivWithin u (Icc a b)) (Icc a b) x) (Icc a b) x :=
    fun x hx ↦ (hU'.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have h₁ : EqOn (deriv u) (derivWithin u (Icc a b)) (Ioo a b) := fun x hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have h₂ : EqOn (deriv (deriv u)) (derivWithin (derivWithin u (Icc a b)) (Icc a b))
      (Ioo a b) := fun x hx ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact (h₁.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  have h := sum_integral_sq_sub_slope_le_of_hasDerivWithinAt hab N hd hd'
    ((hU'.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl
      ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
  rw [integral_congr_Ioo_of_le hab (f := fun x ↦ deriv (deriv u) x ^ 2)
    (g := fun x ↦ derivWithin (derivWithin u (Icc a b)) (Icc a b) x ^ 2)
    fun x hx ↦ by simp only [h₂ hx]]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le h
  refine integral_congr_Ioo_of_le (uniformNode_monotone hab N k.le_succ) fun x hx ↦ ?_
  simp only [h₁ ⟨(le_uniformNode hab N k).trans_lt hx.1,
    hx.2.trans_le (uniformNode_le hab (Finset.mem_range.1 hk))⟩]

end Interpolation

end TauCeti
