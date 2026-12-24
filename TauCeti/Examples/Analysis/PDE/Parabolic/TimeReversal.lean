/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.LowOrder
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.SpaceIndependent
import scripts.DocRoles

set_option doc.verso true

/-!
# Time reversal of the backward heat operator on $`u = s`

On the slab $`\mathbb{R}^n \times [0, T]`, the backward operator
$`P_{\mathrm{back}} u = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u` and
the time reversal $`R(x, s) = (x, T - s)` are related by
$`P_R (u \circ R) = -(P_{\mathrm{back}} u) \circ R`, where $`P_R` is the forward operator with the
reversed coefficients
({name}`TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_timeReverseLIE`). So
$`P_{\mathrm{back}} u = g` exactly when $`P_R v = -g \circ R` for $`v = u \circ R`, and the
terminal-value problem for $`P_{\mathrm{back}}` is the Cauchy problem for $`P_R`.

This file checks the identity on the simplest explicit map, with $`a = I`, $`b = 0` and $`c = 0`,
for which $`P_{\mathrm{back}} = \partial_t + \Delta`, and its reversed coefficients are the same
constants, so $`P_R = \partial_t - \Delta`
({forward}`TauCeti.Examples.ParabolicTimeReversal.exists_euclideanBackwardParabolicOperatorL_eq_const`).
For $`u(x, s) = s` one has $`P_{\mathrm{back}} u = u_t + \Delta u = 1`, while $`v = u \circ R` is
$`v(x, s) = T - s` and $`P_R v = v_t - \Delta v = -1`, which is $`-(1 \circ R)`: the sign of the
time derivative changes and the spatial part does not.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4
  (backward problems by time reversal).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicTimeReversal

open Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α T : ℝ≥0} {hT : (0 : ℝ) < T}

/-- *Time reversal on $`u = s`.* On $`\mathbb{R}^n \times [0, T]`, the map $`u(x, s) = s` of
$`C_b^{2+\alpha,1+\alpha/2}` satisfies $`P_{\mathrm{back}} u = \partial_t u + \Delta u = 1`. Its
time reversal $`v = u \circ R`, $`R(x, s) = (x, T - s)`, is $`v(x, s) = T - s`, and it satisfies
$`P v = \partial_t v - \Delta v = -1`. -/
theorem exists_euclideanBackwardParabolicOperatorL_eq_const (hα : α ≤ 1) :
    ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      (∀ p, u p = (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) ∧
      euclideanBackwardParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 u = HolderSpace.const 1 ∧
      (∀ p, timeReverseLIE T (sub_self (T : ℝ)).symm (sub_zero (T : ℝ)).symm u p =
        T - (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time) ∧
      euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0
          (timeReverseLIE T (sub_self (T : ℝ)).symm (sub_zero (T : ℝ)).symm u) =
        HolderSpace.const (-1) := by
  -- The map `u = s`, built from main's map of time alone.
  set u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT :=
    ParabolicCkHolderSpace.equivParabolicC2HolderSpace
      (ParabolicCkHolderSpace.compSlabTime (k := 2) hα (g := id) contDiff_id)
  have hu : ∀ p, u p = (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time := fun p ↦ by
    simp [u]
  -- `u` is constant in space, and its time derivative is `1`.
  have hx : ∀ p, spatialFDerivL u p = 0 := fun p ↦ by simp [u]
  have hxx : ∀ p, spatialSecondFDerivL u p = 0 := fun p ↦ by
    simp [u, LinearIsometryEquiv.map_zero]
  have ht : ∀ p, timeDerivL u p = 1 := fun p ↦ by simp [u]
  refine ⟨u, hu, HolderSpace.ext fun p ↦ ?_, fun p ↦ ?_, HolderSpace.ext fun p ↦ ?_⟩
  · simp [hx, hxx, ht, HolderSpace.zero_apply]
  · simp [hu, coe_slabTimeReverse, time_timeReverse]
  · simp [hx, hxx, ht, HolderSpace.zero_apply]

end TauCeti.Examples.ParabolicTimeReversal
