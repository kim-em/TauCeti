/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Continuous
public import TauCeti.Topology.Order.BoundaryBlowUp
import scripts.DocRoles

set_option doc.verso true

/-!
# Central points of a barrier

A strictly convex continuous function on a set with compact closure that tends to infinity at the
boundary of the set has exactly one minimizer on the set. Applied to
$`x \mapsto t \cdot c(x) + F(x)`, for a continuous linear functional $`c` and a function $`F` on a
bounded set $`U` of a finite-dimensional space, this gives the _central points_ $`x^\star(t)` of
path-following methods; the value $`t = 0` gives the _analytic center_ of $`U`, the minimizer of
$`F`.

## Main results

* {forward}`StrictConvexOn.existsUnique_isMinOn_of_tendsto_atTop`: a strictly convex function that
  is continuous on a nonempty set $`U` with compact closure and tends to infinity along $`U` at
  every point of $`\operatorname{closure}(U) \setminus U` has a unique minimizer on $`U`.
* {forward}`StrictConvexOn.existsUnique_isMinOn_linear_add`: in a finite-dimensional real normed
  space, if $`F` is strictly convex on a bounded nonempty set $`U` and tends to infinity at the
  frontier of $`U`, then $`x \mapsto t \cdot c(x) + F(x)` has a unique minimizer on $`U`, for every
  continuous linear functional $`c` and every real $`t`.

## References

* Yu. Nesterov, _Lectures on Convex Optimization_, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018: (5.3.19)–(5.3.21), p. 379, for the central path, and
  Definition 5.3.3, p. 377, for the analytic center.
-/

public section

open Filter Set Topology

/-- A strictly convex function {lean}`g` that is continuous on a nonempty set {lean}`U` with compact
closure and tends to infinity along {lean}`U` at every point of {lean}`closure U \ U` has exactly
one minimizer on {lean}`U`. -/
theorem StrictConvexOn.existsUnique_isMinOn_of_tendsto_atTop {𝕜 E β : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β]
    [TopologicalSpace β] [ClosedIicTopology β] {g : E → β} {U : Set E}
    (hg : StrictConvexOn 𝕜 U g) (hcont : ContinuousOn g U) (hU : IsCompact (closure U))
    (hne : U.Nonempty) (hbar : ∀ y ∈ closure U \ U, Tendsto g (𝓝[U] y) atTop) :
    ∃! z, z ∈ U ∧ IsMinOn g U z := by
  obtain ⟨z, hz, hmin⟩ := hcont.exists_isMinOn_of_tendsto_atTop hU hne hbar
  exact ⟨z, ⟨hz, hmin⟩, fun w hw ↦ hg.eq_of_isMinOn hw.2 hmin hw.1 hz⟩

namespace StrictConvexOn

/-- *Central points exist.* In a finite-dimensional real normed space, let {lean}`F` be strictly
convex on a bounded nonempty set {lean}`U` and tend to infinity along {lean}`U` at every point of
the frontier of {lean}`U`. Then for every continuous linear functional {lean}`c` and every real
{lean}`t` the function $`x \mapsto t \cdot c(x) + F(x)` has exactly one minimizer on {lean}`U`. For
$`t = 0` this is the analytic center of {lean}`U` with respect to {lean}`F`. The blow-up at the
frontier makes {lean}`U` open, so that the convex function {lean}`F` is continuous on {lean}`U`. -/
theorem existsUnique_isMinOn_linear_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {U : Set E} (hF : StrictConvexOn ℝ U F)
    (hU : Bornology.IsBounded U) (hne : U.Nonempty)
    (hbar : ∀ y ∈ frontier U, Tendsto F (𝓝[U] y) atTop) (c : E →L[ℝ] ℝ) (t : ℝ) :
    ∃! z, z ∈ U ∧ IsMinOn (fun x ↦ t * c x + F x) U z := by
  have hopen : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun y hy ↦ mem_interior_iff_mem_nhds.1 (by_contra fun hint ↦ ?_)
    exact lt_irrefl _ (((hbar y ⟨subset_closure hy, hint⟩).eventually_gt_atTop
      (F y)).self_of_nhdsWithin hy)
  have hlin : Continuous fun x ↦ t * c x := continuous_const.mul c.continuous
  refine StrictConvexOn.existsUnique_isMinOn_of_tendsto_atTop (𝕜 := ℝ)
    ((((t • c).toLinearMap.convexOn hF.1).add_strictConvexOn hF).congr fun x _ ↦ by simp)
    (hlin.continuousOn.add (hF.convexOn.continuousOn hopen)) hU.isCompact_closure hne fun y hy ↦ ?_
  exact (hlin.tendsto y).mono_left nhdsWithin_le_nhds |>.add_atTop
    (hbar y ⟨hy.1, fun h ↦ hy.2 (interior_subset h)⟩)

end StrictConvexOn
