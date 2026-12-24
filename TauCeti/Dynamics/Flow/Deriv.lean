/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Calculus.Deriv.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives along the trajectories of a flow

Let $`\phi` be a flow of $`\mathbb{R}` on a topological space $`\alpha`. A _derivative of
$`g : \alpha \to F` along the flow_ at $`y` is the derivative at time $`0` of
$`t \mapsto g(\phi(t, y))`; for the flow of a vector field $`V` on a manifold and a differentiable
function $`g` it is $`\operatorname{dg}(V)`. Such derivatives can be read at every point of a
trajectory: the derivative of $`s \mapsto g(\phi(s, x))` at time $`t` is the derivative along the
flow at $`\phi t x` ({forward}`Flow.hasDerivAt_apply_flow_iff`), since the trajectory of $`\phi t x`
is the trajectory of $`x` shifted in time by $`t`.

## Main results

* {forward}`Flow.hasDerivAt_apply_flow_iff`: derivatives along a trajectory at any time.
-/

public section

namespace Flow

variable {α : Type*} [TopologicalSpace α] {ϕ : Flow ℝ α} {x : α}

/-- *Derivatives along a trajectory.* The derivative of $`s \mapsto g(\phi(s, x))` at time {lean}`t`
is the derivative at time $`0` of the same function along the trajectory of {lean}`ϕ t x`. -/
theorem hasDerivAt_apply_flow_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : α → F} {g' : F} {t : ℝ} :
    HasDerivAt (fun s ↦ g (ϕ s x)) g' t ↔ HasDerivAt (fun s ↦ g (ϕ s (ϕ t x))) g' 0 := by
  have hshift : (fun s ↦ g (ϕ s (ϕ t x))) = fun s ↦ g (ϕ (s + t) x) := by
    funext s
    rw [ϕ.map_add]
  rw [hshift]
  refine ⟨fun h ↦ HasDerivAt.comp_add_const 0 t (by rwa [zero_add]), fun h ↦ ?_⟩
  refine (HasDerivAt.comp_sub_const t t (by rwa [sub_self])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [sub_add_cancel]

end Flow
