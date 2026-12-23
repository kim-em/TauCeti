/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complete orbits of autonomous ODEs

{forward}`TauCeti.completeOrbitSet` uses {name}`IsIntegralCurve` to select the points of a set that
lie on a complete trajectory contained in that set. {forward}`TauCeti.mem_completeOrbitSet_iff`
characterizes membership; {forward}`TauCeti.completeOrbitSet_subset` and
{forward}`TauCeti.completeOrbitSet_monotone` give containment and monotonicity.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- {lean}`completeOrbitSet f S` consists of the points reached at time zero by integral curves of
the autonomous field {lean}`f` defined for all real times and staying in {lean}`S` at every time. -/
def completeOrbitSet (f : E → E) (S : Set E) : Set E :=
  {x | ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ ↦ f) ∧ ∀ t, γ t ∈ S}

/-- Membership in {lean}`completeOrbitSet f S` is witnessed by a complete integral curve
through {lean}`x` at time zero with all values in {lean}`S`. -/
@[simp]
theorem mem_completeOrbitSet_iff {f : E → E} {S : Set E} {x : E} :
    x ∈ completeOrbitSet f S ↔
      ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurve γ (fun _ ↦ f) ∧ ∀ t, γ t ∈ S :=
  Iff.rfl

/-- Every point of {lean}`completeOrbitSet f S` belongs to {lean}`S`. -/
theorem completeOrbitSet_subset (f : E → E) (S : Set E) : completeOrbitSet f S ⊆ S := by
  intro x hx
  obtain ⟨γ, rfl, _, hS⟩ := mem_completeOrbitSet_iff.mp hx
  exact hS 0

/-- Enlarging $`S` preserves membership in {lean}`completeOrbitSet f` applied to $`S`. -/
theorem completeOrbitSet_monotone (f : E → E) : Monotone (completeOrbitSet f) := by
  intro S T hST x hx
  obtain ⟨γ, h₀, hγ, hS⟩ := mem_completeOrbitSet_iff.mp hx
  have hT : ∀ t, γ t ∈ T := fun t ↦ hST (hS t)
  exact mem_completeOrbitSet_iff.mpr ⟨γ, h₀, hγ, hT⟩

end TauCeti
