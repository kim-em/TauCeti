/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.TopologicalEntropy.Semiconj
public import Mathlib.Topology.UniformSpace.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological pressure under factors and conjugacies

Let $`h : X \to Y` semiconjugate $`T : X \to X` to $`S : Y \to Y`, that is $`h \circ T = S \circ h`.
If $`h` is surjective, every $`(U, n)`-dynamical net of $`S` lifts, through a right inverse of $`h`,
to a dynamical net of $`T` for the pulled-back entourage {forward_lean}`Prod.map h h ⁻¹' U`
({name}`Dynamics.IsDynNetIn.image_of_semiconj`), with the same weights
$`\exp(\operatorname{birkhoffSum}(S, \psi, n, y)) = \exp(\operatorname{birkhoffSum}(T, \psi \circ h, n, x))`
(Mathlib's {name}`Function.Semiconj.birkhoffSum_comp`). Hence the pressure of a factor is at most
the pressure of the lifted potential, $`P(S, \psi) \le P(T, \psi \circ h)`, when $`h` is uniformly
continuous and surjective, and pressure is invariant under uniform conjugacy:
$`P(S, \psi) = P(T, \psi \circ e)` for $`e`, a {name}`UniformEquiv` from $`X` to $`Y`, conjugating
$`T` to $`S`.

## Main results

* {forward}`TauCeti.pressureNetSum_le_of_semiconj`: comparison of pressure sums.
* {forward}`TauCeti.topologicalPressure_le_of_semiconj`: $`P(S, \psi) \le P(T, \psi \circ h)` for a
  uniformly continuous surjective semiconjugacy $`h`.
* {forward}`TauCeti.topologicalPressure_of_semiconj_uniformEquiv`:
  $`P(S, \psi) = P(T, \psi \circ e)` for a uniform conjugacy $`e`.

## References

* Peter Walters, _An Introduction to Ergodic Theory_, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 9 (properties of topological pressure).
-/

public section

namespace TauCeti

open Dynamics Set Function
open scoped Uniformity

variable {X Y : Type*} {T : X → X} {S : Y → Y} {h : X → Y}

/-- If a surjective map {lean}`h` semiconjugates {lean}`T` to {lean}`S`, the pressure sums of
{lean}`S` and {lean}`ψ` at {lean}`U` are at most those of {lean}`T` and $`\psi \circ h` at the
pulled-back entourage {lean}`Prod.map h h ⁻¹' U`. -/
theorem pressureNetSum_le_of_semiconj (hsc : Semiconj h T S) (hs : Surjective h) (ψ : Y → ℝ)
    (U : SetRel Y Y) (n : ℕ) :
    pressureNetSum S ψ U n ≤ pressureNetSum T (ψ ∘ h) (Prod.map h h ⁻¹' U) n := by
  classical
  rw [pressureNetSum_le_iff]
  intro s hs_net
  -- A right inverse of `h` lifts each net of `S` to a net of `T` with the same weights.
  have hhg : RightInverse (surjInv hs) h := rightInverse_surjInv hs
  have hnet := hs_net.image_of_semiconj hsc hhg
  rw [preimage_univ, ← Finset.coe_image] at hnet
  refine le_trans (le_of_eq ?_) hnet.sum_le_pressureNetSum
  rw [Finset.sum_image fun _ _ _ _ h' ↦ hhg.injective h']
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hsc.birkhoffSum_comp, hhg y]

variable [UniformSpace X] [UniformSpace Y]

/-- *Pressure of a factor.* If a uniformly continuous surjection {lean}`h` semiconjugates {lean}`T`
to {lean}`S`, then $`P(S, \psi) \le P(T, \psi \circ h)`. -/
theorem topologicalPressure_le_of_semiconj (hsc : Semiconj h T S) (hs : Surjective h)
    (hh : UniformContinuous h) (ψ : Y → ℝ) :
    topologicalPressure S ψ ≤ topologicalPressure T (ψ ∘ h) := by
  rw [topologicalPressure_le_iff]
  intro U hU
  refine le_trans ?_ (netPressureEntourage_le_topologicalPressure (hh hU))
  rw [netPressureEntourage_def, netPressureEntourage_def]
  exact ExpGrowth.expGrowthSup_monotone fun n ↦ pressureNetSum_le_of_semiconj hsc hs ψ U n

/-- *Conjugacy invariance of pressure.* If a uniform isomorphism {lean}`e : X ≃ᵤ Y` conjugates
{lean}`T` to {lean}`S`, then $`P(S, \psi) = P(T, \psi \circ e)`. -/
theorem topologicalPressure_of_semiconj_uniformEquiv (e : X ≃ᵤ Y) (hsc : Semiconj e T S)
    (ψ : Y → ℝ) : topologicalPressure S ψ = topologicalPressure T (ψ ∘ e) := by
  refine le_antisymm (topologicalPressure_le_of_semiconj hsc e.surjective e.uniformContinuous ψ)
    ?_
  have := topologicalPressure_le_of_semiconj (hsc.inverse_left e.symm_apply_apply
    e.apply_symm_apply) e.symm.surjective e.symm.uniformContinuous (ψ ∘ e)
  rwa [comp_assoc, e.self_comp_symm, comp_id] at this

end TauCeti
