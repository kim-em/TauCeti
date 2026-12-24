/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.Matrix.VectorState
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

set_option doc.verso true

/-!
# Extensions of the state of $`\mathbb{C}\cdot1` to $`M_2`

The subalgebra $`\mathbb{C}\cdot1` of a unital C⋆-algebra $`A` has the unique state
$`c\cdot1 \mapsto c`, and every state of $`A` extends it, by
{name}`TauCeti.map_algebraMap_of_mem_stateSpace`. For $`A = M_2` these examples compare two kinds of
extension:

* the vector states $`a \mapsto \langle \xi, a \xi \rangle` of unit vectors $`\xi` are pure, by
  {name}`CStarMatrix.vectorFunctional_mem_extremePoints_stateSpace`;
* the normalized trace of $`M_2`, a state by
  {name}`CStarMatrix.normalizedTraceFunctional_mem_stateSpace`, is the midpoint of the vector states
  of the two standard basis vectors, which differ, so it is not pure.

So the state of $`\mathbb{C}\cdot1` has both pure and non-pure extensions to $`M_2`.
-/

public section

noncomputable section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti.StateExtensionExamples

/-- *The normalized trace is not pure.* The state {lean}`normalizedTraceFunctional (Fin 2)` (a state
by {name}`CStarMatrix.normalizedTraceFunctional_mem_stateSpace`) is the midpoint of the vector
states of the two standard basis vectors of $`\mathbb{C}^2`, which differ, so it is not an extreme
point of the state space. -/
theorem normalizedTraceFunctional_notMem_extremePoints_stateSpace :
    normalizedTraceFunctional (Fin 2) ∉
      Set.extremePoints ℝ (stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  have he (i : Fin 2) : star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single i 1 = 1 := by simp
  intro h
  have hseg : normalizedTraceFunctional (Fin 2) ∈
      openSegment ℝ (vectorFunctional (Pi.single 0 1)) (vectorFunctional (Pi.single 1 1)) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num,
      by simp [normalizedTraceFunctional_eq_sum_smul_vectorFunctional, Fin.sum_univ_two]⟩
  have h0 := ((mem_extremePoints.1 h).2 _ (vectorFunctional_mem_stateSpace (he 0)) _
    (vectorFunctional_mem_stateSpace (he 1)) hseg).1
  have h1 := DFunLike.congr_fun h0 (ofMatrix (Matrix.single (0 : Fin 2) 0 (1 : ℂ)))
  rw [vectorFunctional_single, normalizedTraceFunctional_apply, normalizedTrace_eq_sum] at h1
  norm_num [Fin.sum_univ_two] at h1

end TauCeti.StateExtensionExamples
