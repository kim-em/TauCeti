/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SingularCartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.IntegralNullVector
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.AffineSubgraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognition of the affine simply-laced diagrams

A connected finite simple graph $`G` carries a nonzero weight $`a : V \to \mathbb{N}` with
$`\sum_{j \sim i} a(j) = 2 a(i)` at every vertex, that is a nonzero nonnegative integral null vector
of $`2I - A`, exactly when $`G` is isomorphic to the graph of a valid affine simply-laced diagram
other than {forward_lean}`Ã₁`; that diagram is then unique. The possible graphs are therefore the
cycles {forward_lean}`Ãₙ` with $`n \ge 2`, affine $`D_n` with $`n \ge 4`, and affine $`E_6`, $`E_7`
and $`E_8`.

The marks of an affine diagram are such a weight on its graph. Conversely, a nonzero null vector
prevents $`2I - A` from being positive definite, so $`G` is not a Dynkin diagram and contains a copy
of the graph of an affine diagram
({name}`SimpleGraph.Connected.exists_isContained_affineDynkinType_of_not_exists_dynkinType_iso`).
Since the marks of that diagram are a positive additive function, the proper-extension obstruction
{name}`SimpleGraph.Copy.exists_iso_of_sum_le_two_mul` forces the copy to be all of $`G`. The diagram
is unique by {name}`TauCeti.AffineDynkinType.eq_of_graph_iso`: the graphs of distinct valid diagrams
are already told apart by their numbers of nodes, of leaves and of trivalent nodes.

Away from {forward_lean}`Ã₁` this is Kac's characterisation of the connected affine diagrams by a
positive null vector, read on simple graphs; the double edge of {forward_lean}`Ã₁` is not a
simple-graph edge, so {forward_lean}`Ã₁` is not recognised here.

## Main results

* {forward}`SimpleGraph.Connected.exists_sum_eq_two_mul_iff_existsUnique_affineDynkinType_iso`: *the
  recognition theorem*.
* {forward}`SimpleGraph.Connected.posSemidef_and_det_eq_zero_iff_existsUnique_affineDynkinType_iso`:
  its semidefinite form, where the weight is replaced by the condition that $`2I - A` is positive
  semidefinite and singular
  ({name}`SimpleGraph.Preconnected.exists_sum_eq_two_mul_iff_posSemidef_and_det_eq_zero`).

## References

* V. G. Kac, _Infinite dimensional Lie algebras_, 3rd ed., Chapter 4, Theorem 4.3 and Table Aff 1.
* P. Etingof et al., _Introduction to representation theory_, Problem 5.3, for the semidefinite
  form of the classification.
-/

public section

namespace SimpleGraph

open Finset Matrix TauCeti

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- *Recognition of the affine simply-laced diagrams.* A connected finite simple graph carries a
nonzero weight $`a : V \to \mathbb{N}` with $`\sum_{j \sim i} a(j) = 2 a(i)` at every vertex exactly
when it is isomorphic to the graph of a unique valid affine simply-laced diagram other than
{forward_lean}`Ã₁`: a cycle {forward_lean}`Ãₙ` with $`n \ge 2`, affine $`D_n` with $`n \ge 4`, or
affine $`E_6`, $`E_7` or $`E_8`. -/
theorem Connected.exists_sum_eq_two_mul_iff_existsUnique_affineDynkinType_iso
    (hG : G.Connected) :
    (∃ a : V → ℕ, a ≠ 0 ∧ ∀ i, ∑ j ∈ G.neighborFinset i, a j = 2 * a i) ↔
      ∃! t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ Nonempty (G ≃g t.graph) := by
  classical
  constructor
  · rintro ⟨a, ha, hsum⟩
    -- A nonzero null vector of `2I - A` rules out positive definiteness, so `G` is not a Dynkin
    -- diagram and contains the graph of an affine diagram.
    have hD : ¬ ∃ t : DynkinType, t.Valid ∧ Nonempty (G ≃g diagramGraph t.cartanMatrix) := by
      rw [← exists_valid_isSimplyLaced_dynkinType_iso_iff, ← posDef_graphCartanMatrix_iff hG]
      intro hpos
      have hx : (fun i ↦ (a i : ℚ)) ≠ 0 := fun h ↦ ha (funext fun i ↦ by simpa using congrFun h i)
      have hnull : G.graphCartanMatrix ℚ *ᵥ (fun i ↦ (a i : ℚ)) = 0 :=
        graphCartanMatrix_mulVec_eq_zero G fun i ↦ by exact_mod_cast hsum i
      simpa [hnull] using hpos.dotProduct_mulVec_pos hx
    obtain ⟨t, ht, hg, ⟨f⟩⟩ :=
      hG.exists_isContained_affineDynkinType_of_not_exists_dynkinType_iso hD
    -- The marks are a positive additive function on that graph, so the copy is all of `G`.
    obtain ⟨e, -⟩ := f.exists_iso_of_sum_le_two_mul hG.preconnected AffineDynkinType.marks_pos
      (fun i ↦ (AffineDynkinType.sum_marks_neighborFinset_eq_two_mul ht hg i).ge)
      (a := fun i ↦ (a i : ℤ))
      (fun i ↦ by simp)
      (fun h ↦ ha (funext fun i ↦ by simpa using congrFun h i))
      (fun i ↦ by exact_mod_cast (hsum i).le)
    exact ⟨t, ⟨ht, hg, ⟨e.symm⟩⟩, fun t' ⟨ht', _, ⟨e'⟩⟩ ↦
      AffineDynkinType.eq_of_graph_iso ht' ht (e'.symm.trans e.symm)⟩
  · rintro ⟨t, ⟨ht, hg, ⟨e⟩⟩, -⟩
    -- The marks, transported along the isomorphism.
    refine ⟨fun v ↦ (t.marks (e v)).toNat, fun h ↦ ?_, fun i ↦ ?_⟩
    · simpa using congrFun h (e.symm t.affineNode)
    · exact (e.sum_neighborFinset_comp i fun j ↦ (t.marks j).toNat).trans
        (AffineDynkinType.sum_toNat_marks_neighborFinset_eq_two_mul ht hg (e i))

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R]
  [TrivialStar R]

/-- *The semidefinite form of the recognition theorem.* For a connected finite simple graph,
$`2I - A` over a linearly ordered field is positive semidefinite and singular exactly when the graph
is isomorphic to the graph of a unique valid affine simply-laced diagram other than
{forward_lean}`Ã₁`. -/
theorem Connected.posSemidef_and_det_eq_zero_iff_existsUnique_affineDynkinType_iso
    [DecidableEq V] (hG : G.Connected) :
    (G.graphCartanMatrix R).PosSemidef ∧ (G.graphCartanMatrix R).det = 0 ↔
      ∃! t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ Nonempty (G ≃g t.graph) := by
  rw [← hG.preconnected.exists_sum_eq_two_mul_iff_posSemidef_and_det_eq_zero R]
  exact hG.exists_sum_eq_two_mul_iff_existsUnique_affineDynkinType_iso

end SimpleGraph
