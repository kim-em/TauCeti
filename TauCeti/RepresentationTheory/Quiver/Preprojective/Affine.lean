/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Preprojective.CyclicQuotient
public import TauCeti.RepresentationTheory.Quiver.Preprojective.GraphOrientation
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.Affine.Tree

import TauCeti.RepresentationTheory.Quiver.Preprojective.Cycle
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive-degree cyclic classes of non-Dynkin preprojective algebras

Over a nontrivial commutative ring $`k`, the additive preprojective algebra
$`\Pi_k(\operatorname{OrientedQuiver}(G, o))` of any orientation $`o` of a connected finite
non-Dynkin simple graph $`G` has a nonzero cyclic class in some path degree $`d \ge 3`:

* When $`G` is not acyclic, it contains a copy of
  {forward_lean (ns := SimpleGraph.IsTree)}`cycleGraph m` for some $`m \ge 3` (an affine
  $`\tilde{A}_{m-1}` subdiagram), and
  {name}`TauCeti.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_cycleGraph` gives the
  class in path degree $`m`, detected through the unidirectional cycle representation and a trace
  argument.
* When $`G` is acyclic, connectivity makes $`G` a non-Dynkin tree. Its signless preprojective
  algebra has a nonzero cyclic class in path degree $`4`, $`6`, $`8` or $`12` by
  {name}`SimpleGraph.IsTree.exists_mem_signlessPreprojectiveGrade_notMem_commutatorSubmodule`, and
  bipartite sign rescaling ({name}`SimpleGraph.Coloring.signlessPreprojectiveAlgebraEquiv`)
  transports it to $`\Pi_k(\operatorname{OrientedQuiver}(G, o))` in the same degree.

Notice that when $`G` is an odd cycle and $`2 \ne 0` in $`k`, no bipartite sign comparison exists
({name}`TauCeti.DoubledQuiver.Orientation.not_exists_forall_vertexCorner_eq_smul_of_not_isBipartite`);
the cycle representation behind
{name}`TauCeti.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_cycleGraph` factors
through $`\Pi_k(\operatorname{OrientedQuiver}(G, o))` directly, without passing through the signless
algebra.

## Main results

* {forward}`TauCeti.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_not_isAcyclic`: a
  graph that is not acyclic has a nonzero cyclic class of some degree $`d \ge 3` in every
  orientation, by
  {name}`TauCeti.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_cycleGraph` applied to
  a cycle in $`G`.
* {forward}`SimpleGraph.IsTree.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule`: every
  orientation of a finite non-Dynkin tree has a nonzero cyclic class in path degree $`4`, $`6`, $`8`
  or $`12`.
* {forward}`TauCeti.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_not_exists_dynkinType_iso`:
  every orientation of a connected finite non-Dynkin simple graph has a nonzero cyclic class in some
  path degree $`d \ge 3`.

## References

* T. Schedler, _Zeroth Hochschild homology of preprojective algebras over the integers_,
  https://arxiv.org/abs/0704.3278.
* Y. Liu and Z. Wang, _A-infinity deformations of zigzag algebras via Ginzburg dg algebras_,
  https://arxiv.org/abs/2301.06757.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra DoubledQuiver

universe u v w

section Cycle

variable (k : Type w) [CommRing k] [Nontrivial k] {V : Type u} [Finite V] {G : SimpleGraph V}

/-- If a finite simple graph {lean}`G` is not acyclic, then over every nontrivial commutative ring
and for every orientation {lean}`o` of {lean}`G`, the preprojective algebra
$`\Pi_k(\operatorname{OrientedQuiver}(G, o))` has a nonzero cyclic class in some path degree
$`d \ge 3`. -/
theorem exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_not_isAcyclic
    (hc : ¬ G.IsAcyclic) (o : Orientation G) :
    ∃ d, 3 ≤ d ∧ ∃ x ∈ preprojectiveGrade k (OrientedQuiver G o) d,
      x ∉ commutatorSubmodule k (preprojectiveAlgebra k (OrientedQuiver G o)) := by
  obtain ⟨n, hn, hc'⟩ := G.exists_isContained_affineDynkinType_A_of_not_isAcyclic hc
  rw [AffineDynkinType.graph_A] at hc'
  obtain ⟨c⟩ := hc'
  exact ⟨n + 1, by omega,
    exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_cycleGraph k o (by omega) c⟩

end Cycle

end TauCeti

namespace SimpleGraph.IsTree

open TauCeti TauCeti.DoubledQuiver

universe u w

private theorem transport_fintype_neighborSet
    {k : Type w} [CommRing k] {V : Type u} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (f₁ f₂ : ∀ v, Fintype (G.neighborSet v))
    (h : letI := f₁; ∃ x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) d,
      x ∉ commutatorSubmodule k (signlessPreprojectiveAlgebra k (DoubledQuiver G))) :
    letI := f₂; ∃ x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) d,
      x ∉ commutatorSubmodule k (signlessPreprojectiveAlgebra k (DoubledQuiver G)) := by
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  exact h

/-- *Non-Dynkin trees have nonzero preprojective cyclic classes in positive degree.* For every
orientation {lean}`o` of a finite tree {lean}`G` which is not isomorphic to the diagram of any valid
Dynkin type, and over every nontrivial commutative ring {lean}`k`, some element of path degree $`4`,
$`6`, $`8` or $`12` of $`\Pi_k(\operatorname{OrientedQuiver}(G, o))` does not lie in the commutator
submodule. -/
theorem exists_mem_preprojectiveGrade_notMem_commutatorSubmodule
    {k : Type w} [CommRing k] [Nontrivial k] {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree)
    (hD : ¬ ∃ t : DynkinType, t.Valid ∧ Nonempty (G ≃g diagramGraph t.cartanMatrix))
    (o : Orientation G) :
    ∃ d ∈ ({4, 6, 8, 12} : Finset ℕ), ∃ x ∈ preprojectiveGrade k (OrientedQuiver G o) d,
      x ∉ commutatorSubmodule k (preprojectiveAlgebra k (OrientedQuiver G o)) := by
  classical
  let := Fintype.ofFinite V
  let fSub : ∀ v, Fintype (G.neighborSet v) := inferInstance
  obtain ⟨d, hd, hx0⟩ :=
    hG.exists_mem_signlessPreprojectiveGrade_notMem_commutatorSubmodule (k := k) hD
  let fFin : ∀ v, Fintype (G.neighborSet v) := fun v => Fintype.ofFinite (G.neighborSet v)
  have hx1 := transport_fintype_neighborSet fSub fFin hx0
  let := fFin
  exact ⟨d, hd, SimpleGraph.Coloring.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule k
    hG.isAcyclic.isBipartite.coloringBool o hx1⟩

end SimpleGraph.IsTree

namespace TauCeti

open DoubledQuiver

universe u w

/-- *Connected non-Dynkin graphs have nonzero preprojective cyclic classes in degree at least
three.* If a connected finite simple graph {lean}`G` is not isomorphic to the diagram of any valid
Dynkin type, then over every nontrivial commutative ring {lean}`k` and for every orientation
{lean}`o` of {lean}`G`, some homogeneous element of path degree $`d \ge 3` in
$`\Pi_k(\operatorname{OrientedQuiver}(G, o))` does not lie in the commutator submodule. -/
theorem exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_not_exists_dynkinType_iso
    (k : Type w) [CommRing k] [Nontrivial k] {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected)
    (hD : ¬ ∃ t : DynkinType, t.Valid ∧ Nonempty (G ≃g diagramGraph t.cartanMatrix))
    (o : Orientation G) :
    ∃ d, 3 ≤ d ∧ ∃ x ∈ preprojectiveGrade k (OrientedQuiver G o) d,
      x ∉ commutatorSubmodule k (preprojectiveAlgebra k (OrientedQuiver G o)) := by
  by_cases hc : G.IsAcyclic
  · have htree : G.IsTree := ⟨hG, hc⟩
    obtain ⟨d, hd, hx⟩ := htree.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule
      (k := k) hD o
    have hd3 : 3 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    exact ⟨d, hd3, hx⟩
  · exact exists_mem_preprojectiveGrade_notMem_commutatorSubmodule_of_not_isAcyclic k hc o

end TauCeti
