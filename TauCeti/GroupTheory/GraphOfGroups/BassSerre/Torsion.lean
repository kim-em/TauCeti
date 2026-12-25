/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.GraphOfGroups.SpanningTree
import TauCeti.GroupTheory.GraphOfGroups.BassSerre.Elliptic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite subgroups of the fundamental group of a graph of groups

A finite group acting on a tree without inversions fixes a vertex
({name}`TauCeti.GTree.isEllipticSubgroup_of_finite`). Applied to the action of the fundamental group
$`\pi_1(\mathbb{A}, a)` of a graph of groups on its Bass–Serre tree, whose elliptic subgroups are
those contained in a conjugate $`p A_b p^{-1}` of a vertex group
({name}`TauCeti.GraphOfGroups.bassSerreTree_isEllipticSubgroup_iff`), this shows that every finite
subgroup of $`\pi_1(\mathbb{A}, a)`, and every element of finite order, lies in a conjugate of a
vertex group. Consequently the fundamental group of a graph of torsion-free groups is torsion-free.

## Main results

* {forward}`TauCeti.GraphOfGroups.π₁.exists_le_range_vertexHom_of_finite`: a finite subgroup of
  $`\pi_1(\mathbb{A}, a)` lies in a conjugate $`p A_b p^{-1}` of a vertex group.
* {forward}`TauCeti.GraphOfGroups.π₁.exists_vertexHom_eq_of_isOfFinOrder`: an element of finite
  order of $`\pi_1(\mathbb{A}, a)` is the conjugate $`p y p^{-1}` of an element $`y` of finite order
  of a vertex group.
* {forward}`TauCeti.GraphOfGroups.π₁.instIsMulTorsionFree`,
  {forward}`TauCeti.GraphOfGroups.π₁Tree.isMulTorsionFree`: the fundamental group of a graph of
  torsion-free groups is torsion-free.

## References

* J.-P. Serre, _Trees_, Chapter I, §5.3, Theorem 12 (the Bass–Serre tree and its vertex
  stabilizers) and §6.5, Proposition 26 and its corollaries (Serre's lemma).
* V. Guirardel, G. Levitt, _JSJ decompositions of groups_, Astérisque 395 (2017), §1.2, p. 16 (a
  subgroup is elliptic in the Bass–Serre tree exactly when it lies in a conjugate of a vertex
  group; finite groups have Serre's property (FA)).
-/

public section

universe u v w x

namespace TauCeti

namespace GraphOfGroups

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a : Γ.V}

namespace π₁

/-- A finite subgroup of $`\pi_1(\mathbb{A}, a)` lies in a conjugate $`p A_b p^{-1}` of a vertex
group: it fixes a vertex of the Bass–Serre tree. -/
theorem exists_le_range_vertexHom_of_finite (H : Subgroup (π₁ 𝔸 a)) [Finite H] :
    ∃ (b : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨b⟩), H ≤ (vertexHom p).range :=
  bassSerreTree_isEllipticSubgroup_iff.mp (GTree.isEllipticSubgroup_of_finite H)

/-- An element of finite order of $`\pi_1(\mathbb{A}, a)` is the conjugate $`p y p^{-1}` of an
element $`y` of finite order of a vertex group $`A_b`. -/
theorem exists_vertexHom_eq_of_isOfFinOrder {g : π₁ 𝔸 a} (hg : IsOfFinOrder g) :
    ∃ (b : Γ.V) (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (y : 𝔸.vertexGroup b),
      IsOfFinOrder y ∧ vertexHom p y = g := by
  obtain ⟨b, p, z, rfl⟩ := bassSerreTree_isElliptic_iff.mp
    (GTree.isElliptic_of_isOfFinOrder (T := bassSerreTree 𝔸 a) hg)
  exact ⟨b, p, z, (vertexHom_injective p).isOfFinOrder_iff.mp hg, rfl⟩

/-- The fundamental group of a graph of torsion-free groups is torsion-free. -/
instance instIsMulTorsionFree [∀ b, IsMulTorsionFree (𝔸.vertexGroup b)] :
    IsMulTorsionFree (π₁ 𝔸 a) :=
  isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hg ↦ by
    obtain ⟨b, p, y, hy, rfl⟩ := exists_vertexHom_eq_of_isOfFinOrder hg
    exact hg1 (by rw [hy.eq_one', map_one])

end π₁

/-- The fundamental group $`\pi_1(\mathbb{A}, T)` of a graph of torsion-free groups, relative to a
spanning tree {lean}`T`, is torsion-free. -/
theorem π₁Tree.isMulTorsionFree [∀ b, IsMulTorsionFree (𝔸.vertexGroup b)] (T : Γ.SpanningTree) :
    IsMulTorsionFree (π₁Tree 𝔸 T.darts) := by
  obtain ⟨v⟩ := ((SerreGraph.connected_iff _).mp T.isTree.connected).1
  exact (π₁Equiv 𝔸 v T).symm.injective.isMulTorsionFree (π₁Equiv 𝔸 v T).symm.toMonoidHom

end GraphOfGroups

end TauCeti
