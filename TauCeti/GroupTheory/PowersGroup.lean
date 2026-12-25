/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.Order.Disjoint

set_option doc.verso true

/-!
# Powers groups

A group $`\Gamma` is a _Powers group_ (de la Harpe, Definition 9) when for every finite set $`F`
of nontrivial elements and every $`N` there are a partition $`\Gamma = C \sqcup D` and elements
$`\gamma_1, \ldots, \gamma_N` such that $`f C` is disjoint from $`C` for every $`f \in F` and the
translates $`\gamma_j D` are pairwise disjoint. No countability is assumed.

This exact partition condition is the combinatorial input to Powers's averaging argument: in the
left-regular representation, averaging the conjugates of an element supported on $`F` by the
$`\gamma_j` shrinks its norm by a factor $`2 / \sqrt{N}`. This is how one shows that every tracial
state of the reduced group C⋆-algebra of a Powers group is the canonical trace, and that this
algebra is simple. Free groups on at least two generators are Powers groups (proved in
{module -checked}`TauCeti.GroupTheory.FreeGroup.PowersPartition`).

## References

* P. de la Harpe, _On simplicity of reduced C⋆-algebras of groups_, Bull. Lond. Math. Soc. 39
  (2007), 1–26, Definition 9.
-/

public section

namespace TauCeti

/-- A group {lean}`Γ` is a *Powers group* (de la Harpe, Definition 9) if for every finite set $`F`
of nontrivial elements and every $`N : \mathbb{N}` there are a partition $`\Gamma = C \sqcup D` and
elements $`\gamma_1, \ldots, \gamma_N` such that $`f C` is disjoint from $`C` for every $`f \in F`
and the translates $`\gamma_j D` are pairwise disjoint. -/
def IsPowersGroup (Γ : Type*) [Group Γ] : Prop :=
  ∀ F : Finset Γ, (∀ f ∈ F, f ≠ 1) → ∀ N : ℕ, ∃ (C D : Set Γ) (γ : Fin N → Γ),
    Disjoint C D ∧ C ∪ D = Set.univ ∧
    (∀ f ∈ F, Disjoint ((fun x : Γ => f * x) '' C) C) ∧
    Pairwise (fun i j : Fin N =>
      Disjoint ((fun x : Γ => γ i * x) '' D) ((fun x : Γ => γ j * x) '' D))

/-- Unfolding {name}`TauCeti.IsPowersGroup`: the partition condition of de la Harpe's Definition 9.
-/
theorem isPowersGroup_iff {Γ : Type*} [Group Γ] :
    IsPowersGroup Γ ↔ ∀ F : Finset Γ, (∀ f ∈ F, f ≠ 1) → ∀ N : ℕ,
      ∃ (C D : Set Γ) (γ : Fin N → Γ), Disjoint C D ∧ C ∪ D = Set.univ ∧
        (∀ f ∈ F, Disjoint ((fun x : Γ => f * x) '' C) C) ∧
        Pairwise (fun i j : Fin N =>
          Disjoint ((fun x : Γ => γ i * x) '' D) ((fun x : Γ => γ j * x) '' D)) :=
  Iff.rfl

end TauCeti
