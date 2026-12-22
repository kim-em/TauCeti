/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.Equidecomp
import scripts.DocRoles

set_option doc.verso true

/-!
# Paradoxical sets

Let $`G` act on $`X`. A set {forward_lean}`(S : Set X)` is _paradoxical_,
{forward}`TauCeti.Paradoxical` $`G` $`S`, when it is nonempty and splits into two disjoint sets
$`A \cup B = S` each of which is equidecomposable with $`S` using $`G`. Informally, $`S` can be cut
into finitely many pieces which, moved by elements of $`G`, reassemble into two copies of $`S`. The
empty set satisfies the splitting condition trivially and is excluded by the nonemptiness
requirement.

The main result, {forward}`TauCeti.paradoxical_iff_exists_subset`, says that it is enough to find
two disjoint subsets of $`S`, not necessarily covering $`S`, each equidecomposable with $`S`. This
is how paradoxical decompositions are usually exhibited, for instance for the free group of rank
two. The proof enlarges one of the two subsets to the complement of the other using the
Schröder–Bernstein theorem for equidecompositions, {name}`TauCeti.EquidecomposableLE.antisymm`.

Paradoxicality is invariant under equidecomposition, under equivariant bijections, and under
changes of the acting group that do not change the action.

## Main definitions

* {forward}`TauCeti.Paradoxical` $`G` $`S`: $`S` is nonempty and is the union of two disjoint sets,
  each equidecomposable with $`S` using $`G`.

## Main results

* {forward}`TauCeti.paradoxical_iff_exists_subset`: $`S` is paradoxical exactly when it is nonempty
  and has two disjoint subsets each equidecomposable with $`S`.
* {forward}`TauCeti.Paradoxical.of_equidecomposable`,
  {forward}`TauCeti.Equidecomposable.paradoxical_iff`: paradoxicality passes to equidecomposable
  sets.
* {forward}`TauCeti.paradoxical_image_equiv_iff`: paradoxicality is invariant under equivariant
  bijections.
* {forward}`TauCeti.paradoxical_iff_of_surjective`: paradoxicality depends only on the
  transformations through which the group acts.

## References

* A. Garrido, _An introduction to amenable groups_, §1.
* G. Tomkowicz, S. Wagon, _The Banach–Tarski Paradox_, 2nd ed., Definition 1.1 and Chapter 3.
-/

public section

open Function Set

variable {X Y G H : Type*}

namespace TauCeti

section SMul

variable [SMul G X]

variable (G) in
/-- A set {lean}`S : Set X` is _paradoxical_ for the action of {lean}`G` when it is nonempty and is
the union of two disjoint sets $`A` and $`B`, each equidecomposable with {lean}`S` using {lean}`G`.
-/
def Paradoxical (S : Set X) : Prop :=
  S.Nonempty ∧ ∃ A B : Set X, Disjoint A B ∧ A ∪ B = S ∧
    Equidecomposable G A S ∧ Equidecomposable G B S

variable {S : Set X}

/-- Unfolds {name}`Paradoxical`. -/
theorem paradoxical_iff :
    Paradoxical G S ↔ S.Nonempty ∧ ∃ A B : Set X, Disjoint A B ∧ A ∪ B = S ∧
      Equidecomposable G A S ∧ Equidecomposable G B S :=
  Iff.rfl

/-- A paradoxical set is nonempty. -/
theorem Paradoxical.nonempty (h : Paradoxical G S) : S.Nonempty :=
  h.1

/-- The empty set is not paradoxical. -/
@[simp]
theorem not_paradoxical_empty : ¬Paradoxical G (∅ : Set X) :=
  fun h => not_nonempty_empty h.nonempty

/-- Paradoxicality is preserved by an equivariant bijection $`e : X \simeq Y`. -/
theorem Paradoxical.image_equiv [SMul G Y] (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) (h : Paradoxical G S) :
    Paradoxical G (e '' S) := by
  obtain ⟨hS, A, B, hAB, rfl, hA, hB⟩ := h
  exact ⟨hS.image e, e '' A, e '' B, hAB.image e.injective.injOn (subset_univ _) (subset_univ _),
    (image_union e A B).symm, hA.image_equiv e he, hB.image_equiv e he⟩

/-- Paradoxicality is invariant under equivariant bijections. -/
theorem paradoxical_image_equiv_iff [SMul G Y] (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    Paradoxical G (e '' S) ↔ Paradoxical G S := by
  refine ⟨fun h => ?_, Paradoxical.image_equiv e he⟩
  have he' : ∀ (g : G) (y : Y), e.symm (g • y) = g • e.symm y := fun g y => by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  simpa [e.symm_image_image] using h.image_equiv e.symm he'

/-- A set paradoxical using {lean}`G` is paradoxical using {lean}`H` when each element of {lean}`G`
acts as some element of {lean}`H` does. -/
theorem Paradoxical.of_smul_eq [SMul H X] (φ : G → H) (hφ : ∀ (g : G) (x : X), φ g • x = g • x)
    (h : Paradoxical G S) : Paradoxical H S := by
  obtain ⟨hS, A, B, hAB, hAB', hA, hB⟩ := h
  exact ⟨hS, A, B, hAB, hAB', hA.of_smul_eq φ hφ, hB.of_smul_eq φ hφ⟩

/-- Paradoxicality depends only on the transformations through which the group acts: a surjection
$`\varphi : G \to H` with $`\varphi g \cdot x = g \cdot x` identifies paradoxicality using {lean}`G`
and using {lean}`H`. -/
theorem paradoxical_iff_of_surjective [SMul H X] {φ : G → H} (hφs : Surjective φ)
    (hφ : ∀ (g : G) (x : X), φ g • x = g • x) : Paradoxical G S ↔ Paradoxical H S := by
  simp only [paradoxical_iff, equidecomposable_iff_of_surjective hφs hφ]

end SMul

section Group

variable [Group G] [MulAction G X] {S T : Set X}

/-- *Paradoxical decompositions from disjoint subcopies.* A set {lean}`S` is paradoxical exactly
when it is nonempty and has two disjoint subsets $`A, B \subseteq S`, not necessarily covering
{lean}`S`, each equidecomposable with {lean}`S`. -/
theorem paradoxical_iff_exists_subset :
    Paradoxical G S ↔ S.Nonempty ∧ ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧
      Equidecomposable G A S ∧ Equidecomposable G B S := by
  refine ⟨fun ⟨hS, A, B, hAB, hU, hA, hB⟩ => ⟨hS, A, hU ▸ subset_union_left, B,
    hU ▸ subset_union_right, hAB, hA, hB⟩, fun ⟨hS, A, hAS, B, hBS, hAB, hA, hB⟩ => ?_⟩
  -- Enlarge `B` to the complement `S \ A`: it lies between `B` and `S`, and `B ∼ S`.
  have hB' : Equidecomposable G (S \ A) S :=
    (equidecomposableLE_of_subset sdiff_subset).antisymm
      (equidecomposableLE_iff.2 ⟨B, subset_sdiff.2 ⟨hBS, hAB.symm⟩, hB.symm⟩)
  exact ⟨hS, A, S \ A, disjoint_sdiff_right, union_sdiff_cancel hAS, hA, hB'⟩

/-- Paradoxicality passes from a set to every set equidecomposable with it. -/
theorem Paradoxical.of_equidecomposable (hS : Paradoxical G S) (hST : Equidecomposable G S T) :
    Paradoxical G T := by
  obtain ⟨hne, A, hAS, B, hBS, hAB, hA, hB⟩ := paradoxical_iff_exists_subset.1 hS
  obtain ⟨f, rfl, rfl⟩ := equidecomposable_iff.1 hST
  refine paradoxical_iff_exists_subset.2 ⟨f.equidecomposable.nonempty_iff.1 hne, f '' A,
    f.image_source_eq_target ▸ image_mono hAS, f '' B, f.image_source_eq_target ▸ image_mono hBS,
    hAB.image f.injOn hAS hBS, ?_, ?_⟩
  · exact (f.equidecomposable_image hAS).symm.trans (hA.trans f.equidecomposable)
  · exact (f.equidecomposable_image hBS).symm.trans (hB.trans f.equidecomposable)

/-- Equidecomposable sets are simultaneously paradoxical or not. -/
theorem Equidecomposable.paradoxical_iff (hST : Equidecomposable G S T) :
    Paradoxical G S ↔ Paradoxical G T :=
  ⟨fun h => h.of_equidecomposable hST, fun h => h.of_equidecomposable hST.symm⟩

end Group

end TauCeti
