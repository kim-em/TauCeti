/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Connectivity of a CW pair from the dimensions of its cells

Let $`C` be a relative CW complex with base $`D` in a Hausdorff space, all of whose cells have
dimension at least $`n`. Attaching cells of dimension at least $`n` does not change homotopy groups
below degree $`n - 1` (Hatcher, Corollary 4.12). This file states this for the pair $`(C, D)`:

* the relative homotopy set $`\pi_{k+1}(C, D, a)` is trivial for $`k + 1 < n` and every $`a \in D`
  ({forward}`TauCeti.subsingleton_relHomotopyGroup_of_isEmpty_cell`);
* the inclusion $`D \hookrightarrow C` induces a surjection $`\pi_k(D, a) \to \pi_k(C, a)` for
  $`k < n` ({forward}`TauCeti.surjective_homotopyGroupMap_of_isEmpty_cell`) and an injection for
  $`k + 1 < n` ({forward}`TauCeti.injective_homotopyGroupMap_of_isEmpty_cell`).

In degree zero, at a base point $`a \in D`, these say that every point of $`C` is joined by a path
to a point of $`D` (for $`n \ge 1`), and that two points of $`D` joined by a path in $`C` are joined
by a path in $`D` (for $`n \ge 2`).

For an absolute CW complex with a single $`0`-cell, the same applies to its $`n`-skeleton, which is
the point of that cell when there are no cells in the dimensions $`1, \ldots, n`: such a complex is
path connected ({forward}`TauCeti.pathConnectedSpace_of_unique_cell_zero`) and has trivial $`\pi_k`
for $`k \le n` at every base point ({forward}`TauCeti.subsingleton_homotopyGroup_of_isEmpty_cell`).

The same connectivity then holds for any map $`j : B \to Y` that is weakly equivalent to the
inclusion $`D \hookrightarrow C`: given weak homotopy equivalences $`f : D \to B` and $`g : C \to Y`
with $`g \circ (D \hookrightarrow C) = j \circ f`, every point of $`Y` is joined by a path to a
point of the image of $`j` for $`n \ge 1`
({forward}`TauCeti.exists_joined_of_isEmpty_cell_of_comp_eq`), and $`j` induces a surjection
$`\pi_k(B, b) \to \pi_k(Y, j b)` for $`k < n` and an injection for $`k + 1 < n`, at every base point
$`b \in B` ({forward}`TauCeti.surjective_homotopyGroupMap_of_isEmpty_cell_of_comp_eq`,
{forward}`TauCeti.injective_homotopyGroupMap_of_isEmpty_cell_of_comp_eq`). The typical case is the
inclusion of a subspace $`B \subseteq Y` for which a homotopy equivalence of pairs
$`(C, D) \simeq (Y, B)` is known, so that $`(Y, B)` behaves like a CW pair with cells of dimension
at least $`n` without being given such a structure. The transport is the square lemma
{name}`ContinuousMap.IsWeakHomotopyEquivalence.forall_surjective_map_iff_of_comp_eq` (and its
injective counterpart); base points of $`B` outside the image of $`f` are reached by base-point
change.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12.
-/

public section

noncomputable section

universe u v

open Set Topology Topology.RelCWComplex

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D] {n : ℕ}

/-- *A CW pair with cells of dimension at least {lean}`n` is $`(n - 1)`-connected* (Hatcher,
Corollary 4.12). If a relative CW complex {lean}`C` with base {lean}`D` has no cells of dimension
less than {lean}`n`, then the relative homotopy set $`\pi_{k+1}(C, D, a)` is trivial for every
$`a \in D`, where {forward_lean}`k = Nat.card N` and $`k + 1 < n`. -/
theorem subsingleton_relHomotopyGroup_of_isEmpty_cell {N : Type v} [Finite N]
    (hcell : ∀ m < n, IsEmpty (cell C m)) (hN : Nat.card N + 1 < n) (a : D) :
    Subsingleton (RelHomotopyGroup N
      ⟨TopPair.ofInclusion (X := TopCat.of X) (base_subset_complex (C := C)), a⟩) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hD : (skeletonLT C (n + 1) : Set X) = D := by
    exact_mod_cast skeletonLT_eq_base_of_isEmpty_cell C (n + 1) hcell
  exact subsingleton_relHomotopyGroup_skeletonLT (by omega) hD base_subset_complex a

/-- *Attaching cells of dimension at least {lean}`n` is surjective on $`\pi_k` for $`k < n`*
(Hatcher, Corollary 4.12). If a relative CW complex {lean}`C` with base {lean}`D` has no cells of
dimension less than {lean}`n`, then the inclusion $`D \hookrightarrow C` induces a surjection
$`\pi_k(D, a) \to \pi_k(C, a)`, where $`k` = {lean}`Nat.card N` and {lean}`Nat.card N < n`. -/
theorem surjective_homotopyGroupMap_of_isEmpty_cell {N : Type v} [Finite N]
    (hcell : ∀ m < n, IsEmpty (cell C m)) (hN : Nat.card N < n) (a : D) :
    Function.Surjective (HomotopyGroup.map (N := N) (x := a)
      (ContinuousMap.inclusion (base_subset_complex (C := C))) rfl) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hD : (skeletonLT C (n + 1) : Set X) = D := by
    exact_mod_cast skeletonLT_eq_base_of_isEmpty_cell C (n + 1) hcell
  exact surjective_homotopyGroupMap_skeletonLT (by omega) hD base_subset_complex a

/-- *Attaching cells of dimension at least {lean}`n` is injective on $`\pi_k` for $`k + 1 < n`*
(Hatcher, Corollary 4.12). If a relative CW complex {lean}`C` with base {lean}`D` has no cells of
dimension less than {lean}`n`, then the inclusion $`D \hookrightarrow C` induces an injection
$`\pi_k(D, a) \to \pi_k(C, a)`, where {forward_lean}`k = Nat.card N` and $`k + 1 < n`. -/
theorem injective_homotopyGroupMap_of_isEmpty_cell {N : Type v} [Finite N]
    (hcell : ∀ m < n, IsEmpty (cell C m)) (hN : Nat.card N + 1 < n) (a : D) :
    Function.Injective (HomotopyGroup.map (N := N) (x := a)
      (ContinuousMap.inclusion (base_subset_complex (C := C))) rfl) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hD : (skeletonLT C (n + 1) : Set X) = D := by
    exact_mod_cast skeletonLT_eq_base_of_isEmpty_cell C (n + 1) hcell
  exact injective_homotopyGroupMap_skeletonLT (by omega) hD base_subset_complex a

/-! ### Transport along weak homotopy equivalences -/

section Transport

variable {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] {f : C(D, B)} {g : C(C, Y)}
  {j : C(B, Y)}

/-- If a relative CW complex {lean}`C` with base {lean}`D` has no cells of dimension less than
{lean}`n`, where $`n \ge 1`, and $`j : B \to Y` is weakly equivalent to the inclusion
$`D \hookrightarrow C`, through weak homotopy equivalences $`f : D \to B` and $`g : C \to Y` with
$`g \circ (D \hookrightarrow C) = j \circ f`, then every point of {lean}`Y` is joined by a path to a
point of the image of {lean}`j`. -/
theorem exists_joined_of_isEmpty_cell_of_comp_eq (hcell : ∀ m < n, IsEmpty (cell C m))
    (hn : 0 < n) (hf : f.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence)
    (hgf : g.comp (ContinuousMap.inclusion base_subset_complex) = j.comp f) (y : Y) :
    ∃ b, Joined (j b) y := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hD : (skeletonLT C (n + 1) : Set X) = D := by
    exact_mod_cast skeletonLT_eq_base_of_isEmpty_cell C (n + 1) hcell
  exact (hf.forall_exists_joined_iff_of_comp_eq hg hgf).2
    (exists_joined_skeletonLT hD base_subset_complex) y

/-- If a relative CW complex {lean}`C` with base {lean}`D` has no cells of dimension less than
{lean}`n`, and $`j : B \to Y` is weakly equivalent to the inclusion $`D \hookrightarrow C`, through
weak homotopy equivalences $`f : D \to B` and $`g : C \to Y` with
$`g \circ (D \hookrightarrow C) = j \circ f`, then {lean}`j` induces a surjection
$`\pi_k(B, b) \to \pi_k(Y, j b)` at every $`b \in B`, where $`k` = {lean}`Nat.card N` and
{lean}`Nat.card N < n`. -/
theorem surjective_homotopyGroupMap_of_isEmpty_cell_of_comp_eq {N : Type v} [Finite N]
    (hcell : ∀ m < n, IsEmpty (cell C m)) (hN : Nat.card N < n)
    (hf : f.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence)
    (hgf : g.comp (ContinuousMap.inclusion base_subset_complex) = j.comp f) (b : B) :
    Function.Surjective (HomotopyGroup.map (N := N) j (rfl : j b = j b)) :=
  (hf.forall_surjective_map_iff_of_comp_eq hg hgf N).2
    (surjective_homotopyGroupMap_of_isEmpty_cell hcell hN) b

/-- If a relative CW complex {lean}`C` with base {lean}`D` has no cells of dimension less than
{lean}`n`, and $`j : B \to Y` is weakly equivalent to the inclusion $`D \hookrightarrow C`, through
weak homotopy equivalences $`f : D \to B` and $`g : C \to Y` with
$`g \circ (D \hookrightarrow C) = j \circ f`, then {lean}`j` induces an injection
$`\pi_k(B, b) \to \pi_k(Y, j b)` at every $`b \in B`, where {forward_lean}`k = Nat.card N` and
$`k + 1 < n`. -/
theorem injective_homotopyGroupMap_of_isEmpty_cell_of_comp_eq {N : Type v} [Finite N]
    (hcell : ∀ m < n, IsEmpty (cell C m)) (hN : Nat.card N + 1 < n)
    (hf : f.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence)
    (hgf : g.comp (ContinuousMap.inclusion base_subset_complex) = j.comp f) (b : B) :
    Function.Injective (HomotopyGroup.map (N := N) j (rfl : j b = j b)) :=
  (hf.forall_injective_map_iff_of_comp_eq hg hgf N).2
    (injective_homotopyGroupMap_of_isEmpty_cell hcell hN) b

end Transport

/-! ### CW complexes with a single $`0`-cell -/

section Absolute

variable {C : Set X} [CWComplex C] [Unique (cell C 0)]

/-- At the point of the $`0`-cell, the homotopy groups of a CW complex with a single $`0`-cell and
no cells in the dimensions $`1, \ldots, n` vanish up to degree {lean}`n`: the {lean}`n`-skeleton is
that point ({name}`TauCeti.skeletonLT_eq_insert_of_isEmpty_cell`), and its inclusion is onto on
$`\pi_k` for $`k \le n`. -/
private theorem subsingleton_homotopyGroup_map_zero_of_isEmpty_cell {N : Type v} [Finite N]
    (hcell : ∀ m, 0 < m → m ≤ n → IsEmpty (cell C m)) (hN : Nat.card N ≤ n) :
    Subsingleton (HomotopyGroup N C ⟨map (C := C) 0 default 0,
      closedCell_subset_complex 0 default (map_zero_mem_closedCell _ _)⟩) := by
  have hA : (skeletonLT C ((n : ℕ∞) + 1) : Set X) = {map (C := C) 0 default 0} := by
    rw [skeletonLT_eq_insert_of_isEmpty_cell C n hcell, insert_empty_eq]
  have hAC : {map (C := C) 0 default 0} ⊆ C :=
    hA ▸ (skeletonLT C ((n : ℕ∞) + 1)).subset_complex
  exact (surjective_homotopyGroupMap_skeletonLT hN hA hAC ⟨_, mem_singleton _⟩).subsingleton

variable (C) in
/-- *A CW complex with a single $`0`-cell is path connected.* -/
theorem pathConnectedSpace_of_unique_cell_zero : PathConnectedSpace C :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) _).2
    (subsingleton_homotopyGroup_map_zero_of_isEmpty_cell (n := 0) (fun _ _ _ ↦ by omega)
      (by simp))

/-- *A CW complex with a single $`0`-cell and no cells in the dimensions $`1, \ldots, n` is
{lean}`n`-connected* (Hatcher, Corollary 4.12): the homotopy group $`\pi_k(C, x)` is trivial at
every point {lean}`x`, where $`k` = {lean}`Nat.card N` and {lean}`Nat.card N ≤ n`. -/
theorem subsingleton_homotopyGroup_of_isEmpty_cell {N : Type v} [Finite N]
    (hcell : ∀ m, 0 < m → m ≤ n → IsEmpty (cell C m)) (hN : Nat.card N ≤ n) (x : C) :
    Subsingleton (HomotopyGroup N C x) :=
  have := pathConnectedSpace_of_unique_cell_zero C
  subsingleton_homotopyGroup_of_pathConnectedSpace
    (subsingleton_homotopyGroup_map_zero_of_isEmpty_cell hcell hN)

end Absolute

end TauCeti
