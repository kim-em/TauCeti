/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import scripts.DocRoles

set_option doc.verso true

/-!
# Labellings of the Kuhn subdivision

{forward (full := TauCeti.TopologicalCombinatorics.IsSpernerLabelling)}`IsSpernerLabelling`
expresses the boundary condition on the simplex grid. For any labelling,
{forward (full := TauCeti.TopologicalCombinatorics.fullyLabelledCells)}`fullyLabelledCells` collects
the cells whose labels in staircase order form a permutation.
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

/-- A labelling {lean}`lab` of the grid {lean}`simplexGrid n N` by {lean}`Fin (n + 1)` is a _Sperner
labelling_ when every grid point $`x` gets a label $`i` with $`x i \ne 0`: no point of the facet
$`x_i = 0` of the simplex is labelled $`i`. Only the values of {lean}`lab` on the grid matter. -/
def IsSpernerLabelling (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) : Prop :=
  ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0

/-- Unfolds {name}`IsSpernerLabelling`. -/
theorem isSpernerLabelling_iff {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)} :
    IsSpernerLabelling n N lab ↔ ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0 :=
  Iff.rfl

/-- The cells of the staircase subdivision {lean}`kuhnCells n N` that are _fully labelled_ by
{lean}`lab`: their $`n + 1` vertices carry $`n + 1` different labels. -/
def fullyLabelledCells (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (kuhnCells n N).filter fun c => Function.Injective fun t => lab (kuhnVertex c.1 c.2 t)

/-- A cell is fully labelled when the labels of its vertices are pairwise distinct. -/
@[simp] theorem mem_fullyLabelledCells {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ fullyLabelledCells n N lab ↔
      c ∈ kuhnCells n N ∧ Function.Injective fun t => lab (kuhnVertex c.1 c.2 t) :=
  mem_filter

end TauCeti.TopologicalCombinatorics
