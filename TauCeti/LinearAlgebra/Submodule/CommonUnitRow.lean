/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.EquivFin
import scripts.DocRoles

set_option doc.verso true

/-!
# Rows reading as unit vectors under finitely many ring maps

Let $`N` be a submodule of the rows $`\iota \to A` over a ring $`A`, let $`\eta e`, ring
homomorphisms from $`A` to $`B`, ($`e \in E`) be finitely many ring maps and $`c : \kappa \to \iota`
a finite family of coordinates. If, for each $`e` and each $`i : \kappa`, some row of $`N` has
coordinates $`w(c(j))` that $`\eta e` reads as the unit vector $`i`, then for each $`i` a single row
of $`N` does so for all $`e` at once ({forward}`Submodule.exists_mem_forall_map_eq_ite`). The row is
built one map at a time: correcting a row on a new map $`\eta e` by the rows for $`e` leaves its
readings under the earlier maps unchanged, since the correction is a combination of rows that
$`\eta e` reads as unit vectors and the coefficients are read by $`\eta e'` through the unit vectors
of $`\eta e'`.

## Main results

* {forward}`Submodule.exists_mem_forall_map_eq_ite`: unit rows for each of finitely many ring maps
  glue to one unit row for all of them.

## Provenance

{forward}`Submodule.exists_mem_forall_map_eq_ite` follows the source's common-unit-row lemma in
grh-lean (https://github.com/lsernau/grh-lean, at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/New/Congruences/FirstOrder/FittingBlock.lean][FittingBlock], stated here for
arbitrary ring maps.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FittingBlock]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean
-/

public section

open Finset

namespace Submodule

variable {A B E κ ι : Type*} [Ring A] [Ring B]

/-- If for each of finitely many ring maps $`\eta e` and each {lean}`i` some $`w \in N` has
coordinates $`w(c(j))` that $`\eta e` sends to the unit vector {lean}`i`, then for each {lean}`i`
one $`w \in N` does so for all $`e` at once. -/
theorem exists_mem_forall_map_eq_ite [Finite E] [Finite κ] [DecidableEq κ]
    (N : Submodule A (ι → A)) (η : E → A →+* B) (c : κ → ι)
    (h : ∀ e i, ∃ w ∈ N, ∀ j, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ e j, η e (w (c j)) = if j = i then 1 else 0 := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite κ
  choose m hm hm_eq using h
  suffices ∀ s : Finset E, ∃ w ∈ N, ∀ e ∈ s, ∀ j, η e (w (c j)) = if j = i then 1 else 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, N.zero_mem, by simp⟩
  | insert e s _ ih =>
    -- Correct `w` on the map `e` by the `m e j`, which `η e'` reads as `0` for `e' ∈ s`.
    obtain ⟨w, hw, hw_eq⟩ := ih
    refine ⟨w + ∑ j, ((if j = i then 1 else 0) - w (c j)) • m e j,
      add_mem hw (sum_mem fun j _ ↦ N.smul_mem _ (hm e j)), ?_⟩
    rw [forall_mem_insert]
    refine ⟨fun j' ↦ ?_, fun e' he' j' ↦ ?_⟩
    · simp [hm_eq, apply_ite (η e)]
    · simp [hw_eq e' he', apply_ite (η e')]

end Submodule
