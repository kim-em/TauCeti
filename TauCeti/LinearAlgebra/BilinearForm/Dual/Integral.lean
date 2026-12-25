/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of a bilinear form on a subgroup and its dual

For a bilinear form $`B` on a vector space $`V` over a field $`K` and an additive subgroup $`L` of
$`V`, the dual {name}`LinearMap.BilinForm.dualSubmodule` of $`L` with respect to $`B` consists of
the $`a` with $`B (a, l) \in \mathbb{Z}` for all $`l \in L`. This file records that membership as an
existence statement for an integer.

## Main results

* {forward}`LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule`: $`B(a, l)` is an
  integer for $`a` in {name}`LinearMap.BilinForm.dualSubmodule` of $`L` with respect to $`B` and
  $`l \in L`.
-/

public section

/-- $`B(a, l)` is an integer for {lean}`a` in the dual of a subgroup {lean}`L` for a bilinear form
{lean}`B` and $`l \in L`. -/
theorem LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {L : Submodule ℤ V} {a l : V}
    (ha : a ∈ B.dualSubmodule L) (hl : l ∈ L) : ∃ k : ℤ, B a l = k := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (ha l hl)
  exact ⟨k, by rw [← hk, algebraMap_int_eq, eq_intCast]⟩
