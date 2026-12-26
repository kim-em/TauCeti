/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Separating points of open subspaces of $`T_1` type

Let $`j : X \to Y` be an open embedding of a $`T_1` space $`X`. Then every point $`j(x)` of the open
subspace is separated from every other point $`q` of $`Y` by an open set containing $`j(x)` and not
$`q` ({forward}`Topology.IsOpenEmbedding.exists_isOpen_mem_notMem`): the image of
$`X \setminus \{j^{-1}(q)\}` when $`q` lies in the subspace, and the subspace itself otherwise. $`Y`
need not be $`T_1`, but a space covered by open subspaces of this kind is $`T_1` by
{name}`t1Space_iff_exists_open`; this is how the connected sum of two $`T_1` spaces is shown to be
$`T_1`.
-/

public section

open Set

namespace Topology.IsOpenEmbedding

/-- A point of an open subspace given by an open embedding of a $`T_1` space is separated from
every other point of the space by an open set. -/
theorem exists_isOpen_mem_notMem {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] {j : X → Y} (hj : IsOpenEmbedding j) {x : X} {q : Y} (hq : q ≠ j x) :
    ∃ U : Set Y, IsOpen U ∧ j x ∈ U ∧ q ∉ U := by
  by_cases hqr : q ∈ range j
  · obtain ⟨y, rfl⟩ := hqr
    exact ⟨j '' {y}ᶜ, hj.isOpenMap _ isOpen_compl_singleton,
      mem_image_of_mem _ (mem_compl_singleton_iff.2 fun h ↦ hq (h ▸ rfl)),
      fun ⟨y', hy', hyy'⟩ ↦ hy' (hj.injective hyy')⟩
  · exact ⟨range j, hj.isOpen_range, mem_range_self x, hqr⟩

end Topology.IsOpenEmbedding
