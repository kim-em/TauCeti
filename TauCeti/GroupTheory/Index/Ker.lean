/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm
import scripts.DocRoles

set_option doc.verso true

/-!
# Indices of kernels

The kernel of a monoid homomorphism $`f` from a group $`G` to a group $`H` has index dividing
{forward_lean}`Nat.card H`, since the quotient by the kernel embeds in $`H` (when $`H` is infinite,
{forward_lean}`Nat.card H = 0` and this says nothing). For a permutation representation on a finite
type $`\alpha`, the index of the kernel therefore divides {forward_lean}`(Nat.card α).factorial`.

## Main results

* {forward}`MonoidHom.index_ker_dvd_card`: the kernel of $`f` (a monoid homomorphism from $`G` to
  $`H`) has index dividing {forward_lean}`Nat.card H`.
* {forward}`MonoidHom.index_ker_dvd_factorial`: the kernel of a monoid homomorphism $`f`
  from $`G` to {name}`Equiv.Perm` of $`\alpha` has index dividing
  {forward_lean}`(Nat.card α).factorial`.
-/

public section

namespace MonoidHom

/-- The kernel of a homomorphism {lean}`f : G →* H` has index dividing {lean}`Nat.card H`; this is
only informative for finite {lean}`H`, as {lean}`Nat.card H = 0` otherwise. -/
theorem index_ker_dvd_card {G H : Type*} [Group G] [Group H] (f : G →* H) :
    f.ker.index ∣ Nat.card H := by
  rw [Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

/-- The kernel of a permutation representation on a finite type {lean}`α` has index dividing
{forward_lean}`(Nat.card α).factorial`. -/
theorem index_ker_dvd_factorial {G α : Type*} [Group G] [Finite α] (f : G →* Equiv.Perm α) :
    f.ker.index ∣ (Nat.card α).factorial := by
  rw [← Nat.card_perm]
  exact f.index_ker_dvd_card

end MonoidHom
