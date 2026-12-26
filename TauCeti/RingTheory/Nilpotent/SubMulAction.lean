/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.RingTheory.Nilpotent.Defs

set_option doc.verso true

/-!
# Nilpotent elements under conjugation by units

Conjugation by a unit $`u` of a monoid with zero $`M` sends $`a` to $`u a u^{-1}`, so it carries
$`a^n = 0` to $`(u a u^{-1})^n = u a^n u^{-1} = 0`. The nilpotent elements therefore form a
sub-$`G`-set {forward}`TauCeti.nilpotentSubMulAction` of $`M` for the conjugation action of
$`\operatorname{ConjAct}(M^\times)` on $`M`. When $`M` is the endomorphism ring of a vector
space $`V` over a field $`K`, that is
{name (scope := "Mathlib.Algebra.Module.LinearMap.End")}`Module.End`
applied to $`K` and $`V`, its orbits are the conjugacy classes of nilpotent endomorphisms, and its
stabilizers their centralizers in the general linear group.
-/

public section

namespace TauCeti

variable (M : Type*) [MonoidWithZero M]

/-- The nilpotent elements of a monoid with zero {lean}`M`, as a subset stable under conjugation by
the units of {lean}`M`. -/
def nilpotentSubMulAction : SubMulAction (ConjAct Mˣ) M where
  carrier := {a | IsNilpotent a}
  smul_mem' u a := fun ⟨k, hk⟩ ↦
    ⟨k, by rw [← smul_pow', hk, ConjAct.units_smul_def, mul_zero, zero_mul]⟩

variable {M} in
@[simp]
theorem mem_nilpotentSubMulAction {a : M} : a ∈ nilpotentSubMulAction M ↔ IsNilpotent a :=
  Iff.rfl

end TauCeti
