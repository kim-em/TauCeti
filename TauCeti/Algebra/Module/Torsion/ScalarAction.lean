/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar actions on modules killed by an ideal

Let $`A` be a $`k`-algebra and $`N` an $`A`-module killed by an ideal $`J`. Elements of $`A` that
are congruent modulo $`J` act in the same way on $`N`. In particular, if
$`a \cdot f \equiv c \cdot f` modulo $`J` for a scalar $`c : k`, then $`a` acts as $`c` on every
vector fixed by $`f`, and if $`f \cdot a \equiv c \cdot f` modulo $`J`, then $`f \cdot a` acts as
$`c \cdot f` on all of $`N`.

## Main results

* {forward}`Module.IsTorsionBySet.smul_eq_smul_of_smul_eq_self`: on a vector fixed by $`f`, $`a`
  acts as $`c` when $`a \cdot f \equiv c \cdot f` modulo $`J`.
* {forward}`Module.IsTorsionBySet.smul_smul_eq_smul_smul`: $`f \cdot a \cdot x = c \cdot f \cdot x`
  when $`f \cdot a \equiv c \cdot f` modulo $`J`.
-/

public section

namespace Module.IsTorsionBySet

variable {k A N : Type*} [CommSemiring k] [Ring A] [Algebra k A] {J : Ideal A}
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

/-- On a vector fixed by {lean}`f` in a module killed by {lean}`J`, an element {lean}`a` acts as the
scalar {lean}`c` with $`a \cdot f \equiv c \cdot f` modulo {lean}`J`. -/
theorem smul_eq_smul_of_smul_eq_self (hN : Module.IsTorsionBySet A N J) {f a : A} {c : k}
    (hr : a * f - c • f ∈ J) {n : N} (hn : f • n = n) : a • n = c • n :=
  calc a • n = a • f • n := by rw [hn]
    _ = (a * f - c • f) • n + (c • f) • n := by rw [← add_smul, sub_add_cancel, mul_smul]
    _ = c • n := by rw [@hN n ⟨_, hr⟩, zero_add, smul_assoc, hn]

/-- In a module killed by {lean}`J`, $`f \cdot a` acts as the scalar $`c \cdot f` with
$`f \cdot a \equiv c \cdot f` modulo {lean}`J`. -/
theorem smul_smul_eq_smul_smul (hN : Module.IsTorsionBySet A N J) {f a : A} {c : k}
    (hl : f * a - c • f ∈ J) (x : N) : f • a • x = c • f • x :=
  calc f • a • x = (f * a - c • f) • x + (c • f) • x := by
        rw [← add_smul, sub_add_cancel, mul_smul]
    _ = c • f • x := by rw [@hN x ⟨_, hl⟩, zero_add, smul_assoc]

end Module.IsTorsionBySet
