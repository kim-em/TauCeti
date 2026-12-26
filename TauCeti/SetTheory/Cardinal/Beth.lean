/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# Beth numbers: cofinality and iterated exponentials

The beth function $`o \mapsto \beth_o` is normal ({name}`Cardinal.isNormal_beth`), and so is its
composite with {name}`Cardinal.ord`. A normal function preserves the cofinality of limit ordinals,
so at a limit ordinal $`o` the cofinality of $`\beth_o` is that of $`o`. In particular, indexing by
the initial ordinal of a regular cardinal $`c` produces a strong limit cardinal
$`\beth_{\operatorname{ord}(c)}` of cofinality exactly $`c`; this is the standard way of producing
strong limit cardinals of prescribed cofinality, which is what size-bounding arguments with cutoff
cardinals need.

The iterated exponential $`\beth_n(\kappa)`, with $`\beth_0(\kappa) = \kappa` and
$`\beth_{n+1}(\kappa) = 2^{\beth_n(\kappa)}`, generalises the finite steps of the beth function:
$`\beth_n(\beth_o) = \beth_{o + n}`.

## Main definitions

* {forward_lean}`Cardinal.iteratedTwoPow κ n`: the iterated exponential $`\beth_n(\kappa)`.

## Main results

* {forward}`Cardinal.isNormal_ord_beth`: $`o \mapsto \operatorname{ord}(\beth_o)` is a normal
  function.
* {forward}`Cardinal.cof_ord_beth`: at a limit ordinal $`o`,
  $`\operatorname{cof}(\operatorname{ord}(\beth_o)) = \operatorname{cof}(o)`.
* {forward}`Cardinal.IsRegular.cof_ord_beth_ord`: for a regular cardinal $`c`,
  $`\operatorname{cof}(\operatorname{ord}(\beth_{\operatorname{ord}(c)})) = c`.
* {forward}`Cardinal.isStrongLimit_beth_ord`: for an infinite cardinal $`c`,
  $`\beth_{\operatorname{ord}(c)}` is a strong limit.
* {forward}`Cardinal.le_iteratedTwoPow`: $`\kappa \le \beth_n(\kappa)`.
* {forward}`Cardinal.iteratedTwoPow_beth`: $`\beth_n(\beth_o) = \beth_{o + n}`.
-/

public section

universe u

open Ordinal Order

namespace Cardinal

/-- The ordinal-valued beth function {lean}`fun o : Ordinal ↦ (ℶ_ o).ord` is normal. -/
theorem isNormal_ord_beth : IsNormal fun o : Ordinal.{u} ↦ (ℶ_ o).ord :=
  isNormal_ord.comp isNormal_beth

/-- At a limit ordinal {lean}`o`, the beth number {lean}`ℶ_ o` has the same cofinality as {lean}`o`.
-/
theorem cof_ord_beth {o : Ordinal.{u}} (ho : IsSuccLimit o) : (ℶ_ o).ord.cof = o.cof :=
  cof_map_of_isNormal isNormal_ord_beth ho

/-- For a regular cardinal {lean}`c`, the beth number indexed by the initial ordinal of {lean}`c`
has cofinality exactly {lean}`c`. -/
theorem IsRegular.cof_ord_beth_ord {c : Cardinal.{u}} (hc : c.IsRegular) :
    (ℶ_ c.ord).ord.cof = c := by
  rw [cof_ord_beth (isSuccLimit_ord hc.aleph0_le), hc.cof_ord]

/-- For an infinite cardinal {lean}`c`, the beth number indexed by the initial ordinal of {lean}`c`
is a strong limit cardinal. -/
theorem isStrongLimit_beth_ord {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) : IsStrongLimit (ℶ_ c.ord) :=
  isStrongLimit_beth.2 (isSuccLimit_ord hc).isSuccPrelimit

/-- The iterated exponential $`\beth_n(\kappa)`: $`\beth_0(\kappa) = \kappa` and
$`\beth_{n+1}(\kappa) = 2^{\beth_n(\kappa)}`. -/
noncomputable def iteratedTwoPow (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => κ
  | n + 1 => 2 ^ iteratedTwoPow κ n

@[simp]
theorem iteratedTwoPow_zero (κ : Cardinal.{u}) : iteratedTwoPow κ 0 = κ :=
  (rfl)

@[simp]
theorem iteratedTwoPow_succ (κ : Cardinal.{u}) (n : ℕ) :
    iteratedTwoPow κ (n + 1) = 2 ^ iteratedTwoPow κ n :=
  (rfl)

/-- The iterated exponential $`\beth_n(\kappa)` is at least {lean}`κ`. -/
theorem le_iteratedTwoPow (κ : Cardinal.{u}) (n : ℕ) : κ ≤ iteratedTwoPow κ n := by
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans (by simpa using (cantor _).le)

/-- Iterating the exponential {lean}`n` times from {lean}`ℶ_ o` gives {lean}`ℶ_ (o + n)`. -/
theorem iteratedTwoPow_beth (o : Ordinal.{u}) (n : ℕ) : iteratedTwoPow (ℶ_ o) n = ℶ_ (o + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedTwoPow_succ, ih, Nat.cast_succ, ← add_assoc, beth_add_one]

end Cardinal
