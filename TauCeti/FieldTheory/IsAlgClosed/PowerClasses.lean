/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`n`-th power classes of an algebraically closed field

For $`n \ne 0`, every unit of an algebraically closed field $`F` is an $`n`-th power, so the
quotient $`F^x / (F^x)^n` is trivial. This is the local count at a complex place of a number field.

## Main results

* {forward}`TauCeti.card_powerClasses_of_isAlgClosed`: $`\#(F^\times / (F^\times)^n) = 1` for
  $`n \ne 0`.
-/

public section

namespace TauCeti

/-- *The {lean}`n`-th power classes of an algebraically closed field.* For $`n \ne 0`, every unit of
an algebraically closed field is an {lean}`n`-th power, so $`F^x / (F^x)^n` is trivial. -/
theorem card_powerClasses_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ}
    (hn : n ≠ 0) : Nat.card (Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = 1 := by
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_one, MonoidHom.range_eq_top]
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : F) (Nat.pos_of_ne_zero hn)
  exact ⟨Units.mk0 y <| (pow_ne_zero_iff hn).1 <| hy ▸ x.ne_zero, Units.ext hy⟩

end TauCeti
