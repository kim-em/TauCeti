/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Extended natural numbers as extended nonnegative reals

The {name}`WithTop.recTopCoe` expression used for extended hitting-time means agrees with the
canonical coercion from {lean}`ℕ∞` to $`\mathbb{R}\ge0\infty`. The {name}`ENNReal.toReal` of an
element $`v` of {lean}`ℕ∞`, cast to $`\mathbb{R}\ge0\infty`, is the real cast of
$`\operatorname{toNat}(v)`. For a finite set $`s`, casting {name}`Set.encard` of $`s` to
$`\mathbb{R}\ge0\infty` agrees with the natural cast of $`\operatorname{ncard}(s)`
({forward}`Set.Finite.toENNReal_encard`).
-/

public section

open scoped ENNReal

namespace WithTop

/-- Sending infinity to infinity and natural numbers to their casts is {name}`ENat.toENNReal`.
Use explicitly: as a global simp rule, this can leave a cast of {name}`WithTop` infinity that
simp lemmas for {name}`ENat` infinity do not match. -/
theorem recTopCoe_top_natCast_eq_toENNReal (t : WithTop ℕ) :
    t.recTopCoe (⊤ : ℝ≥0∞) (fun n => (n : ℝ≥0∞)) = ENat.toENNReal t := by
  induction t using WithTop.recTopCoe with
  | top => exact ENat.toENNReal_top.symm
  | coe n => exact (ENat.toENNReal_coe n).symm

end WithTop

namespace ENat

/-- The {name}`ENNReal.toReal` of an element of {lean}`ℕ∞`, cast to $`\mathbb{R}\ge0\infty`, is the
real cast of its {name}`toNat`; both are $`0` at {lean}`(⊤ : ℕ∞)`. -/
@[simp]
theorem toReal_toENNReal (v : ℕ∞) : (v : ℝ≥0∞).toReal = (v.toNat : ℝ) := by
  induction v using ENat.recTopCoe <;> simp

end ENat

namespace Set

/-- For a finite set {lean}`s`, casting {lean}`s.encard` from {lean}`ℕ∞` to $`\mathbb{R}\ge0\infty`
equals the natural cast of {lean}`s.ncard`. -/
theorem Finite.toENNReal_encard {α : Type*} {s : Set α} (hs : s.Finite) :
    (s.encard : ℝ≥0∞) = s.ncard := by
  rw [← hs.cast_ncard_eq, ENat.toENNReal_coe]

end Set
