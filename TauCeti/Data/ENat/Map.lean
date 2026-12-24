/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Cast.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing natural numbers with {name}`ENat.map`

An element {forward_lean}`(k : ℕ∞)` is often read in {forward_lean}`WithTop α` through
{forward_lean}`ENat.map f` for a cast $`f : \mathbb{N} \to \alpha`, for example
$`\operatorname{ENat.map}((\uparrow) : \mathbb{N} \to \mathbb{R})` reads a valuation with values
in {lean}`ℕ∞` as one with values in {forward_lean}`WithTop ℝ`. These lemmas compare the image of a
natural number $`m` with {forward_lean}`(k : ℕ∞).map f` by comparing $`m` with $`k` in {lean}`ℕ∞`.

## Main results

* {forward}`ENat.coe_le_map_iff`: for strictly monotone $`f`,
  $`f(m) \le \operatorname{map}(f, k) \iff m \le k`.
* {forward}`ENat.coe_eq_map_iff`: for injective $`f`,
  {forward_lean}`(f m : WithTop α) = (k : ℕ∞).map f ↔ (m : ℕ∞) = k`.
* {forward}`ENat.map_natCast_add`, {forward}`ENat.map_natCast_natCast`: the cast
  {forward_lean}`ℕ∞ → WithTop α` is additive, and sends a natural number $`n` to $`n`.
-/

public section

namespace ENat

variable {α : Type*} {f : ℕ → α} {m : ℕ} {k : ℕ∞}

/-- For a strictly monotone {lean}`f`, comparing {lean}`f m` with {lean}`k.map f` in
{lean}`WithTop α` is comparing {lean}`m` with {lean}`k` in {lean}`ℕ∞`. -/
theorem coe_le_map_iff [Preorder α] (hf : StrictMono f) :
    ((f m : α) : WithTop α) ≤ k.map f ↔ (m : ℕ∞) ≤ k := by
  induction k using ENat.recTopCoe <;> simp [hf.le_iff_le, ENat.natCast_le_natCast]

/-- For an injective {lean}`f`, {lean}`f m` equals {lean}`k.map f` in {lean}`WithTop α` exactly when
{lean}`m` equals {lean}`k` in {lean}`ℕ∞`. -/
theorem coe_eq_map_iff (hf : Function.Injective f) :
    ((f m : α) : WithTop α) = k.map f ↔ (m : ℕ∞) = k := by
  induction k using ENat.recTopCoe <;> simp [hf.eq_iff, ENat.natCast_inj]

/-- The cast {lean}`ℕ∞ → WithTop α` is additive. This is {name}`ENat.map_add` for the bundled cast
{lean}`Nat.castAddMonoidHom α`, stated for the unbundled {name}`Nat.cast`. -/
@[simp]
theorem map_natCast_add [AddMonoidWithOne α] (a b : ℕ∞) :
    (a + b).map ((↑) : ℕ → α) = a.map (↑) + b.map (↑) :=
  ENat.map_add (Nat.castAddMonoidHom α) a b

/-- The cast {lean}`ℕ∞ → WithTop α` sends a natural number {lean}`n` to {lean}`n`. -/
theorem map_natCast_natCast [AddMonoidWithOne α] (n : ℕ) :
    (n : ℕ∞).map ((↑) : ℕ → α) = (n : WithTop α) := by
  rw [ENat.map_natCast, WithTop.coe_natCast]

end ENat
