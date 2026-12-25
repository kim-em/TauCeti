/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import TauCeti.Algebra.AddCircle.FloorDiff
import Mathlib.Data.Int.ModEq
import scripts.DocRoles

set_option doc.verso true

/-!
# The order function of Jacobi-type quotients

Write $`\langle x\rangle = x - \lfloor x\rfloor` for the fractional part of a rational number $`x`.
For a natural number $`c`, this file defines

  $`m_c(x) = \lfloor c \langle x\rangle\rfloor - \lfloor c \langle-x\rangle\rfloor`
  ({forward}`TauCeti.jacobiTypeQuotientOrder`),

a function of $`x` modulo $`\mathbb{Z}`. Its application is proved in
{module -checked}`TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger`: by
Stickelberger's theorem, if $`\psi(x) = \zeta^x` is an additive character of $`\mathbb{F}_p` with
$`\zeta - 1` a uniformizer at a prime $`P` above $`p`, and $`\omega` is the Teichmüller character of
$`P`, then $`m_c(a / (p - 1))` is the order of the Jacobi-type quotient $`J_c(\omega^{-a}, \psi)` at
$`P`, normalised by $`\operatorname{ord}_P(p) = 1`. This file only contains the arithmetic of
$`m_c`, which does not depend on ramification theory.

## Main definitions

* {forward_lean}`TauCeti.jacobiTypeQuotientOrder c x`: the number
  $`m_c(x) = \lfloor c \langle x\rangle\rfloor - \lfloor c \langle-x\rangle\rfloor`.

## Main results

* {forward}`TauCeti.jacobiTypeQuotientOrder_add_intCast`: $`m_c(x + n) = m_c(x)` for every integer
  $`n`.
* {forward}`TauCeti.jacobiTypeQuotientOrder_zero`, {forward}`TauCeti.jacobiTypeQuotientOrder_neg`:
  $`m_c(0) = 0` and $`m_c(-x) = -m_c(x)`.
* {forward}`TauCeti.jacobiTypeQuotientOrder_eq_floorDiff`: $`m_c(x)` is {name}`AddCircle.floorDiff`
  with parameter $`c` at the class of $`x` in $`\mathbb{Q}/\mathbb{Z}`, the form in which its
  distribution relation is stated.
* {forward}`TauCeti.jacobiTypeQuotientOrder_natCast_div_natCast`: for natural numbers $`a` and $`n`,
  $`m_c(a / n) = \lfloor c r / n\rfloor - \lfloor c r' / n\rfloor`, where $`r = a \bmod n` and
  $`r' = (n - r) \bmod n`. For $`n > 0`, $`r'` is the residue of $`-a`; for $`n = 0` both sides are
  $`0`, by Lean's convention $`x / 0 = 0`.
-/

public section

namespace TauCeti

/-- The number $`m_c(x) = \lfloor c \langle x\rangle\rfloor - \lfloor c \langle-x\rangle\rfloor`,
where $`\langle x\rangle = x - \lfloor x\rfloor` is the fractional part. It depends only on
{lean}`x` modulo $`\mathbb{Z}`. Under the hypotheses of
{name (scope := "TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Stickelberger")}`TauCeti.valuation_jacobiTypeQuotient_inv_pow_eq_zpow`
($`\psi(x) = \zeta^x` on $`\mathbb{F}_p` with $`\zeta - 1` a uniformizer at a prime $`P` above $`p`,
and $`\omega` the Teichmüller character of $`P`), $`m_c(a / (p - 1))` is the order of
$`J_c(\omega^{-a}, \psi)` at $`P`, normalised by $`\operatorname{ord}_P(p) = 1`. -/
def jacobiTypeQuotientOrder (c : ℕ) (x : ℚ) : ℤ :=
  ⌊(c : ℚ) * Int.fract x⌋ - ⌊(c : ℚ) * Int.fract (-x)⌋

theorem jacobiTypeQuotientOrder_def (c : ℕ) (x : ℚ) :
    jacobiTypeQuotientOrder c x = ⌊(c : ℚ) * Int.fract x⌋ - ⌊(c : ℚ) * Int.fract (-x)⌋ := by
  unfold jacobiTypeQuotientOrder; rfl

/-- $`m_c(x)` depends only on {lean}`x` modulo $`\mathbb{Z}`. -/
@[simp]
theorem jacobiTypeQuotientOrder_add_intCast (c : ℕ) (x : ℚ) (n : ℤ) :
    jacobiTypeQuotientOrder c (x + n) = jacobiTypeQuotientOrder c x := by
  rw [jacobiTypeQuotientOrder_def, jacobiTypeQuotientOrder_def, Int.fract_add_intCast, neg_add,
    ← Int.cast_neg, Int.fract_add_intCast]

/-- $`m_c(0) = 0`. -/
@[simp]
theorem jacobiTypeQuotientOrder_zero (c : ℕ) : jacobiTypeQuotientOrder c 0 = 0 := by
  simp [jacobiTypeQuotientOrder_def]

/-- $`m_c(-x) = -m_c(x)`. -/
@[simp]
theorem jacobiTypeQuotientOrder_neg (c : ℕ) (x : ℚ) :
    jacobiTypeQuotientOrder c (-x) = -jacobiTypeQuotientOrder c x := by
  rw [jacobiTypeQuotientOrder_def, jacobiTypeQuotientOrder_def, neg_neg, neg_sub]

/-- *$`m_c` at a quotient of natural numbers.* For natural numbers {lean}`a` and {lean}`n`,
$`m_c(a / n) = \lfloor c r / n\rfloor - \lfloor c r' / n\rfloor`, where $`r = a \bmod n` and
$`r' = (n - r) \bmod n`. For $`n > 0`, the fractional parts of $`a / n` and $`-a / n` are $`r / n`
and $`r' / n`, $`r'` being the residue of $`-a`. For $`n = 0` both sides are $`0`, by Lean's
convention $`x / 0 = 0`. -/
theorem jacobiTypeQuotientOrder_natCast_div_natCast (c a n : ℕ) :
    jacobiTypeQuotientOrder c ((a : ℚ) / n) =
      ((c * (a % n) / n : ℕ) : ℤ) - ((c * ((n - a % n) % n) / n : ℕ) : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hfloor (b : ℕ) : ⌊(c : ℚ) * ((b : ℚ) / n)⌋ = ((c * b / n : ℕ) : ℤ) := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Rat.floor_natCast_div_natCast, Int.natCast_div]
  -- the residue of `-a` modulo `n`
  have hmod : (-(a : ℤ)) % n = (((n - a % n) % n : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (Nat.mod_lt a hn).le]
    -- `n - a % n ≡ 0 - a [ZMOD n]`
    have h := Int.modulus_modEq_zero.sub (Int.mod_modEq (a : ℤ) n)
    rw [zero_sub] at h
    exact h.symm
  have hneg : Int.fract (-((a : ℚ) / n)) = (((n - a % n) % n : ℕ) : ℚ) / n := by
    rw [← neg_div, ← Int.cast_natCast (R := ℚ) a, ← Int.cast_neg,
      Int.fract_div_intCast_eq_div_intCast_mod, hmod, Int.cast_natCast]
  rw [jacobiTypeQuotientOrder_def, Int.fract_div_natCast_eq_div_natCast_mod, hneg, hfloor, hfloor]

/-- $`m_c(x)` is the function {name}`AddCircle.floorDiff` with parameter $`c` of the class of
{lean}`x` in $`\mathbb{Q}/\mathbb{Z}`. -/
theorem jacobiTypeQuotientOrder_eq_floorDiff (c : ℕ) (x : ℚ) :
    jacobiTypeQuotientOrder c x = AddCircle.floorDiff c (x : AddCircle (1 : ℚ)) := by
  rw [jacobiTypeQuotientOrder_def, AddCircle.floorDiff_coe, Int.cast_natCast]

end TauCeti
