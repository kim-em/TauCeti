/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Divisible
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatible systems of factorial roots

A _compatible system of factorial roots_ in a monoid $`M` is a sequence $`y : \mathbb{N} \to M` with
$`y (n + 1)^{n + 1} = y n` for every $`n`, so that $`y(n)` plays the role of an $`n!`-th root of
$`y(0)`. In an $`\mathbb{N}`-rootable monoid every element $`x` starts one, obtained by taking roots
one after the other.

## Main definitions

* {forward}`TauCeti.factorialRoots` of $`x`: the compatible system of factorial roots of $`x` in an
  $`\mathbb{N}`-rootable monoid, obtained by taking roots one after the other.

## Main results

* {forward}`TauCeti.pow_factorial_div_factorial_eq`: in a compatible system, $`y m^{m! / n!} = y n`
  for $`n \le m`.
* {forward}`TauCeti.pow_succ_factorial_div_succ_factorial_eq`,
  {forward}`TauCeti.pow_succ_factorial_eq`: the same for systems shifted by one, with
  $`y (n + 1)^{n + 2} = y n`, so that $`y n^{n + 1}! = y 0`.
* {forward}`TauCeti.factorialRoots_succ_pow`: {forward}`TauCeti.factorialRoots` of $`x` is a
  compatible system.
-/

public section

open Nat

variable {M : Type*} [Monoid M]

namespace TauCeti

/-- In a compatible system of factorial roots {lean}`y (n + 1) ^ (n + 1) = y n` in a monoid,
{lean}`y n` is the $`(m! / n!)`-th power of {lean}`y m` for $`n \le m`. -/
theorem pow_factorial_div_factorial_eq {y : ℕ → M} (hy : ∀ n, y (n + 1) ^ (n + 1) = y n)
    {n m : ℕ} (hnm : n ≤ m) : y m ^ (m ! / n !) = y n := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Nat.div_self (factorial_pos n), pow_one]
  | succ m hnm ih =>
    rw [factorial_succ, Nat.mul_div_assoc _ (factorial_dvd_factorial hnm), pow_mul, hy, ih]

/-- The shifted form of {name}`TauCeti.pow_factorial_div_factorial_eq`: in a system with
{lean}`y (n + 1) ^ (n + 2) = y n` in a monoid, so that {lean}`y n` plays the role of an
$`(n + 1)!`-th root of {lean}`y 0`, {lean}`y n` is the $`((m + 1)! / (n + 1)!)`-th power of
{lean}`y m` for $`n \le m`. -/
theorem pow_succ_factorial_div_succ_factorial_eq {y : ℕ → M}
    (hy : ∀ n, y (n + 1) ^ (n + 2) = y n) {n m : ℕ} (hnm : n ≤ m) :
    y m ^ ((m + 1)! / (n + 1)!) = y n :=
  pow_factorial_div_factorial_eq (y := fun k => y (k - 1))
    (fun k => by cases k with | zero => simp | succ k => simpa using hy k) (Nat.succ_le_succ hnm)

/-- In a system with {lean}`y 0 = x` and {lean}`y (n + 1) ^ (n + 2) = y n` in a monoid, every
{lean}`y n` is an $`(n + 1)!`-th root of {lean}`x`. -/
theorem pow_succ_factorial_eq {y : ℕ → M} {x : M} (h0 : y 0 = x)
    (hy : ∀ n, y (n + 1) ^ (n + 2) = y n) (n : ℕ) : y n ^ (n + 1)! = x := by
  simpa [h0] using pow_succ_factorial_div_succ_factorial_eq hy (Nat.zero_le n)

/-- The compatible system of factorial roots of {lean}`x` in an $`\mathbb{N}`-rootable monoid,
obtained by taking roots one after the other: {lean}`factorialRoots x 0 = x`, and
$`\operatorname{factorialRoots}(x, n + 1)` is an $`(n + 1)`-th root of {name}`factorialRoots`
applied to {lean}`x` and $`n`, chosen with {name}`Classical.choose`. -/
noncomputable def factorialRoots [IsRootableBy M ℕ] (x : M) : ℕ → M
  | 0 => x
  | n + 1 => Classical.choose (IsRootableBy.exists_root (factorialRoots x n) n.succ_ne_zero)

@[simp]
theorem factorialRoots_zero [IsRootableBy M ℕ] (x : M) : factorialRoots x 0 = x := by
  rw [factorialRoots]

/-- The term of {lean}`factorialRoots x` at level $`n + 1` is the root chosen by
{name}`Classical.choose`. -/
theorem factorialRoots_succ [IsRootableBy M ℕ] (x : M) (n : ℕ) :
    factorialRoots x (n + 1) =
      Classical.choose (IsRootableBy.exists_root (factorialRoots x n) n.succ_ne_zero) := by
  rw [factorialRoots]

@[simp]
theorem factorialRoots_succ_pow [IsRootableBy M ℕ] (x : M) (n : ℕ) :
    factorialRoots x (n + 1) ^ (n + 1) = factorialRoots x n := by
  rw [factorialRoots_succ]
  exact Classical.choose_spec (IsRootableBy.exists_root (factorialRoots x n) n.succ_ne_zero)

end TauCeti
