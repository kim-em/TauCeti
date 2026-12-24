/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.Sidon.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The Erdős–Turán Sidon set

For a prime $`p`, the $`p` natural numbers $`2pk + (k^2 \bmod p)` with $`0 \le k < p` form a Sidon
set contained in $`\{0, \ldots, 2p^2 - 1\}` ({forward}`TauCeti.isSidon_erdosTuranSet`,
{forward}`TauCeti.card_erdosTuranSet`, {forward}`TauCeti.erdosTuranSet_subset_range`). So for
$`N = 2p^2` the set $`\{0, \ldots, N - 1\}` contains a Sidon set of $`\sqrt{N / 2}` elements: along
these $`N`, the order $`\sqrt{N}` of the Erdős–Turán–Lindström upper bound is attained up to the
factor $`\sqrt{2}`.

Write $`r(k) = k^2 \bmod p`, so $`0 \le r k < p`. If two sums of elements agree, then comparing
quotients and remainders on division by $`2p` gives $`k_1 + k_2 = k_3 + k_4` and
$`r k_1 + r k_2 = r k_3 + r k_4`, so $`k_1^2 + k_2^2 \equiv k_3^2 + k_4^2` modulo $`p`. For odd $`p`
these two relations force $`k_1 k_2 \equiv k_3 k_4`, so $`(k_1 - k_3) (k_1 - k_4) \equiv 0` and
$`\{k_1, k_2\} = \{k_3, k_4\}` modulo $`p`, hence as natural numbers below $`p`. For $`p = 2` the
set is {lean}`({0, 5} : Finset ℕ)`.

Primality is needed: for $`p = 4` the set is {lean}`({0, 9, 16, 25} : Finset ℕ)`, and
$`0 + 25 = 9 + 16`.

## Main definitions

* {forward_lean}`TauCeti.erdosTuranSet p`: the set $`\{2pk + (k^2 \bmod p) : 0 \le k < p\}`.

## Main results

* {forward}`TauCeti.isSidon_erdosTuranSet`: for a prime $`p`,
  {forward_lean (ns := TauCeti)}`erdosTuranSet p` is a Sidon set.
* {forward}`TauCeti.card_erdosTuranSet`: {forward_lean (ns := TauCeti)}`erdosTuranSet p` has $`p`
  elements.
* {forward}`TauCeti.erdosTuranSet_subset_range`: the elements of
  {forward_lean (ns := TauCeti)}`erdosTuranSet p` are less than $`2p^2`.

## References

* K. O'Bryant, _A complete annotated bibliography of work related to Sidon sequences_, Electron.
  J. Combin., Dynamic Survey DS11 (2004), §3.5 and the annotation of Erdős–Turán 1941.
* P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. 16 (1941), 212–215.
-/

public section

open Finset

namespace TauCeti

/-- The Erdős–Turán set $`\{2pk + (k^2 \bmod p) : 0 \le k < p\}`. For a prime {lean}`p` it is a
Sidon set of {lean}`p` natural numbers, all less than $`2p^2`. -/
def erdosTuranSet (p : ℕ) : Finset ℕ :=
  (range p).image fun k => 2 * p * k + k ^ 2 % p

/-- Membership in the Erdős–Turán set. -/
@[simp]
theorem mem_erdosTuranSet {p n : ℕ} :
    n ∈ erdosTuranSet p ↔ ∃ k < p, 2 * p * k + k ^ 2 % p = n := by
  simp [erdosTuranSet]

/-- The Erdős–Turán set has {lean}`p` elements, for every {lean}`p`. -/
@[simp]
theorem card_erdosTuranSet (p : ℕ) : #(erdosTuranSet p) = p := by
  rw [erdosTuranSet, card_image_of_injOn, card_range]
  intro k hk l _ h
  have hp : 0 < p := by grind
  have hr {k : ℕ} : k ^ 2 % p < 2 * p := (Nat.mod_lt _ hp).trans_le (by omega)
  simpa [Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt hr] using
    congrArg (· / (2 * p)) h

/-- The elements of the Erdős–Turán set are less than $`2p^2`. -/
theorem erdosTuranSet_subset_range (p : ℕ) : erdosTuranSet p ⊆ range (2 * p ^ 2) := by
  intro n hn
  obtain ⟨k, hk, rfl⟩ := mem_erdosTuranSet.1 hn
  have := Nat.mod_lt (k ^ 2) (by omega : 0 < p)
  rw [mem_range]
  nlinarith

/-- For a prime {lean}`p`, the Erdős–Turán set $`\{2pk + (k^2 \bmod p) : 0 \le k < p\}` is a Sidon
set. -/
theorem isSidon_erdosTuranSet {p : ℕ} (hp : p.Prime) : IsSidon (erdosTuranSet p) := by
  obtain rfl | hodd := hp.eq_two_or_odd
  · decide
  have : Fact p.Prime := ⟨hp⟩
  simp only [isSidon_iff, erdosTuranSet, forall_mem_image, mem_range]
  intro k₁ hk₁ k₂ _ k₃ hk₃ k₄ hk₄ h
  -- Compare quotients and remainders on division by `2p`.
  have hr {k l : ℕ} : k ^ 2 % p + l ^ 2 % p < 2 * p := by
    have := Nat.mod_lt (k ^ 2) hp.pos
    have := Nat.mod_lt (l ^ 2) hp.pos
    omega
  have h' : 2 * p * (k₁ + k₂) + (k₁ ^ 2 % p + k₂ ^ 2 % p) =
      2 * p * (k₃ + k₄) + (k₃ ^ 2 % p + k₄ ^ 2 % p) := by
    linear_combination h
  have hs : k₁ + k₂ = k₃ + k₄ := by
    simpa [Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt hr] using
      congrArg (· / (2 * p)) h'
  have hq : k₁ ^ 2 % p + k₂ ^ 2 % p = k₃ ^ 2 % p + k₄ ^ 2 % p := by
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] using congrArg (· % (2 * p)) h'
  -- Modulo `p`, the sum and the sum of squares determine the pair, since `2 ≠ 0`.
  have hs' := congrArg (Nat.cast : ℕ → ZMod p) hs
  have hq' := congrArg (Nat.cast : ℕ → ZMod p) hq
  push_cast [ZMod.natCast_mod] at hs' hq'
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hprod : (2 : ZMod p) * (((k₁ : ZMod p) - k₃) * ((k₁ : ZMod p) - k₄)) = 0 := by
    linear_combination (k₁ - k₂ - k₃ - k₄ : ZMod p) * hs' + hq'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left h2) with h13 | h14
  · obtain rfl := CharP.natCast_injOn_Iio (ZMod p) p hk₁ hk₃ (sub_eq_zero.1 h13)
    obtain rfl : k₂ = k₄ := by omega
    exact .inl ⟨rfl, rfl⟩
  · obtain rfl := CharP.natCast_injOn_Iio (ZMod p) p hk₁ hk₄ (sub_eq_zero.1 h14)
    obtain rfl : k₂ = k₃ := by omega
    exact .inr ⟨rfl, rfl⟩

/-! ### Examples -/

example : erdosTuranSet 5 = {0, 11, 24, 34, 41} := by decide

example : ¬ IsSidon (erdosTuranSet 4) := by decide

end TauCeti
