/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.Group.Commute.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Extracting weighted powers from a pair of elements

Call a pair $`(a, b)` in a commutative monoid with zero _primitive of weight $`(m, n)`_ if every
$`\mathcal{l}` with both $`\mathcal{l}^m \mid a` and $`\mathcal{l}^n \mid b` is a unit. When
divisibility is well-founded ({name}`WfDvdMonoid`) and the weights are positive, every pair not both
zero is $`(d^m \cdot a', d^n \cdot b')` for a nonzero $`d` and a pair $`(a', b')` primitive of
weight $`(m, n)`: stripping one non-unit at a time strictly decreases the pair in the lexicographic
order of strict divisibility.

For weight $`(1, 1)` the conclusion amounts to {name}`IsRelPrime` of $`a'` and $`b'`, the extraction
of a greatest common divisor as in {name (scope := "Mathlib.Data.Int.GCD")}`Int.exists_gcd_one`. For
$`\mathbb{Z}` and weight $`(4, 6)` it produces the minimal-pair short Weierstrass equation
$`y^2 = x^3 + Ax + B` of an elliptic curve over $`\mathbb{Q}`, where $`(A, B) \mapsto (u^4A, u^6B)`
is the coefficient freedom of a short equation.

## Main results

* {forward}`TauCeti.exists_eq_pow_mul_and_forall_isUnit_of_pow_dvd`: the statement above.
-/

public section

namespace TauCeti

variable {α : Type*} [CommMonoidWithZero α] [WfDvdMonoid α]

/-- *Every pair not both zero is a weighted power times a primitive pair*: in a monoid with
well-founded divisibility, for positive weights {lean}`m` and {lean}`n` there are $`d \ne 0` and
$`a'`, $`b'` with $`a = d^m \cdot a'`, $`b = d^n \cdot b'`, and every $`\mathcal{l}` with both
$`\mathcal{l}^m \mid a'` and $`\mathcal{l}^n \mid b'` a unit. -/
theorem exists_eq_pow_mul_and_forall_isUnit_of_pow_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {a b : α} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ d a' b' : α, d ≠ 0 ∧ a = d ^ m * a' ∧ b = d ^ n * b' ∧
      ∀ ℓ, ℓ ^ m ∣ a' → ℓ ^ n ∣ b' → IsUnit ℓ := by
  -- Well-founded induction on `(a, b)` in the lexicographic order of strict divisibility,
  -- stripping one non-unit `ℓ` with `ℓ ^ m ∣ a` and `ℓ ^ n ∣ b` at a time.
  suffices ∃ d a' b' : α, a = d ^ m * a' ∧ b = d ^ n * b' ∧
      ∀ ℓ, ℓ ^ m ∣ a' → ℓ ^ n ∣ b' → IsUnit ℓ by
    obtain ⟨d, a', b', ha, hb, hmin⟩ := this
    refine ⟨d, a', b', ?_, ha, hb, hmin⟩
    rintro rfl
    simp [ha, hb, zero_pow hm, zero_pow hn] at h
  obtain ⟨p, hp⟩ : ∃ p : α × α, p = (a, b) := ⟨_, rfl⟩
  induction p using (wellFounded_dvdNotUnit (α := α)).prod_lex (wellFounded_dvdNotUnit (α := α))
    |>.induction generalizing a b with
  | _ p ih =>
  subst hp
  by_cases hmin : ∀ ℓ, ℓ ^ m ∣ a → ℓ ^ n ∣ b → IsUnit ℓ
  · exact ⟨1, a, b, by simp, by simp, hmin⟩
  push Not at hmin
  obtain ⟨ℓ, ⟨a₁, rfl⟩, ⟨b₁, rfl⟩, hℓ⟩ := hmin
  have hne : a₁ ≠ 0 ∨ b₁ ≠ 0 := h.imp right_ne_zero_of_mul right_ne_zero_of_mul
  have hlt : Prod.Lex DvdNotUnit DvdNotUnit (a₁, b₁) (ℓ ^ m * a₁, ℓ ^ n * b₁) := by
    rw [Prod.lex_iff]
    by_cases ha₁ : a₁ = 0
    · exact .inr ⟨by simp [ha₁], hne.resolve_left (not_not.mpr ha₁), ℓ ^ n,
        mt (isUnit_pow_iff hn).mp hℓ, mul_comm _ _⟩
    · exact .inl ⟨ha₁, ℓ ^ m, mt (isUnit_pow_iff hm).mp hℓ, mul_comm _ _⟩
  obtain ⟨d, a', b', ha', hb', hmin'⟩ := ih _ hlt hne rfl
  exact ⟨ℓ * d, a', b', by rw [ha', mul_pow, mul_assoc], by rw [hb', mul_pow, mul_assoc], hmin'⟩

end TauCeti

end
