/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicity and common power-divisibility factorization

The multiplicity of a prime $`p` in $`x^n` is $`n` times its multiplicity in $`x`
({name}`emultiplicity_pow`), giving a divisibility bound on $`x` from a bound on $`x^n`. In
addition, in any monoid, if not every power $`z^n` divides both $`x` and $`y`, one can extract the
maximal common power $`z^n` dividing $`(x, y)` so that the remaining factors are not both divisible
by $`z` (used for coprime-to-$`z` reduction).

## Main results

* {forward}`Prime.pow_succ_dvd_of_pow_mul_add_one_dvd_pow`: for a prime $`p`, if
  $`p^{n \cdot k + 1}` divides $`x^n` then $`p^{k + 1}` divides $`x`.
* {forward}`TauCeti.exists_eq_pow_mul_and_eq_pow_mul_and_not_and_dvd`: in any monoid, if not every
  power $`z^n` divides both $`x` and $`y`, then $`(x, y)` factors as
  $`(z^n \cdot \gamma_0, z^n \cdot \gamma_1)` with $`\gamma_0` and $`\gamma_1` not both divisible by
  $`z`.
-/

public section

section Prime

variable {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α]

/-- For a prime {lean}`p`, if $`p^{n \cdot k + 1}` divides $`x^n` then $`p^{k + 1}` divides
{lean}`x`: the multiplicity of {lean}`p` in $`x^n` is {lean}`n` times that in {lean}`x`. -/
theorem Prime.pow_succ_dvd_of_pow_mul_add_one_dvd_pow {p x : α} (hp : Prime p) {n k : ℕ}
    (h : p ^ (n * k + 1) ∣ x ^ n) : p ^ (k + 1) ∣ x := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_pow hp, Nat.cast_add_one,
    ENat.natCast_add_one_le_iff, Nat.cast_mul] at h
  rw [pow_dvd_iff_le_emultiplicity, Nat.cast_add_one, ENat.natCast_add_one_le_iff]
  exact lt_of_mul_lt_mul_left' h

end Prime

/-- If not every power $`z^n` divides both {lean}`x` and {lean}`y` in a monoid {lean}`M`, then
$`(x, y)` factors as $`(z^n \cdot \gamma_0, z^n \cdot \gamma_1)` with $`\gamma_0` and $`\gamma_1`
not both divisible by {lean}`z`. -/
theorem TauCeti.exists_eq_pow_mul_and_eq_pow_mul_and_not_and_dvd {M : Type*} [Monoid M]
    {z x y : M} (h : ¬ ∀ n : ℕ, z ^ n ∣ x ∧ z ^ n ∣ y) :
    ∃ (n : ℕ) (γ₀ γ₁ : M), x = z ^ n * γ₀ ∧ y = z ^ n * γ₁ ∧ ¬ (z ∣ γ₀ ∧ z ∣ γ₁) := by
  classical
  have hex : ∃ n : ℕ, ¬ (z ^ n ∣ x ∧ z ^ n ∣ y) := not_forall.mp h
  have hm_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
    (h0 ▸ Nat.find_spec hex) ⟨by simp, by simp⟩
  obtain ⟨⟨γ₀, hγ₀⟩, ⟨γ₁, hγ₁⟩⟩ :=
    not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
  refine ⟨Nat.find hex - 1, γ₀, γ₁, hγ₀, hγ₁, ?_⟩
  rintro ⟨⟨r₀, rfl⟩, ⟨r₁, rfl⟩⟩
  have hpow : z ^ (Nat.find hex - 1) * z = z ^ Nat.find hex := by
    rw [← pow_succ, Nat.sub_add_cancel hm_pos]
  exact Nat.find_spec hex
    ⟨⟨r₀, hγ₀.trans (by rw [← mul_assoc, hpow])⟩, ⟨r₁, hγ₁.trans (by rw [← mul_assoc, hpow])⟩⟩
