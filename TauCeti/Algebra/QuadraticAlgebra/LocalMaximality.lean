/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import TauCeti.Data.Int.DivMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximality of quadratic orders at a prime

For integers $`a` and $`b`, Mathlib proves that {forward_lean}`QuadraticAlgebra ℤ a b` (the ring
$`\mathbb{Z}[\omega]` with $`\omega^2 = a + b \omega`) is integrally closed exactly when its
discriminant $`b^2 + 4a` is a fundamental discriminant
({name}`QuadraticAlgebra.Int.isIntegrallyClosed_iff`). A fundamental discriminant is one that is
$`0` or $`1` modulo $`4` and, for no prime $`p`, of the form $`p^2 e` with $`e` again $`0` or $`1`
modulo $`4` ({name}`Int.isFundamentalDiscr_iff_forall_prime`). This file proves the local form of
that statement, one prime at a time: {forward_lean}`QuadraticAlgebra ℤ a b` is maximal at the prime
$`p`, in the sense of {name}`TauCeti.IntegralOrder.IsMaximalAt`, exactly when its discriminant is
not $`p^2 e` with $`e` congruent to $`0` or $`1` modulo $`4`. For odd $`p` the condition on $`e` is
automatic, and maximality at $`p` says that $`p^2` does not divide the discriminant.

The proof works inside {forward_lean}`QuadraticAlgebra ℚ a b`, where maximality at $`p` says that
every integral element with a $`p`-power multiple in the order lies in the order
({name}`TauCeti.IntegralOrder.isMaximalAt_iff_forall_isIntegral`). Mathlib supplies the two halves:
a factorisation $`p^2 e` gives an integral element $`z \notin \mathbb{Z}[\omega]` with
$`p z \in \mathbb{Z}[\omega]` ({name}`QuadraticAlgebra.Int.exists_isIntegral_notMem_of_sq_mul`), and
the denominator $`d` of the $`\omega`-coordinate of an integral element $`z` factors the
discriminant as $`d^2 e` with $`e` congruent to $`0` or $`1` modulo $`4`
({name}`QuadraticAlgebra.Int.exists_im_den_sq_mul`). If $`p^k z \in \mathbb{Z}[\omega]`, then $`d`
is a power of $`p`, so $`d = 1` unless the discriminant has the excluded form.

## Main results

* {forward}`QuadraticAlgebra.Int.isMaximalAt_iff`: {forward_lean}`QuadraticAlgebra ℤ a b` is maximal
  at the prime $`p` iff $`\operatorname{discr}(a, b)` is not $`p^2 e` with {forward_lean}`e % 4 = 0`
  or {forward_lean}`e % 4 = 1`.
* {forward}`QuadraticAlgebra.Int.isMaximalAt_iff_not_sq_dvd`: for an odd prime $`p`, it is maximal
  at $`p` iff $`p^2 \nmid \operatorname{discr}(a, b)`.
-/

public section

namespace QuadraticAlgebra.Int

open TauCeti.IntegralOrder

variable {a b : ℤ} {p : ℕ}

/-- *Maximality of a quadratic order at a prime.* {lean}`QuadraticAlgebra ℤ a b` is maximal at the
prime {lean}`p` exactly when its discriminant $`b^2 + 4a` is not $`p^2 e` with $`e` congruent to
$`0` or $`1` modulo $`4`. -/
theorem isMaximalAt_iff (hp : p.Prime) :
    IsMaximalAt (p : ℤ) (QuadraticAlgebra ℤ a b) ↔
      ¬ ∃ e : ℤ, discr a b = (p : ℤ) ^ 2 * e ∧ (e % 4 = 0 ∨ e % 4 = 1) := by
  -- transport to the image `Λ` of `ℤ[ω]` in `QuadraticAlgebra ℚ a b`
  let φ := IsScalarTower.toAlgHom ℤ (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b)
  let e := AlgEquiv.ofInjective φ (FaithfulSMul.algebraMap_injective _ _)
  have : Module.Finite ℤ φ.range := .equiv e.toLinearEquiv
  have hmem (x : QuadraticAlgebra ℚ a b) :
      x ∈ φ.range ↔ x ∈ Set.range (algebraMap (QuadraticAlgebra ℤ a b) _) := by
    rw [AlgHom.mem_range, Set.mem_range]
    simp only [φ, IsScalarTower.toAlgHom_apply]
  rw [isMaximalAt_congr e, isMaximalAt_iff_forall_isIntegral hp.ne_zero]
  refine ⟨fun h ⟨e, he, he'⟩ ↦ ?_, fun h x hx k hk ↦ ?_⟩
  · obtain ⟨z, hz, hpz, hz'⟩ :=
      exists_isIntegral_notMem_of_sq_mul (d := p) (by simpa using hp.one_lt) he he'
    exact hz' ((hmem z).1 (h z hz 1 ((hmem _).2 (by simpa using hpz))))
  rw [hmem, mem_range_iff_im_mem_range hx]
  -- the denominator of the `ω`-coordinate divides `pᵏ`, so it is a power of `p`
  obtain ⟨y, hy⟩ := (hmem _).1 hk
  have hden : x.im.den ∣ p ^ k := by
    have him : (y.im : ℚ) = (p : ℚ) ^ k * x.im := by
      have h := congr_arg QuadraticAlgebra.im hy
      rwa [im_algebraMap, QuadraticAlgebra.im_smul, zsmul_eq_mul, Int.cast_pow,
        Int.cast_natCast] at h
    have hx' : x.im = Rat.divInt y.im ((p : ℤ) ^ k) := by
      rw [Rat.divInt_eq_div, him]
      field_simp [pow_ne_zero k (Nat.cast_ne_zero.2 hp.ne_zero : (p : ℚ) ≠ 0)]
      push_cast
      ring
    exact Int.natCast_dvd_natCast.1 (by simpa [hx'] using Rat.den_dvd y.im ((p : ℤ) ^ k))
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 hden
  obtain ⟨e, he, he'⟩ := exists_im_den_sq_mul hx
  rcases i with _ | i
  · exact ⟨x.im.num, by simp [(Rat.den_eq_one_iff _).1 (by simpa using hi)]⟩
  · refine absurd ⟨((p : ℤ) ^ i) ^ 2 * e, ?_, Int.sq_mul_emod_four_eq_zero_or_one he' _⟩ h
    rw [he, hi]
    push_cast
    ring

/-- *Maximality of a quadratic order at an odd prime.* For an odd prime {lean}`p`, the order
{lean}`QuadraticAlgebra ℤ a b` is maximal at {lean}`p` exactly when $`p^2` does not divide its
discriminant. -/
theorem isMaximalAt_iff_not_sq_dvd (hp : p.Prime) (hp2 : p ≠ 2) :
    IsMaximalAt (p : ℤ) (QuadraticAlgebra ℤ a b) ↔ ¬ (p : ℤ) ^ 2 ∣ discr a b := by
  rw [isMaximalAt_iff hp]
  refine not_congr ⟨fun ⟨e, he, _⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, he, ?_⟩⟩
  -- `p² ≡ 1 (mod 4)`, so `e` has the residue of `discr a b` modulo `4`
  have hodd : (p : ℤ) ^ 2 % 4 = 1 :=
    Int.sq_emod_four_eq_one_of_odd (by exact_mod_cast hp.odd_of_ne_two hp2)
  have h := discr_emod_four_eq_zero_or_one a b
  rw [he, Int.mul_emod, hodd, one_mul, Int.emod_emod] at h
  exact h

end QuadraticAlgebra.Int
