/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.FractionalIdeal.Inverse
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Radical
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverting a factor of an ideal and its conjugate

For a nonzero ideal $`I` of a domain $`R` and $`J = I e(I)` with $`I` supported at primes containing
an element $`b` coprime to $`e(b)`, the inverse of $`I` is $`I^{-1} = 1 + (e b)^j J^{-1}` for any
$`j` with $`(b \cdot e(b))^j \in J`, where $`1` is the unit fractional ideal $`R`
({forward}`Ideal.conjugate_factor_inv_eq`). It is the case $`C = e(I)`, $`a = (e b)^j` of the
inverse formula $`I^{-1} = 1 + a (I C)^{-1}` for $`a \in C` coprime to $`I`
({name}`Ideal.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv`).

The statement does not need $`I` to be invertible. It is adapted from Tau Ceti PR #50771 by
sqrt-of-2.
-/

public section

open scoped nonZeroDivisors

namespace Ideal

/-- The inverse of a factor {lean}`I` whose primes all contain {lean}`b`, with {lean}`b` coprime to
{lean}`e b`, is the sum of the unit fractional ideal {lean}`R` and the inverse of {lean}`J` scaled
by the conjugate power {lean}`(e b)^j`. Here {lean}`J` is the product of {lean}`I` and its image
under {lean}`e`, and contains {lean}`(b * e b)^j`. -/
theorem conjugate_factor_inv_eq {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (e : R →+* R) {J : Ideal R} {b : R} {j : ℕ}
    (hprod : I * I.map e = J) (hsupport : ∀ P : Ideal R, P.IsPrime → I ≤ P → b ∈ P)
    (hb : IsCoprime b (e b)) (hj : (b * e b) ^ j ∈ J) :
    (I : FractionalIdeal R⁰ K)⁻¹ =
      1 + FractionalIdeal.spanSingleton R⁰ (algebraMap R K ((e b) ^ j)) *
        (J : FractionalIdeal R⁰ K)⁻¹ := by
  have hcop : I ⊔ span {(e b) ^ j} = ⊤ :=
    sup_span_singleton_pow_eq_top_of_forall_prime hb hsupport j
  have hcop' : I.map e ⊔ span {b ^ j} = ⊤ :=
    sup_span_singleton_pow_eq_top_of_forall_prime hb.symm
    (fun P hP hIP ↦ hsupport (P.comap e) (hP.comap e) (map_le_iff_le_comap.mp hIP)) j
  have hin : (e b) ^ j ∈ I.map e := by
    refine (span_singleton_le_iff_mem _).mp (le_of_sup_eq_top_of_mul_le hcop' ?_)
    rw [span_singleton_mul_span_singleton, ← mul_pow, span_singleton_le_iff_mem]
    exact (mul_le_right (I := I)) (hprod ▸ hj)
  obtain ⟨hb₀, heb₀⟩ := hb.ne_zero_and_map_ne_zero
  have hI : I ≠ ⊥ := fun h ↦
    pow_ne_zero _ (mul_ne_zero hb₀ heb₀) (mem_bot.mp (by simpa [← hprod, h] using hj))
  exact hprod ▸ I.inv_coeIdeal_eq_one_add_spanSingleton_mul_inv K hin hcop hI

end Ideal
