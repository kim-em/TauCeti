/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.NumberField.ResidueUnits
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue units of a quadratic field modulo a rational integer

Let $`K` be a quadratic number field with discriminant $`D` and quadratic character $`\chi_D`, given
by {name}`TauCeti.Multiquadratic.fundamentalDiscriminantChar` applied to $`D`. For a rational prime
$`p`, the ring $`\mathcal{O} K / p \mathcal{O} K` has $`p^2` elements, and its units are counted by
the decomposition of $`p`:

* if $`p` splits, $`p \mathcal{O} K = \mathfrak{p} \mathfrak{p}'` with
  $`N \mathfrak{p} = N \mathfrak{p}' = p`, and there are $`(p - 1)^2` units;
* if $`p` is inert, $`p \mathcal{O} K` is prime of norm $`p^2`, and there are $`p^2 - 1` units;
* if $`p` ramifies, $`p \mathcal{O} K = \mathfrak{p}^2` with $`N \mathfrak{p} = p`, and there are
  $`p(p - 1)` units.

Since $`\chi_D(p) = 1, -1, 0` in these three cases, all three counts are $`(p - 1) (p - \chi_D(p))`.
Combined with the reduction to primes
{name}`TauCeti.NumberField.card_units_quotient_span_natCast_mul_prod_pow`, this gives, for every
positive integer $`f`,

```
#(𝓞 K ⧸ f 𝓞 K)ˣ = f² ∏_{p ∣ f} (1 - 1/p) (1 - χ_D(p)/p),
```

stated here without denominators. This is the residue-unit factor in the class number formula
for the order $`\mathbb{Z} + f \mathcal{O} K` of conductor $`f`.

## Main results

* {forward}`TauCeti.NumberField.card_units_quotient_span_natCast_of_prime`:
  $`\#(\mathcal{O} K / p \mathcal{O} K)^\times = (p - 1)(p - \chi_D(p))`.
* {forward}`TauCeti.NumberField.card_units_quotient_span_natCast_mul_prod`:
  $`\#(\mathcal{O} K / f \mathcal{O} K)^\times \cdot \prod_{p \mid f} p^2 = f^2 \prod_{p \mid f} (p - 1)(p - \chi_D(p))`.
* {forward}`TauCeti.NumberField.card_units_quotient_span_two`,
  {forward}`TauCeti.NumberField.card_units_quotient_span_three`,
  {forward}`TauCeti.NumberField.card_units_quotient_span_six`,
  {forward}`TauCeti.NumberField.card_units_quotient_span_eight`:
  explicit counts at levels $`2`, $`3`, $`6`, and $`8` in terms of $`\chi_D(2)` and $`\chi_D(3)`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7, proof of Theorem 7.24.
-/

public section

open Ideal Module
open scoped NumberField
open TauCeti.Multiquadratic (fundamentalDiscriminantChar
  fundamentalDiscriminantChar_isQuadratic)
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- If the primes of a quadratic field above {lean}`p` all have norm $`p^k` and there are {lean}`g`
of them, then $`\#(\mathcal{O} K / p \mathcal{O} K)^\times \cdot p^{k g} = p^2 (p^k - 1)^g`. -/
private theorem card_units_quotient_span_mul_pow_eq (hK : finrank ℚ K = 2) {p : ℕ}
    [hp : Fact p.Prime] {k g : ℕ}
    (hN : ∀ 𝔭 : (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K), absNorm 𝔭.val = p ^ k)
    (hg : ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = g) :
    (Nat.card (𝓞 K ⧸ span {(p : 𝓞 K)})ˣ : ℤ) * (p : ℤ) ^ (k * g) =
      p ^ 2 * ((p : ℤ) ^ k - 1) ^ g := by
  have h := card_units_quotient_span_natCast_mul_prod_absNorm (K := K) (p := p)
  simp only [hN, Finset.prod_const, Finset.card_univ] at h
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hg, hK, ← pow_mul] at h
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.out.pos
  have := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast [Nat.cast_sub h1] at this
  exact this

/-- *Residue units modulo a rational prime in a quadratic field.* For a quadratic field {lean}`K`
with discriminant $`D` and a rational prime {lean}`p`,
$`\#(\mathcal{O} K / p \mathcal{O} K)^\times = (p - 1)(p - \chi_D(p))`: this is $`(p - 1)^2`,
$`p^2 - 1` or $`p(p - 1)` according as {lean}`p` splits, is inert or ramifies.
-/
theorem card_units_quotient_span_natCast_of_prime (hK : finrank ℚ K = 2) (p : ℕ)
    [hp : Fact p.Prime] :
    (Nat.card (𝓞 K ⧸ span {(p : 𝓞 K)})ˣ : ℤ) =
      (p - 1) *
        (p - fundamentalDiscriminantChar (NumberField.discr K)
          (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)
          p) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rcases fundamentalDiscriminantChar_isQuadratic
    (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) p with h | h | h
  · -- `p` ramifies: one prime above `p`, of norm `p`.
    have hmem := (Multiquadratic.fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mp h
    have key := card_units_quotient_span_mul_pow_eq (K := K) hK (k := 1)
      (fun 𝔭 ↦ by rw [pow_one]; exact NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hmem 𝔭.val)
      (NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK hmem)
    rw [h]
    refine mul_right_cancel₀ (pow_ne_zero (1 * 1) hp0) ?_
    push_cast
    linear_combination key
  · -- `p` splits: two primes above `p`, each of norm `p`.
    have key := card_units_quotient_span_mul_pow_eq (K := K) hK (k := 1)
      (fun 𝔭 ↦ by
        rw [pow_one, Multiquadratic.absNorm_eq_of_fundamentalDiscriminantChar_discr_ne_neg_one hK
          p 𝔭.val (by rw [h]; decide)])
      ((Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK p).mp h)
    rw [h]
    refine mul_right_cancel₀ (pow_ne_zero (1 * 2) hp0) ?_
    push_cast
    linear_combination key
  · -- `p` is inert: one prime above `p`, of norm `p²`.
    have key := card_units_quotient_span_mul_pow_eq (K := K) hK (k := 2)
      (fun 𝔭 ↦ Multiquadratic.absNorm_eq_sq_of_fundamentalDiscriminantChar_discr_eq_neg_one hK p
        𝔭.val h)
      ((Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).mp h).2
    rw [h]
    refine mul_right_cancel₀ (pow_ne_zero (2 * 1) hp0) ?_
    push_cast
    linear_combination key

/-- *Residue units modulo {lean}`f` in a quadratic field.* For a quadratic field {lean}`K` with
discriminant $`D` and a positive integer {lean}`f`,
$`\#(\mathcal{O} K / f \mathcal{O} K)^\times \cdot \prod_{p \mid f} p^2 = f^2 \prod_{p \mid f} (p - 1)(p - \chi_D(p))`,
that is,
$`\#(\mathcal{O} K / f \mathcal{O} K)^\times = f^2 \prod_{p \mid f} (1 - 1/p)(1 - \chi_D(p)/p)`. -/
theorem card_units_quotient_span_natCast_mul_prod (hK : finrank ℚ K = 2) {f : ℕ} (hf : f ≠ 0) :
    (Nat.card (𝓞 K ⧸ span {(f : 𝓞 K)})ˣ : ℤ) * ∏ p ∈ f.primeFactors, (p : ℤ) ^ 2 =
      f ^ 2 * ∏ p ∈ f.primeFactors,
        ((p : ℤ) - 1) *
          (p - fundamentalDiscriminantChar (NumberField.discr K)
            (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)
            p) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (card_units_quotient_span_natCast_mul_prod_pow (K := K) hf)
  rw [hK] at h
  push_cast at h
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  exact card_units_quotient_span_natCast_of_prime hK p

/-- Explicit residue-unit count $`\#(\mathcal{O} K / (2))^\times = 2 - \chi_D(2)` in a quadratic
field. -/
theorem card_units_quotient_span_two (hK : finrank ℚ K = 2) :
    (Nat.card (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ : ℤ) =
      2 - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) 2 := by
  simpa using card_units_quotient_span_natCast_of_prime hK 2

/-- Explicit residue-unit count $`\#(\mathcal{O} K / (3))^\times = 2 \cdot (3 - \chi_D(3))` in a
quadratic field. -/
theorem card_units_quotient_span_three (hK : finrank ℚ K = 2) :
    (Nat.card (𝓞 K ⧸ span {(3 : 𝓞 K)})ˣ : ℤ) =
      2 * (3 - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) 3) := by
  simpa using card_units_quotient_span_natCast_of_prime hK 3

/-- Explicit residue-unit count
$`\#(\mathcal{O} K / (6))^\times = 2 \cdot (2 - \chi_D(2)) \cdot (3 - \chi_D(3))` in a quadratic
field. -/
theorem card_units_quotient_span_six (hK : finrank ℚ K = 2) :
    (Nat.card (𝓞 K ⧸ span {(6 : 𝓞 K)})ˣ : ℤ) =
      2 * (2 - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) 2) *
        (3 - fundamentalDiscriminantChar (NumberField.discr K)
          (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) 3) := by
  have h := card_units_quotient_span_natCast_mul_prod hK (f := 6) (by decide)
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [hpf, Finset.prod_pair (by decide), Finset.prod_pair (by decide)] at h
  push_cast at h
  linarith

/-- Explicit residue-unit count $`\#(\mathcal{O} K / (8))^\times = 16 \cdot (2 - \chi_D(2))` in a
quadratic field. -/
theorem card_units_quotient_span_eight (hK : finrank ℚ K = 2) :
    (Nat.card (𝓞 K ⧸ span {(8 : 𝓞 K)})ˣ : ℤ) =
      16 * (2 - fundamentalDiscriminantChar (NumberField.discr K)
        (@isFundamentalDiscr_discr K _ _ ⟨hK⟩) 2) := by
  have h := card_units_quotient_span_natCast_mul_prod hK (f := 8) (by decide)
  have hpf : (8 : ℕ).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two
  rw [hpf, Finset.prod_singleton, Finset.prod_singleton] at h
  push_cast at h
  linarith

end TauCeti.NumberField
