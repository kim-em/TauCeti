/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
-- `Module.IsUnimodular` occurs in the statement of the count of unimodular vectors.
public import Mathlib.LinearAlgebra.Unimodular
import Mathlib.Algebra.Group.Pi.Units
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.Ideal.Quotient.Totient
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler's totient for ideals of a Dedekind domain

For an ideal $`I` of an infinite Dedekind domain $`R` whose quotient $`R / I` is finite, this file
counts the units of $`R / I` in terms of the absolute norm $`N` = {name}`Ideal.absNorm`:
$`\#(R / I)^\times = N I \cdot \prod_{\mathfrak{p} \mid I} (1 - (N \mathfrak{p})^{-1})`, the product
running over the height-one primes dividing $`I`. For $`R = \mathbb{Z}` this is Euler's product
formula for the totient. More generally, the unimodular vectors of $`(R / I)^n`, which for $`n = 1`
are the units, number $`N I^n \cdot \prod_{\mathfrak{p} \mid I} (1 - (N \mathfrak{p})^{-n})`; for
$`n = 2` this is Jordan's totient $`J_2` of $`I`, the index of the congruence level $`K_1(I)` in
$`\operatorname{GL}_2(R)`.

The set of primes dividing $`I` is passed as a {name}`Finset` $`S` together with the
characterisation
{lean}`∀ {R : Type} [CommRing R] [IsDedekindDomain R] (I : Ideal R) (S : Finset (IsDedekindDomain.HeightOneSpectrum R)), ∀ v, v ∈ S ↔ v.asIdeal ∣ I`,
so that any concrete description of the prime divisors of $`I` can be used directly.

The computation is local: by the Chinese remainder theorem $`(R / I)^x` splits into the units of the
quotients $`R / \mathfrak{p}^e`, which are counted by
{name}`Ideal.card_units_quotient_pow_mul_card_quotient` for a maximal ideal of an arbitrary
commutative ring, and the unimodular vectors split in the same way
({name}`Ideal.card_isUnimodular_quotient_pow_mul_card_quotient_pow`).

## Main results

* {forward}`Ideal.card_units_quotient_mul_prod_absNorm`:
  $`\#(R / I)^\times \cdot \prod_{\mathfrak{p} \in S} N \mathfrak{p} = N I \cdot \prod_{\mathfrak{p} \in S} (N \mathfrak{p} - 1)`
  in $`\mathbb{N}`, the analogue of {name}`Nat.totient_mul_prod_primeFactors`.
* {forward}`Ideal.card_units_quotient_eq_absNorm_mul_prod`:
  $`\#(R / I)^\times = N I \cdot \prod_{\mathfrak{p} \in S} (1 - (N \mathfrak{p})^{-1})` in any
  field of characteristic zero, the analogue of {name}`Nat.totient_eq_mul_prod_factors`.
* {forward}`Ideal.card_isUnimodular_quotient_mul_prod_absNorm_pow`:
  $`\#\{v \in (R / I)^n \text{ unimodular}\} \cdot \prod_{\mathfrak{p} \in S} N \mathfrak{p}^n = N I^n \cdot \prod_{\mathfrak{p} \in S} (N \mathfrak{p}^n - 1)`
  in $`\mathbb{N}`.
-/

public section

open IsDedekindDomain

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]

private theorem card_units_quotient_mul_prod_absNorm_of_prod_eq (I : Ideal R)
    {S : Finset (HeightOneSpectrum R)} {e : HeightOneSpectrum R → ℕ} (he : ∀ v ∈ S, e v ≠ 0)
    (hprod : ∏ v ∈ S, v.asIdeal ^ e v = I) : Nat.card (R ⧸ I)ˣ * ∏ v ∈ S, absNorm v.asIdeal =
      absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1) := by
  let φ := HeightOneSpectrum.quotientEquivPiOfProdEq I (fun v : S ↦ (v : HeightOneSpectrum R))
    (fun v ↦ e v) Subtype.coe_injective.pairwise_ne ((Finset.prod_coe_sort S _).trans hprod)
  rw [Nat.card_congr ((Units.mapEquiv φ.toMulEquiv).trans MulEquiv.piUnits).toEquiv, Nat.card_pi,
    Finset.prod_coe_sort S fun v ↦ Nat.card (R ⧸ v.asIdeal ^ e v)ˣ, ← hprod, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  simpa only [absNorm_eq_natCard] using
    card_units_quotient_pow_mul_card_quotient v.asIdeal (he v hv)

/-- *Euler's totient for ideals*, multiplicative form: if {lean}`S` is the set of height-one primes
dividing {lean}`I` and $`R / I` is finite, then
$`\#(R / I)^\times \cdot \prod_{\mathfrak{p} \in S} N \mathfrak{p} = N I \cdot \prod_{\mathfrak{p} \in S} (N \mathfrak{p} - 1)`.
This is the analogue of {name}`Nat.totient_mul_prod_primeFactors`; for the form with the factors
$`1 - (N \mathfrak{p})^{-1}` in a field, see
{forward}`Ideal.card_units_quotient_eq_absNorm_mul_prod`. -/
theorem card_units_quotient_mul_prod_absNorm (I : Ideal R) [Finite (R ⧸ I)]
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    Nat.card (R ⧸ I)ˣ * ∏ v ∈ S, absNorm v.asIdeal =
      absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1) := by
  obtain ⟨e, he, hprod⟩ :=
    exists_prod_asIdeal_pow_eq (fun h ↦ (absNorm_ne_zero_iff I).mpr ‹_› (by rw [h, map_zero])) hS
  exact card_units_quotient_mul_prod_absNorm_of_prod_eq I he hprod

/-- *Euler's totient for ideals*: if {lean}`S` is the set of height-one primes dividing {lean}`I`
and $`R / I` is finite, then
$`\#(R / I)^\times = N I \cdot \prod_{\mathfrak{p} \in S} (1 - (N \mathfrak{p})^{-1})` in any field
of characteristic zero. This is the analogue of {name}`Nat.totient_eq_mul_prod_factors`, which is
stated over $`\mathbb{Q}` only; the identity in $`\mathbb{N}`, free of inverses, is
{name}`Ideal.card_units_quotient_mul_prod_absNorm`. -/
theorem card_units_quotient_eq_absNorm_mul_prod {F : Type*} [Field F] [CharZero F] (I : Ideal R)
    [Finite (R ⧸ I)] {S : Finset (HeightOneSpectrum R)} (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    (Nat.card (R ⧸ I)ˣ : F) = absNorm I * ∏ v ∈ S, (1 - (absNorm v.asIdeal : F)⁻¹) := by
  have hN (v) (hv : v ∈ S) : absNorm v.asIdeal ≠ 0 :=
    ne_zero_of_dvd_ne_zero ((absNorm_ne_zero_iff I).mpr ‹_›) (map_dvd absNorm ((hS v).mp hv))
  have hN' (v) (hv : v ∈ S) : (absNorm v.asIdeal : F) ≠ 0 := Nat.cast_ne_zero.mpr (hN v hv)
  have key (v) (hv : v ∈ S) :
      (1 - (absNorm v.asIdeal : F)⁻¹) * absNorm v.asIdeal = (absNorm v.asIdeal - 1 : ℕ) := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ (hN' v hv), Nat.cast_pred (Nat.pos_of_ne_zero (hN v hv))]
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hN') ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl key]
  exact_mod_cast card_units_quotient_mul_prod_absNorm I hS

/-- *Unimodular vectors modulo an ideal*: if {lean}`S` is the set of height-one primes dividing
{lean}`I`, $`R / I` is finite and {lean}`ι` is a finite index type with $`n` elements, then
$`\#\{v : \iota \to R / I \mid v \text{ unimodular}\} \cdot \prod_{\mathfrak{p} \in S} N \mathfrak{p}^n = N I^n \cdot \prod_{\mathfrak{p} \in S} (N \mathfrak{p}^n - 1)`.
For $`n = 1` the unimodular vectors are the units, and this is
{name}`Ideal.card_units_quotient_mul_prod_absNorm`; for $`n = 2` they are the bottom rows of
$`\operatorname{GL}_2(R / I)`.
-/
theorem card_isUnimodular_quotient_mul_prod_absNorm_pow (I : Ideal R) [Finite (R ⧸ I)]
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) (ι : Type*)
    [Fintype ι] :
    Nat.card {x : ι → R ⧸ I // Module.IsUnimodular (R ⧸ I) x} *
        ∏ v ∈ S, absNorm v.asIdeal ^ Fintype.card ι =
      absNorm I ^ Fintype.card ι * ∏ v ∈ S, (absNorm v.asIdeal ^ Fintype.card ι - 1) := by
  obtain ⟨e, he, hprod⟩ :=
    exists_prod_asIdeal_pow_eq (fun h ↦ (absNorm_ne_zero_iff I).mpr ‹_› (by rw [h, map_zero])) hS
  -- By the Chinese remainder theorem the count is the product of the counts modulo `𝔭 ^ e 𝔭`.
  let φ := HeightOneSpectrum.quotientEquivPiOfProdEq I (fun v : S ↦ (v : HeightOneSpectrum R))
    (fun v ↦ e v) Subtype.coe_injective.pairwise_ne ((Finset.prod_coe_sort S _).trans hprod)
  rw [TauCeti.Module.card_isUnimodular_congr ι φ.symm, TauCeti.Module.card_isUnimodular_pi,
    Finset.prod_coe_sort S fun v ↦
      Nat.card {x : ι → R ⧸ v.asIdeal ^ e v // Module.IsUnimodular (R ⧸ v.asIdeal ^ e v) x},
    ← hprod, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  simpa only [absNorm_eq_natCard] using
    card_isUnimodular_quotient_pow_mul_card_quotient_pow v.asIdeal (he v hv) ι

end Ideal
