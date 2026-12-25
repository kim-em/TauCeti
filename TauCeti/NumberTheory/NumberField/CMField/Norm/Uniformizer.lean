/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.NumberField.CMField.GaussianNorm
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Ideal.LiesOver
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral norms that are uniformizers in prescribed congruence classes

In a CM number field $`E` containing primitive fourth and seventh roots of unity, we construct for
any nonzero $`R, n : \mathbb{N}` a natural number $`D \equiv -1 (\operatorname{mod}(R))` that is an
integral relative norm $`\alpha \cdot \operatorname{conj}(\alpha)` from $`\mathcal{O} E`, together
with a finite place $`P` prime to $`n` at which $`-D` is a uniformizer.

This supplies the arithmetic input for a quadratic step $`E(\sqrt{\alpha t})` with $`t` totally
real: the uniformizer condition forces ramification of $`E(\sqrt{-D})` at $`P` (away from $`n`),
while the relative norm and congruence conditions control the local splitting at the remaining
places.

## Main results

* {forward}`IsPrimitiveRoot.exists_mul_ringOfIntegersComplexConj_eq`: every integer
  $`x^2 + x \cdot y + 2 \cdot y^2` for $`x, y : \mathbb{Z}` is an integral relative norm
  $`z \cdot \operatorname{conj}(z)` when $`E` contains a primitive seventh root of unity.
* {forward}`IsPrimitiveRoot.exists_norm_uniformizer`: existence of $`D`, $`\alpha`, and $`P` with
  $`R \mid D + 1`, $`\alpha \cdot \operatorname{conj}(\alpha) = D`,
  $`(n : \mathcal{O} E) \notin P`, and
  {name}`IsDedekindDomain.HeightOneSpectrum.valuation` of $`P` on $`E` sends $`-D` to
  {name}`WithZero.exp` of $`-1`.

## Provenance

Adapted from the source's lemma New.GaloisRep.exists_norm_uniformiser in
[src/Lib/GaloisRep/Main/QuadraticStep.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/Main/QuadraticStep.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalised to primitive fourth and seventh roots of
unity without requiring $`4 \mid R`.
-/

public section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField

namespace IsPrimitiveRoot

/-- In a CM field containing a primitive seventh root of unity, every integer of the form
$`x^2 + x \cdot y + 2 \cdot y^2` for $`x, y : \mathbb{Z}` is an integral relative norm
$`z \cdot \operatorname{conj}(z)`. -/
theorem exists_mul_ringOfIntegersComplexConj_eq {E : Type*} [Field E]
    [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ζ₇ : E} (h₇ : IsPrimitiveRoot ζ₇ 7)
    (x y : ℤ) :
    ∃ z : 𝓞 E, z * ringOfIntegersComplexConj E z = ((x ^ 2 + x * y + 2 * y ^ 2 : ℤ) : 𝓞 E) := by
  let η : 𝓞 E := h₇.toInteger
  have hη : IsPrimitiveRoot η 7 := h₇.toInteger_isPrimitiveRoot
  obtain ⟨hadd, hmul⟩ := add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven hη
  refine ⟨(x : 𝓞 E) + (y : 𝓞 E) * -(η + η ^ 2 + η ^ 4), ?_⟩
  rw [map_add, map_mul, map_intCast, map_intCast]
  push_cast
  linear_combination (x : 𝓞 E) * (y : 𝓞 E) * hadd + (y : 𝓞 E) ^ 2 * hmul

/-- Given nonzero $`R, n : \mathbb{N}` in a CM number field {lean}`E` containing primitive fourth
and seventh roots of unity, there exist $`D : \mathbb{N}`, $`\alpha : \mathcal{O} E`, and a finite
place $`P` of {lean}`E` with $`R \mid D + 1`, $`\alpha \cdot \operatorname{conj}(\alpha) = D`,
$`(n : \mathcal{O} E) \notin P`, and {name}`IsDedekindDomain.HeightOneSpectrum.valuation` of $`P` on
{lean}`E` sends $`-D` to {name}`WithZero.exp` of $`-1`. -/
theorem exists_norm_uniformizer {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {R n : ℕ} (hR : R ≠ 0) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : HeightOneSpectrum (𝓞 E)),
      R ∣ D + 1 ∧ α * ringOfIntegersComplexConj E α = D ∧ (n : 𝓞 E) ∉ P.asIdeal ∧
      P.valuation E (-(D : E)) = WithZero.exp (-1) := by
  let R' : ℕ := Nat.lcm 4 R
  have hR' : R' ≠ 0 := Nat.lcm_ne_zero (by decide) hR
  obtain ⟨j, b, hb_odd, hRb⟩ := Nat.exists_eq_two_pow_mul_odd hR'
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC_mod4 : C % 4 = 3 := by obtain ⟨t, rfl⟩ := hb_odd; dsimp [C]; ring_nf; omega
  have hC_cop : C.Coprime R' := hRb ▸
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right j).mul_right (by simp [C])
  have : NeZero R' := ⟨hR'⟩
  obtain ⟨q, hq_gt, hq, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (-ZMod.unitOfCoprime C hC_cop)⁻¹.isUnit
      (C * n * Ideal.absNorm (differentIdeal ℤ (𝓞 E)))
  have hD' : R' ∣ C * q + 1 :=
    (ZMod.natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have hq_mod4 : q % 4 ≠ 3 := by
    have h4D : (C * q + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_lcm_left 4 R).trans hD')
    rw [Nat.add_mod, Nat.mul_mod, hC_mod4] at h4D; omega
  obtain ⟨β, hβ⟩ := h₇.exists_mul_ringOfIntegersComplexConj_eq 1 (2 * b)
  obtain ⟨γ, hγ⟩ := hq.exists_mul_ringOfIntegersComplexConj_eq hq_mod4 h₄
  obtain ⟨M, hM_prime, hM_ne, hMq⟩ := NumberField.exists_prime_ne_zero_liesOver (K := E) q hq
  let P : HeightOneSpectrum (𝓞 E) := ⟨M, hM_prime, hM_ne⟩
  have : P.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := hMq
  have hdiff_pos : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 E)) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot)
  have h_ndvd : ¬ q ∣ C * n * Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := fun h ↦
    not_le_of_gt hq_gt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by dsimp [C]; omega)
      (Nat.pos_of_ne_zero hn)) hdiff_pos) h)
  obtain ⟨⟨hq_C, hq_n⟩, hq_diff⟩ :
      (¬ q ∣ C ∧ ¬ q ∣ n) ∧ ¬ q ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := by
    simpa [hq.dvd_mul, not_or] using h_ndvd
  have hP_ndvd : ¬ P.asIdeal ∣ differentIdeal ℤ (𝓞 E) := fun h ↦
    hq_diff ((Ideal.natCast_mem_iff_dvd_of_liesOver P.asIdeal).mp
      (Ideal.dvd_iff_le.mp h (differentIdeal ℤ (𝓞 E)).absNorm_mem))
  have : Algebra.IsUnramifiedAt ℤ P.asIdeal := not_dvd_differentIdeal_iff.mp hP_ndvd
  refine ⟨C * q, β * γ, P, (Nat.dvd_lcm_right 4 R).trans hD', ?_,
    (Ideal.natCast_mem_iff_dvd_of_liesOver P.asIdeal).not.mpr hq_n, ?_⟩
  · rw [map_mul, mul_mul_mul_comm, hβ, hγ]; push_cast [C]; ring
  · have hC_val : P.valuation E (C : E) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 E) E) C, P.valuation_of_algebraMap]
      exact P.intValuation_eq_one_iff.mpr
        ((Ideal.natCast_mem_iff_dvd_of_liesOver P.asIdeal).not.mpr hq_C)
    have hq_val : P.valuation E (q : E) = WithZero.exp (-1) := by
      rw [← map_natCast (algebraMap (𝓞 E) E) q, P.valuation_of_algebraMap]
      exact P.intValuation_natCast_of_isUnramifiedAt
    simp [Nat.cast_mul, map_mul, hC_val, hq_val]

end IsPrimitiveRoot
