/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.JacobiSum.Quartic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Primary
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.JacobiSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi sum of a quartic character

Let $`K = \mathbb{Q}(i)`, given as a number field with
{lean}`fun (K : Type) [Field K] [NumberField K] => IsCyclotomicExtension {4} ℚ K`, so that
$`\mathcal{O} K = \mathbb{Z}[i]`, and let $`\chi` be a multiplicative character on a finite field
$`F` with $`q` elements, with values in $`\mathcal{O} K`. This file shows that the normalised Jacobi
sum $`-\chi (-1) J(\chi, \chi)` is primary, that $`J(\chi, \chi)` has norm $`q`, and that
$`-\chi (-1) J(\chi, \chi)` equals every primary divisor $`\pi` of $`J(\chi, \chi)` of norm $`q`.
For the quartic residue symbol $`\chi = (\cdot / P)_4` at a prime $`P = \pi \mathcal{O} K` with
$`\pi` primary, this gives the identification $`-\chi (-1) J(\chi, \chi) = \pi` on which the proof
of biquadratic reciprocity rests.

* If $`\chi^4 = 1` and $`q \equiv 1 (\operatorname{mod}(4))`, then $`-\chi (-1) J(\chi, \chi)` is
  primary: it is congruent to $`1` modulo $`(1 + i)^3`. This applies to the quartic residue symbol
  $`\chi = (\cdot / P)_4` at a prime $`P` of $`\mathcal{O} K` of odd norm, a character of order $`4`
  ({name}`Ideal.orderOf_powerResidueSymbol`) on a residue field with
  $`N(P) \equiv 1 (\operatorname{mod}(4))` elements ({name}`NumberField.dvd_absNorm_sub_one`).
* If $`\chi` has order $`4`, then complex conjugation inverts the values of $`\chi`, so it maps
  $`J(\chi, \chi)` to $`J(\chi^{-1}, \chi^{-1})`, and $`J(\chi, \chi) J(\chi^{-1}, \chi^{-1}) = q`
  ({name}`jacobiSum_mul_jacobiSum_inv`) says that $`J(\chi, \chi)` has norm $`q`.
* Consequently, if $`\chi` has order $`4` and $`J(\chi, \chi)` is divisible by a primary element
  $`\pi` of norm $`q`, then $`-\chi (-1) J(\chi, \chi)` is an associate of $`\pi` that is primary,
  so it is $`\pi` ({name}`TauCeti.existsUnique_unit_mul_isPrimaryGaussian`).
* For $`\chi = (\cdot / P)_4` with $`P = \pi \mathcal{O} K`, the divisibility holds because
  $`\chi (t) \equiv t^{(q - 1) / 4}` modulo $`\pi`, which makes $`J(\chi, \chi)` a combination of
  power sums $`\sum_t t^j` with $`0 < j < q - 1` modulo $`\pi`
  ({name}`Ideal.jacobiSum_powerResidueSymbol_pow_mem`). Since $`\chi (-1) = \pm 1`, this gives
  $`J(\chi, \chi) = -\chi (-1) \pi`.

## Main results

* {forward}`TauCeti.isPrimaryGaussian_neg_apply_neg_one_mul_jacobiSum`: $`-\chi (-1) J(\chi, \chi)`
  is primary for every character $`\chi` with $`\chi^4 = 1` on a finite field with
  $`q \equiv 1 (\operatorname{mod}(4))` elements, with values in $`\mathcal{O} K`.
* {forward}`TauCeti.norm_jacobiSum_eq_card_of_orderOf_eq_four`: $`J(\chi, \chi)` has norm $`q` for
  every character $`\chi` of order $`4` with values in $`\mathcal{O} K`.
* {forward}`TauCeti.neg_apply_neg_one_mul_jacobiSum_eq_of_dvd`: $`-\chi (-1) J(\chi, \chi) = \pi`
  for every character $`\chi` of order $`4` with values in $`\mathcal{O} K` and every primary $`\pi`
  of norm $`q` dividing $`J(\chi, \chi)`.
* {forward}`Ideal.jacobiSum_powerResidueSymbol_four_eq`: $`J(\chi, \chi) = -\chi (-1) \pi` for the
  quartic residue symbol $`\chi = (\cdot / P)_4` at a prime $`P = \pi \mathcal{O} K` with $`\pi`
  primary.

## References

* K. Ireland and M. Rosen, _A Classical Introduction to Modern Number Theory_, Chapter 9, §9.
* N. Xu, _Reciprocity Laws_, §5, Proposition 5.9, and the proof of Proposition 4.8.
* S. D. Adhikari, _The early reciprocity laws: from Gauss to Eisenstein_, §3, proof of Lemma 3.2.
* The proof of {forward}`TauCeti.norm_jacobiSum_eq_card_of_orderOf_eq_four` by complex conjugation
  follows the formal proof of the norm of the cubic Jacobi sum in
  [TauCetiProject/TauCeti#21047](https://github.com/TauCetiProject/TauCeti/pull/21047).
-/

public section

open NumberField IsCyclotomicExtension.Rat

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  {F : Type*} [Field F] [Fintype F]

/-- *The Jacobi sum of a quartic character is primary up to sign.* If {lean}`χ` is a multiplicative
character with $`\chi^4 = 1` on a finite field {lean}`F` with $`\#F \equiv 1 \pmod{4}`, such as a
character of order $`4`, with values in $`\mathcal{O} K = \mathbb{Z}[i]`, then
$`-\chi (-1) J(\chi, \chi)` is primary. -/
theorem isPrimaryGaussian_neg_apply_neg_one_mul_jacobiSum {χ : MulChar F (𝓞 K)}
    (hχ : χ ^ 4 = 1) (hq : 4 ∣ Fintype.card F - 1) :
    IsPrimaryGaussian (-χ (-1) * jacobiSum χ χ) := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  rw [hζ.isPrimaryGaussian_iff,
    show -χ (-1) * jacobiSum χ χ - 1 = -(χ (-1) * jacobiSum χ χ + 1) by ring, dvd_neg]
  exact one_add_pow_three_dvd_apply_neg_one_mul_jacobiSum_add_one hχ hq
    hζ.toInteger_isPrimitiveRoot

/-- *The norm of the quartic Jacobi sum.* If {lean}`χ` is a multiplicative character of order $`4`
on a finite field {lean}`F`, with values in $`\mathcal{O} K = \mathbb{Z}[i]`, then $`J(\chi, \chi)`
has norm {lean}`Fintype.card F`. -/
theorem norm_jacobiSum_eq_card_of_orderOf_eq_four {χ : MulChar F (𝓞 K)} (hχ : orderOf χ = 4) :
    Algebra.norm ℤ (jacobiSum χ χ) = Fintype.card F := by
  obtain ⟨τ, _, hσ⟩ := exists_gal_apply_eq_pow_three_of_four (K := K)
  let σ : 𝓞 K →+* 𝓞 K := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) τ
  have h4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  -- `σ` inverts the values of `χ`, so it maps `J(χ, χ)` to `J(χ⁻¹, χ⁻¹)`.
  have hinv : χ⁻¹ = χ.ringHomComp σ := by
    refine MulChar.ext fun u ↦ ?_
    dsimp only [σ]
    rw [MulChar.ringHomComp_apply, RingHom.coe_coe,
      hσ _ (by rw [← MulChar.pow_apply_coe, h4, MulChar.one_apply_coe]),
      inv_eq_of_mul_eq_one_right (b := χ ^ 3) (by rw [← pow_succ', h4]), MulChar.pow_apply_coe]
  -- Mathlib's `jacobiSum_mul_jacobiSum_inv`, applied in `K`, gives `J(χ, χ) J(χ⁻¹, χ⁻¹) = #F`.
  let f := algebraMap (𝓞 K) K
  have hf : Function.Injective f := RingOfIntegers.coe_injective
  have h1 : χ.ringHomComp f ≠ 1 := by
    rw [MulChar.ringHomComp_ne_one_iff hf]
    rintro rfl
    simp at hχ
  have h2 : χ.ringHomComp f * χ.ringHomComp f ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, MulChar.ringHomComp_ne_one_iff hf, ← sq]
    intro h
    have := Nat.le_of_dvd two_pos (hχ ▸ orderOf_dvd_of_pow_eq_one h)
    omega
  have hchar : ringChar K ≠ ringChar F := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm
  have hprod := jacobiSum_mul_jacobiSum_inv hchar h1 h1 h2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ← map_mul,
    ← map_natCast f, hinv, jacobiSum_ringHomComp] at hprod
  apply Int.cast_injective (α := 𝓞 K)
  rw [intCast_norm_eq_mul_of_four (σ := σ) hσ, Int.cast_natCast]
  exact hf hprod

/-- *The normalised quartic Jacobi sum is its primary divisor of norm {lean}`Fintype.card F`.* Let
{lean}`χ` be a multiplicative character of order $`4` on a finite field {lean}`F`, with values in
$`\mathcal{O} K = \mathbb{Z}[i]`, and let {lean}`π` be a primary element of norm
{lean}`Fintype.card F` dividing $`J(\chi, \chi)`. Then $`-\chi (-1) J(\chi, \chi) = \pi`. This
applies to the quartic residue symbol $`\chi = (\cdot / P)_4` at a prime $`P = \pi \mathcal{O} K`
with {lean}`π` primary ({forward}`Ideal.jacobiSum_powerResidueSymbol_four_eq`). -/
theorem neg_apply_neg_one_mul_jacobiSum_eq_of_dvd {χ : MulChar F (𝓞 K)} (hχ : orderOf χ = 4)
    {π : 𝓞 K} (hπ : IsPrimaryGaussian π) (hN : Algebra.norm ℤ π = Fintype.card F)
    (hdvd : π ∣ jacobiSum χ χ) : -χ (-1) * jacobiSum χ χ = π := by
  have hprim := isPrimaryGaussian_neg_apply_neg_one_mul_jacobiSum (hχ ▸ pow_orderOf_eq_one χ)
    (hχ ▸ χ.orderOf_dvd_card_sub_one)
  obtain ⟨y, hy⟩ := dvd_mul_of_dvd_right hdvd (-χ (-1))
  -- Comparing norms, the cofactor `y` has norm `±1`, so it is a unit.
  have hu : (Algebra.norm ℤ (-χ (-1))).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (((IsUnit.map χ isUnit_one.neg).neg).map _)
  have hπ0 : (Algebra.norm ℤ π).natAbs ≠ 0 := (Int.natAbs_odd.mpr hπ.odd_norm).pos.ne'
  have hy1 : (Algebra.norm ℤ y).natAbs = 1 := by
    have h := congrArg (fun x ↦ (Algebra.norm ℤ x).natAbs) hy
    simp only [map_mul, Int.natAbs_mul, hu, norm_jacobiSum_eq_card_of_orderOf_eq_four hχ, ← hN,
      one_mul] at h
    exact (Nat.mul_eq_left hπ0).mp h.symm
  have hyu : IsUnit y := by
    rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff, Ideal.absNorm_span_singleton,
      hy1]
  -- Both `π` and `y π` are primary, so the unit `y` is `1`.
  obtain ⟨u, -, huniq⟩ := existsUnique_unit_mul_isPrimaryGaussian hπ.odd_norm
  have h1 := huniq 1 (by simpa only [Units.val_one, one_mul] using hπ)
  have hy' := huniq hyu.unit (by simpa only [IsUnit.unit_spec, mul_comm y, ← hy] using hprim)
  rw [hy, ← hyu.unit_spec, hy'.trans h1.symm, Units.val_one, mul_one]

end TauCeti

namespace Ideal

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  {P : Ideal (𝓞 K)} [P.IsMaximal] [Fintype (𝓞 K ⧸ P)]

/-- *The Jacobi sum of the quartic residue symbol.* If $`K = \mathbb{Q}(i)`,
$`P = \pi \mathcal{O} K` is a prime with {lean}`π` primary, and $`\chi = (\cdot / P)_4`, then
$`J(\chi, \chi) = -\chi (-1) \pi`; equivalently $`-\chi (-1) J(\chi, \chi) = \pi`, since
$`\chi (-1) = \pm 1`. -/
theorem jacobiSum_powerResidueSymbol_four_eq {π : 𝓞 K} (hπ : P = span {π})
    (hπ' : IsPrimaryGaussian π) :
    jacobiSum (powerResidueSymbol P 4) (powerResidueSymbol P 4) =
      -powerResidueSymbol P 4 (-1) * π := by
  let _ := Ideal.Quotient.field P
  have hP : (absNorm P).Coprime 4 := hπ ▸ hπ'.absNorm_span_singleton_coprime_four
  -- `J(χ, χ) ∈ P`, so `π` divides `J(χ, χ)`.
  have hdvd : π ∣ jacobiSum (powerResidueSymbol P 4) (powerResidueSymbol P 4) := by
    rw [← mem_span_singleton, ← hπ]
    simpa only [pow_one] using
      jacobiSum_powerResidueSymbol_pow_mem hP one_ne_zero one_ne_zero (by norm_num)
  have hN : Algebra.norm ℤ π = Fintype.card (𝓞 K ⧸ P) := by
    rw [← Nat.card_eq_fintype_card, ← absNorm_eq_natCard, hπ,
      RingOfIntegers.natCast_absNorm_span_singleton_of_four]
  have h := neg_apply_neg_one_mul_jacobiSum_eq_of_dvd (orderOf_powerResidueSymbol hP) hπ' hN hdvd
  -- Multiply by `-χ (-1)`, using `χ (-1) ^ 2 = χ (1) = 1`.
  rw [← h]
  linear_combination (-jacobiSum (powerResidueSymbol P 4) (powerResidueSymbol P 4)) *
    (powerResidueSymbol P 4).apply_neg_one_mul_self

end Ideal

section Examples

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K] {ζ : K}
  (hζ : IsPrimitiveRoot ζ 4) {P : Ideal (𝓞 K)} [P.IsMaximal] [Fintype (𝓞 K ⧸ P)]
  (hP : P = span {((-1 : ℤ) : 𝓞 K) + (2 : ℤ) * hζ.toInteger})
include hP

/- The primary element `π = -1 + 2i` generates a prime of norm `5`. The quartic residue symbol at
that prime takes the value `(-1) ^ ((5 - 1) / 4) = -1` at `-1`, so the Jacobi sum is `π`
itself. -/
example : jacobiSum (powerResidueSymbol P 4) (powerResidueSymbol P 4) =
    ((-1 : ℤ) : 𝓞 K) + (2 : ℤ) * hζ.toInteger := by
  have hN : absNorm P = 5 := by
    rw [hP, absNorm_span_singleton, hζ.norm_intCast_add_intCast_mul_toInteger_of_four]
    rfl
  have h : powerResidueSymbol P 4 (-1) = -1 := by
    rw [← map_one (Ideal.Quotient.mk P), ← map_neg,
      powerResidueSymbol_mk_of_pow_eq_one (by rw [hN]; decide) (by norm_num), hN]
    norm_num
  rw [jacobiSum_powerResidueSymbol_four_eq hP (by rw [hζ.isPrimaryGaussian_add_mul_iff]; decide),
    h, neg_neg, one_mul]

end Examples
