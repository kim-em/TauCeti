/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.NumberTheory.LocalField.FractionalIdeal
public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalization of the p-adic absolute value

These comparison lemmas let the generic normalized-valuation API interoperate with Mathlib's
concrete p-adic norm and valuation APIs.

## Main results

* {forward}`Padic.toAdd_normalizedValuation_eq_valuation` identifies the additive normalized
  valuation with {name}`Padic.valuation`; {forward}`Padic.toAdd_normalizedValuation_mk0_natCast_pow`
  computes it on $`p^n`, and {forward}`Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq` on units
  of $`\mathbb{Z}_p`. Consequently {forward}`Padic.continuous_valuation_units`: the valuation is
  continuous on $`\mathbb{Q}_p^x`.
* {forward}`Padic.valuation_le_valuation_iff_norm_le`,
  {forward}`Padic.valuation_eq_valuation_iff_norm_eq` and
  {forward}`Padic.valuation_le_valuation_natCast_pow_iff` compare the valuation of the valuative
  relation on $`\mathbb{Q}_p` with Mathlib's norm.
* {forward}`Padic.integerRing_eq_subring` identifies the ring of integers of $`\mathbb{Q}_p` with
  Mathlib's subring {name}`PadicInt.subring` of $`p`, and {forward}`Padic.integerRingEquiv` with
  $`\mathbb{Z}_p`; the simp lemmas {forward}`Padic.coe_integerRingEquiv_apply` and
  {forward}`Padic.coe_integerRingEquiv_symm_apply` say that it is the identity on the underlying
  $`p`-adic numbers, and {forward}`Padic.coe_two_integerRing` that the inclusion sends $`2` to $`2`.
  {forward}`Padic.isUnit_intCast_integerRing` shows that an integer prime to $`p` is a unit of the
  ring of integers.
* {forward}`Padic.normalizedValuationWithZero_eq_inv_mulValuation`: the zero-preserving normalized
  valuation on $`\mathbb{Q}_p` is the inverse of {name}`Padic.mulValuation`.
* {forward}`Padic.discreteNormalization_valuation`, {forward}`Padic.intAddVal_valuation`, and
  {forward}`Padic.normalizedRealAddVal_valuation`: identifications of
  {name}`Valuation.discreteNormalization`, {name}`Valuation.intAddVal`, and
  {name}`Valuation.normalizedRealAddVal` of the valuation {name}`ValuativeRel.valuation` of
  $`\mathbb{Q}_p` with {name}`Padic.mulValuation`, {name}`Padic.addValuation`, and
  {name}`TauCeti.padicRealValuation` of $`p`.
* {forward}`Padic.natCard_residueField` computes the residue-field cardinality of $`\mathbb{Q}_p`,
  and {forward}`Padic.ringChar_residueField` its characteristic.
* {forward}`Padic.normalizedAbsoluteValue_eq_nnnorm` identifies the normalized absolute value with
  Mathlib's norm on $`\mathbb{Q}_p`.
* {forward}`Padic.natCastValuation_eq_padicValNat` identifies the normalized valuation of a natural
  number with {name}`padicValNat`, and {forward}`Padic.addVal_natCast_eq_padicValNat` gives the
  corresponding formula for {name}`IsDiscreteValuationRing.addVal` on $`\mathcal{O}[\mathbb{Q}_p]`.
  {forward}`Padic.natCastValuation_self` and {forward}`Padic.natCastValuation_two` are the two
  values {forward_lean (ns := TauCeti.Padic)}`natCastValuation` takes on the residue prime and on
  $`2`; by the latter, {forward}`Padic.isUnit_two_integerRing` shows that $`2` is a unit of the
  integer ring for odd $`p`, and {forward}`Padic.not_ringChar_residueField_dvd_two` that the residue
  characteristic does not divide $`2`.
* {forward}`TauCeti.Padic.irreducible_natCast_self` shows that the residue prime is a uniformizer of
  the integer ring, {forward}`TauCeti.Padic.irreducible_intCast_mul_natCast_self` that so is its
  product with an integer prime to $`p`. {forward}`TauCeti.padicPrimeUnit` of $`p` is $`p` as a unit
  of $`\mathbb{Q}_p`, {forward}`TauCeti.isUniformizer_padicPrimeUnit` shows that it is a uniformizer
  of $`\mathbb{Q}_p`, and {forward}`TauCeti.normalizedValuation_padicPrimeUnit` records that its
  normalized valuation is one.
* {forward}`TauCeti.Padic.mem_maximalIdeal_pow_iff_norm_le`: $`\mathcal{m}^i` is the disc
  $`\|x\| \le p^{-i}`.
* {forward}`TauCeti.Padic.valuation_eq_one_of_coe_eq`: a unit of $`\mathbb{Z}_p` has valuation one
  in $`\mathbb{Q}_p`.
* {forward}`TauCeti.Padic.spanSingleton_natCast_pow_eq_maximalIdeal_zpow`:
  $`p^n \mathcal{O}[\mathbb{Q}_p] = \mathcal{m}^n`.
* {forward}`Padic.not_isSquare_neg_one_of_mod_four_ne_one`: $`-1` is nonsquare in $`\mathbb{Q}_p`
  when $`p \not\equiv 1 \pmod 4`; its case $`p = 2` is the instance
  {lean}`Fact (¬ IsSquare (-1 : ℚ_[2]))`, which makes the quadratic algebra $`\mathbb{Q}_2(i)` a
  field.
* {forward}`Padic.not_isSquare_intCast_of_not_isSquare_zmod`: an integer that is not a square modulo
  a power of $`p` is not a square in $`\mathbb{Q}_p`; {forward}`Padic.not_isSquare_five` ($`5` in
  {lean}`ℚ_[2]`), {forward}`Padic.not_isSquare_neg_three_padicTwo` ($`-3` in {lean}`ℚ_[2]`) and
  {forward}`Padic.not_isSquare_neg_three` ($`-3` in $`\mathbb{Q}_5`) are its instances.
* {forward}`Padic.irreducible_X_sq_add_X_add_one`: $`X^2 + X + 1` is irreducible over
  $`\mathbb{Q}_5`.

The Padic and residue-field constructions used here are part of Mathlib's upstream
{module}`Mathlib.NumberTheory.Padics.PadicNumbers` development.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero

variable (p : ℕ) [Fact p.Prime]

namespace Padic

/-- The integer-ring inclusion sends $`2` to $`2` in the {lean}`p`-adic field. -/
@[simp]
theorem coe_two_integerRing : ((2 : 𝒪[ℚ_[p]]) : ℚ_[p]) = 2 :=
  map_ofNat (Subring.subtype 𝒪[ℚ_[p]]) 2

/-- The zero-preserving normalized valuation on $`\mathbb{Q}_p` is the inverse of
Mathlib's p-adic valuation. -/
@[simp]
theorem normalizedValuationWithZero_eq_inv_mulValuation (x : ℚ_[p]) :
    TauCeti.normalizedValuationWithZero ℚ_[p] x = (Padic.mulValuation x)⁻¹ := by
  refine Valuation.normalizedValuationWithZero_eq_inv_of_surjective _ (fun z ↦ ?_) x
  obtain ⟨q, hq⟩ := Rat.surjective_padicValuation p z
  exact ⟨q, by simpa [← Padic.comap_mulValuation_eq_padicValuation] using hq⟩

/-- The additive normalized valuation on $`\mathbb{Q}_p` is Mathlib's p-adic valuation. -/
@[simp]
theorem toAdd_normalizedValuation_eq_valuation (x : ℚ_[p]ˣ) :
    (TauCeti.normalizedValuation ℚ_[p] x).toAdd = (x : ℚ_[p]).valuation := by
  have h := normalizedValuationWithZero_eq_inv_mulValuation p (x : ℚ_[p])
  rw [TauCeti.normalizedValuationWithZero_coe] at h
  have hcoe (a : Multiplicative ℤ) : (a : ℤᵐ⁰) = WithZero.exp a.toAdd := by
    rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  rw [hcoe, Padic.mulValuation_toFun, ite_eq_right x.ne_zero, ← WithZero.exp_neg, neg_neg] at h
  exact WithZero.exp_injective h

/-- The additive normalized valuation of $`p^n` in $`\mathbb{Q}_p` is {lean}`n`. -/
theorem toAdd_normalizedValuation_mk0_natCast_pow (n : ℕ) (h : (p : ℚ_[p]) ^ n ≠ 0) :
    (TauCeti.normalizedValuation ℚ_[p] (Units.mk0 ((p : ℚ_[p]) ^ n) h)).toAdd = n := by
  rw [toAdd_normalizedValuation_eq_valuation, Units.val_mk0, valuation_pow, valuation_p, mul_one]

variable {p} in
/-- A unit of $`\mathbb{Z}_p` has additive normalized valuation zero in $`\mathbb{Q}_p`. -/
theorem toAdd_normalizedValuation_eq_zero_of_coe_eq {a : ℚ_[p]ˣ} {u : ℤ_[p]ˣ}
    (ha : (a : ℚ_[p]) = u) : (TauCeti.normalizedValuation ℚ_[p] a).toAdd = 0 := by
  rw [toAdd_normalizedValuation_eq_valuation, ha, PadicInt.valuation_coe,
    PadicInt.valuation_eq_zero_of_isUnit u.isUnit, Nat.cast_zero]

variable {p} in
/-- The {lean}`p`-adic valuation is continuous on $`\mathbb{Q}_p^x`: it is the normalized valuation,
which is locally constant. -/
theorem continuous_valuation_units : Continuous fun x : ℚ_[p]ˣ ↦ (x : ℚ_[p]).valuation := by
  simp_rw [← toAdd_normalizedValuation_eq_valuation]
  exact continuous_of_discreteTopology.comp (TauCeti.continuous_normalizedValuation ℚ_[p])

variable {p} in
/-- On $`\mathbb{Q}_p` the valuation of the valuative relation and the norm induce the same order.
-/
theorem valuation_le_valuation_iff_norm_le {x y : ℚ_[p]} :
    ValuativeRel.valuation ℚ_[p] x ≤ ValuativeRel.valuation ℚ_[p] y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [(isEquiv (ValuativeRel.valuation ℚ_[p]) Padic.mulValuation) x y, ← not_lt, ← not_lt,
    Padic.norm_lt_norm_iff_mulValuation_lt]

variable {p} in
/-- On $`\mathbb{Q}_p` two elements have the same valuation for the valuative relation exactly when
they have the same norm. -/
theorem valuation_eq_valuation_iff_norm_eq {x y : ℚ_[p]} :
    ValuativeRel.valuation ℚ_[p] x = ValuativeRel.valuation ℚ_[p] y ↔ ‖x‖ = ‖y‖ := by
  simp only [le_antisymm_iff, valuation_le_valuation_iff_norm_le]

variable {p} in
/-- On $`\mathbb{Q}_p` the valuation of {lean}`x` is at most that of $`p^i` exactly when
$`\|x\| \le p^{-i}`. -/
theorem valuation_le_valuation_natCast_pow_iff {x : ℚ_[p]} {i : ℕ} :
    ValuativeRel.valuation ℚ_[p] x ≤
        ValuativeRel.valuation ℚ_[p] (((p : 𝒪[ℚ_[p]]) : ℚ_[p])) ^ i ↔
      ‖x‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
  rw [← map_pow, valuation_le_valuation_iff_norm_le]
  simp

/-- The ring of integers of $`\mathbb{Q}_p` for its valuative relation is Mathlib's subring of
elements of norm at most $`1`. -/
theorem integerRing_eq_subring : 𝒪[ℚ_[p]] = PadicInt.subring p := by
  ext x
  rw [Valuation.mem_integer_iff, PadicInt.mem_subring_iff]
  rw [(ValuativeRel.isEquiv (ValuativeRel.valuation ℚ_[p]) Padic.mulValuation).le_one_iff_le_one,
    Padic.mulValuation_le_one_iff]

/-- The ring of integers of $`\mathbb{Q}_p` for its valuative relation is $`\mathbb{Z}_p`. -/
noncomputable def integerRingEquiv : 𝒪[ℚ_[p]] ≃+* ℤ_[p] :=
  RingEquiv.subringCongr (integerRing_eq_subring p)

/-- The identification of the ring of integers of $`\mathbb{Q}_p` with $`\mathbb{Z}_p` is the
identity on the underlying {lean}`p`-adic numbers. -/
@[simp]
theorem coe_integerRingEquiv_apply (x : 𝒪[ℚ_[p]]) : ((integerRingEquiv p x : ℤ_[p]) : ℚ_[p]) = x :=
  (rfl)

/-- The inverse identification of $`\mathbb{Z}_p` with the ring of integers of $`\mathbb{Q}_p` is
the identity on the underlying {lean}`p`-adic numbers. -/
@[simp]
theorem coe_integerRingEquiv_symm_apply (x : ℤ_[p]) :
    (((integerRingEquiv p).symm x : 𝒪[ℚ_[p]]) : ℚ_[p]) = x :=
  (rfl)

variable {p} in
/-- An integer prime to {lean}`p` is a unit of the integer ring of $`\mathbb{Q}_p`. -/
theorem isUnit_intCast_integerRing {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : IsUnit (m : 𝒪[ℚ_[p]]) := by
  have h : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 <| (PadicInt.norm_le_one _).antisymm <|
    not_lt.1 fun h ↦ hm ((PadicInt.norm_int_lt_one_iff_dvd m).1 h)
  simpa using h.map (integerRingEquiv p).symm

/-- The residue field of $`\mathbb{Q}_p` has cardinality {lean}`p`. -/
@[simp high] -- Compute the cardinality before `Nat.card_eq_fintype_card` changes its form.
theorem natCard_residueField :
    Nat.card 𝓀[ℚ_[p]] = p := by
  rw [@Nat.card_eq_fintype_card _ (Fintype.ofFinite 𝓀[ℚ_[p]])]
  rw [@Fintype.card_congr _ _ (Fintype.ofFinite 𝓀[ℚ_[p]]) inferInstance
    ((IsLocalRing.ResidueField.mapEquiv (integerRingEquiv p)).trans
      PadicInt.residueField).toEquiv, ZMod.card]

/-- The residue field of $`\mathbb{Q}_p` has characteristic {lean}`p`. -/
@[simp]
theorem ringChar_residueField : ringChar 𝓀[ℚ_[p]] = p := by
  let _ := Fintype.ofFinite 𝓀[ℚ_[p]]
  refine CharP.ringChar_of_prime_eq_zero Fact.out ?_
  simpa only [← Nat.card_eq_fintype_card, natCard_residueField] using
    Nat.cast_card_eq_zero 𝓀[ℚ_[p]]

/-- The normalized absolute value on $`\mathbb{Q}_p` agrees with Mathlib's norm. -/
@[simp]
theorem normalizedAbsoluteValue_eq_nnnorm (x : ℚ_[p]) :
    TauCeti.normalizedAbsoluteValue ℚ_[p] x = ‖x‖₊ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  apply NNReal.eq
  rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx,
    natCard_residueField p, toAdd_normalizedValuation_eq_valuation]
  simp only [coe_nnNorm]
  simpa using (Padic.norm_eq_zpow_neg_valuation hx).symm

/-- The normalized valuation of a natural number in $`\mathbb{Q}_p` is its {lean}`p`-adic valuation.
-/
@[simp]
theorem natCastValuation_eq_padicValNat (n : ℕ) (hn : (n : ℚ_[p]) ≠ 0) :
    TauCeti.natCastValuation ℚ_[p] n hn = padicValNat p n := by
  have h : ((TauCeti.natCastValuation ℚ_[p] n hn : ℕ) : ℤ) = padicValNat p n := by
    rw [← toAdd_ofAdd ((TauCeti.natCastValuation ℚ_[p] n hn : ℕ) : ℤ),
      ← TauCeti.normalizedValuation_natCast ℚ_[p] n hn,
      toAdd_normalizedValuation_eq_valuation]
    simp [Nat.padicValNat_def]
  exact_mod_cast h

/-- The additive valuation of a nonzero natural number in $`\mathcal{O}[\mathbb{Q}_p]` is
{lean}`padicValNat p m`. -/
theorem addVal_natCast_eq_padicValNat {m : ℕ} (hm : m ≠ 0) :
    IsDiscreteValuationRing.addVal 𝒪[ℚ_[p]] (m : 𝒪[ℚ_[p]]) = (padicValNat p m : ℕ∞) := by
  rw [TauCeti.IsDiscreteValuationRing.addVal_natCast ℚ_[p] m (Nat.cast_ne_zero.mpr hm),
    natCastValuation_eq_padicValNat]

/-- The normalized valuation of the residue prime {lean}`p` in $`\mathbb{Q}_p` is $`1`;
equivalently, $`\mathbb{Q}_p` is absolutely unramified. -/
theorem natCastValuation_self :
    TauCeti.natCastValuation ℚ_[p] p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) = 1 := by
  rw [natCastValuation_eq_padicValNat, Nat.padicValNat_def,
    Nat.multiplicity_self (Fact.out : p.Prime).one_lt]

/-- The normalized valuation of $`2` in $`\mathbb{Q}_p` vanishes for every odd {lean}`p`. -/
theorem natCastValuation_two (hp : p ≠ 2) :
    TauCeti.natCastValuation ℚ_[p] 2 (Nat.cast_ne_zero.mpr two_ne_zero) = 0 := by
  rw [natCastValuation_eq_padicValNat, Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd fun h ↦
    hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)

variable {p} in
/-- For an odd prime {lean}`p`, the integer $`2` is a unit of the integer ring of $`\mathbb{Q}_p`.
-/
theorem isUnit_two_integerRing (hp : p ≠ 2) : IsUnit (2 : 𝒪[ℚ_[p]]) :=
  (TauCeti.natCastValuation_eq_zero_iff (K := ℚ_[p]) 2 (by norm_num)).mp
    (natCastValuation_two p hp)

variable {p} in
/-- For an odd prime {lean}`p`, the residue characteristic of $`\mathbb{Q}_p` does not divide $`2`.
-/
theorem not_ringChar_residueField_dvd_two (hp : p ≠ 2) : ¬ ringChar 𝓀[ℚ_[p]] ∣ 2 :=
  IsLocalRing.isUnit_natCast_iff_not_dvd.1 (by exact_mod_cast isUnit_two_integerRing hp)

variable {p} in
/-- A square root in $`\mathbb{Q}_p` of an integer is a {lean}`p`-adic integer, so an integer that
is not a square modulo some power of {lean}`p` is not a square in $`\mathbb{Q}_p`. -/
theorem not_isSquare_intCast_of_not_isSquare_zmod {a : ℤ} {k : ℕ}
    (h : ¬ IsSquare (a : ZMod (p ^ k))) : ¬ IsSquare (a : ℚ_[p]) := by
  rintro ⟨b, hb⟩
  have hb1 : ‖b‖ ≤ 1 := by
    have : ‖b‖ * ‖b‖ ≤ 1 := by rw [← norm_mul, ← hb]; exact norm_int_le_one a
    nlinarith [norm_nonneg b]
  obtain ⟨c, rfl⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = b := ⟨⟨b, hb1⟩, rfl⟩
  have hc : c * c = a := PadicInt.ext (by push_cast; exact hb.symm)
  exact h ⟨PadicInt.toZModPow k c, by rw [← map_mul, hc, map_intCast]⟩

/-- If $`p \not\equiv 1 \pmod 4`, then $`-1` is not a square in $`\mathbb{Q}_p`. Combined with
{name (scope := "TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic")}`TauCeti.anisotropic_binary_iff`,
this shows that the binary form $`\langle1, 1\rangle` is anisotropic over $`\mathbb{Q}_p` for such
primes. -/
theorem not_isSquare_neg_one_of_mod_four_ne_one (hp : p % 4 ≠ 1) :
    ¬ IsSquare (-1 : ℚ_[p]) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · simpa using not_isSquare_intCast_of_not_isSquare_zmod (p := 2) (a := -1) (k := 2)
      (by rw [IsSquare]; decide)
  simpa using not_isSquare_intCast_of_not_isSquare_zmod (p := p) (a := -1) (k := 1)
    (by rw [pow_one, Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]; omega)

/-- $`-1` is not a square in $`\mathbb{Q}_2`, so the quadratic algebra $`\mathbb{Q}_2(i)` is a
field. -/
instance : Fact (¬ IsSquare (-1 : ℚ_[2])) :=
  ⟨not_isSquare_neg_one_of_mod_four_ne_one 2 (by decide)⟩

/-- $`5` is not a square in {lean}`ℚ_[2]`, since no square is $`5` modulo $`8`. -/
theorem not_isSquare_five : ¬IsSquare (5 : ℚ_[2]) := by
  have h := not_isSquare_intCast_of_not_isSquare_zmod (p := 2) (a := 5) (k := 3)
    (by rintro ⟨x, hx⟩; revert x hx; decide)
  simpa using h

/-- $`-3` is not a square in {lean}`ℚ_[2]`, since no square is $`5` modulo $`8`. -/
theorem not_isSquare_neg_three_padicTwo : ¬IsSquare (-3 : ℚ_[2]) := by
  have h := not_isSquare_intCast_of_not_isSquare_zmod (p := 2) (a := -3) (k := 3)
    (by rintro ⟨x, hx⟩; revert x hx; decide)
  simpa using h

/-- The prime $`5`, as a {name}`Fact`, so that $`\mathbb{Q}_5` can be written. -/
local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- $`-3` is not a square in $`\mathbb{Q}_5`, since its residue $`2` is not a square modulo $`5`. -/
theorem not_isSquare_neg_three : ¬ IsSquare (-3 : ℚ_[5]) := by
  have h := not_isSquare_intCast_of_not_isSquare_zmod (p := 5) (a := -3) (k := 1)
    (by rintro ⟨x, hx⟩; revert x hx; decide)
  simpa using h

open Polynomial in
/-- $`X^2 + X + 1` is irreducible over $`\mathbb{Q}_5`: a root $`r` would make $`(2r + 1)^2 = -3` a
square.
-/
theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : ℚ_[5][X]) := by
  have hdeg : (X ^ 2 + X + 1 : ℚ_[5][X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + X + 1 : ℚ_[5][X]).Monic := by monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots hmonic.ne_zero, IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hr
  exact not_isSquare_neg_three ⟨2 * r + 1, by linear_combination (-4 : ℚ_[5]) * hr⟩

end Padic

namespace TauCeti

/-- The residue prime {lean}`p` as a unit of $`\mathbb{Q}_p`. -/
noncomputable def padicPrimeUnit : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- The unit {lean}`TauCeti.padicPrimeUnit p` is {lean}`p`. -/
@[simp]
theorem coe_padicPrimeUnit : (padicPrimeUnit p : ℚ_[p]) = p :=
  (rfl)

/-- The unit {lean}`TauCeti.padicPrimeUnit p` is {lean}`Units.mk0 (p : ℚ_[p])`. -/
theorem padicPrimeUnit_eq_mk0 :
    padicPrimeUnit p = Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) :=
  (rfl)

end TauCeti

namespace TauCeti.Padic

/-- The residue prime {lean}`p` is a uniformizer of the integer ring of $`\mathbb{Q}_p`. -/
theorem irreducible_natCast_self : Irreducible (p : 𝒪[ℚ_[p]]) := by
  simpa only [map_natCast] using
    (PadicInt.irreducible_p (p := p)).map (_root_.Padic.integerRingEquiv p).symm

variable {p} in
/-- An element of the integer ring of $`\mathbb{Q}_p` lies in $`\mathcal{m}^i` exactly when its norm
is at most $`p^{-i}`. -/
theorem mem_maximalIdeal_pow_iff_norm_le {x : 𝒪[ℚ_[p]]} {i : ℕ} :
    x ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] ^ i ↔ ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
  rw [← _root_.Padic.valuation_le_valuation_natCast_pow_iff]
  exact Set.ext_iff.mp ((irreducible_natCast_self p).maximalIdeal_pow_eq_setOfPred_le_v_coe_pow
    (ValuativeRel.valuation ℚ_[p]) i) x

variable {p} in
/-- The product of {lean}`p` with an integer prime to {lean}`p` is a uniformizer of the integer ring
of $`\mathbb{Q}_p`. -/
theorem irreducible_intCast_mul_natCast_self {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    Irreducible ((m : 𝒪[ℚ_[p]]) * p) :=
  (irreducible_isUnit_mul (_root_.Padic.isUnit_intCast_integerRing hm)).2
    (irreducible_natCast_self p)

variable {p} in
/-- A unit of $`\mathbb{Z}_p` has valuation one in $`\mathbb{Q}_p`. -/
theorem valuation_eq_one_of_coe_eq {a : ℚ_[p]ˣ} {u : ℤ_[p]ˣ} (ha : (a : ℚ_[p]) = u) :
    valuation ℚ_[p] (a : ℚ_[p]) = 1 :=
  (normalizedValuation_eq_one_iff a).mp
    (toAdd_eq_zero.mp (_root_.Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq ha))

/-- The principal fractional ideal of $`p^n` in $`\mathbb{Q}_p` is $`\mathcal{m}[\mathbb{Q}_p]^n`.
-/
theorem spanSingleton_natCast_pow_eq_maximalIdeal_zpow (n : ℕ) :
    FractionalIdeal.spanSingleton (nonZeroDivisors 𝒪[ℚ_[p]]) ((p : ℚ_[p]) ^ n) =
      ((IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] : Ideal 𝒪[ℚ_[p]]) :
        FractionalIdeal (nonZeroDivisors 𝒪[ℚ_[p]]) ℚ_[p]) ^ (n : ℤ) := by
  have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← _root_.Padic.toAdd_normalizedValuation_mk0_natCast_pow p n hp,
    ← Units.spanSingleton_eq_maximalIdeal_zpow, Units.val_mk0]

end TauCeti.Padic

namespace TauCeti

/-- The unit {lean}`TauCeti.padicPrimeUnit p` is a uniformizer of $`\mathbb{Q}_p`. -/
theorem isUniformizer_padicPrimeUnit : IsUniformizer ℚ_[p] (padicPrimeUnit p) := by
  rw [isUniformizer_def]
  apply Multiplicative.toAdd.injective
  rw [_root_.Padic.toAdd_normalizedValuation_eq_valuation, coe_padicPrimeUnit,
    _root_.Padic.valuation_p, toAdd_ofAdd]

/-- The unit {lean}`p` of $`\mathbb{Q}_p` has normalized valuation one. -/
@[simp]
theorem normalizedValuation_padicPrimeUnit :
    normalizedValuation ℚ_[p] (padicPrimeUnit p) = .ofAdd 1 :=
  (isUniformizer_def _).1 (isUniformizer_padicPrimeUnit p)

end TauCeti

namespace Padic

/-- On $`\mathbb{Q}_p`, {lean}`(ValuativeRel.valuation ℚ_[p]).discreteNormalization` equals
{name}`Padic.mulValuation`. -/
@[simp]
theorem discreteNormalization_valuation :
    (ValuativeRel.valuation ℚ_[p]).discreteNormalization = Padic.mulValuation := by
  ext x
  exact inv_injective <|
    (TauCeti.normalizedValuationWithZero_eq_inv_discreteNormalization_valuation x).symm.trans
      (Padic.normalizedValuationWithZero_eq_inv_mulValuation p x)

/-- On $`\mathbb{Q}_p`, {lean}`(ValuativeRel.valuation ℚ_[p]).intAddVal` equals
{name}`Padic.addValuation`. -/
@[simp]
theorem intAddVal_valuation :
    (ValuativeRel.valuation ℚ_[p]).intAddVal = Padic.addValuation := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa [Padic.addValuation.apply hx] using
      (TauCeti.intAddVal_valuation_coe_unit (Units.mk0 x hx)).trans
        (congrArg ((↑) : ℤ → WithTop ℤ) (Padic.toAdd_normalizedValuation_eq_valuation p _))

/-- On $`\mathbb{Q}_p`, {lean}`(ValuativeRel.valuation ℚ_[p]).normalizedRealAddVal` equals
{lean}`TauCeti.padicRealValuation p`.
-/
@[simp]
theorem normalizedRealAddVal_valuation :
    (ValuativeRel.valuation ℚ_[p]).normalizedRealAddVal = TauCeti.padicRealValuation p := by
  ext x
  rw [Valuation.normalizedRealAddVal_eq_map, Padic.intAddVal_valuation p,
    TauCeti.padicRealValuation_eq_map]

end Padic
