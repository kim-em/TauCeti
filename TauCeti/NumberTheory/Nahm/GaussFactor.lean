/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.Nahm.Datum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gauss factor of a Nahm sum at a rational point

Let $`Q(n) = \frac{1}{2} n^T A n + B \cdot n + C` be a rational quadratic exponent in $`N`
variables, and let $`D` be a denominator of $`Q` which is also a strong period of $`Q`. For an
integer $`a` and a natural number $`m` prime to $`D`, choose {forward_lean}`ā` with
$`\bar{a} m \equiv a` modulo $`D`. The _Gauss factor_ of $`Q` at $`a / m` is the average

$`G(Q, a/m) = D^{-N} \sum_{r \bmod D} e(\bar{a} Q(r))`, where $`e(t) = \exp(2\pi i t)`.

It is the constant that the residues modulo $`D` contribute to the asymptotics of the Nahm sum of
$`Q` for $`q = e(\tau)`, when $`\tau` tends vertically to the rational number $`a/m`. It is attached
to the fraction $`a/m` and not only to the root of unity $`e(a/m)`: for a rational exponent $`Q` it
depends on $`a` modulo $`D`, and not only on $`a` modulo $`m`. Both conditions on $`D` are needed:
as $`D` is a strong period, $`Q(r)` modulo $`\mathbb{Z}` only depends on $`r` modulo $`D`, and as
$`D` is a denominator, $`e(\bar{a} Q(r))` only depends on {forward_lean}`ā` modulo $`D`.

The definition {forward}`TauCeti.nahmGaussFactor` writes $`e(\bar{a} Q(r))` as the value of the
standard additive character of {forward_lean}`ZMod D` at $`a m^{-1} (D Q(r))`, so that no
representative {forward_lean}`ā` is chosen. The main result is that the factor does not depend on
$`D`. The factor can be zero; for instance it vanishes for $`Q(n) = n^2 / 2` and $`a / m = 1 / 3`.

## Main definitions

* {forward}`TauCeti.nahmGaussFactor` applied to $`A`, $`B`, $`C`, $`D`, $`a` and $`m`: the Gauss
  factor $`G(Q, a/m)`, computed modulo $`D`.

## Main results

* {forward}`TauCeti.nahmGaussFactor_eq_sum_exp`: the formula with a representative {forward_lean}`ā`
  and the complex exponential function.
* {forward}`TauCeti.nahmGaussFactor_eq_of_dvd`: replacing $`D` by a multiple prime to $`m` does not
  change the factor.
* {forward}`TauCeti.nahmGaussFactor_eq`: any two admissible choices of $`D` give the same factor.
* {forward}`TauCeti.IsQuadraticDenominator.nahmGaussFactor_eq_one`: the factor of an integer-valued
  quadratic exponent is $`1`.

## References

* S. Garoufalidis and D. Zagier, _Asymptotics of Nahm sums at roots of unity_, arXiv:1812.07690,
  §3, equation (16).
-/

public section

open ZMod

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ} {B : ι → ℚ} {C : ℚ}

/-- The _Gauss factor_ $`G(Q, a/m) = D^{-N} \sum_{r \bmod D} e(\bar{a} Q(r))` of the rational
quadratic exponent $`Q = \operatorname{quadraticExponent}(A, B, C)` in $`N` variables, where
$`\bar{a} = a m^{-1}` modulo {lean}`D`. The phase $`e(\bar{a} Q(r))` is the value of the standard
additive character of {lean}`ZMod D` at $`a m^{-1} (D Q(r))`. The definition is meaningful when
{lean}`D` is a denominator and a strong period of $`Q` and {lean}`m` is prime to {lean}`D`; then it
does not depend on {lean}`D` ({forward}`TauCeti.nahmGaussFactor_eq`). -/
noncomputable def nahmGaussFactor (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) (D : ℕ) [NeZero D]
    (a : ℤ) (m : ℕ) : ℂ :=
  ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, stdAddChar
    ((a : ZMod D) * (m : ZMod D)⁻¹ *
      ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D))

/-- The defining formula of the Gauss factor. -/
theorem nahmGaussFactor_def (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) (D : ℕ) [NeZero D] (a : ℤ)
    (m : ℕ) :
    nahmGaussFactor A B C D a m =
      ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, stdAddChar
        ((a : ZMod D) * (m : ZMod D)⁻¹ *
          ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D)) :=
  (rfl)

omit [DecidableEq ι] in
/-- If {lean}`D` is a strong period of $`Q` and $`D \mid D'`, then the phase $`e(z Q(r))` of a
residue {lean}`r` modulo {lean}`D'` is the phase of its reduction modulo {lean}`D`. -/
private theorem exp_mul_quadraticExponent_val_castHom {D D' : ℕ} [NeZero D']
    (hper : IsQuadraticStrongPeriod A B C D) (hD : D ∣ D') (z : ℤ) (r : ι → ZMod D') :
    Complex.exp (2 * Real.pi * Complex.I *
        (z * (quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z * (quadraticExponent A B C fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℚ) : ℚ))) := by
  obtain ⟨l, hl⟩ := hper.exists_intCast_eq (fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℤ))
    fun i ↦ (((r i).val / D : ℕ) : ℤ)
  have hadd : (Int.cast ∘ ((fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℤ)) +
      D • fun i ↦ (((r i).val / D : ℕ) : ℤ)) : ι → ℚ) = fun i ↦ ((r i).val : ℚ) := by
    ext i
    have h : (castHom hD (ZMod D) (r i)).val + D * ((r i).val / D) = (r i).val := by
      rw [castHom_apply, ← natCast_val, val_natCast, Nat.mod_add_div]
    rw [Function.comp_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact_mod_cast h
  have hred : (Int.cast ∘ (fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℤ)) : ι → ℚ) =
      fun i ↦ ((castHom hD (ZMod D) (r i)).val : ℚ) := funext fun i ↦ Int.cast_natCast _
  rw [hadd, hred, eq_sub_iff_add_eq'] at hl
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨z * l, ?_⟩
  rw [← hl]
  push_cast
  ring

/-- *The Gauss factor as a sum of exponentials.* Let {lean}`D` be a denominator of $`Q`, let
{lean}`m` be prime to {lean}`D`, and let {lean}`z` be an integer with $`z m \equiv a` modulo
{lean}`D`. Then $`G(Q, a/m)` is the average of $`e(z Q(r))` over the residues $`r` modulo {lean}`D`.
-/
theorem nahmGaussFactor_eq_sum_exp {D : ℕ} [NeZero D] (hden : IsQuadraticDenominator A B C D)
    {a z : ℤ} {m : ℕ} (hm : m.Coprime D) (hz : (z : ZMod D) * m = a) :
    nahmGaussFactor A B C D a m =
      ((D : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → ZMod D, Complex.exp
        (2 * Real.pi * Complex.I *
          (z * (quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ))) := by
  rw [nahmGaussFactor_def,
    (mul_inv_eq_iff_eq_mul_of_isUnit ((isUnit_iff_coprime m D).2 hm)).2 hz.symm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hk : (((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ℤ) : ℂ) =
      D * ((quadraticExponent A B C fun i ↦ ((r i).val : ℚ) : ℚ) : ℂ) := by
    have h := hden.intCast_num_mul_quadraticExponent fun i ↦ ((r i).val : ℤ)
    simp only [Function.comp_def, Int.cast_natCast] at h
    exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) h
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  rw [← Int.cast_mul, stdAddChar_coe, Int.cast_mul, hk]
  congr 1
  field_simp

/-- *Refining the modulus.* Let {lean}`D` be a denominator and a strong period of $`Q`. If {lean}`D`
divides {lean}`D'` and {lean}`m` is prime to {lean}`D'`, then the Gauss factors of $`Q` at $`a / m`
computed modulo {lean}`D'` and modulo {lean}`D` agree. -/
theorem nahmGaussFactor_eq_of_dvd {D D' : ℕ} [NeZero D] [NeZero D']
    (hden : IsQuadraticDenominator A B C D) (hper : IsQuadraticStrongPeriod A B C D)
    (hD : D ∣ D') (a : ℤ) {m : ℕ} (hm : m.Coprime D') :
    nahmGaussFactor A B C D' a m = nahmGaussFactor A B C D a m := by
  have ⟨t, ht⟩ := hD
  have ht' : D' = t * D := by rw [ht, mul_comm]
  -- An integer `z` which represents `a m⁻¹` modulo `D'` also represents it modulo `D`.
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ZMod D') * m = a :=
    ⟨((a : ZMod D') * (m : ZMod D')⁻¹).cast, by
      rw [intCast_zmod_cast, mul_assoc, mul_comm _ (m : ZMod D'), coe_mul_inv_eq_one m hm, mul_one]⟩
  have hzD : (z : ZMod D) * m = a := by
    simpa only [map_mul, map_intCast, map_natCast] using congrArg (castHom hD (ZMod D)) hz
  have hsum := sum_comp_castHom (ι := ι) D ht'.symm fun y ↦ Complex.exp (2 * Real.pi * Complex.I *
    (z * (quadraticExponent A B C fun i ↦ ((y i).val : ℚ) : ℚ)))
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (ht ▸ NeZero.ne D'))
  rw [nahmGaussFactor_eq_sum_exp (hden.of_dvd hD (NeZero.pos D')) hm hz,
    nahmGaussFactor_eq_sum_exp hden (hm.coprime_dvd_right hD) hzD,
    Finset.sum_congr rfl fun r _ ↦ exp_mul_quadraticExponent_val_castHom hper hD z r, hsum]
  rw [ht, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- *The Gauss factor does not depend on the modulus.* If {lean}`D₁` and {lean}`D₂` are both
denominators and strong periods of $`Q`, and {lean}`m` is prime to both, then they give the same
Gauss factor at $`a / m`. -/
theorem nahmGaussFactor_eq {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (hden₁ : IsQuadraticDenominator A B C D₁) (hper₁ : IsQuadraticStrongPeriod A B C D₁)
    (hden₂ : IsQuadraticDenominator A B C D₂) (hper₂ : IsQuadraticStrongPeriod A B C D₂)
    (a : ℤ) {m : ℕ} (hm₁ : m.Coprime D₁) (hm₂ : m.Coprime D₂) :
    nahmGaussFactor A B C D₁ a m = nahmGaussFactor A B C D₂ a m :=
  (nahmGaussFactor_eq_of_dvd hden₁ hper₁ (Nat.dvd_mul_right D₁ D₂) a (hm₁.mul_right hm₂)).symm.trans
    (nahmGaussFactor_eq_of_dvd hden₂ hper₂ (Nat.dvd_mul_left D₂ D₁) a (hm₁.mul_right hm₂))

/-- The Gauss factor of an integer-valued quadratic exponent is $`1`, for every modulus {lean}`D`.
-/
@[simp]
theorem IsQuadraticDenominator.nahmGaussFactor_eq_one (h : IsQuadraticDenominator A B C 1) (D : ℕ)
    [NeZero D] (a : ℤ) (m : ℕ) : nahmGaussFactor A B C D a m = 1 := by
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
  have hterm (r : ι → ZMod D) :
      ((D * quadraticExponent A B C fun i ↦ ((r i).val : ℚ)).num : ZMod D) = 0 := by
    obtain ⟨k, hk⟩ := h.exists_intCast_eq fun i ↦ ((r i).val : ℤ)
    simp only [Nat.cast_one, one_mul, Function.comp_def, Int.cast_natCast] at hk
    rw [← hk, ← Int.cast_natCast D, ← Int.cast_mul, Rat.num_intCast]
    simp
  rw [nahmGaussFactor_def, Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]]
  simp [hD]

end TauCeti
