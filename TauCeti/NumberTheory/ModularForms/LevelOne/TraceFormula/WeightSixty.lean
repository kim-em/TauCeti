/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.EichlerSelberg

import Mathlib.Tactic.ComputeDegree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of $`T_2` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))`

The space $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` has dimension $`5`
({name}`CuspForm.dimension_level_one`), and the Hecke operator $`T_2` on it has characteristic
polynomial

    X⁵ + 449691864 X⁴ - 2209450184054433792 X³ - 736010060393513697870348288 X²
      + 810634763334812972416233648439689216 X + 263222216157060824115203098902237248565018624.

This file computes it from the Eichler–Selberg trace formula
{name}`TauCeti.trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min`, without a basis of the
space.

* The trace formula gives the traces of $`T_2`, $`T_4`, $`T_8`, $`T_{16}` and $`T_{32}`. Its right
  side needs the Hurwitz class numbers $`H(4n - t^2)` for $`t^2 \le 4n` and the Dickson values
  $`P_{60}(t, n) = E_{58}(t, n)`, which are integers computed by iterating their recurrence
  ({name}`TauCeti.dickson_eval_intCast`). So the trace is the image of a rational number
  ({name}`TauCeti.trace_heckeTCuspLevelOne_eq_ratCast`, in every even weight $`w + 2 \ge 4`), and
  the kernel checks a rational equality for it.
* $`T_{2^j} = E_j(T_2, 2^{59})` and the expansion of $`X^j` in the $`E_i` write the trace of
  $`T_2^j` through those of $`T_1, T_2, \ldots, T_{2^j}`
  ({name}`TauCeti.trace_pow_heckeTCuspLevelOne_eq_sum`), so the traces of the powers of $`T_2`
  follow from the traces above and $`\dim S_{60}(\operatorname{SL}(2, \mathbb{Z})) = 5`.
* Newton's identities ({name}`LinearMap.mul_coeff_reverse_charpoly_eq_neg_sum`) turn the traces of
  $`T_2, T_2^2, \ldots, T_2^5` into the coefficients of the characteristic polynomial.

## Main definitions

* {forward}`TauCeti.heckeCharpolySixtyTwo`: the quintic above, with integer coefficients
  ({forward}`TauCeti.heckeCharpolySixtyTwo_def`).

## Main results

* {forward}`TauCeti.trace_heckeTCuspLevelOne_sixty_two`,
  {forward}`TauCeti.trace_heckeTCuspLevelOne_sixty_four`,
  {forward}`TauCeti.trace_heckeTCuspLevelOne_sixty_eight`,
  {forward}`TauCeti.trace_heckeTCuspLevelOne_sixty_sixteen`,
  {forward}`TauCeti.trace_heckeTCuspLevelOne_sixty_thirtyTwo`: the traces of $`T_2`, $`T_4`, $`T_8`,
  $`T_{16}` and $`T_{32}` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))`.
* {forward}`TauCeti.charpoly_heckeTCuspLevelOne_sixty_two`: the characteristic polynomial of $`T_2`
  on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is the image of
  {forward}`TauCeti.heckeCharpolySixtyTwo` in $`\mathbb{C}[X]`.

## References

* D. Zagier, _The Eichler–Selberg trace formula on SL₂(ℤ)_, appendix to S. Lang,
  _Introduction to Modular Forms_, Springer, 1976.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.3.1.
-/

public section

open Module Polynomial
open scoped MatrixGroups

namespace TauCeti

/-! ### The traces of $`T_2`, $`T_4`, $`T_8`, $`T_{16}` and $`T_{32}` -/

/-- The trace of $`T_n` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is the integer {lean}`v` when
the rational number of {name}`trace_heckeTCuspLevelOne_eq_ratCast` in weight $`60` is {lean}`v`. -/
private theorem trace_heckeTCuspLevelOne_sixty_eq_intCast (n : ℕ) [NeZero n] (v : ℤ)
    (h : (-(∑ i ∈ Finset.range (2 * (4 * n).sqrt + 1),
        hurwitzClassNumber (4 * n - ((i : ℤ) - (4 * n).sqrt) ^ 2).toNat *
          ((fun p : ℤ × ℤ ↦ (p.2, ((i : ℤ) - (4 * n).sqrt) * p.2 - n * p.1))^[58]
            (1, (i : ℤ) - (4 * n).sqrt)).1) / 2 -
      (∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℚ) ^ (58 + 1)) / 2 : ℚ) = v) :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 n) = v := by
  rw [trace_heckeTCuspLevelOne_eq_ratCast (k := 60) (w := 58) (by norm_num) (by decide)
    (by decide), h, Rat.cast_intCast]

/-- *The trace of $`T_2` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is $`-449691864`*, by the
Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_two :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2) = -449691864 := by
  exact_mod_cast trace_heckeTCuspLevelOne_sixty_eq_intCast 2 (-449691864) (by decide +kernel)

/-- *The trace of $`T_4` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is $`1738819379139544640`*,
by the Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_four :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 4) = 1738819379139544640 := by
  exact_mod_cast trace_heckeTCuspLevelOne_sixty_eq_intCast 4 1738819379139544640 (by decide +kernel)

/-- *The trace of $`T_8` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is
$`-345163648945131266751137280`*, by the Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_eight :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 8) = -345163648945131266751137280 := by
  exact_mod_cast trace_heckeTCuspLevelOne_sixty_eq_intCast 8
    (-345163648945131266751137280) (by decide +kernel)

/-- *The trace of $`T_{16}` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is
$`694835480494500010980166187386081280`*, by the Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_sixteen :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 16) = 694835480494500010980166187386081280 := by
  exact_mod_cast trace_heckeTCuspLevelOne_sixty_eq_intCast 16
    694835480494500010980166187386081280 (by decide +kernel)

/-- *The trace of $`T_{32}` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))` is
$`-1074522626525330530995966308544265757955293184`*, by the Eichler–Selberg trace formula. -/
@[simp]
theorem trace_heckeTCuspLevelOne_sixty_thirtyTwo :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 32) =
      -1074522626525330530995966308544265757955293184 := by
  exact_mod_cast trace_heckeTCuspLevelOne_sixty_eq_intCast 32
    (-1074522626525330530995966308544265757955293184) (by decide +kernel)

/-! ### The characteristic polynomial of $`T_2` -/

private theorem finrank_cuspForm_sixty : finrank ℂ (CuspForm 𝒮ℒ 60) = 5 := by
  simpa [Nat.ModEq] using CuspForm.dimension_level_one 60 (by decide)

/-- The traces of $`T_2^2, \ldots, T_2^5` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))`, from those
of $`T_1 = 1, T_2, T_4, \ldots, T_{32}`. -/
private theorem trace_pow_heckeTCuspLevelOne_sixty_two :
    LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 2) = 4621123140656662080 ∧
      LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 3) = -863623069397468870551340544 ∧
      LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 4) =
        7024988852212450664637136898288455680 ∧
      LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 5) =
        -2617594582362029773712841192024643647492685824 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [trace_pow_heckeTCuspLevelOne_eq_sum]
    norm_num [Finset.sum_range_succ, Nat.choose, heckeTCuspLevelOne_one, finrank_cuspForm_sixty]

/-- *The characteristic polynomial of $`T_2` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))`, with
integer coefficients*: the monic quintic

    X⁵ + 449691864 X⁴ - 2209450184054433792 X³ - 736010060393513697870348288 X²
      + 810634763334812972416233648439689216 X + 263222216157060824115203098902237248565018624

({forward}`heckeCharpolySixtyTwo_def`, {forward}`charpoly_heckeTCuspLevelOne_sixty_two`). -/
noncomputable def heckeCharpolySixtyTwo : ℤ[X] :=
  X ^ 5 + C 449691864 * X ^ 4 - C 2209450184054433792 * X ^ 3 -
    C 736010060393513697870348288 * X ^ 2 + C 810634763334812972416233648439689216 * X +
    C 263222216157060824115203098902237248565018624

/-- The coefficients of {name}`heckeCharpolySixtyTwo`. -/
theorem heckeCharpolySixtyTwo_def :
    heckeCharpolySixtyTwo =
      X ^ 5 + C 449691864 * X ^ 4 - C 2209450184054433792 * X ^ 3 -
        C 736010060393513697870348288 * X ^ 2 + C 810634763334812972416233648439689216 * X +
        C 263222216157060824115203098902237248565018624 :=
  (rfl)

/-- The characteristic polynomial of $`T_2` in weight 60 at level one is monic over $`\mathbb{Z}`.
-/
@[simp]
theorem monic_heckeCharpolySixtyTwo : heckeCharpolySixtyTwo.Monic := by
  rw [heckeCharpolySixtyTwo_def]
  monicity!

/-- The characteristic polynomial of $`T_2` in weight 60 at level one has degree five. -/
@[simp]
theorem natDegree_heckeCharpolySixtyTwo : heckeCharpolySixtyTwo.natDegree = 5 := by
  rw [heckeCharpolySixtyTwo_def]
  compute_degree!

/-- *The characteristic polynomial of $`T_2` on $`S_{60}(\operatorname{SL}(2, \mathbb{Z}))`*: on
this five-dimensional space, $`T_2` has the characteristic polynomial {name}`heckeCharpolySixtyTwo`,
mapped to $`\mathbb{C}[X]`. -/
@[simp]
theorem charpoly_heckeTCuspLevelOne_sixty_two :
    (heckeTCuspLevelOne 60 2).charpoly = heckeCharpolySixtyTwo.map (Int.castRingHom ℂ) := by
  rw [heckeCharpolySixtyTwo_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_ofNat]
  obtain ⟨hp2, hp3, hp4, hp5⟩ := trace_pow_heckeTCuspLevelOne_sixty_two
  have hp1 : LinearMap.trace ℂ _ (heckeTCuspLevelOne 60 2 ^ 1) = -449691864 := by
    rw [pow_one, trace_heckeTCuspLevelOne_sixty_two]
  set T := heckeTCuspLevelOne 60 2
  have h1 := T.mul_coeff_reverse_charpoly_eq_neg_sum 1
  have h2 := T.mul_coeff_reverse_charpoly_eq_neg_sum 2
  have h3 := T.mul_coeff_reverse_charpoly_eq_neg_sum 3
  have h4 := T.mul_coeff_reverse_charpoly_eq_neg_sum 4
  have h5 := T.mul_coeff_reverse_charpoly_eq_neg_sum 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, hp1, hp2, hp3, hp4, hp5] at h1 h2 h3 h4 h5
  have hc0 : T.charpoly.reverse.coeff 0 = 1 := by
    rw [coeff_zero_reverse, (LinearMap.charpoly_monic T).leadingCoeff]
  have hc1 : T.charpoly.reverse.coeff 1 = 449691864 := by
    rw [hc0] at h1
    linear_combination h1
  have hc2 : T.charpoly.reverse.coeff 2 = -2209450184054433792 := by
    rw [hc0, hc1] at h2
    linear_combination h2 / 2
  have hc3 : T.charpoly.reverse.coeff 3 = -736010060393513697870348288 := by
    rw [hc0, hc1, hc2] at h3
    linear_combination h3 / 3
  have hc4 : T.charpoly.reverse.coeff 4 = 810634763334812972416233648439689216 := by
    rw [hc0, hc1, hc2, hc3] at h4
    linear_combination h4 / 4
  have hc5 : T.charpoly.reverse.coeff 5 = 263222216157060824115203098902237248565018624 := by
    rw [hc0, hc1, hc2, hc3, hc4] at h5
    linear_combination h5 / 5
  have hdeg : T.charpoly.natDegree = 5 := by
    rw [LinearMap.charpoly_natDegree, finrank_cuspForm_sixty]
  have hcoeff (r : ℕ) (hr : r ≤ 5) : T.charpoly.coeff r = T.charpoly.reverse.coeff (5 - r) := by
    rw [coeff_reverse, hdeg, revAt_le (Nat.sub_le 5 r), Nat.sub_sub_self hr]
  rw [T.charpoly.as_sum_range_C_mul_X_pow, hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hcoeff 0 (by norm_num),
    hcoeff 1 (by norm_num), hcoeff 2 (by norm_num), hcoeff 3 (by norm_num),
    hcoeff 4 (by norm_num), hcoeff 5 le_rfl, Nat.reduceSub, Nat.reduceAdd, hc0, hc1, hc2, hc3,
    hc4, hc5, map_neg, map_one, pow_zero, pow_one, mul_one, one_mul]
  ring

end TauCeti
