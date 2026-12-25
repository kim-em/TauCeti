/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

import Mathlib.NumberTheory.ModularForms.QExpansionInjective
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
import TauCeti.NumberTheory.Bernoulli.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.HahnSeries.Multiplication
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Low-order $`q`-expansion coefficients at level one

Mathlib records the constant and linear $`q`-coefficients of $`E_4`, $`E_6` and $`\Delta`. This file
continues them to the $`q^2` and $`q^3` terms, $`E_4 = 1 + 240 q + 2160 q^2 + 6720 q^3 + \cdots`,
$`E_6 = 1 - 504 q - 16632 q^2 - 122976 q^3 + \cdots` and $`\Delta = q - 24 q^2 + 252 q^3 + \cdots`,
proves that every coefficient of a normalised Eisenstein series is rational and every coefficient of
$`E_4` and of $`\Delta` is an integer, reads off its expansion at every period $`N`, and records
that $`\Delta` is asymptotic to $`q` at $`i\infty`. These are the coefficients the $`q`-expansion of
the modular invariant $`j = E_4^3 / \Delta` is computed from.

The Eisenstein coefficients are $`240 \sigma_3(n)` and $`-504 \sigma_5(n)` (Mathlib's
{name}`EisensteinSeries.E_qExpansion_coeff`). The coefficients of $`\Delta` are read off the
identity $`1728 \Delta = E_4^3 - E_6^2` in the graded ring, transported to $`q`-expansions.

## Main results

* {forward}`TauCeti.ModularForm.E_twelve_qExpansion_coeff`:
  $`E_{12} = 1 + (65520/691) \sum \sigma_{11}(m) q^m`.
* {forward}`ModularForm.qExpansion_add_smul_discriminant`: the $`q`-expansion of $`f + c \Delta` in
  weight $`12`.
* {forward}`TauCeti.ModularForm.qExpansion_E₄_eq`, {forward}`TauCeti.ModularForm.qExpansion_E₆_eq`:
  the $`q`-expansions $`E_4 = 1 + 240 \sum \sigma_3(n) q^n` and
  $`E_6 = 1 - 504 \sum \sigma_5(n) q^n`, as images of integral power series.
* {forward}`TauCeti.ModularForm.E_apply_eq_divisorSumAt`,
  {forward}`TauCeti.ModularForm.E₄_apply_eq_divisorSumAt`,
  {forward}`TauCeti.ModularForm.E₆_apply_eq_divisorSumAt`: the values
  $`E_k(z) = 1 - (2k / B_k) s_{k-1}(q)`, $`E_4(z) = 1 + 240 s_3(q)` and $`E_6(z) = 1 - 504 s_5(q)`
  at $`q = e^{2\pi i z}`.
* {forward}`TauCeti.ModularForm.map_eisensteinQExpansionRat_eq_qExpansion_E`: the rational series
  agrees with the analytic $`q`-expansion in even weights at least four.
* {forward}`ModularForm.qExpansion_mul_restrict_E`: multiplication by a restricted level-one
  Eisenstein series multiplies the rational $`q`-expansion by the rational Eisenstein series.
* {forward}`TauCeti.ModularForm.qExpansion_E_mem_range_map`: the $`q`-expansion of a normalised
  Eisenstein series has rational coefficients.
* {forward}`TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero`,
  {forward}`TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast`: the coefficients of $`E_4`
  are $`240 \sigma_3(m)`, so they are integers.
* {forward}`TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq`: the $`q`-expansion of
  $`\Delta` is $`(E_4^3 - E_6^2) / 1728`, computed on power series.
* {forward}`TauCeti.ModularForm.discriminant_qExpansion_coeff_two`,
  {forward}`TauCeti.ModularForm.discriminant_qExpansion_coeff_three`: $`\tau(2) = -24` and
  $`\tau(3) = 252`.
* {forward}`TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast`: every
  $`q`-coefficient of $`\Delta` is an integer.
* {forward}`TauCeti.ModularForm.qExpansion_natCast_discriminant`: at period $`N`, the expansion of
  $`\Delta` is its expansion at period $`1` in the variable $`q^N`, so it is $`q^N + \cdots` with
  integer coefficients.
* {forward}`TauCeti.ModularForm.qExpansion_natCast_discriminant_order`,
  {forward}`TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow`: at period $`N`,
  $`\Delta` has order $`N` and $`\Delta^m` has order $`m N`.
* {forward}`TauCeti.ModularForm.mapRingHom_laurentQExpansion_discriminant_zpow`: every complex ring
  endomorphism fixes the Laurent expansion of every integer power of $`\Delta` at period $`N`.
* {forward}`TauCeti.ModularForm.mem_range_map_of_qExpansion_discriminant_mul_mem`: if $`\Delta Q` is
  the image of a power series over a ring $`R` under a ring homomorphism from $`R` to $`\mathbb{C}`,
  then so is the power series $`Q`.
* {forward}`TauCeti.ModularForm.qExpansion_discriminantEquiv_mem_range`: dividing a level-one cusp
  form by $`\Delta` preserves the property that its $`q`-expansion is the image of a power series
  over a ring $`R` under a ring homomorphism from $`R` to $`\mathbb{C}`.
* {forward}`TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty`: $`\Delta / q \to 1` at
  $`i\infty`.
* {forward}`TauCeti.ModularForm.algebraicIndependent_qExpansion_E₄_E₆`: the $`q`-expansions of
  $`E_4` and $`E_6` are algebraically independent over $`\mathbb{C}`.

## References

* J.-P. Serre, _A Course in Arithmetic_, VII.4 — the expansions of $`E_4`, $`E_6` and $`\Delta`.
-/

public noncomputable section

open UpperHalfPlane ModularForm EisensteinSeries Filter Topology
open scoped ArithmeticFunction.sigma MatrixGroups

namespace TauCeti.ModularForm

/-- The $`q`-expansion of {name}`E₄` is $`1 + 240 \sum \sigma_3(n) q^n`. -/
theorem qExpansion_E₄_eq :
    qExpansion 1 E₄ = (1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3).map (Int.castRingHom ℂ) := by
  ext m
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  simp only [map_add, map_mul, map_one, map_ofNat, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map, TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]
    norm_num

/-- The $`q`-expansion of {name}`E₆` is $`1 - 504 \sum \sigma_5(n) q^n`. -/
theorem qExpansion_E₆_eq :
    qExpansion 1 E₆ = (1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5).map (Int.castRingHom ℂ) := by
  ext m
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  simp only [map_sub, map_mul, map_one, map_ofNat, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map, TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]
    norm_num

open scoped Real in
/-- The value of the normalised Eisenstein series of even weight $`k \ge 4` at {lean}`z`, as the sum
of its $`q`-expansion at $`q = e^{2\pi i z}`: $`E_k(z) = 1 - (2k / B_k) s_{k-1}(q)`. -/
theorem E_apply_eq_divisorSumAt {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    E hk z = 1 - 2 * k / bernoulli k *
      TauCeti.divisorSumAt (k - 1) (Complex.exp (2 * π * Complex.I * z)) := by
  simp only [q_expansion_bernoulli hk hk2 z, TauCeti.divisorSumAt_eq_tsum_pnat, zpow_natCast]

open scoped Real in
/-- The value $`E_4(z) = 1 + 240 s_3(q)` of the $`q`-expansion at $`q = e^{2\pi i z}`. -/
theorem E₄_apply_eq_divisorSumAt (z : ℍ) :
    E₄ z = 1 + 240 * TauCeti.divisorSumAt 3 (Complex.exp (2 * π * Complex.I * z)) := by
  rw [E₄, E_apply_eq_divisorSumAt _ ⟨2, rfl⟩, bernoulli_four]
  norm_num

open scoped Real in
/-- The value $`E_6(z) = 1 - 504 s_5(q)` of the $`q`-expansion at $`q = e^{2\pi i z}`. -/
theorem E₆_apply_eq_divisorSumAt (z : ℍ) :
    E₆ z = 1 - 504 * TauCeti.divisorSumAt 5 (Complex.exp (2 * π * Complex.I * z)) := by
  rw [E₆, E_apply_eq_divisorSumAt _ ⟨3, rfl⟩, bernoulli_six]
  norm_num

/-- The $`q^2`-coefficient of {name}`E₄` is $`240 \sigma_3(2) = 2160`. -/
theorem E₄_qExpansion_coeff_two : (qExpansion 1 E₄).coeff 2 = 2160 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, bernoulli_four, ArithmeticFunction.sigma_apply,
    Nat.prime_two.divisors]

/-- The constant coefficient of $`E_4^3` is $`1`. -/
theorem E₄_cube_qExpansion_coeff_zero : (qExpansion 1 E₄ ^ 3).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, E_qExpansion_coeff_zero _ ⟨2, rfl⟩, one_pow]

/-- The linear coefficient of $`E_4^3` is $`720`. -/
theorem E₄_cube_qExpansion_coeff_one : (qExpansion 1 E₄ ^ 3).coeff 1 = 720 := by
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

/-- The quadratic coefficient of $`E_4^3` is $`179280`. -/
theorem E₄_cube_qExpansion_coeff_two : (qExpansion 1 E₄ ^ 3).coeff 2 = 179280 := by
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_qExpansion_coeff_one, E₄_qExpansion_coeff_two, E_qExpansion_coeff_zero _ ⟨2, rfl⟩]

/-- The $`q^3`-coefficient of {name}`E₄` is $`240 \sigma_3(3) = 6720`. -/
theorem E₄_qExpansion_coeff_three : (qExpansion 1 E₄).coeff 3 = 6720 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, bernoulli_four, ArithmeticFunction.sigma_apply,
    Nat.prime_three.divisors]

/-- For $`m \ne 0`, the $`q^m`-coefficient of {name}`E₄` is $`240 \sigma_3(m)`. -/
theorem E₄_qExpansion_coeff_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 E₄).coeff m = 240 * σ 3 m := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, hm, bernoulli_four]

/-- *The $`q`-expansion of {name}`E₄` has integer coefficients.* -/
theorem exists_E₄_qExpansion_coeff_eq_intCast (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 E₄).coeff n = m := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp [E_qExpansion_coeff_zero _ ⟨2, rfl⟩]⟩
  · exact ⟨240 * σ 3 n, by simp [E₄_qExpansion_coeff_of_ne_zero hn]⟩

/-- The $`q^2`-coefficient of {name}`E₆` is $`-504 \sigma_5(2) = -16632`. -/
theorem E₆_qExpansion_coeff_two : (qExpansion 1 E₆).coeff 2 = -16632 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, bernoulli_six, ArithmeticFunction.sigma_apply,
    Nat.prime_two.divisors]

/-- The $`q^3`-coefficient of {name}`E₆` is $`-504 \sigma_5(3) = -122976`. -/
theorem E₆_qExpansion_coeff_three : (qExpansion 1 E₆).coeff 3 = -122976 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, bernoulli_six, ArithmeticFunction.sigma_apply,
    Nat.prime_three.divisors]

/-- The $`q`-coefficients of the normalised Eisenstein series of weight $`12`: the constant term is
$`1`, and for $`m \ge 1` the coefficient of $`q^m` is
$`-(24 / B_{12}) \sigma_{11}(m) = (65520/691) \sigma_{11}(m)`. -/
theorem E_twelve_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 (E (by norm_num : 3 ≤ 12))).coeff m =
      if m = 0 then 1 else (65520 / 691 : ℂ) * σ 11 m := by
  rw [E_qExpansion_coeff _ ⟨6, rfl⟩, bernoulli_twelve]
  norm_num

end TauCeti.ModularForm

namespace ModularForm

/-- The $`q`-expansion of a weight-$`12` level-one form plus a multiple of $`\Delta` is the
corresponding linear combination of power series. -/
theorem qExpansion_add_smul_discriminant (f : ModularForm 𝒮ℒ 12) (c : ℂ) :
    qExpansion 1 (f + c • CuspForm.toModularFormₗ CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      qExpansion 1 f + c • qExpansion 1 ModularForm.discriminant := by
  have hΔ : ⇑(CuspForm.toModularFormₗ CuspForm.discriminant) =
      ModularForm.discriminant := (funext (CuspForm.toModularFormₗ_apply _)).trans
        CuspForm.coe_discriminant
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hΔ]

end ModularForm

namespace TauCeti.ModularForm

/-- The $`q`-expansion of the weight-$`12` form $`E_4^3 + c \Delta` is the corresponding linear
combination of power series. -/
theorem qExpansion_E₄_cube_add_smul_discriminant (c : ℂ) :
    qExpansion 1
      (ModularForm.mcast (by norm_num) (E₄.pow 3) +
        c • CuspForm.toModularFormₗ CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      qExpansion 1 E₄ ^ 3 + c • qExpansion 1 ModularForm.discriminant := by
  rw [qExpansion_add_smul_discriminant, coe_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- The rational multiplier $`-2k/B_k` of the divisor sums in the Eisenstein series. -/
def eisensteinMultiplier (k : ℕ) : ℚ := -(2 * (k : ℚ) / bernoulli k)

/-- The Eisenstein multiplier in terms of the Bernoulli number. -/
theorem eisensteinMultiplier_def (k : ℕ) :
    eisensteinMultiplier k = -(2 * (k : ℚ) / bernoulli k) := (rfl)

/-- The rational series $`1 - (2k/B_k) \sum_{n \ge 1} \sigma_{k-1}(n) q^n`. -/
def eisensteinQExpansionRat (k : ℕ) : PowerSeries ℚ :=
  1 + PowerSeries.C (eisensteinMultiplier k) * divisorSumSeries (k - 1)

/-- The rational Eisenstein series in terms of the divisor-sum series. -/
theorem eisensteinQExpansionRat_def (k : ℕ) :
    eisensteinQExpansionRat k =
      1 + PowerSeries.C (eisensteinMultiplier k) * divisorSumSeries (k - 1) := (rfl)

/-- The rational Eisenstein series has constant coefficient one and positive coefficients
$`-(2k/B_k) \sigma_{k-1}(n)`. -/
@[simp]
theorem coeff_eisensteinQExpansionRat (k n : ℕ) :
    (eisensteinQExpansionRat k).coeff n =
      if n = 0 then 1 else eisensteinMultiplier k * σ (k - 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eisensteinQExpansionRat_def]
  · simp [eisensteinQExpansionRat_def, hn.ne']

/-- The normalized rational Eisenstein series has constant term one. -/
@[simp]
theorem constantCoeff_eisensteinQExpansionRat (k : ℕ) :
    PowerSeries.constantCoeff (eisensteinQExpansionRat k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- In even weight at least four, the rational Eisenstein series gives the analytic
$`q`-expansion of the normalized Eisenstein series. -/
theorem map_eisensteinQExpansionRat_eq_qExpansion_E {k : ℕ} (hk : 3 ≤ k) (heven : Even k) :
    (eisensteinQExpansionRat k).map (Rat.castHom ℂ) = qExpansion 1 (E hk) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_eisensteinQExpansionRat, E_qExpansion_coeff hk heven]
  split_ifs <;> simp [eisensteinMultiplier_def]

end TauCeti.ModularForm

namespace ModularForm

open TauCeti.ModularForm in
/-- If {lean}`f` has rational expansion {lean}`S` at period one and its cusp function is analytic at
zero, then multiplying {lean}`f` by the restriction of the level-one Eisenstein series of even
weight $`k \ge 4` gives the rational expansion {lean}`S * eisensteinQExpansionRat k`. -/
theorem qExpansion_mul_restrict_E
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
    {w : ℤ} (f : ModularForm Γ w) (hΓ : Γ ≤ (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (hf₀ : AnalyticAt ℂ (cuspFunction 1 f) 0)
    {k : ℕ} (hk : 3 ≤ k) (he : Even k)
    {S : PowerSeries ℚ} (hS : S.map (Rat.castHom ℂ) = qExpansion 1 f) :
    (S * eisensteinQExpansionRat k).map (Rat.castHom ℂ) =
      qExpansion 1 (f.mul ((E hk).restrict hΓ)) := by
  have hE := ModularFormClass.analyticAt_cuspFunction_zero (E hk) one_pos
    one_mem_strictPeriods_SL
  rw [ModularForm.coe_mul, ModularForm.coe_restrict, UpperHalfPlane.qExpansion_mul hf₀ hE,
    map_mul, hS, map_eisensteinQExpansionRat_eq_qExpansion_E hk he]

end ModularForm

namespace TauCeti.ModularForm

/-- The $`q`-expansion of a normalised Eisenstein series of weight $`k \ge 3` has rational
coefficients, so it is the image of a power series over {lean}`K` under every ring homomorphism
{lean}`φ : K →+* ℂ`. For odd {lean}`k` the series vanishes. -/
theorem qExpansion_E_mem_range_map {K : Type*} [Field K] (φ : K →+* ℂ) {k : ℕ} (hk : 3 ≤ k) :
    qExpansion 1 (E hk) ∈ (PowerSeries.map φ).range := by
  rcases Nat.even_or_odd k with hk2 | hk2
  · have : CharZero K := φ.charZero
    refine RingHom.mem_range.2 ⟨(eisensteinQExpansionRat k).map (Rat.castHom K), ?_⟩
    rw [← map_eisensteinQExpansionRat_eq_qExpansion_E hk hk2, ← RingHom.comp_apply,
      ← PowerSeries.map_comp, RingHom.ext_rat (φ.comp (Rat.castHom K)) (Rat.castHom ℂ)]
  · rw [levelOne_odd_weight_eq_zero hk2.natCast (E hk), FunLike.coe_zero, qExpansion_zero]
    exact zero_mem _

/-- The $`q`-expansion of the discriminant is $`(E_4^3 - E_6^2) / 1728`, the image of Mathlib's
{name}`ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq_graded` under the $`q`-expansion algebra
homomorphism {name}`ModularForm.qExpansionAlgHom`. -/
theorem qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq :
    qExpansion 1 discriminant = (1728 : ℂ)⁻¹ • (qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2) := by
  simpa [CuspForm.coe_discriminant] using congr(ModularForm.qExpansionAlgHom 1 one_pos
    one_mem_strictPeriods_SL $discriminant_eq_E₄_cube_sub_E₆_sq_graded)

/-- The constant coefficient of the discriminant vanishes: $`\Delta` is a cusp form. -/
theorem discriminant_qExpansion_coeff_zero : (qExpansion 1 discriminant).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

/-- The $`q^2`-coefficient of the discriminant is Ramanujan's $`\tau(2) = -24`. -/
theorem discriminant_qExpansion_coeff_two : (qExpansion 1 discriminant).coeff 2 = -24 := by
  rw [qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E₄_qExpansion_coeff_two, E₆_qExpansion_coeff_two,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  norm_num

/-- The $`q^3`-coefficient of the discriminant is Ramanujan's $`\tau(3) = 252`. -/
theorem discriminant_qExpansion_coeff_three : (qExpansion 1 discriminant).coeff 3 = 252 := by
  rw [qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  simp [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E₄_qExpansion_coeff_two, E₆_qExpansion_coeff_two,
    E₄_qExpansion_coeff_three, E₆_qExpansion_coeff_three,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩]
  norm_num

/-- *The $`q`-expansion of the discriminant has integer coefficients.* -/
theorem exists_discriminant_qExpansion_coeff_eq_intCast (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 discriminant).coeff n = m := by
  -- With `E₄ = 1 + 240 A`, `E₆ = 1 - 504 B`, `A = ∑ σ₃(n) qⁿ` and `B = ∑ σ₅(n) qⁿ`, one has
  -- `(E₄³ - E₆²) / 1728 = (5 A + 7 B) / 12 + 100 A² + 8000 A³ - 147 B²`, and `C = (5 A + 7 B) / 12`
  -- is integral by the congruence `12 ∣ 5 σ₃(n) + 7 σ₅(n)`
  -- (`TauCeti.twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two` at `k = 3`).
  let A := TauCeti.divisorSumSeries (R := ℤ) 3
  let B := TauCeti.divisorSumSeries (R := ℤ) 5
  let C : PowerSeries ℤ := PowerSeries.mk fun n ↦ ((5 * σ 3 n + 7 * σ 5 n) / 12 : ℕ)
  have hC : 12 * C = 5 * A + 7 * B := by
    ext n
    have := Nat.mul_div_cancel'
      (twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two (k := 3) (by norm_num) n)
    simp only [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_mk,
      TauCeti.coeff_divisorSumSeries, C, A, B]
    exact_mod_cast this
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have hE₄ : qExpansion 1 E₄ = 1 + 240 * φ A := by
    simp only [qExpansion_E₄_eq, map_add, map_mul, map_one, map_ofNat, φ, A]
  have hE₆ : qExpansion 1 E₆ = 1 - 504 * φ B := by
    simp only [qExpansion_E₆_eq, map_sub, map_mul, map_one, map_ofNat, φ, B]
  set P := C + 100 * A ^ 2 + 8000 * A ^ 3 - 147 * B ^ 2
  have hP : (1 + 240 * φ A) ^ 3 - (1 - 504 * φ B) ^ 2 = 1728 * φ P := by
    have : (1 + 240 * A) ^ 3 - (1 - 504 * B) ^ 2 = 1728 * P := by
      linear_combination (-144) * hC
    simpa only [map_sub, map_pow, map_add, map_mul, map_one, map_ofNat] using congrArg φ this
  refine ⟨P.coeff n, ?_⟩
  rw [qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq, hE₄, hE₆, hP, PowerSeries.coeff_smul,
    PowerSeries.coeff_ofNat_mul, smul_eq_mul, inv_mul_cancel_left₀ (by norm_num)]
  simp [φ]

section Period

variable {N : ℕ} [NeZero N]

/-- The expansion of a normalized Eisenstein series of weight $`k \ge 3` in the parameter of any
positive integral period is the image of a power series over {lean}`K` under every ring homomorphism
{lean}`φ : K →+* ℂ`. -/
theorem qExpansion_natCast_E_mem_range_map {K : Type*} [Field K] (φ : K →+* ℂ) {k : ℕ}
    (hk : 3 ≤ k) : qExpansion N (E hk) ∈ (PowerSeries.map φ).range := by
  have hperiod : qExpansion N (E hk) =
      PowerSeries.expand N (NeZero.ne N) (qExpansion 1 (E hk)) :=
    ModularFormClass.qExpansion_natCast_eq_expand (E hk) one_mem_strictPeriods_SL
  obtain ⟨P, hP⟩ := qExpansion_E_mem_range_map φ hk
  exact ⟨PowerSeries.expand N (NeZero.ne N) P, by rw [PowerSeries.map_expand, hP, hperiod]⟩

/-- The normalized Eisenstein series has coefficients in every subfield of $`\mathbb{C}`, also
when expanded in the parameter of any positive integral period. -/
theorem qExpansion_natCast_E_coeff_mem {K : Subfield ℂ} {k : ℕ} (hk : 3 ≤ k) (i : ℕ) :
    (qExpansion N (E hk)).coeff i ∈ K := by
  obtain ⟨P, hP⟩ := qExpansion_natCast_E_mem_range_map (N := N) K.subtype hk
  rw [← hP, PowerSeries.coeff_map]
  exact (P.coeff i).property

/-- The expansion of $`\Delta` at period {lean}`N` is its expansion at period $`1` in the variable
$`q^N`. -/
theorem qExpansion_natCast_discriminant :
    qExpansion N discriminant =
      PowerSeries.expand N (NeZero.ne N) (qExpansion 1 discriminant) := by
  simpa only [CuspForm.coe_discriminant] using ModularFormClass.qExpansion_natCast_eq_expand
    (m := N) CuspForm.discriminant one_mem_strictPeriods_SL

omit [NeZero N] in
/-- The coefficients of $`\Delta` at period {lean}`N` vanish below {lean}`N`. -/
@[simp]
theorem qExpansion_natCast_discriminant_coeff_of_lt {i : ℕ} (hi : i < N) :
    (qExpansion N discriminant).coeff i = 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [qExpansion_natCast_discriminant, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h hi
    simpa using discriminant_qExpansion_coeff_zero
  · rfl

/-- The coefficient of $`q^N` in the expansion of $`\Delta` at period {lean}`N` is $`1`. -/
@[simp]
theorem qExpansion_natCast_discriminant_coeff_self :
    (qExpansion N discriminant).coeff N = 1 := by
  simpa [qExpansion_natCast_discriminant, discriminant_qExpansion_coeff_one] using
    PowerSeries.coeff_expand_mul N (NeZero.ne N) (qExpansion 1 discriminant) 1

/-- The expansion of $`\Delta` at period {lean}`N` has order {lean}`N`. -/
@[simp]
theorem qExpansion_natCast_discriminant_order : (qExpansion N discriminant).order = N :=
  PowerSeries.order_eq_nat.mpr
    ⟨by simp, fun _ hi ↦ qExpansion_natCast_discriminant_coeff_of_lt hi⟩

/-- The Laurent expansion of $`\Delta^m` at period {lean}`N` has order $`m N`: in the parameter
$`\exp(2 \pi i \tau / N)` the discriminant vanishes to order {lean}`N` at $`i\infty`, with leading
coefficient $`1` ({name}`TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_self`). -/
@[simp]
theorem orderTop_laurentQExpansion_discriminant_pow (m : ℕ) :
    (UpperHalfPlane.laurentQExpansion N (discriminant ^ m)).orderTop = (m * N : WithTop ℤ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hΔ : AnalyticAt ℂ (cuspFunction N discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant hN
        (by rw [Subgroup.strictPeriods_SL2Z]; exact ⟨N, by simp⟩)
  have h1 : (UpperHalfPlane.laurentQExpansion N discriminant).orderTop = (N : ℤ) := by
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ, PowerSeries.orderTop_coe,
      qExpansion_natCast_discriminant_order, ENat.map_natCast]
  rw [UpperHalfPlane.laurentQExpansion_pow hΔ.meromorphicAt, HahnSeries.orderTop_pow, h1,
    ← WithTop.coe_nsmul, nsmul_eq_mul]
  simp

/-- The coefficients of $`\Delta` at period {lean}`N` lie in every subring of $`\mathbb{C}`. -/
theorem qExpansion_natCast_discriminant_coeff_mem {R : Subring ℂ} (i : ℕ) :
    (qExpansion N discriminant).coeff i ∈ R := by
  rw [qExpansion_natCast_discriminant, PowerSeries.coeff_expand]
  split_ifs
  · obtain ⟨m, hm⟩ := exists_discriminant_qExpansion_coeff_eq_intCast (i / N)
    rw [hm]
    exact intCast_mem R m
  · exact R.zero_mem

/-- The Laurent expansion of $`\Delta^m` at $`\infty` is fixed by every ring endomorphism of
$`\mathbb{C}`: the $`q`-expansion of $`\Delta` has integer coefficients. -/
theorem mapRingHom_laurentQExpansion_discriminant_zpow (φ : ℂ →+* ℂ) (m : ℤ) :
    HahnSeries.mapRingHom φ (UpperHalfPlane.laurentQExpansion N
        fun τ ↦ ModularForm.discriminant τ ^ m) =
      UpperHalfPlane.laurentQExpansion N fun τ ↦ ModularForm.discriminant τ ^ m := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hperiodSL : (N : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨N, by simp⟩
  have hΔ : AnalyticAt ℂ (cuspFunction N ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant hN hperiodSL
  have hfix : HahnSeries.mapRingHom φ
      (UpperHalfPlane.laurentQExpansion N ModularForm.discriminant) =
      UpperHalfPlane.laurentQExpansion N ModularForm.discriminant := by
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]
    ext n
    rw [HahnSeries.coeff_mapRingHom, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero φ
    · exact ModularForm.qExpansion_natCast_discriminant_coeff_mem (N := N)
        (R := φ.eqLocus (RingHom.id ℂ)) _
  have hpow : UpperHalfPlane.laurentQExpansion N
      (fun τ ↦ ModularForm.discriminant τ ^ m) =
      UpperHalfPlane.laurentQExpansion N ModularForm.discriminant ^ m :=
    UpperHalfPlane.laurentQExpansion_zpow hΔ.meromorphicAt m
  rw [hpow, map_zpow₀, hfix]

end Period

/-- If the $`q`-expansion of $`\Delta` times a power series {lean}`Q` is the image of a power series
over a ring {lean}`R` under {lean}`φ : R →+* ℂ`, then so is {lean}`Q`: the $`q`-expansion of
$`\Delta` has integer coefficients and is $`q` times a power series with constant term $`1`. -/
theorem mem_range_map_of_qExpansion_discriminant_mul_mem {R : Type*} [Ring R] (φ : R →+* ℂ)
    {Q : PowerSeries ℂ} (hQ : qExpansion 1 discriminant * Q ∈ (PowerSeries.map φ).range) :
    Q ∈ (PowerSeries.map φ).range := by
  rw [PowerSeries.mem_map_range] at hQ ⊢
  refine PowerSeries.coeff_mem_of_coeff_mul_mem (m := 1) (D := qExpansion 1 discriminant)
    (fun i hi ↦ by rw [Nat.lt_one_iff.1 hi, discriminant_qExpansion_coeff_zero])
    discriminant_qExpansion_coeff_one (fun i ↦ ?_) (by simpa only [mul_comm] using hQ)
  simpa using
    qExpansion_natCast_discriminant_coeff_mem (N := 1) (R := φ.range) i

/-- Dividing a level-one cusp form by $`\Delta` preserves the property that its $`q`-expansion is
the image of a power series over a ring {lean}`R` under {lean}`φ : R →+* ℂ`. -/
theorem qExpansion_discriminantEquiv_mem_range {R : Type*} [Ring R] (φ : R →+* ℂ) {k : ℤ}
    {g : CuspForm 𝒮ℒ k} (hg : qExpansion 1 g ∈ (PowerSeries.map φ).range) :
    qExpansion 1 (CuspForm.discriminantEquiv g) ∈ (PowerSeries.map φ).range := by
  have hΔg : qExpansion 1 discriminant * qExpansion 1 (CuspForm.discriminantEquiv g) =
      qExpansion 1 g := by
    rw [← CuspForm.coe_discriminant, ← ModularForm.qExpansion_mul_coe one_pos
      one_mem_strictPeriods_SL, CuspForm.coe_discriminant, discriminant_mul_discriminantEquiv]
  exact mem_range_map_of_qExpansion_discriminant_mul_mem φ (hΔg ▸ hg)

/-- The discriminant is asymptotic to $`q` at $`i\infty`: $`\Delta / q \to 1`. -/
theorem tendsto_discriminant_div_qParam_atImInfty :
    Tendsto (fun τ ↦ discriminant τ / Function.Periodic.qParam 1 τ) atImInfty (𝓝 1) := by
  simpa [discriminant_qExpansion_coeff_one] using
    TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
        one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL).differentiableAt
      discriminant_qExpansion_coeff_zero

/-- The level-one $`q`-expansions of {name}`E₄` and {name}`E₆` satisfy no nonzero polynomial
relation over $`\mathbb{C}` in $`\mathbb{C}[[q]]`. -/
theorem algebraicIndependent_qExpansion_E₄_E₆ :
    AlgebraicIndependent ℂ ![qExpansion 1 E₄, qExpansion 1 E₆] := by
  convert _root_.ModularForm.algebraicIndependent_E₄_E₆.map'
    (_root_.ModularForm.qExpansionAlgHom_injective one_pos one_mem_strictPeriods_SL) using 1
  ext i
  fin_cases i <;> simp

end TauCeti.ModularForm
