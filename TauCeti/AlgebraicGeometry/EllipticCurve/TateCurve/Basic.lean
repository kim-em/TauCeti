/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Congruence
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate curve over $`\mathbb{Z}[\![q]\!]`

The Tate curve is the Weierstrass equation

$`E_q : y^2 + xy = x^3 + a_4(q) x + a_6(q)`, $`a_4(q) = -5 s_3(q)`,
$`a_6(q) = -(5 s_3(q) + 7 s_5(q)) / 12`,

where $`s_k(q) = \sum_{n \ge 1} n^k q^n / (1 - q^n) = \sum_{n \ge 1} \sigma_k(n) q^n`. This file
defines it as a Weierstrass curve over the formal power series ring $`\mathbb{Z}[\![q]\!]`. The
division by $`12` in $`a_6` is carried out on coefficients, using
$`12 \mid 5 \sigma_3(n) + 7 \sigma_5(n)`, so no denominator is ever introduced: the curve is defined
over $`\mathbb{Z}[\![q]\!]`, and by {name}`WeierstrassCurve.map` over $`R[\![q]\!]` for every
commutative ring $`R`, residue characteristics $`2` and $`3` included. Over a complete
non-archimedean field $`K` and $`q \in K^x` with $`|q| < 1` the series converge, and specialising
gives the curve whose points are $`K^x / q^z`; this file contains the formal half of that story.

The formal invariants are those of the Tate curve as an elliptic curve over the Laurent series
$`\mathbb{Z}(\!(q)\!)`: $`c_4 = 1 + 240 s_3` and $`c_6 = -1 + 504 s_5`, the discriminant is $`q`
times a unit of $`\mathbb{Z}[\![q]\!]`, so that the curve is elliptic over $`\mathbb{Z}(\!(q)\!)`,
and its $`j`-invariant is $`1 / q + 744 + \cdots` with integral coefficients.

## Main definitions

* {forward}`TauCeti.divisorSumSeries` $`k`: the series $`s_k(q) = \sum_{n \ge 1} \sigma_k(n) q^n` in
  $`\mathbb{Z}[\![q]\!]`.
* {forward}`TauCeti.tateCurve`: the Tate curve, a Weierstrass curve over $`\mathbb{Z}[\![q]\!]`.

## Main results

* {forward}`TauCeti.tateCurve_a₄` and {forward}`TauCeti.twelve_mul_tateCurve_a₆`: $`a_4 = -5 s_3`
  and $`12 a_6 = -(5 s_3 + 7 s_5)`, which determine the coefficients since $`\mathbb{Z}[\![q]\!]` is
  torsion-free.
* {forward}`TauCeti.constantCoeff_tateCurve_a₄` and {forward}`TauCeti.constantCoeff_tateCurve_a₆`:
  at $`q = 0` the Tate curve is the nodal cubic $`y^2 + xy = x^3`.
* {forward}`TauCeti.tateCurve_c₄` and {forward}`TauCeti.tateCurve_c₆`: $`c_4 = 1 + 240 s_3` and
  $`c_6 = -1 + 504 s_5`.
* {forward}`TauCeti.constantCoeff_tateCurve_c₄`: $`c_4` is $`1` at $`q = 0`, so it is a unit of
  $`\mathbb{Z}[\![q]\!]`.
* {forward}`TauCeti.order_tateCurve_Δ` and {forward}`TauCeti.exists_tateCurve_Δ_eq_X_mul`:
  $`\Delta = q \cdot u` with $`u` a power series of constant coefficient $`1`, and
  $`\Delta = q - 24 q^2 + \cdots`.
* {forward}`TauCeti.exists_tateCurve_a₆_eq_X_mul`: $`a_6 = q \cdot u` with $`u` a power series of
  constant coefficient $`-1`, so $`a_6 = -q + \cdots`.
* {forward}`TauCeti.exists_tateCurve_Δ_inv_eq` and
  {forward}`TauCeti.tateCurve_Δ_inv_notMem_range_algebraMap`: over $`\mathbb{Z}(\!(q)\!)` the
  inverse discriminant is $`q^{-1} \cdot v(q)` with
  $`v = 1 + 24 q + \cdots \in \mathbb{Z}[\![q]\!]`, and fails holomorphy at the cusp (not in the
  {name}`Set.range` of {name}`algebraMap` from $`\mathbb{Z}[\![q]\!]` to $`\mathbb{Z}(\!(q)\!)`).
* {forward}`TauCeti.exists_tateCurve_j_eq`: over $`\mathbb{Z}(\!(q)\!)` the Tate curve is elliptic
  and $`j = q^{-1} \cdot J(q)` with $`J \in \mathbb{Z}[\![q]\!]` and $`J = 1 + 744 q + \cdots`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, §V.3.
* J. Tate, _A review of non-Archimedean elliptic functions_, in *Elliptic curves, modular forms,
  & Fermat's last theorem* (Hong Kong, 1993), International Press (1995), 162–184.
-/

public section

open PowerSeries ArithmeticFunction
open scoped ArithmeticFunction.sigma LaurentSeries

namespace TauCeti

/-- *The Tate curve* $`y^2 + xy = x^3 + a_4 x + a_6` over $`\mathbb{Z}[\![q]\!]`, with
$`a_4 = -5 s_3` and $`a_6 = -(5 s_3 + 7 s_5) / 12`. The $`n`-th coefficient of $`a_6` is
$`-(5 \sigma_3(n) + 7 \sigma_5(n)) / 12`, an integer by
{name}`twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two`; use {forward}`coeff_tateCurve_a₆` and
{forward}`twelve_mul_tateCurve_a₆` rather than the definition. -/
noncomputable def tateCurve : WeierstrassCurve ℤ⟦X⟧ where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := PowerSeries.mk fun n ↦ -5 * σ 3 n
  a₆ := PowerSeries.mk fun n ↦ -(((5 * σ 3 n + 7 * σ 5 n) / 12 : ℕ) : ℤ)

@[simp] theorem tateCurve_a₁ : tateCurve.a₁ = 1 := (rfl)
@[simp] theorem tateCurve_a₂ : tateCurve.a₂ = 0 := (rfl)
@[simp] theorem tateCurve_a₃ : tateCurve.a₃ = 0 := (rfl)

@[simp]
theorem coeff_tateCurve_a₄ (n : ℕ) : coeff n tateCurve.a₄ = -5 * σ 3 n := by
  simp [tateCurve]

/-- The {lean}`n`-th coefficient of $`a_6` is $`-(5 \sigma_3(n) + 7 \sigma_5(n)) / 12`. -/
@[simp]
theorem coeff_tateCurve_a₆ (n : ℕ) :
    coeff n tateCurve.a₆ = -(((5 * σ 3 n + 7 * σ 5 n) / 12 : ℕ) : ℤ) := by
  simp [tateCurve]

/-- The coefficients of $`a_6`: $`12 \cdot [q^n] a_6 = -(5 \sigma_3(n) + 7 \sigma_5(n))`. -/
-- `coeff_tateCurve_a₆` already simplifies the left-hand side; `simpNF` rejects this as a simp rule.
theorem twelve_mul_coeff_tateCurve_a₆ (n : ℕ) :
    12 * coeff n tateCurve.a₆ = -(5 * σ 3 n + 7 * σ 5 n) := by
  have h : (12 : ℤ) * (((5 * σ 3 n + 7 * σ 5 n) / 12 : ℕ) : ℤ) = 5 * σ 3 n + 7 * σ 5 n := by
    exact_mod_cast Nat.mul_div_cancel'
      (twelve_dvd_five_mul_sigma_add_seven_mul_sigma_add_two (k := 3) (by norm_num) n)
  simp only [tateCurve, coeff_mk]
  linear_combination -h

/-- $`a_4 = -5 s_3`. -/
-- Keep the coefficient and constant-coefficient simp rules: tagging this makes both redundant
-- according to `simpNF`.
theorem tateCurve_a₄ : tateCurve.a₄ = -5 * divisorSumSeries 3 := by
  ext n
  rw [coeff_tateCurve_a₄, ← map_ofNat C 5, ← map_neg, coeff_C_mul, coeff_divisorSumSeries]

/-- $`12 a_6 = -(5 s_3 + 7 s_5)`. -/
@[simp]
theorem twelve_mul_tateCurve_a₆ :
    12 * tateCurve.a₆ = -(5 * divisorSumSeries 3 + 7 * divisorSumSeries 5) := by
  ext n
  rw [← map_ofNat C 12, ← map_ofNat C 5, ← map_ofNat C 7]
  simp only [coeff_C_mul, map_neg, map_add, coeff_divisorSumSeries]
  exact twelve_mul_coeff_tateCurve_a₆ n

/-- $`c_4 = 1 + 240 s_3`, the normalised Eisenstein series of weight $`4`. -/
@[simp]
theorem tateCurve_c₄ : tateCurve.c₄ = 1 + 240 * divisorSumSeries 3 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, tateCurve_a₁,
    tateCurve_a₂, tateCurve_a₃, tateCurve_a₄]
  ring

/-- $`c_6 = -1 + 504 s_5`, minus the normalised Eisenstein series of weight $`6`. -/
@[simp]
theorem tateCurve_c₆ : tateCurve.c₆ = -1 + 504 * divisorSumSeries 5 := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    tateCurve_a₁, tateCurve_a₂, tateCurve_a₃, tateCurve_a₄]
  linear_combination (-72 : ℤ⟦X⟧) * twelve_mul_tateCurve_a₆

private theorem tateCurve_Δ_eq :
    tateCurve.Δ = tateCurve.a₄ ^ 2 - tateCurve.a₆ - 64 * tateCurve.a₄ ^ 3
      - 432 * tateCurve.a₆ ^ 2 + 72 * (tateCurve.a₄ * tateCurve.a₆) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, tateCurve_a₁, tateCurve_a₂, tateCurve_a₃]
  ring

/-- $`a_4` vanishes at $`q = 0`. -/
@[simp]
theorem constantCoeff_tateCurve_a₄ : constantCoeff tateCurve.a₄ = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_tateCurve_a₄]
  simp

/-- $`a_6` vanishes at $`q = 0`. -/
@[simp]
theorem constantCoeff_tateCurve_a₆ : constantCoeff tateCurve.a₆ = 0 := by
  have h := twelve_mul_coeff_tateCurve_a₆ 0
  simp only [ArithmeticFunction.map_zero, coeff_zero_eq_constantCoeff_apply] at h
  omega

-- Not a simp lemma: `simp` already proves it from `tateCurve_c₄` and
-- `constantCoeff_divisorSumSeries`.
/-- $`c_4` is $`1` at $`q = 0`, so it is a unit of $`\mathbb{Z}[\![q]\!]`. -/
theorem constantCoeff_tateCurve_c₄ : constantCoeff tateCurve.c₄ = 1 := by
  simp

private theorem coeff_tateCurve_Δ :
    constantCoeff tateCurve.Δ = 0 ∧ coeff 1 tateCurve.Δ = 1 ∧ coeff 2 tateCurve.Δ = -24 := by
  simp [map_ofNat constantCoeff, tateCurve_Δ_eq, coeff_mul, pow_succ,
    Finset.Nat.antidiagonal_succ, constantCoeff_tateCurve_a₆, sigma_apply,
    Nat.Prime.divisors Nat.prime_two]

/-- $`\Delta` vanishes at $`q = 0`. -/
@[simp]
theorem constantCoeff_tateCurve_Δ : constantCoeff tateCurve.Δ = 0 :=
  coeff_tateCurve_Δ.1

/-- The $`q`-coefficient of $`\Delta` is $`1`. -/
@[simp]
theorem coeff_one_tateCurve_Δ : coeff 1 tateCurve.Δ = 1 :=
  coeff_tateCurve_Δ.2.1

/-- The $`q^2`-coefficient of $`\Delta` is $`-24`. -/
@[simp]
theorem coeff_two_tateCurve_Δ : coeff 2 tateCurve.Δ = -24 :=
  coeff_tateCurve_Δ.2.2

/-- *$`v(\Delta) = v(q)`*: the discriminant of the Tate curve has order $`1` in $`q`. -/
@[simp]
theorem order_tateCurve_Δ : tateCurve.Δ.order = 1 := by
  rw [← Nat.cast_one, order_eq_nat]
  refine ⟨by simp, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simp

/-- *The discriminant of the Tate curve is $`q` times a unit*: $`\Delta = q \cdot u` with
$`u \in \mathbb{Z}[\![q]\!]` of constant coefficient $`1`, hence invertible in
$`\mathbb{Z}[\![q]\!]`. -/
theorem exists_tateCurve_Δ_eq_X_mul :
    ∃ u : ℤ⟦X⟧, constantCoeff u = 1 ∧ IsUnit u ∧ tateCurve.Δ = X * u := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr constantCoeff_tateCurve_Δ
  have hu₀ : constantCoeff u = 1 := by
    have h := coeff_one_tateCurve_Δ
    rwa [hu, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h
  exact ⟨u, hu₀, isUnit_iff_constantCoeff.mpr (by simp only [hu₀, isUnit_one]), hu⟩

/-- *The coefficient $`a_6` of the Tate curve is $`q` times a unit*: $`a_6 = q \cdot u` with
$`u \in \mathbb{Z}[\![q]\!]` of constant coefficient $`-1`, hence invertible in
$`\mathbb{Z}[\![q]\!]`. -/
theorem exists_tateCurve_a₆_eq_X_mul :
    ∃ u : ℤ⟦X⟧, constantCoeff u = -1 ∧ IsUnit u ∧ tateCurve.a₆ = X * u := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr constantCoeff_tateCurve_a₆
  have hu₀ : constantCoeff u = -1 := by
    have h := twelve_mul_coeff_tateCurve_a₆ 1
    rw [hu, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h
    simp [ArithmeticFunction.sigma_apply] at h
    omega
  exact ⟨u, hu₀, isUnit_iff_constantCoeff.mpr (by simp [hu₀]), hu⟩

/-- Over the Laurent series $`\mathbb{Z}(\!(q)\!)`, where $`q` is invertible, the Tate curve is
elliptic. -/
instance isElliptic_baseChange_tateCurve : (tateCurve.baseChange ℤ⸨X⸩).IsElliptic := by
  obtain ⟨u, -, hu, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  refine ⟨?_⟩
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔ, map_mul]
  exact (IsLocalization.map_units ℤ⸨X⸩ (⟨X, 1, pow_one X⟩ : Submonoid.powers (X : ℤ⟦X⟧))).mul
    (hu.map _)

private theorem coeff_tateCurve_c₄_pow_three :
    constantCoeff (tateCurve.c₄ ^ 3) = 1 ∧ coeff 1 (tateCurve.c₄ ^ 3) = 720 := by
  simp [map_ofNat constantCoeff, tateCurve_c₄, coeff_mul, pow_succ, Finset.Nat.antidiagonal_succ,
    constantCoeff_divisorSumSeries, sigma_apply]

/-- *$`\Delta(q)^{-1} = 1 / q + 24 + \cdots`*: over $`\mathbb{Z}(\!(q)\!)` the inverse of the Tate
discriminant is $`q^{-1} \cdot v(q)` for a power series $`v \in \mathbb{Z}[\![q]\!]` with
$`v = 1 + 24 q + \cdots`. -/
theorem exists_tateCurve_Δ_inv_eq :
    ∃ v : ℤ⟦X⟧, constantCoeff v = 1 ∧ coeff 1 v = 24 ∧
      (((tateCurve.baseChange ℤ⸨X⸩).Δ'⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
        HahnSeries.single (-1) 1 * (v : ℤ⸨X⸩) := by
  obtain ⟨u, hu₀, -, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  have hu₁ : coeff 1 u = -24 := by
    have h := coeff_two_tateCurve_Δ
    rwa [hΔ, coeff_succ_X_mul] at h
  set v := invOfUnit u 1
  have huv : u * v = 1 := mul_invOfUnit u 1 (by simp [hu₀])
  have hv₀ : constantCoeff v = 1 := by
    simpa [hu₀] using congrArg constantCoeff huv
  have hv₁ : coeff 1 v = 24 := by
    have h := congrArg (coeff 1) huv
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, hu₀, hu₁, hv₀] at h
    linarith
  refine ⟨v, hv₀, hv₁, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [WeierstrassCurve.coe_Δ', WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔ,
    LaurentSeries.coe_algebraMap, map_mul, HahnSeries.ofPowerSeries_X,
    mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul, huv]
  simp

/-- The inverse discriminant $`\Delta^{-1}` of the Tate curve over $`\mathbb{Z}(\!(q)\!)` has a pole
at $`q = 0`: it does not lie in the subring $`\mathbb{Z}[\![q]\!]` of formal power series
holomorphic at the cusp. -/
theorem tateCurve_Δ_inv_notMem_range_algebraMap :
    (((tateCurve.baseChange ℤ⸨X⸩).Δ'⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) ∉ Set.range (algebraMap ℤ⟦X⟧ ℤ⸨X⸩) := by
  rintro ⟨P, hP⟩
  have hmul : algebraMap ℤ⟦X⟧ ℤ⸨X⸩ (tateCurve.Δ * P) = 1 := by
    rw [map_mul, hP, ← WeierstrassCurve.map_Δ, ← WeierstrassCurve.baseChange,
      ← WeierstrassCurve.coe_Δ', Units.mul_inv]
  rw [LaurentSeries.coe_algebraMap, ← map_one (HahnSeries.ofPowerSeries ℤ ℤ)] at hmul
  have h1 : tateCurve.Δ * P = 1 := HahnSeries.ofPowerSeries_injective hmul
  have h0 : (0 : ℤ) = 1 := by
    simpa [constantCoeff_tateCurve_Δ] using congrArg (constantCoeff (R := ℤ)) h1
  exact zero_ne_one h0

/-- *$`j(q) = 1 / q + 744 + \cdots`*: over $`\mathbb{Z}(\!(q)\!)` the $`j`-invariant of the Tate
curve is $`q^{-1} \cdot J(q)` for a power series $`J \in \mathbb{Z}[\![q]\!]` with
$`J = 1 + 744 q + \cdots`. In particular $`j` has a simple pole at $`q = 0` and integral
coefficients. -/
theorem exists_tateCurve_j_eq :
    ∃ J : ℤ⟦X⟧, constantCoeff J = 1 ∧ coeff 1 J = 744 ∧
      (tateCurve.baseChange ℤ⸨X⸩).j = HahnSeries.single (-1) 1 * (J : ℤ⸨X⸩) := by
  obtain ⟨v, hv₀, hv₁, hinv⟩ := exists_tateCurve_Δ_inv_eq
  refine ⟨v * tateCurve.c₄ ^ 3, ?_, ?_, ?_⟩
  · rw [map_mul, coeff_tateCurve_c₄_pow_three.1]
    simp [hv₀]
  · rw [coeff_one_mul, coeff_tateCurve_c₄_pow_three.1, coeff_tateCurve_c₄_pow_three.2]
    simp [hv₀, hv₁]
  · rw [WeierstrassCurve.j, hinv, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
      LaurentSeries.coe_algebraMap]
    simp only [map_mul, map_pow]
    ring

end TauCeti

end
