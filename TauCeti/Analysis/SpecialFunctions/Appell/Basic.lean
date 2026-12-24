/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficients of the Appell series

Where they converge, and when their lower parameters are off the poles of $`\Gamma`, the four Appell
functions have the double series expansions $`\sum_{m,n} c_{m,n} x^m y^n` (DLMF 16.13.1–16.13.4)
with the classical coefficients

* $`F_1(\alpha; \beta, \beta'; \gamma; x, y)`:
  $`(\alpha)_{m+n} (\beta)_m (\beta')_n / ((\gamma)_{m+n} m! n!)`,
* $`F_2(\alpha; \beta, \beta'; \gamma, \gamma'; x, y)`:
  $`(\alpha)_{m+n} (\beta)_m (\beta')_n / ((\gamma)_m (\gamma')_n m! n!)`,
* $`F_3(\alpha, \alpha'; \beta, \beta'; \gamma; x, y)`:
  $`(\alpha)_m (\alpha')_n (\beta)_m (\beta')_n / ((\gamma)_{m+n} m! n!)`,
* $`F_4(\alpha, \beta; \gamma, \gamma'; x, y)`:
  $`(\alpha)_{m+n} (\beta)_{m+n} / ((\gamma)_m (\gamma')_n m! n!)`.

This file defines the coefficients of the regularized series $`\mathbf{F}_1 = F_1/\Gamma(\gamma)`,
$`\mathbf{F}_2 = F_2/(\Gamma(\gamma) \Gamma(\gamma'))`, $`\mathbf{F}_3 = F_3/\Gamma(\gamma)` and
$`\mathbf{F}_4 = F_4/(\Gamma(\gamma) \Gamma(\gamma'))`, in which every reciprocal Pochhammer symbol
$`1/(\gamma)_k` of a bottom parameter is replaced by $`\Gamma(\gamma + k)^{-1}`. These
reciprocal-Gamma formulas are defined for all complex parameters, the bottom ones included at the
poles of $`\Gamma`; the quotient descriptions $`F_1/\Gamma(\gamma)`, … are identities of
coefficients, and they hold only off the poles of the bottom parameters. The file is about the
coefficients alone: it defines neither the sums of the double series nor their analytic
continuations.

## Main definitions

* {forward}`Complex.appellF1Coeff`, {forward}`Complex.appellF2Coeff`,
  {forward}`Complex.appellF3Coeff`, {forward}`Complex.appellF4Coeff`: the coefficients of $`x^m y^n`
  in $`\mathbf{F}_1`, $`\mathbf{F}_2`, $`\mathbf{F}_3`, $`\mathbf{F}_4`.

## Main results

* {forward}`Complex.appellF1Coeff_zero_zero` and its analogues: the constant terms
  $`\Gamma(\gamma)^{-1}` and $`\Gamma(\gamma)^{-1} \Gamma(\gamma')^{-1}`.
* {forward}`Complex.appellF2Coeff_one`: at $`\alpha = \beta = \beta' = \gamma = \gamma' = 1` the
  coefficients of $`\mathbf{F}_2` are the binomial coefficients $`\binom{m+n}{m}`.
* {forward}`Complex.appellF1Coeff_zero_right`, {forward}`Complex.appellF1Coeff_zero_left` and their
  analogues: on the two axes the coefficients are those of a regularized Gauss series,
  {name}`Complex.regularizedHGFunCoeff` with two upper and one lower parameter (times the reciprocal
  Gamma factor of the unused lower parameter for $`\mathbf{F}_2` and $`\mathbf{F}_4`). They are
  {tactic}`simp` lemmas of low priority, so that the constant terms take precedence.
* {forward}`Complex.appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries` and its analogues: for
  fixed $`n`, the coefficients in $`m` are a factor depending on $`n` times the coefficients of a
  regularized Gauss series with shifted parameters.
* {forward}`Complex.gamma_mul_appellF1Coeff` and its analogues: when no bottom parameter lies in
  $`\{0, -1, -2, \ldots\}`, the Gamma factors times the regularized coefficient are the classical
  coefficient.
* {forward}`Complex.appellF1Coeff_recurrence_left`,
  {forward}`Complex.appellF1Coeff_recurrence_right` and their analogues: the recurrences of the
  coefficients in $`m` and in $`n`, in cross-multiplied form, for all parameters, for example
  $`(m + 1)(\gamma + m + n) c_{m+1,n} = (\alpha + m + n)(\beta + m) c_{m,n}` for $`\mathbf{F}_1`.
  Wherever the current coefficient and the corresponding recurrence prefactor (here
  $`(m + 1)(\gamma + m + n)`) are nonzero, the ratios $`c_{m+1,n}/c_{m,n}` and $`c_{m,n+1}/c_{m,n}`
  are rational in $`m` and $`n`, which is Horn's definition of a hypergeometric series in two
  variables.
* {forward}`Complex.add_one_mul_appellF1Coeff_add_one_left` and its analogues: the coefficient form
  of the derivative in $`x`, for example
  $`(m + 1) c_{m+1,n}(\alpha; \beta, \beta'; \gamma) = \alpha \beta c_{m,n}(\alpha + 1; \beta + 1, \beta'; \gamma + 1)`
  for $`\mathbf{F}_1`.
* {forward}`Complex.appellF1Coeff_swap` and its analogues: exchanging the two variables.
* {forward}`Complex.appellF3Coeff_comm_left`, {forward}`Complex.appellF3Coeff_comm_right`,
  {forward}`Complex.appellF4Coeff_comm`: the symmetries of the coefficients of $`\mathbf{F}_3` in
  $`\alpha \leftrightarrow \beta` and in $`\alpha' \leftrightarrow \beta'`, and of those of
  $`\mathbf{F}_4` in $`\alpha \leftrightarrow \beta`.
* {forward}`Complex.appellF1Coeff_conj` and its analogues: conjugating the parameters.
* {forward}`Complex.appellF1Coeff_param_zero_of_ne_zero`,
  {forward}`Complex.appellF3Coeff_param_zero_of_ne_zero`: for $`\beta' = 0` the coefficients of
  $`\mathbf{F}_1` and $`\mathbf{F}_3` with $`n \ne 0` vanish.

## Implementation notes

The recurrences in $`m` are those of the regularized Gauss coefficients,
{name}`Complex.add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one` (the Gauss case of
{name}`Complex.add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one`), through the fixed-$`n`
expansions; they hold at the poles too, because $`\Gamma(s)^{-1} = s \Gamma(s + 1)^{-1}` for every
$`s`. The recurrences in $`m` follow the first-index recurrences
{forward (full := Complex.appellF1Coeff_recurrence_left)}`appellF1Coeff_recurrence_left` …
{forward (full := Complex.appellF4Coeff_recurrence_left)}`appellF4Coeff_recurrence_left` of the file
DLMF/GeneralizedHypergeometric/Appell/SeriesAndDifferentialEquations.lean in B. Braams' lean-DLMF
(Apache-2.0), which are stated for the classical coefficients; the recurrences in $`n` come from
them by the exchange of the variables, as there.

## References

* NIST _Digital Library of Mathematical Functions_, 16.13.1–16.13.4,
  {url}`https://dlmf.nist.gov/16.13`.
* K. Aomoto and M. Kita, _Theory of Hypergeometric Functions_, Springer, 2011, §3.1.
-/

public section

noncomputable section

open Polynomial ComplexConjugate
open scoped Nat

namespace Complex

/-- The coefficient of $`x^m y^n` in the regularized Appell function
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y)`:
$`(\alpha)_{m+n} (\beta)_m (\beta')_n \Gamma(\gamma + m + n)^{-1} / (m! n!)`. -/
def appellF1Coeff (a b b' c : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' *
    (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ)

theorem appellF1Coeff_def (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' * (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ) := (rfl)

/-- The coefficient of $`x^m y^n` in the regularized Appell function
$`\mathbf{F}_2(\alpha; \beta, \beta'; \gamma, \gamma'; x, y)`:
$`(\alpha)_{m+n} (\beta)_m (\beta')_n \Gamma(\gamma + m)^{-1} \Gamma(\gamma' + n)^{-1} / (m! n!)`.
-/
def appellF2Coeff (a b b' c c' : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' *
    (Gamma (c + m))⁻¹ * (Gamma (c' + n))⁻¹ / (m ! * n ! : ℂ)

theorem appellF2Coeff_def (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' * (Gamma (c + m))⁻¹ * (Gamma (c' + n))⁻¹ /
          (m ! * n ! : ℂ) := (rfl)

/-- The coefficient of $`x^m y^n` in the regularized Appell function
$`\mathbf{F}_3(\alpha, \alpha'; \beta, \beta'; \gamma; x, y)`:
$`(\alpha)_m (\alpha')_n (\beta)_m (\beta')_n \Gamma(\gamma + m + n)^{-1} / (m! n!)`. -/
def appellF3Coeff (a a' b b' c : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
    (ascPochhammer ℂ n).eval b' * (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ)

theorem appellF3Coeff_def (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' * (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ) := (rfl)

/-- The coefficient of $`x^m y^n` in the regularized Appell function
$`\mathbf{F}_4(\alpha, \beta; \gamma, \gamma'; x, y)`:
$`(\alpha)_{m+n} (\beta)_{m+n} \Gamma(\gamma + m)^{-1} \Gamma(\gamma' + n)^{-1} / (m! n!)`. -/
def appellF4Coeff (a b c c' : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b * (Gamma (c + m))⁻¹ *
    (Gamma (c' + n))⁻¹ / (m ! * n ! : ℂ)

theorem appellF4Coeff_def (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b * (Gamma (c + m))⁻¹ *
        (Gamma (c' + n))⁻¹ / (m ! * n ! : ℂ) := (rfl)

/-! ### Exchanging the variables -/

/-- Exchanging the variables of $`\mathbf{F}_1`:
$`c_{m,n}(\alpha; \beta, \beta'; \gamma) = c_{n,m}(\alpha; \beta', \beta; \gamma)`. -/
theorem appellF1Coeff_swap (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n = appellF1Coeff a b' b c n m := by
  rw [appellF1Coeff_def, appellF1Coeff_def, add_comm n m]
  ring

/-- Exchanging the variables of $`\mathbf{F}_2`:
$`c_{m,n}(\alpha; \beta, \beta'; \gamma, \gamma') = c_{n,m}(\alpha; \beta', \beta; \gamma', \gamma)`.
-/
theorem appellF2Coeff_swap (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n = appellF2Coeff a b' b c' c n m := by
  rw [appellF2Coeff_def, appellF2Coeff_def, add_comm n m]
  ring

/-- Exchanging the variables of $`\mathbf{F}_3`:
$`c_{m,n}(\alpha, \alpha'; \beta, \beta'; \gamma) = c_{n,m}(\alpha', \alpha; \beta', \beta; \gamma)`.
-/
theorem appellF3Coeff_swap (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff a' a b' b c n m := by
  rw [appellF3Coeff_def, appellF3Coeff_def, add_comm n m]
  ring

/-- Exchanging the variables of $`\mathbf{F}_4`:
$`c_{m,n}(\alpha, \beta; \gamma, \gamma') = c_{n,m}(\alpha, \beta; \gamma', \gamma)`. -/
theorem appellF4Coeff_swap (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = appellF4Coeff a b c' c n m := by
  rw [appellF4Coeff_def, appellF4Coeff_def, add_comm n m]
  ring

/-! ### Symmetries in the parameters and conjugation -/

/-- The coefficients of $`\mathbf{F}_1` at conjugate parameters are the conjugates. -/
theorem appellF1Coeff_conj (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff (conj a) (conj b) (conj b') (conj c) m n = conj (appellF1Coeff a b b' c m n) := by
  simp only [appellF1Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of $`\mathbf{F}_2` at conjugate parameters are the conjugates. -/
theorem appellF2Coeff_conj (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff (conj a) (conj b) (conj b') (conj c) (conj c') m n =
      conj (appellF2Coeff a b b' c c' m n) := by
  simp only [appellF2Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of $`\mathbf{F}_3` at conjugate parameters are the conjugates. -/
theorem appellF3Coeff_conj (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff (conj a) (conj a') (conj b) (conj b') (conj c) m n =
      conj (appellF3Coeff a a' b b' c m n) := by
  simp only [appellF3Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of $`\mathbf{F}_4` at conjugate parameters are the conjugates. -/
theorem appellF4Coeff_conj (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff (conj a) (conj b) (conj c) (conj c') m n =
      conj (appellF4Coeff a b c c' m n) := by
  simp only [appellF4Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of $`\mathbf{F}_3` are symmetric in $`\alpha` and $`\beta`. -/
theorem appellF3Coeff_comm_left (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff b a' a b' c m n := by
  rw [appellF3Coeff_def, appellF3Coeff_def]
  ring

/-- The coefficients of $`\mathbf{F}_3` are symmetric in $`\alpha'` and $`\beta'`. -/
theorem appellF3Coeff_comm_right (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff a b' b a' c m n := by
  rw [appellF3Coeff_def, appellF3Coeff_def]
  ring

/-- The coefficients of $`\mathbf{F}_4` are symmetric in $`\alpha` and $`\beta`. -/
theorem appellF4Coeff_comm (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = appellF4Coeff b a c c' m n := by
  rw [appellF4Coeff_def, appellF4Coeff_def]
  ring

/-! ### Constant terms, axes and fixed-index expansions -/

/-- The constant term of $`\mathbf{F}_1` is $`\Gamma(\gamma)^{-1}`. -/
@[simp]
theorem appellF1Coeff_zero_zero (a b b' c : ℂ) : appellF1Coeff a b b' c 0 0 = (Gamma c)⁻¹ := by
  simp [appellF1Coeff_def]

/-- The constant term of $`\mathbf{F}_2` is $`\Gamma(\gamma)^{-1} \Gamma(\gamma')^{-1}`. -/
@[simp]
theorem appellF2Coeff_zero_zero (a b b' c c' : ℂ) :
    appellF2Coeff a b b' c c' 0 0 = (Gamma c)⁻¹ * (Gamma c')⁻¹ := by
  simp [appellF2Coeff_def]

/-- The constant term of $`\mathbf{F}_3` is $`\Gamma(\gamma)^{-1}`. -/
@[simp]
theorem appellF3Coeff_zero_zero (a a' b b' c : ℂ) :
    appellF3Coeff a a' b b' c 0 0 = (Gamma c)⁻¹ := by
  simp [appellF3Coeff_def]

/-- The constant term of $`\mathbf{F}_4` is $`\Gamma(\gamma)^{-1} \Gamma(\gamma')^{-1}`. -/
@[simp]
theorem appellF4Coeff_zero_zero (a b c c' : ℂ) :
    appellF4Coeff a b c c' 0 0 = (Gamma c)⁻¹ * (Gamma c')⁻¹ := by
  simp [appellF4Coeff_def]

/-- At $`\alpha = \beta = \beta' = \gamma = \gamma' = 1` the coefficient of $`\mathbf{F}_2` is the
binomial coefficient $`\binom{m+n}{m}`. -/
@[simp]
theorem appellF2Coeff_one (m n : ℕ) : appellF2Coeff 1 1 1 1 1 m n = (m + n).choose m := by
  simp only [appellF2Coeff_def, ascPochhammer_eval_one, add_comm (1 : ℂ) (m : ℂ),
    add_comm (1 : ℂ) (n : ℂ), Gamma_nat_eq_factorial]
  rw [Nat.cast_add_choose]
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

/-- For fixed {lean}`n`, the coefficients of $`\mathbf{F}_1` in {lean}`m` are
$`(\alpha)_n (\beta')_n / n!` times those of the regularized Gauss series
$`\mathbf{F}(\alpha + n, \beta; \gamma + n; \cdot)`.
-/
theorem appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n = (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' /
      (n ! : ℂ) * (regularizedGaussHGFunSeries (a + n) b (c + n)).coeff m := by
  have hΓ : Gamma (c + (m + n : ℕ)) = Gamma (c + n + m) := by
    rw [Nat.cast_add, add_comm (m : ℂ), add_assoc]
  rw [appellF1Coeff_def, coeff_regularizedGaussHGFunSeries, hΓ, add_comm m n,
    TauCeti.ascPochhammer_add_eval]
  ring

/-- For fixed {lean}`n`, the coefficients of $`\mathbf{F}_2` in {lean}`m` are
$`(\alpha)_n (\beta')_n \Gamma(\gamma' + n)^{-1} / n!` times those of the regularized Gauss series
$`\mathbf{F}(\alpha + n, \beta; \gamma; \cdot)`. -/
theorem appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n = (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' *
      (Gamma (c' + n))⁻¹ / (n ! : ℂ) * (regularizedGaussHGFunSeries (a + n) b c).coeff m := by
  rw [appellF2Coeff_def, coeff_regularizedGaussHGFunSeries, add_comm m n,
    TauCeti.ascPochhammer_add_eval]
  ring

/-- For fixed {lean}`n`, the coefficients of $`\mathbf{F}_3` in {lean}`m` are
$`(\alpha')_n (\beta')_n / n!` times those of the regularized Gauss series
$`\mathbf{F}(\alpha, \beta; \gamma + n; \cdot)`. -/
theorem appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ n).eval b' /
      (n ! : ℂ) * (regularizedGaussHGFunSeries a b (c + n)).coeff m := by
  have hΓ : Gamma (c + (m + n : ℕ)) = Gamma (c + n + m) := by
    rw [Nat.cast_add, add_comm (m : ℂ), add_assoc]
  rw [appellF3Coeff_def, coeff_regularizedGaussHGFunSeries, hΓ]
  ring

/-- For fixed {lean}`n`, the coefficients of $`\mathbf{F}_4` in {lean}`m` are
$`(\alpha)_n (\beta)_n \Gamma(\gamma' + n)^{-1} / n!` times those of the regularized Gauss series
$`\mathbf{F}(\alpha + n, \beta + n; \gamma; \cdot)`. -/
theorem appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
      (Gamma (c' + n))⁻¹ / (n ! : ℂ) *
        (regularizedGaussHGFunSeries (a + n) (b + n) c).coeff m := by
  rw [appellF4Coeff_def, coeff_regularizedGaussHGFunSeries, add_comm m n,
    TauCeti.ascPochhammer_add_eval, TauCeti.ascPochhammer_add_eval]
  ring

/-- On the axis $`n = 0`, the coefficients of $`\mathbf{F}_1` are those of
$`\mathbf{F}(\alpha, \beta; \gamma; \cdot)`. -/
@[simp low]
theorem appellF1Coeff_zero_right (a b b' c : ℂ) (m : ℕ) :
    appellF1Coeff a b b' c m 0 = regularizedHGFunCoeff {a, b} {c} m := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]

/-- On the axis $`m = 0`, the coefficients of $`\mathbf{F}_1` are those of
$`\mathbf{F}(\alpha, \beta'; \gamma; \cdot)`. -/
@[simp low]
theorem appellF1Coeff_zero_left (a b b' c : ℂ) (n : ℕ) :
    appellF1Coeff a b b' c 0 n = regularizedHGFunCoeff {a, b'} {c} n := by
  rw [appellF1Coeff_swap, appellF1Coeff_zero_right]

/-- On the axis $`n = 0`, the coefficients of $`\mathbf{F}_2` are $`\Gamma(\gamma')^{-1}` times
those of $`\mathbf{F}(\alpha, \beta; \gamma; \cdot)`. -/
@[simp low]
theorem appellF2Coeff_zero_right (a b b' c c' : ℂ) (m : ℕ) :
    appellF2Coeff a b b' c c' m 0 = regularizedHGFunCoeff {a, b} {c} m * (Gamma c')⁻¹ := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries, mul_comm]

/-- On the axis $`m = 0`, the coefficients of $`\mathbf{F}_2` are $`\Gamma(\gamma)^{-1}` times those
of $`\mathbf{F}(\alpha, \beta'; \gamma'; \cdot)`.
-/
@[simp low]
theorem appellF2Coeff_zero_left (a b b' c c' : ℂ) (n : ℕ) :
    appellF2Coeff a b b' c c' 0 n = regularizedHGFunCoeff {a, b'} {c'} n * (Gamma c)⁻¹ := by
  rw [appellF2Coeff_swap, appellF2Coeff_zero_right]

/-- On the axis $`n = 0`, the coefficients of $`\mathbf{F}_3` are those of
$`\mathbf{F}(\alpha, \beta; \gamma; \cdot)`. -/
@[simp low]
theorem appellF3Coeff_zero_right (a a' b b' c : ℂ) (m : ℕ) :
    appellF3Coeff a a' b b' c m 0 = regularizedHGFunCoeff {a, b} {c} m := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]

/-- On the axis $`m = 0`, the coefficients of $`\mathbf{F}_3` are those of
$`\mathbf{F}(\alpha', \beta'; \gamma; \cdot)`. -/
@[simp low]
theorem appellF3Coeff_zero_left (a a' b b' c : ℂ) (n : ℕ) :
    appellF3Coeff a a' b b' c 0 n = regularizedHGFunCoeff {a', b'} {c} n := by
  rw [appellF3Coeff_swap, appellF3Coeff_zero_right]

/-- On the axis $`n = 0`, the coefficients of $`\mathbf{F}_4` are $`\Gamma(\gamma')^{-1}` times
those of $`\mathbf{F}(\alpha, \beta; \gamma; \cdot)`. -/
@[simp low]
theorem appellF4Coeff_zero_right (a b c c' : ℂ) (m : ℕ) :
    appellF4Coeff a b c c' m 0 = regularizedHGFunCoeff {a, b} {c} m * (Gamma c')⁻¹ := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries, mul_comm]

/-- On the axis $`m = 0`, the coefficients of $`\mathbf{F}_4` are $`\Gamma(\gamma)^{-1}` times those
of $`\mathbf{F}(\alpha, \beta; \gamma'; \cdot)`. -/
@[simp low]
theorem appellF4Coeff_zero_left (a b c c' : ℂ) (n : ℕ) :
    appellF4Coeff a b c c' 0 n = regularizedHGFunCoeff {a, b} {c'} n * (Gamma c)⁻¹ := by
  rw [appellF4Coeff_swap, appellF4Coeff_zero_right]

/-- For $`\beta' = 0` the coefficients of $`\mathbf{F}_1` with $`n \ne 0` vanish, since
$`(0)_n = 0`. -/
@[simp]
theorem appellF1Coeff_param_zero_of_ne_zero (a b c : ℂ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    appellF1Coeff a b 0 c m n = 0 := by
  rw [appellF1Coeff_def, ascPochhammer_ne_zero_eval_zero ℂ hn, mul_zero, zero_mul, zero_div]

/-- For $`\beta' = 0` the coefficients of $`\mathbf{F}_3` with $`n \ne 0` vanish, since
$`(0)_n = 0`. -/
@[simp]
theorem appellF3Coeff_param_zero_of_ne_zero (a a' b c : ℂ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    appellF3Coeff a a' b 0 c m n = 0 := by
  rw [appellF3Coeff_def, ascPochhammer_ne_zero_eval_zero ℂ hn, mul_zero, zero_mul, zero_div]

/-! ### The classical coefficients -/

/-- The classical coefficient of $`F_1` (DLMF 16.13.1): for $`\gamma \notin \{0, -1, -2, \ldots\}`,
$`\Gamma(\gamma)` times the coefficient of $`\mathbf{F}_1` is
$`(\alpha)_{m+n} (\beta)_m (\beta')_n / ((\gamma)_{m+n} m! n!)`. -/
theorem gamma_mul_appellF1Coeff (a b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m n : ℕ) :
    Gamma c * appellF1Coeff a b b' c m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' / ((ascPochhammer ℂ (m + n)).eval c * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m + n)⁻¹ = 1/(γ)_{m+n}`
  have h := congrArg (·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m + n) c hc)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF1Coeff_def]
  linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
    (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) * h

/-- The classical coefficient of $`F_2` (DLMF 16.13.2): for
$`\gamma, \gamma' \notin \{0, -1, -2, \ldots\}`, $`\Gamma(\gamma) \Gamma(\gamma')` times the
coefficient of $`\mathbf{F}_2` is
$`(\alpha)_{m+n} (\beta)_m (\beta')_n / ((\gamma)_m (\gamma')_n m! n!)`. -/
theorem gamma_mul_gamma_mul_appellF2Coeff (a b b' : ℂ) {c c' : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc' : ∀ k : ℕ, c' ≠ -k) (m n : ℕ) :
    Gamma c * Gamma c' * appellF2Coeff a b b' c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' /
          ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval c' * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m)⁻¹ Γ(γ′) Γ(γ′ + n)⁻¹ = 1/((γ)ₘ (γ′)ₙ)`
  have h := congrArg₂ (·⁻¹ * ·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m) c hc)
    (Gamma_add_nat_div_Gamma_eq (n := n) c' hc')
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF2Coeff_def]
  linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
    (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) * h

/-- The classical coefficient of $`F_3` (DLMF 16.13.3): for $`\gamma \notin \{0, -1, -2, \ldots\}`,
$`\Gamma(\gamma)` times the coefficient of $`\mathbf{F}_3` is
$`(\alpha)_m (\alpha')_n (\beta)_m (\beta')_n / ((\gamma)_{m+n} m! n!)`. -/
theorem gamma_mul_appellF3Coeff (a a' b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m n : ℕ) :
    Gamma c * appellF3Coeff a a' b b' c m n =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' / ((ascPochhammer ℂ (m + n)).eval c * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m + n)⁻¹ = 1/(γ)_{m+n}`
  have h := congrArg (·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m + n) c hc)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF3Coeff_def]
  linear_combination ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' *
    (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) * h

/-- The classical coefficient of $`F_4` (DLMF 16.13.4): for
$`\gamma, \gamma' \notin \{0, -1, -2, \ldots\}`, $`\Gamma(\gamma) \Gamma(\gamma')` times the
coefficient of $`\mathbf{F}_4` is $`(\alpha)_{m+n} (\beta)_{m+n} / ((\gamma)_m (\gamma')_n m! n!)`.
-/
theorem gamma_mul_gamma_mul_appellF4Coeff (a b : ℂ) {c c' : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc' : ∀ k : ℕ, c' ≠ -k) (m n : ℕ) :
    Gamma c * Gamma c' * appellF4Coeff a b c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b /
        ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval c' * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m)⁻¹ Γ(γ′) Γ(γ′ + n)⁻¹ = 1/((γ)ₘ (γ′)ₙ)`
  have h := congrArg₂ (·⁻¹ * ·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m) c hc)
    (Gamma_add_nat_div_Gamma_eq (n := n) c' hc')
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF4Coeff_def]
  linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b /
    (m ! * n ! : ℂ)) * h

/-! ### The recurrences -/

/-- The recurrence of the coefficients of $`\mathbf{F}_1` in {lean}`m`, for all parameters:
$`(m + 1)(\gamma + m + n) c_{m+1,n} = (\alpha + m + n)(\beta + m) c_{m,n}`. -/
theorem appellF1Coeff_recurrence_left (a b b' c : ℂ) (m n : ℕ) :
    (m + 1) * (c + m + n) * appellF1Coeff a b b' c (m + 1) n =
      (a + m + n) * (b + m) * appellF1Coeff a b b' c m n := by
  rw [appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' / (n ! : ℂ) *
    add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a + n) b (c + n) m

/-- The recurrence of the coefficients of $`\mathbf{F}_1` in {lean}`n`, for all parameters:
$`(n + 1)(\gamma + m + n) c_{m,n+1} = (\alpha + m + n)(\beta' + n) c_{m,n}`. -/
theorem appellF1Coeff_recurrence_right (a b b' c : ℂ) (m n : ℕ) :
    (n + 1) * (c + m + n) * appellF1Coeff a b b' c m (n + 1) =
      (a + m + n) * (b' + n) * appellF1Coeff a b b' c m n := by
  have h := appellF1Coeff_recurrence_left a b' b c n m
  rw [appellF1Coeff_swap a b' b c (n + 1) m, appellF1Coeff_swap a b' b c n m] at h
  linear_combination h

/-- The recurrence of the coefficients of $`\mathbf{F}_2` in {lean}`m`, for all parameters:
$`(m + 1)(\gamma + m) c_{m+1,n} = (\alpha + m + n)(\beta + m) c_{m,n}`. -/
theorem appellF2Coeff_recurrence_left (a b b' c c' : ℂ) (m n : ℕ) :
    (m + 1) * (c + m) * appellF2Coeff a b b' c c' (m + 1) n =
      (a + m + n) * (b + m) * appellF2Coeff a b b' c c' m n := by
  rw [appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' *
    (Gamma (c' + n))⁻¹ / (n ! : ℂ) *
      add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a + n) b c m

/-- The recurrence of the coefficients of $`\mathbf{F}_2` in {lean}`n`, for all parameters:
$`(n + 1)(\gamma' + n) c_{m,n+1} = (\alpha + m + n)(\beta' + n) c_{m,n}`. -/
theorem appellF2Coeff_recurrence_right (a b b' c c' : ℂ) (m n : ℕ) :
    (n + 1) * (c' + n) * appellF2Coeff a b b' c c' m (n + 1) =
      (a + m + n) * (b' + n) * appellF2Coeff a b b' c c' m n := by
  have h := appellF2Coeff_recurrence_left a b' b c' c n m
  rw [appellF2Coeff_swap a b' b c' c (n + 1) m, appellF2Coeff_swap a b' b c' c n m] at h
  linear_combination h

/-- The recurrence of the coefficients of $`\mathbf{F}_3` in {lean}`m`, for all parameters:
$`(m + 1)(\gamma + m + n) c_{m+1,n} = (\alpha + m)(\beta + m) c_{m,n}`. -/
theorem appellF3Coeff_recurrence_left (a a' b b' c : ℂ) (m n : ℕ) :
    (m + 1) * (c + m + n) * appellF3Coeff a a' b b' c (m + 1) n =
      (a + m) * (b + m) * appellF3Coeff a a' b b' c m n := by
  rw [appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ n).eval b' / (n ! : ℂ) *
    add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one a b (c + n) m

/-- The recurrence of the coefficients of $`\mathbf{F}_3` in {lean}`n`, for all parameters:
$`(n + 1)(\gamma + m + n) c_{m,n+1} = (\alpha' + n)(\beta' + n) c_{m,n}`. -/
theorem appellF3Coeff_recurrence_right (a a' b b' c : ℂ) (m n : ℕ) :
    (n + 1) * (c + m + n) * appellF3Coeff a a' b b' c m (n + 1) =
      (a' + n) * (b' + n) * appellF3Coeff a a' b b' c m n := by
  have h := appellF3Coeff_recurrence_left a' a b' b c n m
  rw [appellF3Coeff_swap a' a b' b c (n + 1) m, appellF3Coeff_swap a' a b' b c n m] at h
  linear_combination h

/-- The recurrence of the coefficients of $`\mathbf{F}_4` in {lean}`m`, for all parameters:
$`(m + 1)(\gamma + m) c_{m+1,n} = (\alpha + m + n)(\beta + m + n) c_{m,n}`. -/
theorem appellF4Coeff_recurrence_left (a b c c' : ℂ) (m n : ℕ) :
    (m + 1) * (c + m) * appellF4Coeff a b c c' (m + 1) n =
      (a + m + n) * (b + m + n) * appellF4Coeff a b c c' m n := by
  rw [appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
    (Gamma (c' + n))⁻¹ / (n ! : ℂ) *
      add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a + n) (b + n) c m

/-- The recurrence of the coefficients of $`\mathbf{F}_4` in {lean}`n`, for all parameters:
$`(n + 1)(\gamma' + n) c_{m,n+1} = (\alpha + m + n)(\beta + m + n) c_{m,n}`. -/
theorem appellF4Coeff_recurrence_right (a b c c' : ℂ) (m n : ℕ) :
    (n + 1) * (c' + n) * appellF4Coeff a b c c' m (n + 1) =
      (a + m + n) * (b + m + n) * appellF4Coeff a b c c' m n := by
  have h := appellF4Coeff_recurrence_left a b c' c n m
  rw [appellF4Coeff_swap a b c' c (n + 1) m, appellF4Coeff_swap a b c' c n m] at h
  linear_combination h

/-! ### Differentiation in $`x` -/

/-- The coefficients of $`\partial_x \mathbf{F}_1`, for all parameters:
$`(m + 1) c_{m+1,n}(\alpha; \beta, \beta'; \gamma) = \alpha \beta c_{m,n}(\alpha + 1; \beta + 1, \beta'; \gamma + 1)`.
-/
theorem add_one_mul_appellF1Coeff_add_one_left (a b b' c : ℂ) (m n : ℕ) :
    (m + 1) * appellF1Coeff a b b' c (m + 1) n =
      a * b * appellF1Coeff (a + 1) (b + 1) b' (c + 1) m n := by
  have hΓ : c + ((m + 1 + n : ℕ) : ℂ) = c + 1 + ((m + n : ℕ) : ℂ) := by push_cast; ring
  rw [appellF1Coeff_def, appellF1Coeff_def, hΓ, Nat.add_right_comm,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficients of $`\partial_x \mathbf{F}_2`, for all parameters:
$`(m + 1) c_{m+1,n}(\alpha; \beta, \beta'; \gamma, \gamma') = \alpha \beta c_{m,n}(\alpha + 1; \beta + 1, \beta'; \gamma + 1, \gamma')`.
-/
theorem add_one_mul_appellF2Coeff_add_one_left (a b b' c c' : ℂ) (m n : ℕ) :
    (m + 1) * appellF2Coeff a b b' c c' (m + 1) n =
      a * b * appellF2Coeff (a + 1) (b + 1) b' (c + 1) c' m n := by
  have hΓ : c + ((m + 1 : ℕ) : ℂ) = c + 1 + (m : ℂ) := by push_cast; ring
  rw [appellF2Coeff_def, appellF2Coeff_def, hΓ, Nat.add_right_comm,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficients of $`\partial_x \mathbf{F}_3`, for all parameters:
$`(m + 1) c_{m+1,n}(\alpha, \alpha'; \beta, \beta'; \gamma) = \alpha \beta c_{m,n}(\alpha + 1, \alpha'; \beta + 1, \beta'; \gamma + 1)`.
-/
theorem add_one_mul_appellF3Coeff_add_one_left (a a' b b' c : ℂ) (m n : ℕ) :
    (m + 1) * appellF3Coeff a a' b b' c (m + 1) n =
      a * b * appellF3Coeff (a + 1) a' (b + 1) b' (c + 1) m n := by
  have hΓ : c + ((m + 1 + n : ℕ) : ℂ) = c + 1 + ((m + n : ℕ) : ℂ) := by push_cast; ring
  rw [appellF3Coeff_def, appellF3Coeff_def, hΓ, TauCeti.ascPochhammer_succ_eval_left,
    TauCeti.ascPochhammer_succ_eval_left, Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficients of $`\partial_x \mathbf{F}_4`, for all parameters:
$`(m + 1) c_{m+1,n}(\alpha, \beta; \gamma, \gamma') = \alpha \beta c_{m,n}(\alpha + 1, \beta + 1; \gamma + 1, \gamma')`.
-/
theorem add_one_mul_appellF4Coeff_add_one_left (a b c c' : ℂ) (m n : ℕ) :
    (m + 1) * appellF4Coeff a b c c' (m + 1) n =
      a * b * appellF4Coeff (a + 1) (b + 1) (c + 1) c' m n := by
  have hΓ : c + ((m + 1 : ℕ) : ℂ) = c + 1 + (m : ℂ) := by push_cast; ring
  rw [appellF4Coeff_def, appellF4Coeff_def, hΓ, Nat.add_right_comm,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ]
  push_cast
  field_simp

end Complex
