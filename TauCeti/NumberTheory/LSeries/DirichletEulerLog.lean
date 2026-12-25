/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithm of a Dirichlet $`L`-function near the line $`\operatorname{re}(s) = 1`

For a Dirichlet character $`\chi`, the coefficients
$`\operatorname{eulerLogCoeff}(\chi, n) = \chi(n) \Lambda(n) / \log n` are those of the logarithm of
the Euler product of $`L(\chi, s)`: they vanish off prime powers, equal $`\chi p^k / k` at $`p^k`,
and are bounded by $`1`. For $`1 < \operatorname{re}(s)` their $`L`-series converges absolutely and
its exponential is $`L(\chi, s)` (Mathlib's {name}`DirichletCharacter.LSeries_eq_exp_LSeries`).
Comparing termwise with the real $`p`-series gives
$`\|\operatorname{LSeries}(\operatorname{eulerLogCoeff}(\chi), s)\| \le \operatorname{Re} \zeta(\operatorname{re}(s))`
and therefore the level- and character-independent lower bound
$`\exp (-\operatorname{Re} \zeta(re s)) \le \|L(\chi, s)\|` on $`1 < \operatorname{re}(s)`.

When $`\chi` is nontrivial, $`L(\chi, s)` is entire and has no zero on the closed half-plane
$`1 \le re s`. The main result,
{forward}`DirichletCharacter.exists_differentiableOn_exp_eq_LFunction`, uses this to continue the
logarithm holomorphically to an open neighbourhood of that closed half-plane, keeping its
exponential equal to $`L(\chi, s)`. The continuation is
{name}`TauCeti.exists_differentiableOn_eqOn_exp_comp_le_re`, which patches local branches of the
logarithm on discs centred on the line $`\operatorname{re}(s) = 1`; it asserts nothing about a strip
of uniform width, and the continued logarithm is not asserted to be (and need not be) the principal
logarithm of $`L(\chi, s)`.

The continued logarithm has the shape of the hypotheses of a bounded Tauberian theorem for
Dirichlet series at $`s = 1`: coefficients bounded by $`1`, an absolutely convergent $`L`-series for
$`1 < \operatorname{re}(s)`, and a holomorphic extension to an open neighbourhood of $`1 \le re s`.

The nonvanishing input is Mathlib's {name}`DirichletCharacter.LFunction_ne_zero_of_one_le_re`.

## Main results

* {forward}`DirichletCharacter.eulerLogCoeff_prime_pow`,
  {forward}`DirichletCharacter.eulerLogCoeff_eq_zero_of_not_isPrimePow`,
  {forward}`DirichletCharacter.norm_eulerLogCoeff_le_one`: the values and bound of the coefficients.
* {forward}`DirichletCharacter.exp_LSeries_eulerLogCoeff`: $`\exp` of their $`L`-series is
  $`L(\chi, s)` for $`1 < \operatorname{re}(s)`.
* {forward}`DirichletCharacter.norm_LSeries_eulerLogCoeff_le`,
  {forward}`DirichletCharacter.exp_neg_re_riemannZeta_le_norm_LFunction`: uniform norm bound on the
  Euler logarithm and uniform lower bound on $`\|L(\chi, s)\|` for $`1 < \operatorname{re}(s)`.
* {forward}`DirichletCharacter.exists_differentiableOn_exp_eq_LFunction`: the holomorphic
  continuation of that logarithm to a neighbourhood of $`1 \le re s`, for nontrivial $`\chi`.
-/

public section

open ArithmeticFunction Complex LSeries Set

namespace DirichletCharacter

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- The coefficients $`\chi(n) \cdot \Lambda(n) / \log n` of the logarithm of the Euler product of
the Dirichlet $`L`-function $`L(\chi, s)`: by {forward}`DirichletCharacter.eulerLogCoeff_prime_pow`
they are $`\chi p^k / k` at a prime power $`p^k`, and they vanish elsewhere. -/
noncomputable def eulerLogCoeff (n : ℕ) : ℂ :=
  χ n * Λ n / Real.log n

/-- The defining formula of {name}`DirichletCharacter.eulerLogCoeff`. -/
theorem eulerLogCoeff_apply (n : ℕ) : χ.eulerLogCoeff n = χ n * Λ n / Real.log n := by
  rw [eulerLogCoeff]

/-- The coefficient at $`0` is $`0`, as {lean}`Λ 0 = 0`. -/
@[simp]
theorem eulerLogCoeff_zero : χ.eulerLogCoeff 0 = 0 := by
  simp [eulerLogCoeff]

/-- The coefficient at $`1` is $`0`, as {lean}`Λ 1 = 0`. -/
@[simp]
theorem eulerLogCoeff_one : χ.eulerLogCoeff 1 = 0 := by
  simp [eulerLogCoeff]

/-- The coefficients vanish off prime powers. -/
theorem eulerLogCoeff_eq_zero_of_not_isPrimePow {n : ℕ} (hn : ¬IsPrimePow n) :
    χ.eulerLogCoeff n = 0 := by
  simp [eulerLogCoeff, vonMangoldt_eq_zero_iff.mpr hn]

/-- At a prime power $`p^k`, the coefficient is {lean}`χ p ^ k / k`, the coefficient of
$`p^{-k s}` in the expansion $`-\log(1 - \chi(p) p^{-s}) = \sum_k \frac{\chi(p)^k}{k} p^{-k s}`. For
$`k = 0` both sides are $`0`, the right side by the convention $`x / 0 = 0`. -/
theorem eulerLogCoeff_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} :
    χ.eulerLogCoeff (p ^ k) = χ p ^ k / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hlog : (Real.log p : ℂ) ≠ 0 := mod_cast hp.log_ne_zero
  rw [eulerLogCoeff, vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]
  simp only [Nat.cast_pow, Real.log_pow, map_pow]
  rw [ofReal_mul, ofReal_natCast, mul_div_mul_right _ _ hlog]

/-- At a prime {lean}`p`, the coefficient is {lean}`χ p`. -/
@[simp]
theorem eulerLogCoeff_prime {p : ℕ} (hp : p.Prime) : χ.eulerLogCoeff p = χ p := by
  simpa using χ.eulerLogCoeff_prime_pow (k := 1) hp

/-- The coefficients are bounded by $`1`, because {lean}`‖χ n‖ ≤ 1` and $`\Lambda n \le \log n`. -/
theorem norm_eulerLogCoeff_le_one (n : ℕ) : ‖χ.eulerLogCoeff n‖ ≤ 1 := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  have hlog : 0 < Real.log n := Real.log_pos (mod_cast hn)
  rw [eulerLogCoeff, norm_div, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg hlog.le, div_le_one hlog]
  calc ‖χ n‖ * Λ n ≤ 1 * Real.log n :=
        mul_le_mul (χ.norm_le_one _) vonMangoldt_le_log vonMangoldt_nonneg zero_le_one
    _ = Real.log n := one_mul _

/-- The $`L`-series of the coefficients converges absolutely for {lean}`1 < re s`. -/
theorem LSeriesSummable_eulerLogCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable χ.eulerLogCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ χ.norm_eulerLogCoeff_le_one n) hs

/-- The $`L`-series of the coefficients is holomorphic on {forward_lean}`1 < re s`. -/
theorem differentiableOn_LSeries_eulerLogCoeff :
    DifferentiableOn ℂ (LSeries χ.eulerLogCoeff) {s : ℂ | 1 < s.re} :=
  (LSeries_differentiableOn _).mono fun s (hs : 1 < s.re) ↦
    (abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ χ.norm_eulerLogCoeff_le_one n⟩).trans_lt
      (mod_cast hs)

/-- For {lean}`1 < re s`, the $`L`-series of the coefficients is a logarithm of $`L(\chi, s)`. -/
theorem exp_LSeries_eulerLogCoeff [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    exp (LSeries χ.eulerLogCoeff s) = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, ← LSeries_eq_exp_LSeries χ hs, funext χ.eulerLogCoeff_apply]

/-- For {lean}`1 < re s`, the $`L`-series of {name}`DirichletCharacter.eulerLogCoeff` has norm at
most $`\operatorname{Re} \zeta(re s)`, uniformly in the level and the character. -/
theorem norm_LSeries_eulerLogCoeff_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries χ.eulerLogCoeff s‖ ≤ (riemannZeta s.re).re :=
  TauCeti.norm_LSeries_le_riemannZeta_re χ.norm_eulerLogCoeff_le_one hs

/-- For {lean}`1 < re s`, $`\|L(\chi, s)\|` is bounded below by
$`\exp (-\operatorname{Re} \zeta(re s))`, uniformly in the positive level {lean}`N` and the
character {lean}`χ`. -/
theorem exp_neg_re_riemannZeta_le_norm_LFunction [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    Real.exp (-(riemannZeta s.re).re) ≤ ‖LFunction χ s‖ := by
  rw [← χ.exp_LSeries_eulerLogCoeff hs, norm_exp]
  exact Real.exp_le_exp.mpr
    (abs_le.mp ((abs_re_le_norm _).trans (χ.norm_LSeries_eulerLogCoeff_le hs))).1

/-- *The logarithm of a Dirichlet $`L`-function continues across {forward_lean}`re s = 1`.* For a
nontrivial Dirichlet character {lean}`χ`, some open neighbourhood $`\Omega` of the closed half-plane
$`1 \le re s` carries a holomorphic $`F` with $`\exp(F(s)) = L(\chi, s)` on $`\Omega` and with
$`F(s)` the sum of the absolutely convergent $`L`-series of
{lean}`DirichletCharacter.eulerLogCoeff χ` for {forward_lean}`1 < re s`.

$`\Omega` need not contain a strip $`1 - \delta < re s` of uniform width. -/
theorem exists_differentiableOn_exp_eq_LFunction [NeZero N] (hχ : χ ≠ 1) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ {s : ℂ | 1 ≤ s.re} ⊆ Ω ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧
      (∀ s ∈ Ω, exp (F s) = LFunction χ s) ∧
      ∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.eulerLogCoeff s (F s) := by
  obtain ⟨Ω, hΩ, hcover, F, hFd, hFexp, hFf⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp_le_re isOpen_univ (subset_univ _)
      (differentiable_LFunction hχ).differentiableOn
      (fun s hs ↦ LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs)
      χ.differentiableOn_LSeries_eulerLogCoeff fun s hs ↦ χ.exp_LSeries_eulerLogCoeff hs
  refine ⟨Ω, hΩ, hcover, F, hFd, fun s hs ↦ hFexp hs, fun s hs ↦ ?_⟩
  rw [hFf hs]
  exact (χ.LSeriesSummable_eulerLogCoeff hs).LSeriesHasSum

end DirichletCharacter
