/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.DerivativeSelection
public import TauCeti.NumberTheory.DiophantineApproximation.Roth.ValueBounds
public import TauCeti.NumberTheory.Height.Rat
import TauCeti.Algebra.MvPolynomial.Degrees
import scripts.DocRoles

set_option doc.verso true

/-!
# The key inequality in the proof of Roth's theorem

Let $`\alpha` be a real number and let $`\beta \in \mathbb{Q}^n` be a tuple of rational
approximations of $`\alpha` with $`|\beta_i - \alpha| \le H(\beta_i)^{-\kappa}`. Let
$`P \in \mathbb{Z}[X_1, \ldots, X_n]` be an auxiliary polynomial with partial degrees
$`\operatorname{degreeOf}(i, P) \le r_i`, coefficients at most $`\exp(C_1 \sum_i r_i)` in absolute
value, and weighted index at least $`(n / 2) (1 - \varepsilon)` at the diagonal point
$`(\alpha, \ldots, \alpha)`. Suppose that the weighted index of $`P` at $`\beta` is at most
$`5 n \varepsilon / 2`, as Roth's lemma guarantees for approximations of rapidly increasing heights.

Then a Hasse derivative $`Q` of $`P` does not vanish at $`\beta` and still has index at least
$`t = (1 / 2 - 3 \varepsilon) n` at the diagonal point ({name}`TauCeti.exists_roth_hasseDeriv`).
Comparing the lower bound $`\log |Q(\beta)| \ge -\sum_i r_i \log \operatorname{den}(\beta_i)` with
the upper bound coming from the Taylor expansion of $`Q` at the diagonal point
({name}`TauCeti.log_abs_eval_le_of_le_weightedIndex`) gives the inequality

$`\kappa D' t \le n D + C_2 D / L`, where $`C_2 = 4 C_1 + 2 \log (2 \max(1, |\alpha|)) + 4`,

whenever $`D' \le r_i h(\beta_i) \le D` for all $`i` and $`\sum_i r_i \le 2 D / L`. With
$`r_i = \lfloor D / h(\beta_i)\rfloor` the ratio $`D' / D` tends to $`1` as $`D` grows, so for $`L`
large this forces $`\kappa (1 / 2 - 3 \varepsilon) \le 1 + o(1)`, which is false once $`\kappa > 2`
and $`\varepsilon` is small. This is the contradiction that proves Roth's theorem.

## Main results

* {forward}`TauCeti.roth_key_inequality_of_eval_ne_zero`: for an integer polynomial $`Q` with
  $`Q(\beta) \ne 0` and weighted index at least $`t` at a point $`a`,
  $`\kappa D' t \le \sum_i r_i h(\beta_i) + \log B + \sum_i r_i (\log 2 + \log \max(1, |a_i|)) + 2 \sum_i \log (r_i + 1)`.
* {forward}`TauCeti.roth_key_inequality`: Pottmeyer's inequality (3.42) over $`\mathbb{Q}`,
  $`\kappa D' (1 / 2 - 3 \varepsilon) n \le n D + C_2 D / L`, for an auxiliary polynomial of small
  index at $`\beta`.

## References

* L. Pottmeyer, [_Diophantine Approximation_](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf)
  (2022), §3.5.3 and §3.5.4, inequalities (3.40)–(3.42).
-/

public section

namespace TauCeti

open MvPolynomial Finset Height

variable {σ : Type*} [Fintype σ]

/-- *The key inequality for a nonvanishing polynomial.* Let $`Q \in \mathbb{Z}[X]` have partial
degrees $`\operatorname{degreeOf}(i, Q) \le r(i)`, coefficients bounded by {lean}`B` in absolute
value, and weighted index at least {lean}`t` at $`a \in \mathbb{R}^{\sigma}`. If
$`\beta \in \mathbb{Q}^{\sigma}` satisfies $`|\beta_i - a_i| \le H(\beta_i)^{-\kappa}` and
$`D \le r_i h(\beta_i)`, with $`\kappa, D \ge 0`, and $`Q(\beta) \ne 0`, then
$`\kappa D t \le \sum_i r_i h(\beta_i) + \log B + \sum_i r_i (\log 2 + \log \max(1, |a_i|)) + 2 \sum_i \log (r_i + 1)`.
-/
theorem roth_key_inequality_of_eval_ne_zero {Q : MvPolynomial σ ℤ} {r : σ → ℕ}
    (hdeg : ∀ i, Q.degreeOf i ≤ r i) {B : ℝ} (hB : ∀ μ, |(Q.coeff μ : ℝ)| ≤ B) {a : σ → ℝ}
    {t : ℝ} (ht : ENNReal.ofReal t ≤ weightedIndex r a (Q.map (Int.castRingHom ℝ)))
    {β : σ → ℚ} {κ D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (hβ : ∀ i, |(β i : ℝ) - a i| ≤ mulHeight₁ (β i) ^ (-κ))
    (hr : ∀ i, D ≤ r i * logHeight₁ (β i)) (hQ : eval β (Q.map (Int.castRingHom ℚ)) ≠ 0) :
    κ * D * t ≤ ∑ i, r i * logHeight₁ (β i) + Real.log B +
      ∑ i, r i * (Real.log 2 + Real.log (max 1 |a i|)) + 2 * ∑ i, Real.log (r i + 1) := by
  have hcast : eval (fun i ↦ (β i : ℝ)) (Q.map (Int.castRingHom ℝ)) =
      ((eval β (Q.map (Int.castRingHom ℚ)) : ℚ) : ℝ) := by
    simp [eval_map, eval₂_eq']
  have hQ' : eval (fun i ↦ (β i : ℝ)) (Q.map (Int.castRingHom ℝ)) ≠ 0 := by
    rw [hcast]
    exact_mod_cast hQ
  have hdeg' (i : σ) : (Q.map (Int.castRingHom ℝ)).degreeOf i ≤ r i :=
    (degreeOf_map_le _ Q i).trans (hdeg i)
  have hlow := neg_sum_mul_log_den_le_log_abs_eval hdeg β hQ'
  have hup := log_abs_eval_le_of_le_weightedIndex hdeg' (fun μ ↦ by simpa [coeff_map] using hB μ)
    ht hκ hD hβ hr hQ'
  have hden : ∑ i, (r i : ℝ) * Real.log (β i).den ≤ ∑ i, r i * logHeight₁ (β i) :=
    sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Rat.log_den_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith

/-- *The key inequality in the proof of Roth's theorem* (Pottmeyer, (3.42) over $`\mathbb{Q}`). Let
$`P \in \mathbb{Z}[X]` have partial degrees $`\operatorname{degreeOf}(i, P) \le r(i)`, where
$`\sum_i r_i \le 2 D / L`, coefficients at most $`\exp(C_1 \sum_i r_i)` in absolute value, where
$`C_1 \ge \log 2`, and weighted index at least $`(n / 2) (1 - \varepsilon)` at the diagonal point
$`(\alpha, \ldots, \alpha)`, with $`0 \le \varepsilon`. Let $`\beta \in \mathbb{Q}^{\sigma}` satisfy
$`|\beta_i - \alpha| \le H(\beta_i)^{-\kappa}` and $`D' \le r_i h(\beta_i) \le D`, with
$`\kappa, D' \ge 0`. If the weighted index of {lean}`P` at {lean}`β` is at most
$`5 n \varepsilon / 2`, then
$`\kappa D' (1 / 2 - 3 \varepsilon) n \le n D + (4 C_1 + 2 \log (2 \max(1, |\alpha|)) + 4) D / L`.
-/
theorem roth_key_inequality {P : MvPolynomial σ ℤ} {r : σ → ℕ}
    (hdeg : ∀ i, P.degreeOf i ≤ r i) {ε C₁ D L : ℝ} (hε : 0 ≤ ε) (hC₁ : Real.log 2 ≤ C₁)
    (hr : ∑ i, (r i : ℝ) ≤ 2 * D / L)
    (hP : ∀ μ, |(P.coeff μ : ℝ)| ≤ Real.exp (C₁ * ∑ i, (r i : ℝ))) {α : ℝ}
    (hα : ENNReal.ofReal (Fintype.card σ / 2 * (1 - ε)) ≤
      weightedIndex r (fun _ ↦ α) (P.map (Int.castRingHom ℝ)))
    {β : σ → ℚ} (hβP : weightedIndex r β (P.map (Int.castRingHom ℚ)) ≤
      ENNReal.ofReal (5 * Fintype.card σ * ε / 2))
    {κ D' : ℝ} (hκ : 0 ≤ κ) (hD' : 0 ≤ D') (hβ : ∀ i, |(β i : ℝ) - α| ≤ mulHeight₁ (β i) ^ (-κ))
    (hlow : ∀ i, D' ≤ r i * logHeight₁ (β i)) (hup : ∀ i, r i * logHeight₁ (β i) ≤ D) :
    κ * D' * ((1 / 2 - 3 * ε) * Fintype.card σ) ≤
      Fintype.card σ * D + (4 * C₁ + 2 * Real.log (2 * max 1 |α|) + 4) * D / L := by
  obtain ⟨d, hne, hind, hdeg', hcoeff⟩ := exists_roth_hasseDeriv hdeg hε hC₁ hr hP hα hβP
  have key := roth_key_inequality_of_eval_ne_zero hdeg' hcoeff hind hκ hD' hβ hlow hne
  rw [Real.log_exp] at key
  -- Bound the three error terms by `n D`, `log (2 max(1, |α|)) ∑ᵢ rᵢ` and `2 ∑ᵢ rᵢ`.
  have hheight : ∑ i, (r i : ℝ) * logHeight₁ (β i) ≤ Fintype.card σ * D := by
    simpa using sum_le_sum fun i (_ : i ∈ univ) ↦ hup i
  have hc : Real.log 2 + Real.log (max 1 |α|) = Real.log (2 * max 1 |α|) :=
    (Real.log_mul two_ne_zero (by positivity)).symm
  have hc₀ : 0 ≤ Real.log (2 * max 1 |α|) :=
    Real.log_nonneg (by nlinarith [le_max_left 1 |α|])
  have hlin : ∑ i, (r i : ℝ) * (Real.log 2 + Real.log (max 1 |α|)) ≤
      2 * D / L * Real.log (2 * max 1 |α|) := by
    rw [← sum_mul, hc]
    exact mul_le_mul_of_nonneg_right hr hc₀
  have hlog : ∑ i, Real.log ((r i : ℝ) + 1) ≤ 2 * D / L :=
    (sum_le_sum fun i _ ↦ by linarith [Real.log_le_sub_one_of_pos (by positivity :
      (0 : ℝ) < r i + 1)]).trans hr
  have hsplit : (4 * C₁ + 2 * Real.log (2 * max 1 |α|) + 4) * D / L =
      4 * C₁ * D / L + 2 * D / L * Real.log (2 * max 1 |α|) + 2 * (2 * D / L) := by
    ring
  linarith

end TauCeti
