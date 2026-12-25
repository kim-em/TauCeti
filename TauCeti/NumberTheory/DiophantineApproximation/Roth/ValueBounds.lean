/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.RingTheory.MvPolynomial.WeightedIndex

import TauCeti.RingTheory.MvPolynomial.Abv.Taylor
import scripts.DocRoles

set_option doc.verso true

/-!
# Upper and lower bounds for the value of an auxiliary polynomial at a rational point

In the proof of Roth's theorem, an auxiliary polynomial $`Q` in $`n` variables with partial degrees
$`\operatorname{degreeOf}(i, Q) \le r(i)` is evaluated at a point $`\beta \in \mathbb{Q}^n` whose
coordinates are very good rational approximations of an algebraic number $`\alpha`. Two estimates
for $`|Q(\beta)|` then contradict each other.

* *Lower bound.* If $`Q` has integer coefficients and $`Q(\beta) \ne 0`, then
  $`\prod_i \operatorname{den}(\beta_i)^{r_i} \cdot Q(\beta)` is a nonzero integer, so
  $`\log |Q(\beta)| \ge -\sum_i r_i \log \operatorname{den}(\beta_i)`.
* *Upper bound.* Expand $`Q(\beta) = \sum_d (\partial^d Q)(a) (\beta - a)^d` by Taylor's formula at
  a point $`a` where $`Q` has weighted index at least $`t` with respect to the weights $`r`. The
  terms of weight $`\sum_i d_i / r_i < t` vanish. If $`|\beta_i - a_i| \le H(\beta_i)^{-\kappa}` and
  $`r_i h(\beta_i) \ge D`, each of the remaining terms has
  $`\prod_i |\beta_i - a_i|^{d_i} \le \exp(-\kappa D t)`, while the Hasse jets $`(\partial^d Q)(a)`
  are bounded in terms of the coefficients of $`Q`. For coefficients bounded by $`B` this gives
  $`|Q(\beta)| \le B \left(\prod_i (r_i + 1)\right)^2 \prod_i (2 \max(1, |a_i|))^{r_i} \exp(-\kappa D t)`.

Here $`H` and $`h` are Mathlib's multiplicative and logarithmic heights {name}`Height.mulHeight₁`
and {name}`Height.logHeight₁` on $`\mathbb{Q}`. In Roth's theorem $`a` is the diagonal point
$`(\alpha, \ldots, \alpha)`.

## Main results

* {forward}`TauCeti.one_le_prod_den_pow_mul_abs_eval`:
  $`1 \le \prod_i \operatorname{den}(\beta_i)^{r_i} \cdot |Q(\beta)|` for $`Q \in \mathbb{Z}[X]`
  with $`Q(\beta) \ne 0`.
* {forward}`TauCeti.neg_sum_mul_log_den_le_log_abs_eval`: its logarithmic form
  $`-\sum_i r_i \log \operatorname{den}(\beta_i) \le \log |Q(\beta)|`.
* {forward}`TauCeti.prod_abs_sub_pow_le_exp`: $`\prod_i |\beta_i - a_i|^{d_i} \le \exp(-\kappa D t)`
  for a multi-index $`d \le r` of weight at least $`t`.
* {forward}`TauCeti.abs_eval_le_of_le_weightedIndex`: the upper bound for a real polynomial of
  weighted index at least $`t` at $`a`.
* {forward}`TauCeti.log_abs_eval_le_of_le_weightedIndex`: its logarithmic form
  $`\log |Q(\beta)| \le \log B + \sum_i r_i (\log 2 + \log \max(1, |a_i|)) + 2 \sum_i \log(r_i + 1) - \kappa D t`.

## References

* L. Pottmeyer, [_Diophantine Approximation_](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf)
  (2022), §3.5.3 and Exercise 3.10.
-/

public section

open Finset MvPolynomial Height

namespace TauCeti

variable {σ : Type*} [Fintype σ]

/-! ### The lower bound -/

/-- *Lower bound for an integer polynomial at a rational point.* If $`Q \in \mathbb{Z}[X]` has
partial degrees $`\operatorname{degreeOf}(i, Q) \le r(i)` and does not vanish at
$`\beta \in \mathbb{Q}^{\sigma}`, then
$`1 \le \prod_i \operatorname{den}(\beta_i)^{r_i} \cdot |Q(\beta)|`: clearing denominators turns
$`Q(\beta)` into a nonzero integer. -/
theorem one_le_prod_den_pow_mul_abs_eval {Q : MvPolynomial σ ℤ} {r : σ → ℕ}
    (hdeg : ∀ i, Q.degreeOf i ≤ r i) (β : σ → ℚ)
    (hQ : eval β (map (Int.castRingHom ℚ) Q) ≠ 0) :
    1 ≤ (∏ i, ((β i).den : ℚ) ^ r i) * |eval β (map (Int.castRingHom ℚ) Q)| := by
  set c : ℚ := ∏ i, ((β i).den : ℚ) ^ r i
  have hc : 0 < c := by positivity
  -- Each monomial `∏ᵢ βᵢ ^ μᵢ` of `Q(β)` has `μᵢ ≤ rᵢ`, so `c ∏ᵢ βᵢ ^ μᵢ` is an integer.
  obtain ⟨z, hz⟩ : c * eval β (map (Int.castRingHom ℚ) Q) ∈ (Int.castRingHom ℚ).range := by
    rw [eval_eq', mul_sum]
    refine Subring.sum_mem _ fun μ hμ ↦ ?_
    rw [coeff_map, mul_left_comm, ← prod_mul_distrib]
    refine Subring.mul_mem _ ⟨_, rfl⟩ (Subring.prod_mem _ fun i _ ↦ ?_)
    have hμi : μ i ≤ r i :=
      (monomial_le_degreeOf i (support_map_subset _ _ hμ)).trans (hdeg i)
    refine ⟨(β i).num ^ μ i * (β i).den ^ (r i - μ i), ?_⟩
    rw [← pow_mul_pow_sub ((β i).den : ℚ) hμi, eq_intCast]
    push_cast [← Rat.den_mul_eq_num]
    ring
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hQ (by simpa [hc.ne'] using hz.symm)
  calc (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz0
    _ = c * |eval β (map (Int.castRingHom ℚ) Q)| := by
      rw [eq_intCast] at hz
      rw [hz, abs_mul, abs_of_pos hc]

/-- *Lower bound for an integer polynomial at a rational point*, logarithmic form: if
$`Q \in \mathbb{Z}[X]` has partial degrees $`\operatorname{degreeOf}(i, Q) \le r(i)` and
$`Q(\beta) \ne 0` for $`\beta \in \mathbb{Q}^{\sigma}`, then
$`-\sum_i r_i \log \operatorname{den}(\beta_i) \le \log |Q(\beta)|`. -/
theorem neg_sum_mul_log_den_le_log_abs_eval {Q : MvPolynomial σ ℤ} {r : σ → ℕ}
    (hdeg : ∀ i, Q.degreeOf i ≤ r i) (β : σ → ℚ)
    (hQ : eval (fun i ↦ (β i : ℝ)) (map (Int.castRingHom ℝ) Q) ≠ 0) :
    -∑ i, (r i : ℝ) * Real.log (β i).den ≤
      Real.log |eval (fun i ↦ (β i : ℝ)) (map (Int.castRingHom ℝ) Q)| := by
  have hcast : eval (fun i ↦ (β i : ℝ)) (map (Int.castRingHom ℝ) Q) =
      ((eval β (map (Int.castRingHom ℚ) Q) : ℚ) : ℝ) := by
    simp [eval_map, eval₂_eq']
  rw [hcast] at hQ ⊢
  have h1 : (1 : ℝ) ≤
      (∏ i, ((β i).den : ℝ) ^ r i) * |(eval β (map (Int.castRingHom ℚ) Q) : ℝ)| := by
    exact_mod_cast one_le_prod_den_pow_mul_abs_eval hdeg β (by exact_mod_cast hQ)
  have hlog := Real.log_nonneg h1
  simp (disch := first | positivity | intro i _; positivity) only [Real.log_mul,
    Real.log_prod, Real.log_pow] at hlog
  linarith

/-! ### The upper bound -/

/-- If $`D \le d j h j` for every $`j` with $`0 \le D`, then a multi-index $`\mu \le d` of weight
{lean}`∑ j, μ j / d j ≥ t` has {lean}`t * D ≤ ∑ j, μ j * h j`. -/
theorem mul_le_sum_mul_of_le_sum_div {d : σ → ℕ} {h : σ → ℝ} {t D : ℝ} (hD : 0 ≤ D)
    (hDh : ∀ j, D ≤ d j * h j) {μ : σ →₀ ℕ} (hμd : ∀ j, μ j ≤ d j)
    (hμt : t ≤ ∑ j, (μ j : ℝ) / d j) : t * D ≤ ∑ j, μ j * h j := by
  calc t * D ≤ (∑ j, (μ j : ℝ) / d j) * D := mul_le_mul_of_nonneg_right hμt hD
    _ = ∑ j, (μ j : ℝ) / d j * D := sum_mul ..
    _ ≤ ∑ j, μ j * h j := sum_le_sum fun j _ ↦ by
        rcases (Nat.zero_le (d j)).eq_or_lt with h₀ | h₀
        · have : μ j = 0 := Nat.le_zero.1 (h₀ ▸ hμd j)
          simp [this]
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast h₀)]
          have := mul_le_mul_of_nonneg_left (hDh j) (Nat.cast_nonneg (μ j))
          linarith

/-- *Smallness of a high-weight monomial in the approximation errors.* If
$`\beta \in \mathbb{Q}^{\sigma}` satisfies $`|\beta_i - a_i| \le H(\beta_i)^{-\kappa}` and
$`D \le r_i h(\beta_i)` for all $`i`, with $`\kappa, D \ge 0`, then every multi-index $`d \le r` of
weight $`\sum_i d_i / r_i \ge t` has $`\prod_i |\beta_i - a_i|^{d_i} \le \exp(-\kappa D t)`. -/
theorem prod_abs_sub_pow_le_exp {r : σ → ℕ} {a : σ → ℝ} {β : σ → ℚ} {κ D t : ℝ}
    (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hβ : ∀ i, |(β i : ℝ) - a i| ≤ mulHeight₁ (β i) ^ (-κ))
    (hr : ∀ i, D ≤ r i * logHeight₁ (β i)) {d : σ →₀ ℕ} (hdr : ∀ i, d i ≤ r i)
    (ht : t ≤ ∑ i, (d i : ℝ) / r i) :
    ∏ i, |(β i : ℝ) - a i| ^ d i ≤ Real.exp (-(κ * D * t)) := by
  have hpow (i : σ) : mulHeight₁ (β i) ^ (-κ) = Real.exp (-(κ * logHeight₁ (β i))) := by
    rw [Real.rpow_def_of_pos (mulHeight₁_pos _), logHeight₁_eq_log_mulHeight₁]
    ring_nf
  -- `D t ≤ ∑ᵢ dᵢ D / rᵢ ≤ ∑ᵢ dᵢ h(βᵢ)`, using `dᵢ = 0` whenever `rᵢ = 0`.
  have hsum := mul_le_sum_mul_of_le_sum_div hD hr hdr ht
  calc ∏ i, |(β i : ℝ) - a i| ^ d i
      ≤ ∏ i, Real.exp (-(κ * logHeight₁ (β i))) ^ d i :=
        prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hpow i ▸ hβ i) _
    _ = Real.exp (-(κ * ∑ i, (d i : ℝ) * logHeight₁ (β i))) := by
        simp only [← Real.exp_natCast_mul, ← Real.exp_sum, mul_sum]
        congr 1
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ Real.exp (-(κ * D * t)) := by
        rw [Real.exp_le_exp, mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (by simpa only [mul_comm t D] using hsum) hκ)

/-- *Upper bound for an auxiliary polynomial at a rational point.* Let {lean}`P` be a real
polynomial with partial degrees $`\operatorname{degreeOf}(i, P) \le r(i)`, coefficients bounded by
{lean}`B`, and weighted index at least {lean}`t` at {lean}`a` with respect to the weights {lean}`r`.
If $`\beta \in \mathbb{Q}^{\sigma}` satisfies $`|\beta_i - a_i| \le H(\beta_i)^{-\kappa}` and
$`D \le r_i h(\beta_i)` for all $`i`, with $`\kappa, D \ge 0`, then
$`|P(\beta)| \le B \left(\prod_i (r_i + 1)\right)^2 \prod_i (2 \max(1, |a_i|))^{r_i} \exp(-\kappa D t)`.
-/
theorem abs_eval_le_of_le_weightedIndex {P : MvPolynomial σ ℝ} {r : σ → ℕ}
    (hdeg : ∀ i, P.degreeOf i ≤ r i) {B : ℝ} (hB : ∀ μ, |P.coeff μ| ≤ B) {a : σ → ℝ} {t : ℝ}
    (ht : ENNReal.ofReal t ≤ weightedIndex r a P) {β : σ → ℚ} {κ D : ℝ} (hκ : 0 ≤ κ)
    (hD : 0 ≤ D) (hβ : ∀ i, |(β i : ℝ) - a i| ≤ mulHeight₁ (β i) ^ (-κ))
    (hr : ∀ i, D ≤ r i * logHeight₁ (β i)) :
    |eval (fun i ↦ (β i : ℝ)) P| ≤
      B * (∏ i, ((r i : ℝ) + 1)) ^ 2 * (∏ i, (2 * max 1 |a i|) ^ r i) *
        Real.exp (-(κ * D * t)) := by
  have h := AbsoluteValue.abs.apply_eval_le_of_le_weightedIndex hdeg hB ht (fun i ↦ (β i : ℝ))
    (Real.exp_pos _).le fun d hdr hd ↦ prod_abs_sub_pow_le_exp hκ hD hβ hr hdr hd
  simpa only [AbsoluteValue.abs_apply, max_comm _ (1 : ℝ)] using h

/-- *Upper bound for an auxiliary polynomial at a rational point*, logarithmic form: under the
hypotheses of {name}`TauCeti.abs_eval_le_of_le_weightedIndex`, if moreover $`P(\beta) \ne 0`, then
$`\log |P(\beta)| \le \log B + \sum_i r_i (\log 2 + \log \max(1, |a_i|)) + 2 \sum_i \log(r_i + 1) - \kappa D t`.
-/
theorem log_abs_eval_le_of_le_weightedIndex {P : MvPolynomial σ ℝ} {r : σ → ℕ}
    (hdeg : ∀ i, P.degreeOf i ≤ r i) {B : ℝ} (hB : ∀ μ, |P.coeff μ| ≤ B) {a : σ → ℝ} {t : ℝ}
    (ht : ENNReal.ofReal t ≤ weightedIndex r a P) {β : σ → ℚ} {κ D : ℝ} (hκ : 0 ≤ κ)
    (hD : 0 ≤ D) (hβ : ∀ i, |(β i : ℝ) - a i| ≤ mulHeight₁ (β i) ^ (-κ))
    (hr : ∀ i, D ≤ r i * logHeight₁ (β i)) (hP : eval (fun i ↦ (β i : ℝ)) P ≠ 0) :
    Real.log |eval (fun i ↦ (β i : ℝ)) P| ≤
      Real.log B + ∑ i, (r i : ℝ) * (Real.log 2 + Real.log (max 1 |a i|)) +
        2 * ∑ i, Real.log ((r i : ℝ) + 1) - κ * D * t := by
  have h := abs_eval_le_of_le_weightedIndex hdeg hB ht hκ hD hβ hr
  have hB0 : 0 < B := by
    by_contra! hB0
    have hK : 0 ≤ (∏ i, ((r i : ℝ) + 1)) ^ 2 * (∏ i, (2 * max 1 |a i|) ^ r i) *
        Real.exp (-(κ * D * t)) := by positivity
    linarith [abs_pos.2 hP, mul_nonpos_of_nonpos_of_nonneg hB0 hK]
  refine (Real.log_le_log (abs_pos.2 hP) h).trans_eq ?_
  simp (disch := first | positivity | intro i _; positivity) only [Real.log_mul, Real.log_exp,
    Real.log_pow, Real.log_prod]
  push_cast
  ring

end TauCeti
