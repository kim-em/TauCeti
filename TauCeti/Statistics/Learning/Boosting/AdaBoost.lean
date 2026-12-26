/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Exp.CenteredBound
import scripts.DocRoles

set_option doc.verso true

/-!
# AdaBoost on a finite sample

Let $`y : \operatorname{Fin}(m) \to \mathbb{R}` be labels and
$`H(t) : \operatorname{Fin}(m) \to \mathbb{R}` the predictions of the base learner of round $`t` on
the sample, all with values $`\pm1`. AdaBoost keeps a score
$`F(t) : \operatorname{Fin}(m) \to \mathbb{R}`, with $`F(0) = 0`, and the distribution
$`D_t(i) \propto \exp(-y_i F_t(i))` on the sample. The weighted error of round $`t` is
$`\varepsilon_t = \sum_i D_t(i) 1\{H(t, i) \ne y_i\}`, the coefficient is
$`\alpha_t = (1/2) \log ((1 - \varepsilon_t) / \varepsilon_t)`, and
$`F (t + 1) = F t + \alpha_t H t`.

## Main definitions

* {forward_lean}`TauCeti.adaDist y F`: the distribution $`\exp(-y_i F_i) / \sum_j \exp(-y_j F_j)` on
  the sample.
* {forward_lean}`TauCeti.adaScore y H t`: the score after $`t` rounds.
* {forward_lean}`TauCeti.adaError y H t`: the weighted error $`\varepsilon_t` of round $`t`.
* {forward_lean}`TauCeti.adaAlpha y H t`: the coefficient $`\alpha_t` of round $`t`.

## Main results

Let the labels and the base predictions of the rounds $`t < T` take values $`\pm1`, and let
$`0 < \varepsilon_t < 1` for every $`t < T`.

* {forward}`TauCeti.adaBoost_margin_le`: for every real $`\rho`, the fraction of sample points with
  $`y_i F_T(i) \le \rho \sum_{t<T} \alpha_t` is at most
  $`2^T \prod_{t<T} \sqrt{\varepsilon_t^{1-\rho} (1 - \varepsilon_t)^{1+\rho}}`.
* {forward}`TauCeti.adaBoost_trainingError_le`: the fraction of sample points with
  $`y_i F_T(i) \le 0` is at most $`\prod_{t<T} 2 \sqrt{\varepsilon_t (1 - \varepsilon_t)}`; this
  fraction bounds the training error of the sign of $`F(T)` for any choice of the sign at $`0`.
* {forward}`TauCeti.adaAlpha_isMinOn`: $`\alpha_t` minimizes the exponential loss
  $`a \mapsto \sum_i \exp(-y_i (F_t(i) + a H_t(i)))` along $`H(t)`.
* {forward}`TauCeti.adaBoost_bounds`: the four statements together, with
  $`\prod_{t<T} 2 \sqrt{\varepsilon_t (1 - \varepsilon_t)} \le \exp\left(-2 \sum_{t<T} (1/2 - \varepsilon_t)^2\right)`.

The proofs follow the standard route: with $`S_t = \sum_i \exp(-y_i F_t(i))`, the exponential loss
along $`H(t)` is $`(e^{-a} (1 - \varepsilon_t) + e^a \varepsilon_t) S_t`, which at $`a = \alpha_t`
is $`2 \sqrt{\varepsilon_t (1 - \varepsilon_t)} S_t`, so $`S_T / m` telescopes into a product, and
$`1\{u \le c\} \le \exp(c - u)`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, _Foundations of Machine Learning_, 2nd ed., MIT
  Press, 2018, Theorem 7.2, p. 149, and Theorem 7.7, p. 159.

The telescoping of the normalizers and the value $`2 \sqrt{\varepsilon (1 - \varepsilon)}` of the
normalizer at $`\alpha_t` are adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Learning/Algorithms.lean (the source's
lemma on the product of the boosting normalizers, its lemma computing the boosting normalizer, its
boosting training-error bound), restated for the recursively defined scores.
-/

public section

noncomputable section

open Real Set

namespace TauCeti

variable {m : ℕ}

/-- The AdaBoost distribution $`D(i) = \exp(-y_i F_i) / \sum_j \exp(-y_j F_j)` on the sample, for
labels {lean}`y` and a current score {lean}`F`. On the empty sample it is the junk value $`0`. -/
def adaDist (y F : Fin m → ℝ) (i : Fin m) : ℝ :=
  exp (-(y i * F i)) / ∑ j, exp (-(y j * F j))

/-- The AdaBoost scores on the sample: $`F(0) = 0` and $`F (t + 1) = F t + \alpha_t H t`, with
$`\alpha_t = (1/2) \log ((1 - \varepsilon_t) / \varepsilon_t)` for the weighted error
$`\varepsilon_t` of the base predictions $`H(t)`.
-/
def adaScore (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => 0
  | t + 1 =>
    adaScore y H t +
      ((1 / 2 : ℝ) * log ((1 - ∑ i, adaDist y (adaScore y H t) i *
          (if H t i = y i then 0 else 1)) /
        ∑ i, adaDist y (adaScore y H t) i * (if H t i = y i then 0 else 1))) • H t

/-- The weighted error $`\varepsilon_t = \sum_i D_t(i) 1\{H(t, i) \ne y_i\}` of round {lean}`t`. -/
def adaError (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ i, adaDist y (adaScore y H t) i * (if H t i = y i then 0 else 1)

/-- The coefficient $`\alpha_t = (1/2) \log ((1 - \varepsilon_t) / \varepsilon_t)` of round
{lean}`t`. At $`\varepsilon_t = 0` and $`\varepsilon_t = 1` it is the junk value $`0`. -/
def adaAlpha (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) : ℝ :=
  (1 / 2) * log ((1 - adaError y H t) / adaError y H t)

/-- The defining formula of {name}`TauCeti.adaDist`. -/
theorem adaDist_def (y F : Fin m → ℝ) (i : Fin m) :
    adaDist y F i = exp (-(y i * F i)) / ∑ j, exp (-(y j * F j)) :=
  (rfl)

/-- The defining formula of {name}`TauCeti.adaError`. -/
theorem adaError_def (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaError y H t = ∑ i, adaDist y (adaScore y H t) i * (if H t i = y i then 0 else 1) :=
  (rfl)

/-- The defining formula of {name}`TauCeti.adaAlpha`. -/
theorem adaAlpha_def (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaAlpha y H t = (1 / 2) * log ((1 - adaError y H t) / adaError y H t) :=
  (rfl)

/-- The AdaBoost score starts at $`0`. -/
@[simp]
theorem adaScore_zero (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) : adaScore y H 0 = 0 := by
  rw [adaScore]

/-- The AdaBoost score is updated by $`F (t + 1) = F t + \alpha_t H t`. -/
theorem adaScore_succ (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaScore y H (t + 1) = adaScore y H t + adaAlpha y H t • H t := by
  rw [adaScore, adaAlpha_def, adaError_def]

/-- The AdaBoost distribution is the softmax of the negative signed scores. -/
theorem adaDist_eq_softmax (y F : Fin m → ℝ) :
    adaDist y F = softmax (fun i ↦ -(y i * F i)) := by
  funext i
  rw [adaDist_def, softmax_apply]

/-- The AdaBoost distribution is nonnegative. -/
theorem adaDist_nonneg (y F : Fin m → ℝ) (i : Fin m) : 0 ≤ adaDist y F i := by
  rw [adaDist_eq_softmax]
  exact (softmax_pos _ i).le

/-- On a nonempty sample the AdaBoost distribution sums to $`1`. -/
theorem sum_adaDist (hm : 0 < m) (y F : Fin m → ℝ) : ∑ i, adaDist y F i = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [adaDist_eq_softmax, sum_softmax]

/-- At the score $`0` the AdaBoost distribution is uniform. -/
@[simp]
theorem adaDist_zero_right (y : Fin m → ℝ) (i : Fin m) : adaDist y 0 i = (m : ℝ)⁻¹ := by
  simp [adaDist_def]

/-- The weighted error of an AdaBoost round is nonnegative. -/
theorem adaError_nonneg (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    0 ≤ adaError y H t := by
  rw [adaError_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (adaDist_nonneg _ _ i) (by split_ifs <;> norm_num)

/-- The weighted error of an AdaBoost round is at most one, including on an empty sample. -/
theorem adaError_le_one (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaError y H t ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [adaError_def]
  rw [adaError_def]
  calc
    _ ≤ ∑ i, adaDist y (adaScore y H t) i := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> simp [adaDist_nonneg]
    _ = 1 := sum_adaDist hm _ _

/-- At round zero the weighted error is the unweighted error of the first learner. -/
@[simp]
theorem adaError_zero (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) :
    adaError y H 0 = (m : ℝ)⁻¹ * ∑ i, (if H 0 i = y i then 0 else 1 : ℝ) := by
  simp only [adaError_def, adaScore_zero, adaDist_zero_right, ← Finset.mul_sum]

/-- The weighted error times the total weight $`\sum_i \exp(-y_i F_t(i))` is the total weight of the
misclassified points. -/
private theorem adaError_mul_sum (y : Fin m → ℝ) (H : ℕ → Fin m → ℝ) (t : ℕ) :
    adaError y H t * ∑ i, exp (-(y i * adaScore y H t i)) =
      ∑ i, exp (-(y i * adaScore y H t i)) * (if H t i = y i then 0 else 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hS : ∑ i, exp (-(y i * adaScore y H t i)) ≠ 0 :=
    (Finset.univ.sum_exp_pos ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _).ne'
  simp only [adaError_def, adaDist_def, div_mul_eq_mul_div, ← Finset.sum_div]
  exact mul_div_cancel_right₀ _ hS

/-- The exponential loss along the base predictions of round {lean}`t`:
$`\sum_i \exp(-y_i (F_t(i) + a H_t(i))) = (e^{-a} (1 - \varepsilon_t) + e^a \varepsilon_t) \sum_i \exp(-y_i F_t(i))`.
-/
private theorem sum_exp_neg_mul_adaScore_add {y : Fin m → ℝ} {H : ℕ → Fin m → ℝ} {t : ℕ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hH : ∀ i, H t i = 1 ∨ H t i = -1) (a : ℝ) :
    ∑ i, exp (-(y i * (adaScore y H t i + a * H t i))) =
      (exp (-a) * (1 - adaError y H t) + exp a * adaError y H t) *
        ∑ i, exp (-(y i * adaScore y H t i)) := by
  have h := adaError_mul_sum y H t
  simp only [exp_neg_mul_add_mul (hy _) (hH _), mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_left_comm _ (exp (-a) - exp a), ← h]
  rw [← Finset.sum_mul]
  ring

/-- The total weight $`\sum_i \exp(-y_i F_T(i))` after {lean}`T` rounds is {lean}`m` times the
product of the normalizers $`e^{-\alpha_t} (1 - \varepsilon_t) + e^{\alpha_t} \varepsilon_t` of the
rounds $`t < T`. -/
private theorem sum_exp_neg_mul_adaScore_eq {y : Fin m → ℝ} {H : ℕ → Fin m → ℝ} {T : ℕ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1) :
    ∑ i, exp (-(y i * adaScore y H T i)) =
      m * ∏ t ∈ Finset.range T, (exp (-adaAlpha y H t) * (1 - adaError y H t) +
        exp (adaAlpha y H t) * adaError y H t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [adaScore_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_exp_neg_mul_adaScore_add hy (hH T T.lt_succ_self),
      ih fun t ht ↦ hH t (ht.trans T.lt_succ_self), Finset.prod_range_succ]
    ring

/-- *AdaBoost margin bound.* If the labels and the base predictions of the rounds $`t < T` take
values $`\pm1` and $`0 < \varepsilon_t < 1` for every $`t < T`, then for every real {lean}`ρ` the
fraction of sample points with $`y_i F_T(i) \le \rho \sum_{t<T} \alpha_t` is at most
$`2^T \prod_{t<T} \sqrt{\varepsilon_t^{1-\rho} (1 - \varepsilon_t)^{1+\rho}}`.
-/
theorem adaBoost_margin_le (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) (T : ℕ) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : ∀ t < T, 0 < adaError y H t ∧ adaError y H t < 1) (ρ : ℝ) :
    ((Finset.univ.filter fun i ↦
        y i * adaScore y H T i ≤ ρ * ∑ t ∈ Finset.range T, adaAlpha y H t).card : ℝ) / m ≤
      2 ^ T * ∏ t ∈ Finset.range T,
        √(adaError y H t ^ (1 - ρ) * (1 - adaError y H t) ^ (1 + ρ)) := by
  set c := ρ * ∑ t ∈ Finset.range T, adaAlpha y H t with hc
  -- `1{u ≤ c} ≤ exp (c - u)`, summed over the sample.
  have hcard : ((Finset.univ.filter fun i ↦ y i * adaScore y H T i ≤ c).card : ℝ) ≤
      exp c * ∑ i, exp (-(y i * adaScore y H T i)) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← exp_add]
    split_ifs with h
    · rw [Nat.cast_one]
      exact one_le_exp (by linarith)
    · rw [Nat.cast_zero]
      exact (exp_pos _).le
  have hprod : 2 ^ T * ∏ t ∈ Finset.range T,
        √(adaError y H t ^ (1 - ρ) * (1 - adaError y H t) ^ (1 + ρ)) =
      exp c * ∏ t ∈ Finset.range T, (exp (-adaAlpha y H t) * (1 - adaError y H t) +
        exp (adaAlpha y H t) * adaError y H t) := by
    have h2 : (2 : ℝ) ^ T = ∏ _t ∈ Finset.range T, 2 := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hc, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    obtain ⟨h0, h1⟩ := hε t (Finset.mem_range.1 ht)
    rw [adaAlpha_def, exp_mul_mul_exp_neg_mul_add h0 h1]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, div_zero]
    positivity
  rw [div_le_iff₀ (Nat.cast_pos.2 hm), hprod]
  calc _ ≤ _ := hcard
    _ = _ := by rw [sum_exp_neg_mul_adaScore_eq hy hH]; ring

/-- *AdaBoost training-error bound.* If the labels and the base predictions of the rounds $`t < T`
take values $`\pm1` and $`0 < \varepsilon_t < 1` for every $`t < T`, then the fraction of sample
points with $`y_i F_T(i) \le 0` is at most
$`\prod_{t<T} 2 \sqrt{\varepsilon_t (1 - \varepsilon_t)}`. -/
theorem adaBoost_trainingError_le (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) (T : ℕ) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : ∀ t < T, 0 < adaError y H t ∧ adaError y H t < 1) :
    ((Finset.univ.filter fun i ↦ y i * adaScore y H T i ≤ 0).card : ℝ) / m ≤
      ∏ t ∈ Finset.range T, 2 * √(adaError y H t * (1 - adaError y H t)) := by
  have h := adaBoost_margin_le y hy H T hH hε 0
  simp only [zero_mul, sub_zero, add_zero, rpow_one] at h
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- *The AdaBoost coefficient is a line search.* If the labels and the base predictions of round
{lean}`t` take values $`\pm1` and $`0 < \varepsilon_t < 1`, then $`\alpha_t` minimizes the
exponential loss $`a \mapsto \sum_i \exp(-y_i (F_t(i) + a H_t(i)))` along {lean}`H t`. -/
theorem adaAlpha_isMinOn (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) {t : ℕ} (hH : ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : 0 < adaError y H t ∧ adaError y H t < 1) :
    IsMinOn (fun a : ℝ ↦ ∑ i, exp (-(y i * (adaScore y H t i + a * H t i)))) univ
      (adaAlpha y H t) := by
  refine isMinOn_univ_iff.2 fun a ↦ ?_
  simp only [sum_exp_neg_mul_adaScore_add hy hH]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le)
  have h := exp_mul_mul_exp_neg_mul_add hε.1 hε.2 0
  simp only [zero_mul, exp_zero, one_mul, sub_zero, add_zero, rpow_one] at h
  rw [adaAlpha_def, h]
  exact two_mul_sqrt_le_exp_neg_mul_add hε.1.le hε.2.le a

/-- *AdaBoost* (Mohri–Rostamizadeh–Talwalkar, Theorems 7.2 and 7.7). If the labels and the base
predictions of the rounds $`t < T` take values $`\pm1` and $`0 < \varepsilon_t < 1` for every
$`t < T`, then the training error after {lean}`T` rounds is at most
$`\prod 2\sqrt{\varepsilon_t(1 - \varepsilon_t)}`, which is at most
$`\exp\left(-2 \sum (1/2 - \varepsilon_t)^2\right)`; for every real $`\rho` the fraction of margins
$`y_i F_T(i)` at most $`\rho \sum \alpha_t` is at most
$`2^T \prod \sqrt{\varepsilon_t^{1-\rho}(1 - \varepsilon_t)^{1+\rho}}`; and each $`\alpha_t`
minimizes the exponential loss along $`H(t)`. -/
theorem adaBoost_bounds (y : Fin m → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (H : ℕ → Fin m → ℝ) (T : ℕ) (hH : ∀ t < T, ∀ i, H t i = 1 ∨ H t i = -1)
    (hε : ∀ t < T, 0 < adaError y H t ∧ adaError y H t < 1) :
    ((Finset.univ.filter fun i ↦ y i * adaScore y H T i ≤ 0).card : ℝ) / m ≤
        ∏ t ∈ Finset.range T, 2 * √(adaError y H t * (1 - adaError y H t)) ∧
      ∏ t ∈ Finset.range T, 2 * √(adaError y H t * (1 - adaError y H t)) ≤
        exp (-(2 * ∑ t ∈ Finset.range T, (1 / 2 - adaError y H t) ^ 2)) ∧
      (∀ ρ : ℝ,
        ((Finset.univ.filter fun i ↦
            y i * adaScore y H T i ≤ ρ * ∑ t ∈ Finset.range T, adaAlpha y H t).card : ℝ) / m ≤
          2 ^ T * ∏ t ∈ Finset.range T,
            √(adaError y H t ^ (1 - ρ) * (1 - adaError y H t) ^ (1 + ρ))) ∧
      ∀ t < T, IsMinOn (fun a : ℝ ↦ ∑ i, exp (-(y i * (adaScore y H t i + a * H t i)))) univ
        (adaAlpha y H t) := by
  refine ⟨adaBoost_trainingError_le y hy H T hH hε, ?_, adaBoost_margin_le y hy H T hH hε,
    fun t ht ↦ adaAlpha_isMinOn y hy H (hH t ht) (hε t ht)⟩
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  exact Finset.prod_le_prod₀ (fun t _ ↦ by positivity) fun t _ ↦
    two_mul_sqrt_mul_one_sub_le_exp _

end TauCeti
