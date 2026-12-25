/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Data
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.EqOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The Liouville reduction of a short rational coefficient relation

In the rank argument of Waldschmidt's proof of his lower bound for linear forms in logarithms
(W00 §9.2.3, §9.3.2), the normalized linear form is

$`\Lambda = \beta_0 + \beta_1 \lambda_1 + \cdots + \beta_{m-1} \lambda_{m-1} - \lambda_m`,

with coefficient vector $`c = (\beta_1, \ldots, \beta_{m-1}, -1)`. One excluded case of the zero
estimate is $`\beta_0 = 0` together with a nonzero integral vector $`s` (a sum of differences of
grid indices) on the line $`\mathbb{C} c`. Such an $`s` is a short rational coefficient relation:
$`s_m \ne 0` and $`\beta_k = -s_k / s_m`, so that

$`s_m \Lambda = -(s_1 \lambda_1 + \cdots + s_m \lambda_m)`, i.e.
$`\exp(-s_m \Lambda) = \alpha_1^{s_1} \cdots \alpha_m^{s_m}`,

where $`\alpha_j = \exp(\lambda_j)`. A lower bound $`\delta \le |\alpha^s - 1|`, which Liouville's
inequality
{name (scope := "TauCeti.NumberTheory.Height.FundamentalInequality")}`NumberField.exp_neg_le_norm_prod_zpow_sub_one_of_le`
supplies when the $`\alpha_j` are algebraic and $`\alpha^s \ne 1`, then bounds $`|\Lambda|` from
below; when $`\alpha^s = 1`, the number $`s_m \Lambda` is a nonzero multiple of $`2\pi i` as soon as
$`\Lambda \ne 0`. Either way $`|\Lambda|` cannot be as small as the measure assumes, which rules the
case out.

Throughout, $`m = n + 1`, with the indexing conventions of
{module}`TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Data`.

## Main results

* {forward}`TauCeti.eq_neg_div_of_intCast_mem_span_snoc`: a nonzero integral vector on the line
  through the coefficient vector has nonzero last coordinate $`s_m`, and $`\beta_k = -s_k / s_m`.
* {forward}`TauCeti.intCast_mul_waldschmidtLinearForm_eq_neg_sum`,
  {forward}`TauCeti.exp_neg_intCast_mul_waldschmidtLinearForm`: for such a relation with
  $`\beta_0 = 0`, $`s_m \Lambda = -(s_1 \lambda_1 + \cdots + s_m \lambda_m)` and
  $`\exp(-s_m \Lambda) = \alpha^s`.
* {forward}`TauCeti.min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm`: a lower bound
  $`\delta \le |\alpha^s - 1|` gives $`\min 1 (\delta / 2) \le |s_m \Lambda|`.
* {forward}`TauCeti.two_mul_pi_le_norm_intCast_mul_waldschmidtLinearForm`: if $`\alpha^s = 1` and
  $`\Lambda \ne 0`, then $`2\pi \le |s_m \Lambda|`.
* {forward}`TauCeti.min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm_of_ne_zero`: both
  cases together, under $`\Lambda \ne 0`.
* {forward}`TauCeti.min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm_of_mem_span`: the same
  bound $`\min 1 (\delta / 2) \le |s_m| |\Lambda|`, starting from a nonzero integral vector on the
  line $`\mathbb{C} c`.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §9.2.3 and §9.3.2, Step 2.
-/

public section

open Complex Finset

namespace TauCeti

variable {n : ℕ}

/-- A nonzero integral vector {lean}`s` on the line through the coefficient vector
$`c = (\beta_1, \ldots, \beta_{m-1}, -1)` is a short rational coefficient relation: its last
coordinate $`s_m` is nonzero and $`\beta_k = -s_k / s_m` for $`1 \le k < m`. -/
theorem eq_neg_div_of_intCast_mem_span_snoc {K : Type*} [Field K] [CharZero K]
    (b : Fin (n + 1) → K) {s : Fin (n + 1) → ℤ} (hs : s ≠ 0)
    (hmem : (fun i ↦ (s i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) :
    s (Fin.last n) ≠ 0 ∧ ∀ k : Fin n, b k.succ = -(s k.castSucc : K) / s (Fin.last n) := by
  rw [← comap_waldschmidtPointMap_span_single, Submodule.mem_comap] at hmem
  have hv := eq_neg_smul_snoc_of_waldschmidtPointMap_mem b hmem
  have hlast : s (Fin.last n) ≠ 0 := by
    refine fun h ↦ hs (funext fun i ↦ ?_)
    simpa [h] using congrFun hv i
  refine ⟨hlast, fun k ↦ ?_⟩
  have := congrFun hv k.castSucc
  simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul] at this
  rw [eq_div_iff (Int.cast_ne_zero.2 hlast), this]
  ring

/-- A short rational coefficient relation turns the linear form into an integral one: if
$`\beta_0 = 0` and $`\beta_k = -s_k / s_m` for $`1 \le k < m` (as
{name}`TauCeti.eq_neg_div_of_intCast_mem_span_snoc` provides), then
$`s_m \Lambda = -(s_1 \lambda_1 + \cdots + s_m \lambda_m)`.
-/
theorem intCast_mul_waldschmidtLinearForm_eq_neg_sum (l b : Fin (n + 1) → ℂ)
    {s : Fin (n + 1) → ℤ} (hlast : s (Fin.last n) ≠ 0) (hb₀ : b 0 = 0)
    (hb : ∀ k : Fin n, b k.succ = -(s k.castSucc : ℂ) / s (Fin.last n)) :
    (s (Fin.last n) : ℂ) * waldschmidtLinearForm l b = -∑ j, (s j : ℂ) * l j := by
  have hb' : b = waldschmidtNormalize 0 fun j ↦ (s j : ℂ) :=
    funext (Fin.cases (by simp [hb₀]) (by simp [hb]))
  have h := add_sum_mul_eq_neg_mul_waldschmidtLinearForm (RingHom.id ℂ) l 0 (fun j ↦ (s j : ℂ))
    (Int.cast_ne_zero.2 hlast)
  simp only [RingHom.id_apply, zero_add] at h
  rw [hb', h, neg_mul, neg_neg]

/-- The exponential form of {name}`TauCeti.intCast_mul_waldschmidtLinearForm_eq_neg_sum`: for a
short rational coefficient relation with $`\beta_0 = 0`,
$`\exp(-s_m \Lambda) = \alpha_1^{s_1} \cdots \alpha_m^{s_m}` with $`\alpha_j = \exp(\lambda_j)`. So
$`\Lambda \ne 0` as soon as $`\alpha^s \ne 1`. -/
theorem exp_neg_intCast_mul_waldschmidtLinearForm (l b : Fin (n + 1) → ℂ)
    {s : Fin (n + 1) → ℤ} (hlast : s (Fin.last n) ≠ 0) (hb₀ : b 0 = 0)
    (hb : ∀ k : Fin n, b k.succ = -(s k.castSucc : ℂ) / s (Fin.last n)) :
    cexp (-((s (Fin.last n) : ℂ) * waldschmidtLinearForm l b)) = ∏ j, cexp (l j) ^ s j := by
  rw [intCast_mul_waldschmidtLinearForm_eq_neg_sum l b hlast hb₀ hb, neg_neg, Complex.exp_sum]
  exact prod_congr rfl fun j _ ↦ Complex.exp_intCast_mul (s j) (l j)

/-- A lower bound $`\delta \le |\alpha^s - 1|` (for instance Liouville's inequality,
{name (scope := "TauCeti.NumberTheory.Height.FundamentalInequality")}`NumberField.exp_neg_le_norm_prod_zpow_sub_one_of_le`)
bounds the linear form of a short rational coefficient relation with $`\beta_0 = 0` from below:
$`\min 1 (\delta / 2) \le |s_m \Lambda|`. This is because $`\exp(-s_m \Lambda) = \alpha^s`
({name}`TauCeti.exp_neg_intCast_mul_waldschmidtLinearForm`) and $`|\exp z - 1| \le 2 |z|` for
$`|z| \le 1`. -/
theorem min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm (l b : Fin (n + 1) → ℂ)
    {s : Fin (n + 1) → ℤ} (hlast : s (Fin.last n) ≠ 0) (hb₀ : b 0 = 0)
    (hb : ∀ k : Fin n, b k.succ = -(s k.castSucc : ℂ) / s (Fin.last n)) {δ : ℝ}
    (hδ : δ ≤ ‖∏ j, cexp (l j) ^ s j - 1‖) :
    min 1 (δ / 2) ≤ ‖(s (Fin.last n) : ℂ) * waldschmidtLinearForm l b‖ := by
  rcases le_or_gt ‖(s (Fin.last n) : ℂ) * waldschmidtLinearForm l b‖ 1 with h | h
  · refine min_le_of_right_le (div_le_of_le_mul₀ zero_le_two (norm_nonneg _) ?_)
    rw [← exp_neg_intCast_mul_waldschmidtLinearForm l b hlast hb₀ hb] at hδ
    rw [mul_comm, ← norm_neg ((s (Fin.last n) : ℂ) * _)]
    exact hδ.trans (Complex.norm_exp_sub_one_le ((norm_neg _).trans_le h))
  · exact min_le_of_left_le h.le

/-- The case $`\alpha^s = 1` of the Liouville reduction: for a short rational coefficient relation
with $`\beta_0 = 0`, $`\alpha_1^{s_1} \cdots \alpha_m^{s_m} = 1` and $`\Lambda \ne 0`, the number
$`s_m \Lambda` is a nonzero multiple of $`2\pi i`
({name}`TauCeti.exp_neg_intCast_mul_waldschmidtLinearForm`), so $`2\pi \le |s_m \Lambda|`. -/
theorem two_mul_pi_le_norm_intCast_mul_waldschmidtLinearForm (l b : Fin (n + 1) → ℂ)
    {s : Fin (n + 1) → ℤ} (hlast : s (Fin.last n) ≠ 0) (hb₀ : b 0 = 0)
    (hb : ∀ k : Fin n, b k.succ = -(s k.castSucc : ℂ) / s (Fin.last n))
    (hΛ : waldschmidtLinearForm l b ≠ 0) (hα : ∏ j, cexp (l j) ^ s j = 1) :
    2 * Real.pi ≤ ‖(s (Fin.last n) : ℂ) * waldschmidtLinearForm l b‖ := by
  refine le_of_not_gt fun hlt ↦ mul_ne_zero (Int.cast_ne_zero.2 hlast) hΛ ?_
  exact neg_eq_zero.1 (Complex.eq_zero_of_exp_eq_one_of_norm_lt
    ((exp_neg_intCast_mul_waldschmidtLinearForm l b hlast hb₀ hb).trans hα)
    (by rwa [norm_neg]))

/-- The Liouville reduction of a short rational coefficient relation with $`\beta_0 = 0`, both cases
together: if $`\Lambda \ne 0` and $`\delta \le |\alpha^s - 1|` whenever $`\alpha^s \ne 1` (for
instance by Liouville's inequality,
{name (scope := "TauCeti.NumberTheory.Height.FundamentalInequality")}`NumberField.exp_neg_le_norm_prod_zpow_sub_one_of_le`),
then $`\min 1 (\delta / 2) \le |s_m \Lambda|`. -/
theorem min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm_of_ne_zero
    (l b : Fin (n + 1) → ℂ) {s : Fin (n + 1) → ℤ} (hlast : s (Fin.last n) ≠ 0) (hb₀ : b 0 = 0)
    (hb : ∀ k : Fin n, b k.succ = -(s k.castSucc : ℂ) / s (Fin.last n))
    (hΛ : waldschmidtLinearForm l b ≠ 0) {δ : ℝ}
    (hδ : ∏ j, cexp (l j) ^ s j ≠ 1 → δ ≤ ‖∏ j, cexp (l j) ^ s j - 1‖) :
    min 1 (δ / 2) ≤ ‖(s (Fin.last n) : ℂ) * waldschmidtLinearForm l b‖ := by
  by_cases hα : ∏ j, cexp (l j) ^ s j = 1
  · refine min_le_of_left_le (le_trans ?_
      (two_mul_pi_le_norm_intCast_mul_waldschmidtLinearForm l b hlast hb₀ hb hΛ hα))
    linarith [Real.two_le_pi]
  · exact min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm l b hlast hb₀ hb (hδ hα)

/-- The Liouville reduction in the form the excluded case $`\beta_0 = 0`,
$`(S - S)[2] \cap \mathbb{C} c \ne \{0\}` presents it: a nonzero integral vector {lean}`s` on the
line through $`c = (\beta_1, \ldots, \beta_{m-1}, -1)` has $`s_m \ne 0`, and if $`\Lambda \ne 0` and
$`\delta \le |\alpha^s - 1|` whenever $`\alpha^s \ne 1`, then
$`\min 1 (\delta / 2) \le |s_m| |\Lambda|`. -/
theorem min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm_of_mem_span
    (l b : Fin (n + 1) → ℂ) {s : Fin (n + 1) → ℤ} (hs : s ≠ 0)
    (hmem : (fun i ↦ (s i : ℂ)) ∈ ℂ ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) (hb₀ : b 0 = 0)
    (hΛ : waldschmidtLinearForm l b ≠ 0) {δ : ℝ}
    (hδ : ∏ j, cexp (l j) ^ s j ≠ 1 → δ ≤ ‖∏ j, cexp (l j) ^ s j - 1‖) :
    s (Fin.last n) ≠ 0 ∧
      min 1 (δ / 2) ≤ |(s (Fin.last n) : ℝ)| * ‖waldschmidtLinearForm l b‖ := by
  obtain ⟨hlast, hb⟩ := eq_neg_div_of_intCast_mem_span_snoc b hs hmem
  refine ⟨hlast, ?_⟩
  have h := min_one_div_two_le_norm_intCast_mul_waldschmidtLinearForm_of_ne_zero l b hlast hb₀
    hb hΛ hδ
  rwa [norm_mul, Complex.norm_intCast] at h

end TauCeti
