/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonality relation of the Jacobi polynomials

For $`-1 < \alpha` and $`-1 < \beta` the Jacobi polynomials $`P_n^{(\alpha,\beta)}` =
{forward_lean (ns := Polynomial)}`Polynomial.jacobi α β n` are orthogonal with respect to the Jacobi
measure $`(1 - x)^{\alpha} (1 + x)^{\beta} \, dx` on $`(-1, 1)` (DLMF 18.2.1 with Table 18.3.1):

$`\int P_m^{(\alpha,\beta)}(x) P_n^{(\alpha,\beta)}(x) (1 - x)^{\alpha} (1 + x)^{\beta} \, dx = \delta_{mn} h_n`,

where {forward_lean}`hₙ = Polynomial.jacobiNormSq α β n` is the total mass
$`2^{\alpha + \beta + 1} B(\alpha + 1, \beta + 1)` of the measure for $`n = 0`, and
$`\frac{2^{\alpha + \beta + 1}}{2n + \alpha + \beta + 1} \cdot \frac{\Gamma(n + \alpha + 1) \Gamma(n + \beta + 1)}{\Gamma(n + \alpha + \beta + 1) n!}`
for $`n \ge 1`. The case $`n = 0` is given on its own because at $`\alpha + \beta = -1` the quotient
formula reads $`0 / 0` there. The norms are positive, so the normalized Jacobi polynomials form an
orthonormal family of $`L^2(\operatorname{jacobiMeasure}(\alpha, \beta))`.

The proof is the classical one. By the Rodrigues formula {name}`Polynomial.jacobi_rodrigues` the
weight times $`P_n^{(\alpha,\beta)}` is $`(-1)^n / (2^n n!)` times the $`n`-th derivative of
$`(1 - t)^{n + \alpha} \cdot (1 + t)^{n + \beta}`. Integrating by parts $`n` times moves the $`n`
derivatives onto a polynomial $`q`; the boundary terms vanish by
{name}`Polynomial.exists_continuousOn_iteratedDeriv_jacobiWeight`. The $`n`-th derivative of $`q` is
$`0` when $`q` has degree less than $`n`, and the constant $`n!` times the coefficient of $`X^n`
when $`q` has degree at most $`n`. In the latter case what remains is the Beta integral
$`\int_{-1}^{1} (1 - x)^{n + \alpha} (1 + x)^{n + \beta} \, dx = 2^{2n + \alpha + \beta + 1} B(n + \alpha + 1, n + \beta + 1)`,
and at $`q = P_n^{(\alpha,\beta)}`, whose leading coefficient is
$`(n + \alpha + \beta + 1)_n / (2^n n!)`, the functional equation of $`\Gamma` turns the result into
$`h_n`.

## Main statements

* {forward}`Polynomial.integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt`: $`P_n^{(\alpha,\beta)}`
  is orthogonal to every polynomial of degree less than $`n`.
* {forward}`Polynomial.integral_eval_mul_jacobi_jacobiMeasure`: for $`q` of degree at most $`n`,
  $`\int q P_n^{(\alpha,\beta)} = 2^{n + \alpha + \beta + 1} B(n + \alpha + 1, n + \beta + 1) \cdot \operatorname{coeff}(q, n)`.
* {forward}`Polynomial.jacobiNormSq`: the norm sequence $`h_n`, with
  {forward}`Polynomial.jacobiNormSq_pos`.
* {forward}`Polynomial.jacobiNormSq_eq_beta_mul_ascPochhammer`: the edge-free formula
  $`h_n = 2^{\alpha + \beta + 1} B(n + \alpha + 1, n + \beta + 1) (n + \alpha + \beta + 1)_n / n!`.
* {forward}`Polynomial.integral_jacobi_mul_jacobi_jacobiMeasure`: the orthogonality relation
  $`\int P_m^{(\alpha,\beta)} P_n^{(\alpha,\beta)} = \begin{cases} h_n & m = n \\ 0 & m \ne n \end{cases}`.
* {forward}`Polynomial.integral_jacobi_mul_jacobi_two_mul_sub_one`: the same relation on $`(0, 1)`
  in the variable $`t = (1 + x) / 2`, with weight $`(1 - t)^{\alpha} \cdot t^{\beta}`.
* {forward}`Polynomial.jacobiNormSq_natCast_right`: for a natural number $`\beta = d`,
  $`h_n = \frac{2^{\alpha + d + 1}}{2n + \alpha + d + 1} \cdot \frac{(n + d)! (\alpha + 1)_n}{(\alpha + 1)_{n+d} n!}`.
* {forward}`Polynomial.mul_jacobiNormSq_add_one_add_one`: the norms for the raised parameters,
  $`(n + \alpha + \beta + 2) h_n^{(\alpha+1,\beta+1)} = 4 (n + 1) h_{n+1}^{(\alpha,\beta)}` for
  $`2n + \alpha + \beta + 3 \ne 0`.

Integrability of the integrands is {name}`Polynomial.integrable_eval_jacobiMeasure`, applied to the
product polynomial.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, {url}`https://dlmf.nist.gov`, 18.2.1 and
  Table 18.3.1.
* G. Szegő, _Orthogonal Polynomials_, AMS Colloquium Publications 23, §4.3.
-/

public section

namespace Polynomial

open MeasureTheory ProbabilityTheory Real Set

/-- An interval integral over $`[-1, 1]` as a set integral over $`(-1, 1)`. -/
private theorem intervalIntegral_neg_one_one_eq_setIntegral_Ioo (f : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in Ioo (-1 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-- For real {lean}`a`, {lean}`b` with $`-1 < a - j` and $`-1 < b - j`, the {lean}`j`-th derivative
of $`(1 - t)^a \cdot (1 + t)^b` is integrable on $`(-1, 1)`. -/
private theorem intervalIntegrable_iteratedDeriv_one_sub_rpow_mul_one_add_rpow {a b : ℝ}
    {j : ℕ} (ha : -1 < a - j) (hb : -1 < b - j) :
    IntervalIntegrable (iteratedDeriv j (fun t : ℝ => (1 - t) ^ a * (1 + t) ^ b))
      volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  refine (integrable_jacobiMeasure_iff.1 (integrable_eval_jacobiMeasure ha hb
    (C ((-2 : ℝ) ^ j * j.factorial) * jacobi (a - j) (b - j) j))).congr_fun
    (fun t ht => ?_) measurableSet_Ioo
  rw [iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi _ _ j ht]
  simp
  ring

/-- One integration by parts: for $`-1 < \alpha`, $`-1 < \beta` and $`j < n`, moving one derivative
from the $`(j + 1)`-st derivative of $`(1 - t)^{n + \alpha} \cdot (1 + t)^{n + \beta}` onto a
polynomial {lean}`q` changes the sign of the integral over $`(-1, 1)`; the boundary terms vanish. -/
private theorem integral_eval_mul_iteratedDeriv_succ_jacobiWeight {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {j n : ℕ} (hj : j < n) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * iteratedDeriv (j + 1)
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x =
      -∫ x in (-1 : ℝ)..1, (derivative q).eval x * iteratedDeriv j
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x := by
  obtain ⟨g, hgc, hg₁, hg₂, hg⟩ := exists_continuousOn_iteratedDeriv_jacobiWeight hα hβ hj
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hIoo : Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1) = Ioo (-1) 1 := by
    rw [min_eq_left hle, max_eq_right hle]
  have hIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le hle
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hgd : ∀ x ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt g
      (iteratedDeriv (j + 1)
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) x := by
    intro x hx
    rw [hIoo] at hx
    have h := (hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow
      ((n : ℝ) + α) ((n : ℝ) + β) j hx).differentiableAt.hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact h.congr_of_eventuallyEq (hg.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => q.eval x) (v := g) (u' := fun x => (derivative q).eval x)
    (v' := iteratedDeriv (j + 1)
      (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)))
    q.continuous.continuousOn (hIcc ▸ hgc) (fun x _ => Polynomial.hasDerivAt q x) hgd
    ((derivative q).continuous.intervalIntegrable _ _)
    (intervalIntegrable_iteratedDeriv_one_sub_rpow_mul_one_add_rpow
      (by push_cast; linarith) (by push_cast; linarith))
  -- integrate by parts; the boundary terms vanish
  rw [hibp]
  simp only [hg₁, hg₂, mul_zero, sub_zero, zero_sub, neg_inj]
  -- on the open interval `g` is the `j`-th derivative
  rw [intervalIntegral_neg_one_one_eq_setIntegral_Ioo,
    intervalIntegral_neg_one_one_eq_setIntegral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp only [hg hx]

/-- Integrating by parts $`k \le n` times moves {lean}`k` derivatives from the {lean}`n`-th
derivative of $`(1 - t)^{n + \alpha} \cdot (1 + t)^{n + \beta}` onto a polynomial {lean}`q`, with
sign $`(-1)^k`. -/
private theorem integral_eval_mul_iteratedDeriv_jacobiWeight_eq {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {k n : ℕ} (hk : k ≤ n) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * iteratedDeriv n
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x =
      (-1) ^ k * ∫ x in (-1 : ℝ)..1, (derivative^[k] q).eval x * iteratedDeriv (n - k)
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : n - (k + 1) < n := by omega
    have hn : n - k = n - (k + 1) + 1 := by omega
    rw [ih (Nat.le_of_succ_le hk), hn,
      integral_eval_mul_iteratedDeriv_succ_jacobiWeight hα hβ hlt,
      Function.iterate_succ_apply', pow_succ]
    ring

/-- By the Rodrigues formula and {lean}`n` integrations by parts, the integral of
$`q P_n^{(\alpha,\beta)}` against the Jacobi measure is $`1 / (2^n n!)` times the integral over
$`(-1, 1)` of the {lean}`n`-th derivative of {lean}`q` against
$`(1 - x)^{n + \alpha} \cdot (1 + x)^{n + \beta}`. -/
private theorem integral_eval_mul_jacobi_jacobiMeasure_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (q : ℝ[X]) :
    ∫ x, q.eval x * (jacobi α β n).eval x ∂jacobiMeasure α β =
      ((2 : ℝ) ^ n * n.factorial)⁻¹ * ∫ x in Ioo (-1 : ℝ) 1, (derivative^[n] q).eval x *
        ((1 - x) ^ ((n : ℝ) + α) * (1 + x) ^ ((n : ℝ) + β)) := by
  have h : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ((1 - x) ^ α * (1 + x) ^ β) • (q.eval x * (jacobi α β n).eval x) =
        (-1) ^ n / (2 ^ n * n.factorial) * (q.eval x * iteratedDeriv n
          (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) := by
    intro x hx
    have h₃ : (1 - x) ^ α ≠ 0 := (rpow_pos_of_pos (by linarith [hx.2]) α).ne'
    have h₄ : (1 + x) ^ β ≠ 0 := (rpow_pos_of_pos (by linarith [hx.1]) β).ne'
    rw [jacobi_rodrigues α β n hx.1 hx.2, rpow_neg (by linarith [hx.2]),
      rpow_neg (by linarith [hx.1]), smul_eq_mul]
    field_simp
  rw [integral_jacobiMeasure, setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul,
    ← intervalIntegral_neg_one_one_eq_setIntegral_Ioo,
    integral_eval_mul_iteratedDeriv_jacobiWeight_eq hα hβ le_rfl q,
    intervalIntegral_neg_one_one_eq_setIntegral_Ioo]
  simp only [Nat.sub_self, iteratedDeriv_zero]
  -- What remains is the scalar identity; the signs `(-1) ^ n` from the Rodrigues formula and
  -- from the `n` integrations by parts cancel.
  field_simp
  simp [pow_right_comm _ n 2]

/-- For $`-1 < \alpha` and $`-1 < \beta`, the Jacobi polynomial $`P_n^{(\alpha,\beta)}` is
orthogonal, with respect to the Jacobi measure, to every polynomial of degree
({name}`Polynomial.degree`) less than {lean}`n`. -/
theorem integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    ∫ x, q.eval x * (jacobi α β n).eval x ∂jacobiMeasure α β = 0 := by
  rw [integral_eval_mul_jacobi_jacobiMeasure_eq hα hβ, iterate_derivative_eq_zero_of_degree_lt hq]
  simp

/-- For $`-1 < \alpha`, $`-1 < \beta` and a real polynomial {lean}`q` of degree at most {lean}`n`,
the integral of $`q P_n^{(\alpha,\beta)}` against the Jacobi measure is
$`2^{n + \alpha + \beta + 1} B(n + \alpha + 1, n + \beta + 1)` times the coefficient of $`X^n` in
{lean}`q`. -/
theorem integral_eval_mul_jacobi_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∫ x, q.eval x * (jacobi α β n).eval x ∂jacobiMeasure α β =
      2 ^ ((n : ℝ) + α + β + 1) * beta ((n : ℝ) + α + 1) ((n : ℝ) + β + 1) * q.coeff n := by
  have hd : derivative^[n] q = C (n.factorial * q.coeff n) := by
    rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative q n).trans (by omega)),
      coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  rw [integral_eval_mul_jacobi_jacobiMeasure_eq hα hβ, hd]
  simp only [eval_C]
  -- Split the exponent as `n + (n + α + β + 1)` so that `rpow_add` and `rpow_natCast` turn
  -- `2 ^ (2n + α + β + 1)` from `integral_jacobiWeight` into `2 ^ n * 2 ^ (n + α + β + 1)`.
  rw [integral_const_mul, integral_jacobiWeight (by linarith) (by linarith),
    show (n : ℝ) + α + ((n : ℝ) + β) + 1 = n + ((n : ℝ) + α + β + 1) by ring,
    rpow_add two_pos, rpow_natCast]
  field_simp

/-- The *orthogonality relation* for the Jacobi polynomials (DLMF Table 18.3.1), off the diagonal:
for $`-1 < \alpha`, $`-1 < \beta` and $`m \ne n`, the polynomials $`P_m^{(\alpha,\beta)}` and
$`P_n^{(\alpha,\beta)}` are orthogonal with respect to the Jacobi measure. -/
theorem integral_jacobi_mul_jacobi_jacobiMeasure_of_ne {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (jacobi α β m).eval x * (jacobi α β n).eval x ∂jacobiMeasure α β = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ
      ((degree_jacobi_le α β m).trans_lt (by exact_mod_cast h))
  · simp_rw [mul_comm ((jacobi α β m).eval _)]
    exact integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ
      ((degree_jacobi_le α β n).trans_lt (by exact_mod_cast h))

/-! ### The norm sequence and the orthogonality relation -/

/-- The squared norm $`h_n` of the Jacobi polynomial $`P_n^{(\alpha,\beta)}` in
$`L^2(\operatorname{jacobiMeasure}(\alpha, \beta))` (DLMF Table 18.3.1). For $`n = 0` it is the
total mass $`2^{\alpha + \beta + 1} B(\alpha + 1, \beta + 1)` of the Jacobi measure, and for
$`n \ge 1` it is
$`\frac{2^{\alpha + \beta + 1}}{2n + \alpha + \beta + 1} \cdot \frac{\Gamma(n + \alpha + 1) \Gamma(n + \beta + 1)}{\Gamma(n + \alpha + \beta + 1) n!}`.
The case $`n = 0` is separate because at $`\alpha + \beta = -1`, which includes the Chebyshev weight
$`\alpha = \beta = -1/2`, the quotient formula reads $`0 / 0` there; for $`\alpha + \beta + 1 \ne 0`
the two agree ({forward}`Polynomial.jacobiNormSq_eq_div`). The sequence is positive for
$`-1 < \alpha` and $`-1 < \beta` ({forward}`Polynomial.jacobiNormSq_pos`). -/
noncomputable def jacobiNormSq (α β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 ^ (α + β + 1) * beta (α + 1) (β + 1)
  else
    2 ^ (α + β + 1) / (2 * n + α + β + 1) *
      (Gamma (n + α + 1) * Gamma (n + β + 1) / (Gamma (n + α + β + 1) * n.factorial))

/-- The norm $`h_0` is the total mass $`2^{\alpha + \beta + 1} B(\alpha + 1, \beta + 1)` of the
Jacobi measure. -/
@[simp]
theorem jacobiNormSq_zero (α β : ℝ) :
    jacobiNormSq α β 0 = 2 ^ (α + β + 1) * beta (α + 1) (β + 1) := by
  simp [jacobiNormSq]

/-- For $`n \ne 0` the norm $`h_n` is the classical quotient
$`\frac{2^{\alpha + \beta + 1}}{2n + \alpha + \beta + 1} \cdot \frac{\Gamma(n + \alpha + 1) \Gamma(n + \beta + 1)}{\Gamma(n + \alpha + \beta + 1) n!}`.
-/
theorem jacobiNormSq_of_ne_zero (α β : ℝ) {n : ℕ} (hn : n ≠ 0) :
    jacobiNormSq α β n = 2 ^ (α + β + 1) / (2 * n + α + β + 1) *
      (Gamma (n + α + 1) * Gamma (n + β + 1) / (Gamma (n + α + β + 1) * n.factorial)) := by
  simp [jacobiNormSq, hn]

/-- Away from the edge $`2n + \alpha + \beta + 1 = 0`, the norm $`h_n` is given by the classical
quotient
$`\frac{2^{\alpha + \beta + 1}}{2n + \alpha + \beta + 1} \cdot \frac{\Gamma(n + \alpha + 1) \Gamma(n + \beta + 1)}{\Gamma(n + \alpha + \beta + 1) n!}`
for every {lean}`n`, including $`n = 0`. -/
theorem jacobiNormSq_eq_div {α β : ℝ} {n : ℕ} (h : 2 * (n : ℝ) + α + β + 1 ≠ 0) :
    jacobiNormSq α β n = 2 ^ (α + β + 1) / (2 * n + α + β + 1) *
      (Gamma (n + α + 1) * Gamma (n + β + 1) / (Gamma (n + α + β + 1) * n.factorial)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      mul_one] at h ⊢
    -- Write the Beta denominator `Γ(α + 1 + (β + 1))` as `Γ((α + β + 1) + 1)` to unfold it with
    -- `Gamma_add_one`, which needs `α + β + 1 ≠ 0`.
    rw [jacobiNormSq_zero, beta, show α + 1 + (β + 1) = α + β + 1 + 1 by ring, Gamma_add_one h,
      div_mul_eq_div_div_swap]
    ring
  · exact jacobiNormSq_of_ne_zero α β hn

/-- The norm $`h_n` is symmetric in the two parameters. -/
theorem jacobiNormSq_swap (α β : ℝ) (n : ℕ) : jacobiNormSq β α n = jacobiNormSq α β n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [jacobiNormSq_zero, jacobiNormSq_zero, beta_comm, add_comm β α]
  · rw [jacobiNormSq_of_ne_zero _ _ hn, jacobiNormSq_of_ne_zero _ _ hn]
    ring_nf

/-- For $`-2 < \alpha + \beta`, the norm $`h_n` is
$`2^{\alpha + \beta + 1} B(n + \alpha + 1, n + \beta + 1) (n + \alpha + \beta + 1)_n / n!` for every
{lean}`n`, a single formula with no edge case. -/
theorem jacobiNormSq_eq_beta_mul_ascPochhammer {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    jacobiNormSq α β n = 2 ^ (α + β + 1) * beta ((n : ℝ) + α + 1) ((n : ℝ) + β + 1) *
      (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) / n.factorial := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hz : 0 < (n : ℝ) + α + β + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    linarith
  have hΓ := Gamma_add_natCast_eq_ascPochhammer_eval_mul
    (fun m : ℕ => by linarith [m.cast_nonneg (α := ℝ)] : ∀ m : ℕ, (n : ℝ) + α + β + 1 ≠ -m) n
  have hΓ₁ := Gamma_add_one (by linarith : (n : ℝ) + α + β + 1 + n ≠ 0)
  have := Gamma_pos_of_pos hz
  -- With `z = n + α + β + 1`: the Beta denominator `Γ(2n + α + β + 2)` is `Γ((z + n) + 1)`, which
  -- `hΓ₁` and then `hΓ` turn into `(z + n) (z)ₙ Γ(z)`; the factor `2n + α + β + 1` of the quotient
  -- is rewritten to the same `z + n` so that `field_simp` can cancel it.
  rw [jacobiNormSq_of_ne_zero α β hn, beta,
    show (n : ℝ) + α + 1 + ((n : ℝ) + β + 1) = (n : ℝ) + α + β + 1 + n + 1 by ring, hΓ₁, hΓ,
    show 2 * (n : ℝ) + α + β + 1 = (n : ℝ) + α + β + 1 + n by ring]
  have hP := ascPochhammer_pos n _ hz
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- *The Jacobi norms are positive*: $`0 < h_n` for $`-1 < \alpha`, $`-1 < \beta` and every
{lean}`n`, including the edge $`n = 0`, $`\alpha + \beta = -1`. -/
theorem jacobiNormSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiNormSq α β n := by
  rw [jacobiNormSq_eq_beta_mul_ascPochhammer (by linarith)]
  have hP : 0 < (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) := by
    rcases n with _ | n
    · simp
    · exact ascPochhammer_pos _ _ (by push_cast; linarith)
  have hB : 0 < beta ((n : ℝ) + α + 1) ((n : ℝ) + β + 1) := by
    have := n.cast_nonneg (α := ℝ)
    exact beta_pos (by linarith) (by linarith)
  positivity

/-- *The orthogonality relation of the Jacobi polynomials* (DLMF 18.2.1 with Table 18.3.1). For
$`-1 < \alpha` and $`-1 < \beta`,
$`\int P_m^{(\alpha,\beta)}(x) P_n^{(\alpha,\beta)}(x) (1 - x)^{\alpha} (1 + x)^{\beta} \, dx = \begin{cases} h_n & m = n \\ 0 & m \ne n \end{cases}`
over $`(-1, 1)`, where {forward_lean}`hₙ = Polynomial.jacobiNormSq α β n`. -/
theorem integral_jacobi_mul_jacobi_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m n : ℕ) :
    ∫ x, (jacobi α β m).eval x * (jacobi α β n).eval x ∂jacobiMeasure α β =
      if m = n then jacobiNormSq α β n else 0 := by
  split_ifs with hmn
  · subst hmn
    -- Split `2 ^ (m + α + β + 1)` as `2 ^ m * 2 ^ (α + β + 1)`, to cancel the `2 ^ m` in the
    -- leading coefficient of `Pₘ^{(α,β)}`.
    rw [integral_eval_mul_jacobi_jacobiMeasure hα hβ (natDegree_jacobi_le α β m),
      coeff_jacobi_self, Rat.smul_def, ← eval_eq_smeval,
      jacobiNormSq_eq_beta_mul_ascPochhammer (by linarith),
      show (m : ℝ) + α + β + 1 = m + (α + β + 1) by ring, rpow_add two_pos, rpow_natCast]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · exact integral_jacobi_mul_jacobi_jacobiMeasure_of_ne hα hβ hmn

/-- *The orthogonality relation of the Jacobi polynomials on $`(0, 1)`.* For $`-1 < \alpha` and
$`-1 < \beta`, in the variable $`t = (1 + x) / 2`,
$`\int P_m^{(\alpha,\beta)}(2t - 1) P_n^{(\alpha,\beta)}(2t - 1) (1 - t)^{\alpha} t^{\beta} \, dt = \begin{cases} h_n / 2^{\alpha + \beta + 1} & m = n \\ 0 & m \ne n \end{cases}`
over $`(0, 1)`, where {forward_lean}`hₙ = Polynomial.jacobiNormSq α β n`. -/
theorem integral_jacobi_mul_jacobi_two_mul_sub_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ α * t ^ β *
        ((jacobi α β m).eval (2 * t - 1) * (jacobi α β n).eval (2 * t - 1)) =
      if m = n then jacobiNormSq α β n / 2 ^ (α + β + 1) else 0 := by
  set f : ℝ → ℝ := fun x =>
    ((1 - x) ^ α * (1 + x) ^ β) • ((jacobi α β m).eval x * (jacobi α β n).eval x) with hf
  have h₁ : ∫ x in (-1 : ℝ)..1, f x = if m = n then jacobiNormSq α β n else 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      ← integral_jacobiMeasure]
    exact integral_jacobi_mul_jacobi_jacobiMeasure hα hβ m n
  have h₂ : ∫ t in (0 : ℝ)..1, f (2 * t - 1) = 2⁻¹ * ∫ x in (-1 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_comp_two_mul_sub_one f, smul_eq_mul,
      inv_mul_cancel_left₀ two_ne_zero]
  have h₃ : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) ^ α * t ^ β *
      ((jacobi α β m).eval (2 * t - 1) * (jacobi α β n).eval (2 * t - 1)) =
        (2 ^ (α + β))⁻¹ * f (2 * t - 1) := by
    intro t _
    rw [hf]
    simp only [smul_eq_mul]
    rw [jacobiWeight_two_mul_sub_one α β t]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo h₃, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, h₂, h₁]
  split_ifs
  · rw [rpow_add_one two_ne_zero]
    field_simp
  · simp only [mul_zero]

/-- For a natural number $`\beta = d` and $`\alpha + 1` not a nonpositive integer, the norm $`h_n`
is
$`\frac{2^{\alpha + d + 1}}{2n + \alpha + d + 1} \cdot \frac{(n + d)! (\alpha + 1)_n}{(\alpha + 1)_{n+d} n!}`.
-/
theorem jacobiNormSq_natCast_right {α : ℝ} (hα : ∀ m : ℕ, α + 1 ≠ -m) (d n : ℕ) :
    jacobiNormSq α d n = 2 ^ (α + d + 1) / (2 * n + α + d + 1) *
      (((n + d).factorial * (ascPochhammer ℝ n).eval (α + 1)) /
        ((ascPochhammer ℝ (n + d)).eval (α + 1) * n.factorial)) := by
  have h0 : 2 * (n : ℝ) + α + d + 1 ≠ 0 := fun h =>
    hα (2 * n + d) (by push_cast; linarith)
  have hΓ := Gamma_ne_zero hα
  have h₁ : Gamma ((n : ℝ) + α + 1) = (ascPochhammer ℝ n).eval (α + 1) * Gamma (α + 1) := by
    rw [← Gamma_add_natCast_eq_ascPochhammer_eval_mul hα]
    ring_nf
  have h₂ : Gamma ((n : ℝ) + α + d + 1) =
      (ascPochhammer ℝ (n + d)).eval (α + 1) * Gamma (α + 1) := by
    rw [← Gamma_add_natCast_eq_ascPochhammer_eval_mul hα]
    push_cast
    ring_nf
  have h₃ : Gamma ((n : ℝ) + d + 1) = (n + d).factorial := by
    simpa only [Nat.cast_add] using Gamma_nat_eq_factorial (n + d)
  have hP := TauCeti.ascPochhammer_eval_ne_zero hα (n + d)
  rw [jacobiNormSq_eq_div h0, h₁, h₂, h₃]
  field_simp

/-- *The norms for the raised parameters.* For $`2n + \alpha + \beta + 3 \ne 0`, the norm of
$`P_n^{(\alpha+1,\beta+1)}` and the norm of $`P_{n+1}^{(\alpha,\beta)}` are related by
$`(n + \alpha + \beta + 2) h_n^{(\alpha+1,\beta+1)} = 4 (n + 1) h_{n+1}^{(\alpha,\beta)}`, the
factor $`(n + \alpha + \beta + 2) / 2` being the one in the derivative relation
$`(P_{n+1}^{(\alpha,\beta)})' = ((n + \alpha + \beta + 2) / 2) P_n^{(\alpha+1,\beta+1)}`. At
$`n + \alpha + \beta + 2 = 0` both sides are $`0`. For $`2n + \alpha + \beta + 3 = 0` the identity
fails: at $`\alpha = \beta = -3/2` and $`n = 0` the left side is $`-\pi` and the right side is the
junk value $`0`. -/
theorem mul_jacobiNormSq_add_one_add_one {α β : ℝ} {n : ℕ} (h : 2 * (n : ℝ) + α + β + 3 ≠ 0) :
    ((n : ℝ) + α + β + 2) * jacobiNormSq (α + 1) (β + 1) n =
      4 * ((n : ℝ) + 1) * jacobiNormSq α β (n + 1) := by
  rw [jacobiNormSq_eq_div (by convert h using 1; ring),
    jacobiNormSq_eq_div (by push_cast; convert h using 1; ring)]
  push_cast
  -- Bring the Gamma arguments of the two sides to a common form; the only remaining difference
  -- is `Γ(n + α + β + 3) = (n + α + β + 2) Γ(n + α + β + 2)`.
  rw [show (n : ℝ) + (α + 1) + 1 = n + 1 + α + 1 by ring,
    show (n : ℝ) + (β + 1) + 1 = n + 1 + β + 1 by ring,
    show (n : ℝ) + (α + 1) + (β + 1) + 1 = n + α + β + 2 + 1 by ring,
    show (n : ℝ) + 1 + α + β + 1 = n + α + β + 2 by ring,
    show α + 1 + (β + 1) + 1 = α + β + 1 + 2 by ring, rpow_add two_pos, Nat.factorial_succ]
  rcases eq_or_ne ((n : ℝ) + α + β + 2) 0 with h0 | h0
  · simp [h0]
  rw [Gamma_add_one h0]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  norm_num
  ring

end Polynomial
