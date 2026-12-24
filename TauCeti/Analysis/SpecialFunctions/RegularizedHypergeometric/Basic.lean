/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularized hypergeometric functions $`{}_pF_q` and $`{}_0F_1`

Mathlib defines the regularized hypergeometric function {forward_lean}`Complex.regularizedHGFun a b`
as the sum of its power series. This file records that series as a {name}`HasSum` statement,
develops general convergence, differentiation, coefficient recurrences, and terminating-polynomial
properties of {forward_lean (ns := Complex)}`regularizedHGFun a b`, and establishes the theory of
the function $`{}_0F_1(; b; z) = \sum z^n / (n! \Gamma(b + n))` ($`a = 0`, $`b = \{b\}`) underlying
the Bessel and Airy functions. (The regularized Gauss hypergeometric function
{name}`Complex.regularizedGaussHGFun` is developed in
{module -checked}`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss`, and the joint
analyticity of {forward_lean (ns := Complex)}`regularizedHGFun` in its parameters and argument,
including that of $`{}_0F_1(; b; z)` in $`(b, z)`, in
{module -checked}`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic`.)

For every complex $`b`, Mathlib provides the contiguous relation
$`{}_0F_1(; b; z) = b\, {}_0F_1(; b + 1; z) + z\, {}_0F_1(; b + 2; z)`. For every pair of complex
parameters $`a`, $`b`, the product $`{}_0F_1(; a; z)\, {}_0F_1(; b; z)` expands as an everywhere
convergent power series with coefficients $`(a + b + n - 1)_n / (n! \Gamma(a + n) \Gamma(b + n))`,
valid without pole exclusions on $`a` or $`b`. For real $`b` and real $`y` the value is real, given
by the real series $`\sum y^n / (n! \Gamma(b + n))`; it has derivative $`{}_0F_1(; b + 1; y)` in
$`y`. Conjugating all the parameters and the argument conjugates the value of
{forward_lean (ns := Complex)}`regularizedHGFun a b`, so for real $`b` the function
$`{}_0F_1(; b; \cdot)` commutes with complex conjugation. For $`y \ge 0` all terms after the first
are nonnegative when $`b > -1`, so $`{}_0F_1(; b; y) \ge 1 / \Gamma(b)`, which is positive when
$`b > 0`. For general parameter multisets, an upper parameter $`-n` makes every coefficient of index
greater than $`n` vanish, so the series terminates and the function is a polynomial of degree at
most $`n`, with no condition on the lower parameters.

## Main results

* {forward}`Complex.add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one` — the coefficient
  recurrence $`(n + 1) \prod (b_j + n) c_{n+1} = \prod (a_i + n) c_n`, valid for all parameters.
* {forward}`Complex.mul_regularizedHGFunCoeff_cons_left` — the coefficient relation
  $`(n + a_0) c_n(a_0, \mathbf{a}; \mathbf{b}) = a_0 c_n(a_0 + 1, \mathbf{a}; \mathbf{b})` for an
  upper parameter, for all parameters.
* {forward}`Complex.regularizedHGFunCoeff_shift_bottom`,
  {forward}`Complex.regularizedHGFunCoeff_succ_shift_top`,
  {forward}`Complex.hasSum_regularizedHGFunCoeff_shift_bottom`,
  {forward}`Complex.hasSum_regularizedHGFunCoeff_shift_top` — the two shift relations of the
  regularized hypergeometric series, raising a lower and an upper parameter, for the coefficients
  (all parameters) and for the sums (wherever the series on the right converge).
* {forward}`Complex.hasSum_regularizedHGFun_of_mem_eball`,
  {forward}`Complex.summable_norm_regularizedHGFun_of_mem_eball` — {name}`HasSum` and absolute
  convergence on the formal convergence ball of
  {forward_lean (ns := Complex)}`regularizedHGFunSeries`.
* {forward}`Complex.hasSum_regularizedHGFun`,
  {forward}`Complex.tendsto_sum_range_ceil_regularizedHGFunCoeff` — the power series of
  {forward_lean (ns := Complex)}`regularizedHGFun a b` converges to it everywhere when
  {forward_lean (ns := Complex)}`(a : Multiset ℂ).card ≤ (b : Multiset ℂ).card` (and along
  ceiling-truncated partial sums), absolutely by {forward}`Complex.summable_norm_regularizedHGFun`.
* {forward}`Complex.differentiable_regularizedHGFun_of_card_le` —
  {forward_lean (ns := Complex)}`regularizedHGFun a b` is entire when
  {forward_lean (ns := Complex)}`(a : Multiset ℂ).card ≤ (b : Multiset ℂ).card`, and
  {forward}`Complex.hasSum_deriv_regularizedHGFun` expresses its derivative as the termwise
  differentiated series.
* {forward}`Complex.hasDerivAt_regularizedHGFun_zero_singleton` — the derivative of
  $`{}_0F_1(; b; z)` is $`{}_0F_1(; b + 1; z)`, the $`a = 0`, $`b = \{b\}` case of Mathlib's
  {name}`Complex.hasDerivAt_regularizedHGFun`.
* {forward}`Complex.regularizedHGFun_zero_singleton_mul_sub_mul` — the product identity
  $`\mathbf{F}(\nu + 1; x) \mathbf{F}(-\nu; x) - x \mathbf{F}(\nu + 2; x) \mathbf{F}(1 - \nu; x) = -\sin(\pi\nu)/\pi`
  for the regularized $`{}_0F_1`.
* {forward}`Complex.hasDerivAt_regularizedHGFun_zero_singleton_mul_sq` — the derivative of
  $`z \mapsto {}_0F_1(; b; A z^2)` is $`2 A z\, {}_0F_1(; b + 1; A z^2)`.
* {forward}`Complex.regularizedHGFun_zero_singleton_inv_mul_sq_ode` — the equation
  $`x f'' + (2c - 1) f' - x f = 0` for $`f(x) = \mathbf{F}(c, x^2/4)`, the regularized $`{}_0F_1`.
* {forward}`Complex.regularizedHGFun_of_zero_mem` — when $`0 \in a`,
  {forward_lean (ns := Complex)}`regularizedHGFun a b` is constant and equals
  {forward_lean (ns := Complex)}`((b : Multiset ℂ).map Gamma).prod⁻¹`.
* {forward}`Complex.regularizedHGFunCoeff_cons_left` — adding an upper parameter $`a_0` multiplies
  the $`n`-th coefficient by $`(a_0)_n`.
* {forward}`Complex.regularizedHGFunCoeff_cons_cons` — adding an upper parameter $`a_0` and a lower
  parameter $`b_0` multiplies the $`n`-th coefficient by $`(a_0)_n / \Gamma(b_0 + n)`.
* {forward}`Complex.regularizedHGFunCoeff_map_univ`,
  {forward}`Complex.differentiable_regularizedHGFunCoeff_map_univ_mul_pow` — for parameter vectors
  $`\alpha : \operatorname{Fin}(p) \to \mathbb{C}` and
  $`\beta : \operatorname{Fin}(q) \to \mathbb{C}`, the coefficients as finite products, and each
  term of the series is entire in $`(\alpha, \beta, z)`.
* {forward}`Complex.regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add` — for $`k \le n`, the $`k`-th
  coefficient with the lower $`\Gamma`-factors taken at $`x + n`,
  $`(\mathbf{A})_k (\mathbf{B} + k)_{n-k}/(k! \Gamma(\mathbf{B} + n))`, for all parameters.
* {forward}`Complex.hasSum_regularizedHGFun_of_card_eq_add_one`,
  {forward}`Complex.summable_norm_regularizedHGFun_of_card_eq_add_one` — unit-disk {name}`HasSum`
  and absolute convergence when
  {forward_lean (ns := Complex)}`(a : Multiset ℂ).card = (b : Multiset ℂ).card + 1`;
  {forward}`Complex.hasSum_regularizedHGFun_of_card_le_add_one` combines both cases on the unit
  disk, and {forward}`Complex.radius_regularizedHGFunSeries_ge_one_of_card_le_add_one` bounds the
  radius below by $`1` ({forward}`Complex.enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one`
  for points of the disk).
* {forward}`Complex.regularizedHGFun_singleton_zero` — the binomial series
  $`{}_1F_0(a; ; z) = (1 - z)^{-a}` on the unit disk.
* {forward}`Complex.regularizedHGFunCoeff_one_left` — the coefficients
  $`1 / \prod_i \Gamma(b_i + n)` of $`{}_1F_q(1; b; z) / \prod_i \Gamma(b_i)`, with the cases
  {forward}`Complex.regularizedHGFunCoeff_one_singleton` (the Kummer function
  $`\mathbf{M}(1, b, z) = \sum z^n / \Gamma(b + n)`) and
  {forward}`Complex.regularizedHGFunCoeff_one_pair`.
* {forward}`Complex.hasSum_regularizedHGFun_one_pair` — the series
  $`\sum_k (-1)^k (z/2)^{2k} / (\Gamma(k + b_1) \Gamma(k + b_2))` of
  $`\mathbf{F}_{12}(b_1, b_2; -z^2/4)`.
* {forward}`Complex.hasSum_prod_Gamma_mul_regularizedHGFun_one_left` — at regular lower parameters,
  $`\left(\prod_j \Gamma(b_j)\right) \mathbf{F}(1; \mathbf{b}; z) = \sum_n z^n / \prod_j (b_j)_n`.
* {forward}`Complex.regularizedHGFunCoeff_map_ofReal`, {forward}`Complex.regularizedHGFun_ofReal_im`
  — at real parameters the coefficients are real, and so is the function at real arguments.
* {forward}`Complex.sum_regularizedHGFunCoeff_zero_singleton_mul` and
  {forward}`Complex.hasSum_regularizedHGFun_zero_singleton_mul` — the Cauchy product series of
  $`{}_0F_1(; a; z)\, {}_0F_1(; b; z)`, absolutely convergent by
  {forward}`Complex.summable_norm_regularizedHGFun_zero_singleton_mul`.
* {forward}`Complex.hasSum_cpow_mul_regularizedHGFun_zero_singleton` — the series
  $`\sum_j c^j w^{2 j + \nu} / (j! \Gamma(j + \nu + 1))` of $`w^{\nu}\, {}_0F_1(; \nu + 1; c w^2)`,
  the common power series of the Bessel functions $`J_{\nu}` and $`I_{\nu}`.
* {forward}`Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re` — the real series of
  $`{}_0F_1` at real arguments, with Cauchy product
  {forward}`Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re_mul`.
* {forward}`Complex.regularizedHGFunCoeff_map_conj`, {forward}`Complex.regularizedHGFun_map_conj` —
  conjugating all the parameters and the argument conjugates the coefficients and the function; the
  case {forward}`Complex.regularizedHGFun_zero_singleton_conj` is
  $`{}_0F_1(; \operatorname{conj} b; \operatorname{conj} z) = \operatorname{conj}\, {}_0F_1(; b; z)`,
  and {forward}`Complex.regularizedHGFun_zero_ofReal_singleton_conj` covers real $`b`.
* {forward}`Complex.inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re`,
  {forward}`Complex.regularizedHGFun_zero_singleton_ofReal_re_pos` — for $`y \ge 0`,
  $`{}_0F_1(; b; y) \ge 1 / \Gamma(b)` when $`b > -1`, and $`{}_0F_1(; b; y) > 0` when $`b > 0`.
* {forward}`Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re` — the derivative in $`y`.
* {forward}`Complex.hasSum_regularizedHGFun_of_neg_natCast_mem`,
  {forward}`Complex.regularizedHGFun_eq_sum_range_of_neg_natCast_mem`,
  {forward}`Complex.exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem` — if an upper parameter
  is a nonpositive integer $`-n`, the series terminates, converges at every $`z`, and is a
  polynomial of degree at most $`n`.
* {forward}`Complex.prod_map_Gamma_mul_regularizedHGFun_neg_natCast_cons` — off the poles of the
  lower parameters,
  $`\Gamma(b_1) \cdots \Gamma(b_q) \cdot \operatorname{regularizedHGFun}(\{-m\} + a, b, z)` is the
  terminating sum $`\sum_{k \le m} (-m)_k (a)_k/((b)_k k!) z^k`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology ENNReal

namespace Complex

/-- The coefficients of $`{}_0F_1(; b; z)` are $`1 / (n! \Gamma(b + n))`. -/
@[simp]
theorem regularizedHGFunCoeff_zero_singleton (b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff 0 {b} n = (n ! * Gamma (b + n))⁻¹ := by
  simp [regularizedHGFunCoeff]

/-- At zero argument and a real parameter, the real part of $`{}_0F_1(; b; 0)` is $`1 / \Gamma(b)`,
including the poles of $`\Gamma`, where its inverse vanishes. -/
theorem regularizedHGFun_zero_singleton_ofReal_zero_re (b : ℝ) :
    (regularizedHGFun 0 {(b : ℂ)} 0).re = (Real.Gamma b)⁻¹ := by
  have h : regularizedHGFun 0 {(b : ℂ)} 0 = (((Real.Gamma b)⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv, ← Gamma_ofReal]
    simp
  rw [h, ofReal_re]

/-- The recurrence $`(n + 1) \prod (b_j + n) c_{n+1} = \prod (a_i + n) c_n` of the coefficients
$`c_n = (a)_n / (n! \prod \Gamma(b_j + n))` of {lean}`regularizedHGFun a b`, for all parameters: the
denominator-cleared form of Mathlib's recurrence {name}`regularizedHGFunCoeff_add_one`. Away from
the poles it is that recurrence; at a pole $`-n \in b` both sides vanish, so it reduces to $`0 = 0`
and no longer determines $`c_{n+1}`. -/
theorem add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one (a b : Multiset ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (b.map (· + (n : ℂ))).prod * regularizedHGFunCoeff a b (n + 1) =
      (a.map (· + (n : ℂ))).prod * regularizedHGFunCoeff a b n := by
  by_cases! hb : ∀ k ∈ b, k ≠ -n
  · have hP : (b.map (· + (n : ℂ))).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨k, hk, h0⟩ := Multiset.mem_map.1 h
      exact hb k hk (eq_neg_of_add_eq_zero_left h0)
    rw [regularizedHGFunCoeff_add_one hb]
    field_simp [Nat.cast_add_one_ne_zero n]
  · -- At a pole `-n ∈ b`, both `∏ (bⱼ + n)` and `cₙ` vanish.
    obtain ⟨k, hk, rfl⟩ := hb
    have hP : (b.map (· + (n : ℂ))).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨-n, hk, neg_add_cancel _⟩)
    rw [hP, regularizedHGFunCoeff_eq_zero_right a b n 0 (by simpa using hk)]
    ring

/-- {lean}`regularizedHGFun a b z` is the sum {lean}`∑' n, regularizedHGFunCoeff a b n * z ^ n` of
the regularized hypergeometric series, which is $`0` where the series does not converge. -/
theorem regularizedHGFun_eq_tsum (a b : Multiset ℂ) (z : ℂ) :
    regularizedHGFun a b z = ∑' n, regularizedHGFunCoeff a b n * z ^ n := by
  simp [regularizedHGFun, regularizedHGFunSeries, FormalMultilinearSeries.sum, mul_comm]

/-- If $`0` is an upper parameter, all positive-degree terms of the regularized hypergeometric
series vanish, so {lean}`regularizedHGFun a b z = (b.map Gamma).prod⁻¹`. -/
theorem regularizedHGFun_of_zero_mem {a b : Multiset ℂ} (h : (0 : ℂ) ∈ a) (z : ℂ) :
    regularizedHGFun a b z = (b.map Gamma).prod⁻¹ := by
  rw [regularizedHGFun_eq_tsum, tsum_eq_single 0]
  · simp [regularizedHGFunCoeff]
  · intro n hn
    simp [regularizedHGFunCoeff_eq_zero_left a b n 0 (by simpa using h) (Nat.pos_of_ne_zero hn)]

/-- Inside the convergence ball of {lean}`regularizedHGFunSeries a b`, the regularized
hypergeometric series converges absolutely. -/
theorem summable_norm_regularizedHGFun_of_mem_eball {a b : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ := by
  simpa [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
    (regularizedHGFunSeries a b).summable_norm_apply hz

/-- Inside the convergence ball of {lean}`regularizedHGFunSeries a b`, the regularized
hypergeometric series converges to {lean}`regularizedHGFun a b z`. -/
theorem hasSum_regularizedHGFun_of_mem_eball {a b : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  rw [regularizedHGFun_eq_tsum]
  exact (summable_norm_regularizedHGFun_of_mem_eball hz).of_norm.hasSum

/-- When there are at most as many upper as lower parameters, the regularized hypergeometric
series converges to {lean}`regularizedHGFun a b z` at every {lean}`z`. -/
theorem hasSum_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- Partial sums of {forward_lean}`regularizedHGFunCoeff a b k * z ^ k` up to
$`\lceil N + x\rceil_+` converge to {lean}`regularizedHGFun a b z` as $`N \to \infty` when
{lean}`a.card ≤ b.card`. -/
theorem tendsto_sum_range_ceil_regularizedHGFunCoeff {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (z : ℂ) (x : ℝ) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range ⌈(N : ℝ) + x⌉₊,
        regularizedHGFunCoeff a b k * z ^ k)
      atTop (𝓝 (regularizedHGFun a b z)) :=
  (hasSum_regularizedHGFun h z).tendsto_sum_nat.comp
    (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- When there is one more upper than lower parameter, the regularized hypergeometric series
converges to {lean}`regularizedHGFun a b z` on the open unit disk $`\|z\| < 1`. -/
theorem hasSum_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one h) <| by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- When there is one more upper than lower parameter, the regularized hypergeometric series
converges absolutely on the open unit disk $`\|z\| < 1`. -/
theorem summable_norm_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ :=
  summable_norm_regularizedHGFun_of_mem_eball <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one h) <| by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- When there is at most one more upper than lower parameter, the regularized hypergeometric
series has radius of convergence at least $`1`. -/
theorem radius_regularizedHGFunSeries_ge_one_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) : 1 ≤ (regularizedHGFunSeries a b).radius := by
  rcases h.lt_or_eq with h | h
  · simp [radius_regularizedHGFunSeries_eq_top (Nat.lt_succ_iff.mp h)]
  · exact radius_regularizedHGFunSeries_ge_one h

/-- When there is at most one more upper than lower parameter, every point of the open unit disk
lies inside the radius of convergence of the regularized hypergeometric series. -/
theorem enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z‖ₑ < (regularizedHGFunSeries a b).radius :=
  (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hz : ‖z‖ₑ < 1).trans_le
    (radius_regularizedHGFunSeries_ge_one_of_card_le_add_one h)

/-- When there is at most one more upper than lower parameter, the regularized hypergeometric
series converges to {lean}`regularizedHGFun a b z` on the open unit disk $`\|z\| < 1`. -/
theorem hasSum_regularizedHGFun_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  rcases h.lt_or_eq with h | h
  · exact hasSum_regularizedHGFun (Nat.lt_succ_iff.mp h) z
  · exact hasSum_regularizedHGFun_of_card_eq_add_one h hz

/-- Adding an upper parameter {lean}`a₀` multiplies the {lean}`n`-th coefficient of the regularized
hypergeometric series by $`(a_0)_n`, for all parameters. -/
theorem regularizedHGFunCoeff_cons_left (a₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) b n =
      regularizedHGFunCoeff a b n * (ascPochhammer ℂ n).eval a₀ := by
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- Adding an upper parameter {lean}`a₀` and a lower parameter {lean}`b₀` multiplies the
{lean}`n`-th coefficient of the regularized hypergeometric series by $`(a_0)_n / \Gamma(b_0 + n)`,
for all parameters. -/
theorem regularizedHGFunCoeff_cons_cons (a₀ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) n =
      regularizedHGFunCoeff a b n * (ascPochhammer ℂ n).eval a₀ / Gamma (b₀ + n) := by
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- The coefficients of the regularized hypergeometric series with parameter vectors {lean}`α` and
{lean}`β`, as finite products:
$`(\alpha_1)_n \cdots (\alpha_p)_n / (n! \Gamma(\beta_1 + n) \cdots \Gamma(\beta_q + n))`. -/
theorem regularizedHGFunCoeff_map_univ {p q : ℕ} (α : Fin p → ℂ) (β : Fin q → ℂ) (n : ℕ) :
    regularizedHGFunCoeff (Finset.univ.val.map α) (Finset.univ.val.map β) n =
      (∏ i, (ascPochhammer ℂ n).eval (α i)) * ((n ! : ℂ)⁻¹ * ∏ j, (Gamma (β j + n))⁻¹) := by
  simp only [regularizedHGFunCoeff, Multiset.map_map, Function.comp_def, Finset.prod_map_val,
    div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]

/-- Each term of the regularized hypergeometric series is entire in the parameter vectors and the
argument. -/
theorem differentiable_regularizedHGFunCoeff_map_univ_mul_pow {p q : ℕ} (n : ℕ) :
    Differentiable ℂ fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      regularizedHGFunCoeff (Finset.univ.val.map x.1) (Finset.univ.val.map x.2.1) n *
        x.2.2 ^ n := by
  simp only [regularizedHGFunCoeff_map_univ]
  have hΓ (j : Fin q) : Differentiable ℂ fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      (Gamma (x.2.1 j + n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  fun_prop

/-- For $`k \le n`, the {lean}`k`-th coefficient of the regularized hypergeometric series with the
lower $`\Gamma`-factors taken at $`x + n`:
$`(\mathbf{A})_k (\mathbf{B} + k)_{n-k}/(k! \Gamma(\mathbf{B} + n))`, by
$`1/\Gamma(x + k) = (x + k)_{n-k}/\Gamma(x + n)`, which holds for all $`x` with Mathlib's junk value
$`\Gamma = 0` at the poles. -/
theorem regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add (A B : Multiset ℂ) {k n : ℕ}
    (hkn : k ≤ n) :
    regularizedHGFunCoeff A B k = (A.map (ascPochhammer ℂ k).eval).prod *
      (B.map fun x : ℂ => (ascPochhammer ℂ (n - k)).eval (x + k)).prod * (k ! : ℂ)⁻¹ *
        ((B.map fun x : ℂ => Gamma (x + n)).prod)⁻¹ := by
  have h (x : ℂ) : (Gamma (x + k))⁻¹ =
      (ascPochhammer ℂ (n - k)).eval (x + k) * (Gamma (x + n))⁻¹ := by
    rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (x + k) (n - k), Nat.cast_sub hkn,
      add_add_sub_cancel]
  rw [regularizedHGFunCoeff, div_eq_mul_inv, mul_inv, ← Multiset.prod_map_inv]
  simp only [h, Multiset.prod_map_mul, Multiset.prod_map_inv]
  ring

/-- The coefficient relation for an upper parameter {lean}`a₀` of the regularized hypergeometric
series: $`(n + a_0) c_n(a_0, \mathbf{a}; \mathbf{b}) = a_0 c_n(a_0 + 1, \mathbf{a}; \mathbf{b})`,
both sides containing the Pochhammer symbol $`(a_0)_{n+1}`. -/
theorem mul_regularizedHGFunCoeff_cons_left (a₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    (n + a₀) * regularizedHGFunCoeff (a₀ ::ₘ a) b n =
      a₀ * regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) b n := by
  -- `(n + a₀) (a₀)ₙ = a₀ (a₀ + 1)ₙ`, both being `(a₀)ₙ₊₁`.
  have hpoch : (n + a₀) * (ascPochhammer ℂ n).eval a₀ = a₀ * (ascPochhammer ℂ n).eval (a₀ + 1) := by
    simpa only [mul_comm, add_comm] using (ascPochhammer_eval_succ n a₀).symm
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * hpoch

/-- The shift relation raising a lower parameter, for the coefficients of the regularized
hypergeometric series and all parameters: the {lean}`n`-th coefficient of
$`\mathbf{F}(a_1, \mathbf{a}; b_0, \mathbf{b}; \cdot)` is $`b_0 - a_1` times that of
$`\mathbf{F}(a_1, \mathbf{a}; b_0 + 1, \mathbf{b}; \cdot)` plus {lean}`a₁` times that of
$`\mathbf{F}(a_1 + 1, \mathbf{a}; b_0 + 1, \mathbf{b}; \cdot)`. -/
theorem regularizedHGFunCoeff_shift_bottom (a₁ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₁ ::ₘ a) (b₀ ::ₘ b) n =
      (b₀ - a₁) * regularizedHGFunCoeff (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) n +
        a₁ * regularizedHGFunCoeff ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) n := by
  have hap := ascPochhammer_eval_succ n a₁
  have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b₀ + n)
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, div_eq_mul_inv,
    mul_inv]
  rw [add_right_comm b₀ 1 (n : ℂ), hΓ]
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * (n ! : ℂ)⁻¹ *
    (Gamma (b₀ + n + 1))⁻¹ * (b.map (fun x => Gamma (x + n))).prod⁻¹ * (-hap)

/-- The shift relation raising an upper parameter, for the coefficients of the regularized
hypergeometric series and all parameters: the $`(n + 1)`-st coefficient of
$`\mathbf{F}(a_0, \mathbf{a}; b_0, \mathbf{b}; \cdot)` is that of
$`\mathbf{F}(a_0 + 1, \mathbf{a}; b_0, \mathbf{b}; \cdot)` minus {lean}`a.prod` times the
{lean}`n`-th coefficient of $`\mathbf{F}(a_0 + 1, \mathbf{a} + 1; b_0 + 1, \mathbf{b} + 1; \cdot)`.
The coefficients of index $`0` agree, since they do not depend on the upper parameters. -/
theorem regularizedHGFunCoeff_succ_shift_top (a₀ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) (n + 1) =
      regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) (n + 1) -
        a.prod * regularizedHGFunCoeff ((a₀ + 1) ::ₘ a.map (· + 1)) ((b₀ + 1) ::ₘ b.map (· + 1))
          n := by
  -- `(x)ₙ₊₁ = x (x + 1)ₙ` for every upper parameter, and the lower Gamma factors only re-index.
  have hsucc (x : ℂ) : (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
    simp [ascPochhammer_succ_left]
  have hA : (a.map (ascPochhammer ℂ (n + 1)).eval).prod =
      a.prod * (a.map fun x => (ascPochhammer ℂ n).eval (x + 1)).prod := by
    rw [Multiset.map_congr rfl fun x _ => hsucc x, Multiset.prod_map_mul, Multiset.map_id']
  have hB : (b.map fun x => Gamma (x + ((n + 1 : ℕ) : ℂ))).prod =
      ((b.map (· + 1)).map fun x => Gamma (x + n)).prod := by
    rw [Multiset.map_map]
    exact congrArg Multiset.prod <| Multiset.map_congr rfl fun x _ => by
      simp only [Function.comp_apply]; congr 1; push_cast; ring
  have hΓ : Gamma (b₀ + ((n + 1 : ℕ) : ℂ)) = Gamma (b₀ + 1 + n) := by
    congr 1; push_cast; ring
  have h₀ := hsucc a₀
  have h₁ := ascPochhammer_succ_eval n (a₀ + 1)
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
    Function.comp_def]
  rw [hA, hB, hΓ, h₀, h₁, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  simp only [Multiset.map_map, Function.comp_def]
  field_simp
  ring

/-- The shift relation raising a lower parameter, for sums of the regularized hypergeometric
series: wherever the two series on the right converge, so does the one on the left, to
$`(b_0 - a_1) s_1 + a_1 s_2`. -/
theorem hasSum_regularizedHGFunCoeff_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ} {z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => regularizedHGFunCoeff (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) n * z ^ n) s₁)
    (h₂ : HasSum (fun n => regularizedHGFunCoeff ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) n * z ^ n) s₂) :
    HasSum (fun n => regularizedHGFunCoeff (a₁ ::ₘ a) (b₀ ::ₘ b) n * z ^ n)
      ((b₀ - a₁) * s₁ + a₁ * s₂) := by
  convert (h₁.mul_left (b₀ - a₁)).add (h₂.mul_left a₁) using 1
  ext n
  rw [regularizedHGFunCoeff_shift_bottom]
  ring

/-- The shift relation raising an upper parameter, for sums of the regularized hypergeometric
series: wherever the two series on the right converge, so does the one on the left, to
{lean}`s₁ - z * a.prod * s₂`. -/
theorem hasSum_regularizedHGFunCoeff_shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ} {z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) n * z ^ n) s₁)
    (h₂ : HasSum (fun n => regularizedHGFunCoeff ((a₀ + 1) ::ₘ a.map (· + 1))
      ((b₀ + 1) ::ₘ b.map (· + 1)) n * z ^ n) s₂) :
    HasSum (fun n => regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) n * z ^ n)
      (s₁ - z * a.prod * s₂) := by
  rw [← hasSum_nat_add_iff' 1]
  have h₁' := (hasSum_nat_add_iff' 1).2 h₁
  convert h₁'.sub (h₂.mul_left (z * a.prod)) using 1
  · ext n
    rw [regularizedHGFunCoeff_succ_shift_top, pow_succ]
    ring
  · simp [regularizedHGFunCoeff, sub_right_comm]

/-- The binomial series: on the open unit disk, $`{}_1F_0(a; ; z) = (1 - z)^{-a}`, the principal
power. -/
theorem regularizedHGFun_singleton_zero (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun {a} 0 z = (1 - z) ^ (-a) := by
  rw [cpow_neg, inv_eq_one_div]
  refine (hasSum_regularizedHGFun_of_card_eq_add_one (by simp) hz).unique ?_
  convert TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hz using 2
  simp [regularizedHGFunCoeff, TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    div_eq_inv_mul]

/-- When there are at most as many upper as lower parameters, the regularized hypergeometric
series converges absolutely at every {lean}`z`. -/
theorem summable_norm_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ :=
  summable_norm_regularizedHGFun_of_mem_eball (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- When there are at most as many upper as lower parameters, {lean}`regularizedHGFun a b` is
entire. -/
@[fun_prop]
theorem differentiable_regularizedHGFun_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    Differentiable ℂ (regularizedHGFun a b) :=
  fun z => (analyticAt_regularizedHGFun_of_card_le h z).differentiableAt

/-- When there are at most as many upper as lower parameters, the derivative of
{lean}`regularizedHGFun a b` is the sum of its termwise differentiated power series. -/
theorem hasSum_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * regularizedHGFunCoeff a b (n + 1) * z ^ n)
      (deriv (regularizedHGFun a b) z) := by
  set R : ℝ := ‖z‖ + 1
  have hfun : regularizedHGFun a b = fun w => ∑' n, regularizedHGFunCoeff a b n * w ^ n :=
    funext fun w => (hasSum_regularizedHGFun h w).tsum_eq.symm
  have hd := hasSum_deriv_of_summable_norm (summable_norm_regularizedHGFun h (R : ℂ))
    (F := fun n w => regularizedHGFunCoeff a b n * w ^ n) (U := Metric.ball 0 R)
    (fun n => ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => ?_) (z := z) (by simp [R])
  · rw [hfun]
    convert (hasSum_nat_add_iff' 1).mpr hd using 1
    · ext n
      simp only [deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
      push_cast
      ring
    · simp
  · rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr

/-- The derivative of $`{}_0F_1(; b; z)` in {lean}`z` is $`{}_0F_1(; b + 1; z)`, for every complex
{lean}`b`.
-/
theorem hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := 0) (b := {b}) (z := z) (by simp)

open scoped Real in
/-- The product identity
$`\mathbf{F}(\nu + 1; x) \mathbf{F}(-\nu; x) - x \mathbf{F}(\nu + 2; x) \mathbf{F}(1 - \nu; x) = -\sin(\pi\nu)/\pi`
for the regularized $`\mathbf{F}(b; x) = {}_0F_1(; b; x)`, for all complex {lean}`ν` and {lean}`x`:
the left side is constant in {lean}`x`, with value $`\Gamma(\nu + 1)^{-1} \Gamma(-\nu)^{-1}` at
$`x = 0`.

Adapted from the source's Bessel Wronskian series lemma in the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/Bessel/Basic/WeberAndHankel.lean. -/
theorem regularizedHGFun_zero_singleton_mul_sub_mul (ν x : ℂ) :
    regularizedHGFun 0 {ν + 1} x * regularizedHGFun 0 {-ν} x -
      x * (regularizedHGFun 0 {ν + 2} x * regularizedHGFun 0 {1 - ν} x) = -(sin (π * ν) / π) := by
  have hd := hasDerivAt_regularizedHGFun_zero_singleton
  have hΦ (w : ℂ) : HasDerivAt (fun x => regularizedHGFun 0 {ν + 1} x *
      regularizedHGFun 0 {-ν} x - x * (regularizedHGFun 0 {ν + 2} x *
        regularizedHGFun 0 {1 - ν} x)) 0 w := by
    have h := ((hd (ν + 1) w).mul (hd (-ν) w)).sub
      ((hasDerivAt_id' w).mul ((hd (ν + 2) w).mul (hd (1 - ν) w)))
    have c₁ := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) w
    have c₂ := regularizedHGFun_zero_singleton_eq_mul_add_mul (-ν) w
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 2 + 1 = ν + 1 + 2 by ring,
      show -ν + 1 = 1 - ν by ring, show 1 - ν + 1 = -ν + 2 by ring] at h
    simp only [Pi.mul_apply] at h
    rw [show ν + 1 + 1 = ν + 2 by ring] at c₁
    rw [show -ν + 1 = 1 - ν by ring] at c₂
    refine h.congr_deriv ?_
    linear_combination regularizedHGFun 0 {ν + 2} w * c₂ + regularizedHGFun 0 {1 - ν} w * c₁
  have hconst := is_const_of_deriv_eq_zero (fun w => (hΦ w).differentiableAt)
    (fun w => (hΦ w).deriv) x 0
  beta_reduce at hconst
  rw [hconst]
  simp only [zero_mul, sub_zero, regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  simpa [sub_add_eq_sub_sub, mul_add, sin_add_pi, neg_div] using
    inv_Gamma_mul_inv_Gamma_one_sub (ν + 1)

/-- For all complex {lean}`c`, {lean}`ν` and {lean}`w`, the product
$`w^{\nu}\, {}_0F_1(; \nu + 1; c w^2)` is the sum of the series
$`\sum_j c^j w^{2 j + \nu} / (j! \Gamma(j + \nu + 1))`, with the principal complex power, including
at $`w = 0` and at the nonpositive integer poles of $`\Gamma(j + \nu + 1)`. At $`w = z / 2` this is
the power series of the Bessel function $`J_{\nu}(z)` for $`c = -1` and of the modified Bessel
function $`I_{\nu}(z)` for $`c = 1`. -/
theorem hasSum_cpow_mul_regularizedHGFun_zero_singleton (c ν w : ℂ) :
    HasSum (fun j : ℕ => c ^ j * w ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)))
      (w ^ ν * regularizedHGFun 0 {ν + 1} (c * w ^ 2)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (0 : ℂ) ^ ν * regularizedHGFun 0 {ν + 1} (c * 0 ^ 2) = if ν = 0 then 1 else 0 := by
      split_ifs with h <;> simp [h, regularizedHGFunCoeff]
    rw [h0]
    split_ifs with hν
    · subst hν
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have hj0 : 2 * (j : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hj.ne')
        simp [hj.ne', zero_cpow hj0]
    · convert hasSum_zero with j
      by_cases h : 2 * (j : ℂ) + ν = 0
      · have hj0 : j ≠ 0 := by
          rintro rfl
          exact hν (by simpa using h)
        have hj : (j : ℂ) + ν + 1 = -((j - 1 : ℕ) : ℂ) := by
          have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have h2 : ((j - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by simp [Nat.cast_sub h1]
          rw [h2]
          linear_combination h
        simp [hj, Gamma_neg_nat_eq_zero]
      · simp [zero_cpow h]
  · have hcast (j : ℕ) : 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) := by
      push_cast
      ring
    have hadd (j : ℕ) : (j : ℂ) + ν + 1 = ν + 1 + j := by ring
    convert (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) (c * w ^ 2)).mul_left
      (w ^ ν) using 2 with j
    rw [regularizedHGFunCoeff_zero_singleton, hcast, cpow_add _ _ hw, cpow_natCast, mul_pow,
      ← pow_mul, hadd]
    ring

/-- The coefficients of $`{}_1F_q(1; b; z) / \prod_i \Gamma(b_i)` are
$`1 / \prod_i \Gamma(b_i + n)`: the rising factorial $`(1)_n = n!` of the upper parameter $`1`
cancels the $`n!` of the series. -/
theorem regularizedHGFunCoeff_one_left (b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} b n = ((b.map (Gamma <| · + n)).prod)⁻¹ := by
  simpa [regularizedHGFunCoeff, ascPochhammer_eval_one] using
    div_mul_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) (b.map (Gamma <| · + n)).prod

/-- The derivative of $`z \mapsto {}_0F_1(; b; A z^2)` is $`2 A z\, {}_0F_1(; b + 1; A z^2)`, for
all complex {lean}`b` and {lean}`A`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (b A z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ regularizedHGFun 0 {b} (A * w ^ 2))
      (2 * A * z * regularizedHGFun 0 {b + 1} (A * z ^ 2)) z :=
  ((hasDerivAt_regularizedHGFun_zero_singleton b (A * z ^ 2)).comp z
    (((hasDerivAt_id z).pow 2).const_mul A)).congr_deriv (by simp only [id]; ring)

/-- The equation of $`{}_0F_1` in the variable $`x^2/4`: $`f(x) = \mathbf{F}(c, x^2/4)` satisfies
$`x f'' + (2c - 1) f' - x f = 0`. -/
theorem regularizedHGFun_zero_singleton_inv_mul_sq_ode (c x : ℂ) :
    x * deriv^[2] (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) x +
      (2 * c - 1) * deriv (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) x -
      x * regularizedHGFun 0 {c} (4⁻¹ * x ^ 2) = 0 := by
  have hd : deriv (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) =
      fun x => 2⁻¹ * x * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2) :=
    funext fun x => (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq c 4⁻¹ x).deriv.trans
      (by ring)
  have h1 : HasDerivAt (fun x => 2⁻¹ * x * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2))
      (2⁻¹ * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2) +
        2⁻¹ * x * (2 * 4⁻¹ * x * regularizedHGFun 0 {c + 1 + 1} (4⁻¹ * x ^ 2))) x :=
    (((hasDerivAt_id x).const_mul 2⁻¹).mul
      (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (c + 1) 4⁻¹ x)).congr_deriv
        (by simp only [id]; ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd, h1.deriv]
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul c (4⁻¹ * x ^ 2)
  rw [← (one_add_one_eq_two : (1 : ℂ) + 1 = 2), ← add_assoc] at h
  linear_combination (-x) * h

/-- The coefficients of the Kummer function $`\mathbf{M}(1, b, z) = {}_1F_1(1; b; z) / \Gamma(b)`
are $`1 / \Gamma(b + n)`. -/
@[simp]
theorem regularizedHGFunCoeff_one_singleton (b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} {b} n = (Gamma (b + n))⁻¹ := by
  simp [regularizedHGFunCoeff_one_left]

/-- The coefficients of
$`\mathbf{F}_{12}(b_1, b_2; z) = {}_1F_2(1; b_1, b_2; z) / (\Gamma(b_1) \Gamma(b_2))` are
$`1 / (\Gamma(b_1 + n) \Gamma(b_2 + n))`. -/
@[simp]
theorem regularizedHGFunCoeff_one_pair (b₁ b₂ : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} (b₁ ::ₘ {b₂}) n = (Gamma (b₁ + n))⁻¹ * (Gamma (b₂ + n))⁻¹ := by
  simp [regularizedHGFunCoeff_one_left, mul_comm]

/-- The series of
$`\mathbf{F}_{12}(b_1, b_2; -z^2/4) = {}_1F_2(1; b_1, b_2; -z^2/4) / (\Gamma(b_1) \Gamma(b_2))`:
$`\sum_k (-1)^k (z/2)^{2k} / (\Gamma(k + b_1) \Gamma(k + b_2))`, for all complex {lean}`b₁`,
{lean}`b₂` and {lean}`z`.

Adapted from the source's series lemma for the regularized $`{}_1F_2` with upper parameter $`1` in
the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/Struve/AngerWeber/IntegralAndSeries.lean. -/
theorem hasSum_regularizedHGFun_one_pair (b₁ b₂ z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k) / (Gamma (k + b₁) * Gamma (k + b₂)))
      (regularizedHGFun {1} {b₁, b₂} (-z ^ 2 / 4)) := by
  refine (hasSum_regularizedHGFun (by simp) (-z ^ 2 / 4)).congr_fun fun k => ?_
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  -- Writing the argument as `(-1) * (z/2)²` turns its `k`-th power into `(-1)ᵏ (z/2)^{2k}`.
  have harg : -z ^ 2 / 4 = -1 * (z / 2) ^ 2 := by ring
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, ascPochhammer_eval_one]
  rw [harg, mul_pow, ← pow_mul, add_comm b₁, add_comm b₂]
  field_simp

/-- At regular lower parameters, none a pole of $`\Gamma`, the series with upper parameter $`1` in
its unregularized form:
$`\left(\prod_j \Gamma(b_j)\right) \mathbf{F}(1; \mathbf{b}; z) = \sum_n z^n / \prod_j (b_j)_n`, for
every {lean}`z`, when there is at least one lower parameter. -/
theorem hasSum_prod_Gamma_mul_regularizedHGFun_one_left {b : Multiset ℂ} (hb : 1 ≤ b.card)
    (hreg : ∀ c ∈ b, ∀ m : ℕ, c ≠ -m) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (b.map fun c => (ascPochhammer ℂ n).eval c).prod)
      ((b.map Gamma).prod * regularizedHGFun {1} b z) := by
  have hΓ : (b.map Gamma).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h => by
      obtain ⟨c, hc, h0⟩ := Multiset.mem_map.1 h
      exact Gamma_ne_zero (hreg c hc) h0
  refine ((hasSum_regularizedHGFun (by simpa using hb) z).mul_left _).congr_fun fun n => ?_
  -- `Γ(bⱼ + n) = (bⱼ)ₙ Γ(bⱼ)` factor by factor
  have hp : (b.map (Gamma <| · + n)).prod =
      (b.map fun c => (ascPochhammer ℂ n).eval c).prod * (b.map Gamma).prod := by
    rw [← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun c hc =>
      Gamma_add_natCast_eq_ascPochhammer_eval_mul (hreg c hc) n)
  rw [regularizedHGFunCoeff_one_left, hp, mul_inv, div_eq_mul_inv]
  field_simp

/-- The complex-valued $`{}_0F_1` series at real parameters and arguments sums to its regularized
hypergeometric value. -/
theorem hasSum_ofReal_regularizedHGFun_zero_singleton (b y : ℝ) :
    HasSum (fun n : ℕ => ((y ^ n / (n ! * Real.Gamma (b + n)) : ℝ) : ℂ))
      (regularizedHGFun 0 {(b : ℂ)} y) := by
  convert hasSum_regularizedHGFun (a := 0) (b := {(b : ℂ)}) (by simp) (y : ℂ) with n
  push_cast [← Gamma_ofReal, regularizedHGFunCoeff_zero_singleton]
  ring

/-- At real parameters, the coefficients of the regularized hypergeometric series are real. -/
theorem regularizedHGFunCoeff_map_ofReal (a b : Multiset ℝ) (n : ℕ) :
    regularizedHGFunCoeff (a.map ofReal) (b.map ofReal) n =
      (((a.map (ascPochhammer ℝ n).eval).prod /
        (n ! * (b.map (Real.Gamma <| · + n)).prod) : ℝ) : ℂ) := by
  simp only [regularizedHGFunCoeff, Multiset.map_map, Function.comp_def, ofReal_div, ofReal_mul,
    ofReal_natCast]
  congr 2
  · rw [← ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    exact (ascPochhammer_eval_ofReal n x).symm
  · rw [← ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    simp [← Gamma_ofReal]

/-- At real parameters and a real argument the regularized hypergeometric function is real. The
parameters are complex numbers with vanishing imaginary parts, so that {tactic}`simp` can discharge
the hypotheses for literal parameter lists. Where the series does not converge,
{name}`regularizedHGFun` takes the junk value $`0`. -/
@[simp]
theorem regularizedHGFun_ofReal_im {a b : Multiset ℂ} (ha : ∀ x ∈ a, x.im = 0)
    (hb : ∀ x ∈ b, x.im = 0) (y : ℝ) : (regularizedHGFun a b y).im = 0 := by
  -- Write each parameter list as the image of its real parts, so that the coefficients are real.
  have hmap (s : Multiset ℂ) (hs : ∀ x ∈ s, x.im = 0) : (s.map re).map ofReal = s := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx => ext (by simp) (by simp [hs x hx])).trans
      (Multiset.map_id s)
  rw [← hmap a ha, ← hmap b hb, regularizedHGFun_eq_tsum]
  simp only [regularizedHGFunCoeff_map_ofReal, ← ofReal_pow, ← ofReal_mul, ← ofReal_tsum,
    ofReal_im]

/-- At real arguments, $`{}_0F_1(; b; y)` is real. -/
theorem regularizedHGFun_zero_singleton_ofReal_im (b y : ℝ) :
    (regularizedHGFun 0 {(b : ℂ)} y).im = 0 :=
  regularizedHGFun_ofReal_im (by simp) (by simp) y

/-- At real arguments, $`{}_0F_1(; b; y)` is the sum of the real series
$`\sum y^n / (n! \Gamma(b + n))`. -/
theorem hasSum_regularizedHGFun_zero_singleton_ofReal_re (b y : ℝ) :
    HasSum (fun n : ℕ => y ^ n / (n ! * Real.Gamma (b + n)))
      (regularizedHGFun 0 {(b : ℂ)} y).re := by
  simpa only [ofReal_re] using hasSum_re (hasSum_ofReal_regularizedHGFun_zero_singleton b y)

open scoped ComplexConjugate in
/-- The coefficients of the regularized hypergeometric series commute with complex conjugation
of all the parameters. -/
theorem regularizedHGFunCoeff_map_conj (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a.map conj) (b.map conj) n = conj (regularizedHGFunCoeff a b n) := by
  simp only [regularizedHGFunCoeff, map_div₀, map_mul, map_natCast, map_multiset_prod,
    Multiset.map_map, Function.comp_def]
  congr 2
  · refine Multiset.map_congr rfl fun x _ => ?_
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  · refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    rw [← Gamma_conj, map_add, map_natCast]

open scoped ComplexConjugate in
/-- The regularized hypergeometric function commutes with complex conjugation of the parameters
and the argument together, at every argument: where the series diverges both sides are the junk
value $`0`. -/
theorem regularizedHGFun_map_conj (a b : Multiset ℂ) (z : ℂ) :
    regularizedHGFun (a.map conj) (b.map conj) (conj z) = conj (regularizedHGFun a b z) := by
  simp only [regularizedHGFun_eq_tsum, conj_tsum, map_mul, map_pow,
    regularizedHGFunCoeff_map_conj]

open scoped ComplexConjugate in
/-- $`{}_0F_1(; b; z)` commutes with complex conjugation of the parameter and the argument together:
$`{}_0F_1(; \operatorname{conj} b; \operatorname{conj} z) = \operatorname{conj}\, {}_0F_1(; b; z)`.

Adapted from the source's conjugation lemma for the regularized $`{}_0F_1` in the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/Bessel/Basic/RegularizedSeries.lean. -/
theorem regularizedHGFun_zero_singleton_conj (b z : ℂ) :
    regularizedHGFun 0 {conj b} (conj z) = conj (regularizedHGFun 0 {b} z) := by
  simpa using regularizedHGFun_map_conj 0 {b} z

open scoped ComplexConjugate in
/-- For a real parameter {lean}`b`, $`{}_0F_1(; b; z)` commutes with complex conjugation:
$`{}_0F_1(; b; \operatorname{conj} z) = \operatorname{conj}\, {}_0F_1(; b; z)`. -/
theorem regularizedHGFun_zero_ofReal_singleton_conj (z : ℂ) (b : ℝ) :
    regularizedHGFun 0 {(b : ℂ)} (conj z) = conj (regularizedHGFun 0 {(b : ℂ)} z) := by
  simpa using regularizedHGFun_zero_singleton_conj b z

/-- For $`b > -1` and $`y \ge 0` every term of the real series of $`{}_0F_1(; b; y)` after the first
is nonnegative, so $`{}_0F_1(; b; y)` is at least its first term $`1 / \Gamma(b)`. -/
theorem inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re {b y : ℝ} (hb : -1 < b)
    (hy : 0 ≤ y) : (Real.Gamma b)⁻¹ ≤ (regularizedHGFun 0 {(b : ℂ)} y).re := by
  have h := le_hasSum (hasSum_regularizedHGFun_zero_singleton_ofReal_re b y) 0 fun n hn => by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hbn : 0 < b + n := by linarith
    have := Real.Gamma_pos_of_pos hbn
    positivity
  simpa using h

/-- For $`b > 0` and $`y \ge 0`, $`{}_0F_1(; b; y)` is positive. -/
theorem regularizedHGFun_zero_singleton_ofReal_re_pos {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    0 < (regularizedHGFun 0 {(b : ℂ)} y).re :=
  (inv_pos.2 (Real.Gamma_pos_of_pos hb)).trans_le
    (inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re (by linarith) hy)

/-- The derivative of $`{}_0F_1(; b; y)` in a real argument {lean}`y` is $`{}_0F_1(; b + 1; y)`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (b y : ℝ) :
    HasDerivAt (fun y : ℝ => (regularizedHGFun 0 {(b : ℂ)} y).re)
      (regularizedHGFun 0 {(b : ℂ) + 1} y).re y := by
  simpa using (hasDerivAt_regularizedHGFun_zero_singleton (b : ℂ) y).real_of_complex

/-- The finite convolution of the coefficients of $`{}_0F_1(; a; z)` and $`{}_0F_1(; b; z)`, valid
at every pair of complex parameters {lean}`a`, {lean}`b`, including poles of $`\Gamma`. -/
theorem sum_regularizedHGFunCoeff_zero_singleton_mul (a b : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      regularizedHGFunCoeff 0 {a} k * regularizedHGFunCoeff 0 {b} (n - k) =
    (ascPochhammer ℂ n).eval (a + b + n - 1) / (n ! * Gamma (a + n) * Gamma (b + n)) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      regularizedHGFunCoeff 0 {a} k * regularizedHGFunCoeff 0 {b} (n - k) =
        ((n.choose k : ℂ) *
          ((descPochhammer ℤ k).smeval (b + n - 1) *
            (descPochhammer ℤ (n - k)).smeval (a + n - 1))) /
          (n ! * Gamma (a + n) * Gamma (b + n)) := by
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    have ha : (Gamma (a + k))⁻¹ =
        (descPochhammer ℤ (n - k)).smeval (a + n - 1) * (Gamma (a + n))⁻¹ := by
      have han : a + k + ((n - k : ℕ) : ℂ) = a + n := by rw [Nat.cast_sub hk]; ring
      have hsub : a + n - 1 - ((n - k : ℕ) : ℂ) + 1 = a + k := by rw [Nat.cast_sub hk]; ring
      rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a + k) (n - k), han,
        Polynomial.descPochhammer_smeval_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval, hsub]
    have hb : (Gamma (b + (n - k : ℕ)))⁻¹ =
        (descPochhammer ℤ k).smeval (b + n - 1) * (Gamma (b + n))⁻¹ := by
      have hbn : b + ((n - k : ℕ) : ℂ) + k = b + n := by rw [Nat.cast_sub hk]; ring
      have hsub : b + n - 1 - k + 1 = b + ((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hk]; ring
      rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (b + (n - k : ℕ)) k, hbn,
        Polynomial.descPochhammer_smeval_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval, hsub]
    have hfac : (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ = (n.choose k : ℂ) * (n ! : ℂ)⁻¹ := by
      have hchoose : (n.choose k : ℂ) * k ! * (n - k)! = n ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have hk0 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      have hnk0 : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
      have hn0 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      field_simp
      linear_combination -hchoose
    rw [regularizedHGFunCoeff_zero_singleton, regularizedHGFunCoeff_zero_singleton,
      mul_inv, mul_inv, mul_mul_mul_comm, hfac, ha, hb]
    ring
  have harg : b + n - 1 + (a + n - 1) - n + 1 = a + b + n - 1 := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l =>
      (n.choose k : ℂ) *
        ((descPochhammer ℤ k).smeval (b + n - 1) * (descPochhammer ℤ l).smeval (a + n - 1)),
    ← Ring.descPochhammer_smeval_add n (Commute.all _ _),
    Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, harg]

private theorem sum_range_regularizedHGFun_zero_singleton_mul (a b z : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (regularizedHGFunCoeff 0 {a} k * z ^ k) *
        (regularizedHGFunCoeff 0 {b} (n - k) * z ^ (n - k)) =
    (ascPochhammer ℂ n).eval (a + b + n - 1) / (n ! * Gamma (a + n) * Gamma (b + n)) * z ^ n := by
  have hpow : ∀ k ∈ Finset.range (n + 1),
      (regularizedHGFunCoeff 0 {a} k * z ^ k) *
        (regularizedHGFunCoeff 0 {b} (n - k) * z ^ (n - k)) =
      (regularizedHGFunCoeff 0 {a} k * regularizedHGFunCoeff 0 {b} (n - k)) * z ^ n := by
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hk]
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, sum_regularizedHGFunCoeff_zero_singleton_mul]

/-- The Cauchy product series of $`{}_0F_1(; a; z)\, {}_0F_1(; b; z)` converges everywhere, without
pole exclusions on {lean}`a` or {lean}`b`. -/
theorem hasSum_regularizedHGFun_zero_singleton_mul (a b z : ℂ) :
    HasSum
      (fun n : ℕ =>
        (ascPochhammer ℂ n).eval (a + b + n - 1) /
          (n ! * Gamma (a + n) * Gamma (b + n)) * z ^ n)
      (regularizedHGFun 0 {a} z * regularizedHGFun 0 {b} z) := by
  have ha := hasSum_regularizedHGFun (a := 0) (b := {a}) (by simp) z
  have hb := hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) z
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_regularizedHGFun (a := 0) (b := {a}) (by simp) z)
    (summable_norm_regularizedHGFun (a := 0) (b := {b}) (by simp) z)
  rw [ha.tsum_eq, hb.tsum_eq] at h
  simpa only [sum_range_regularizedHGFun_zero_singleton_mul] using h

/-- The Cauchy product series of $`{}_0F_1(; a; z)\, {}_0F_1(; b; z)` converges absolutely
everywhere. -/
theorem summable_norm_regularizedHGFun_zero_singleton_mul (a b z : ℂ) :
    Summable fun n : ℕ =>
      ‖(ascPochhammer ℂ n).eval (a + b + n - 1) /
        (n ! * Gamma (a + n) * Gamma (b + n)) * z ^ n‖ := by
  simpa only [sum_range_regularizedHGFun_zero_singleton_mul] using
    summable_norm_sum_mul_range_of_summable_norm
      (summable_norm_regularizedHGFun (a := 0) (b := {a}) (by simp) z)
      (summable_norm_regularizedHGFun (a := 0) (b := {b}) (by simp) z)

/-- At real parameters and a real argument, the product of two $`{}_0F_1` functions is given by the
real Cauchy product series. -/
theorem hasSum_regularizedHGFun_zero_singleton_ofReal_re_mul (a b y : ℝ) :
    HasSum
      (fun n : ℕ =>
        (ascPochhammer ℝ n).eval (a + b + n - 1) /
          (n ! * Real.Gamma (a + n) * Real.Gamma (b + n)) * y ^ n)
      ((regularizedHGFun 0 {(a : ℂ)} y).re * (regularizedHGFun 0 {(b : ℂ)} y).re) := by
  have h := hasSum_re (hasSum_regularizedHGFun_zero_singleton_mul a b y)
  have hre : (regularizedHGFun 0 {(a : ℂ)} y * regularizedHGFun 0 {(b : ℂ)} y).re =
      (regularizedHGFun 0 {(a : ℂ)} y).re * (regularizedHGFun 0 {(b : ℂ)} y).re := by
    simp [mul_re]
  rw [hre] at h
  refine h.congr_fun fun n => ?_
  have hc : (a : ℂ) + b + n - 1 = ((a + b + n - 1 : ℝ) : ℂ) := by push_cast; ring
  have ha : (a : ℂ) + n = ((a + n : ℝ) : ℂ) := by push_cast; ring
  have hb : (b : ℂ) + n = ((b + n : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ha, hb, ← ascPochhammer_eval_ofReal, Gamma_ofReal, Gamma_ofReal]
  norm_cast

/-- If $`-n` is an upper parameter, the regularized hypergeometric series converges to
{lean}`regularizedHGFun a b z` at every complex {lean}`z`. -/
theorem hasSum_regularizedHGFun_of_neg_natCast_mem {a b : Multiset ℂ} {n : ℕ}
    (ha : -(n : ℂ) ∈ a) (z : ℂ) :
    HasSum (fun k => regularizedHGFunCoeff a b k * z ^ k) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball
    (by simp [radius_regularizedHGFunSeries_eq_top_of_finite ha rfl])

/-- If $`-n` is an upper parameter, the regularized hypergeometric series terminates at
degree {lean}`n`: {lean}`regularizedHGFun a b z` is the sum of its first $`n + 1` terms. -/
theorem regularizedHGFun_eq_sum_range_of_neg_natCast_mem {a b : Multiset ℂ} {n : ℕ}
    (ha : -(n : ℂ) ∈ a) (z : ℂ) :
    regularizedHGFun a b z =
      ∑ k ∈ Finset.range (n + 1), regularizedHGFunCoeff a b k * z ^ k := by
  rw [regularizedHGFun, (regularizedHGFunSeries a b).sum_of_finite (n := n + 1) (fun m hm =>
    regularizedHGFunSeries_eq_zero.2 (regularizedHGFunCoeff_eq_zero_left a b m n ha hm)) z]
  simp only [FormalMultilinearSeries.partialSum, regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- A terminating sum with Pochhammer coefficients is $`\Gamma(b_1) \cdots \Gamma(b_q)` times a
regularized hypergeometric function: if no lower parameter is a nonpositive integer, then
$`\Gamma(b_1) \cdots \Gamma(b_q) \cdot \operatorname{regularizedHGFun}(\{-m\} + a, b, z) = \sum_{k \le m} (-m)_k (a)_k/((b)_k k!) z^k`,
the left side of the reversal
{name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Basic")}`List.terminatingSum_reverse_16_2_3`
(DLMF 16.2.3). -/
theorem prod_map_Gamma_mul_regularizedHGFun_neg_natCast_cons {a b : List ℂ}
    (hb : ∀ x ∈ b, ∀ n : ℕ, x ≠ -n) (m : ℕ) (z : ℂ) :
    (b.map Gamma).prod * regularizedHGFun (-(m : ℂ) ::ₘ (a : Multiset ℂ)) b z =
      ∑ k ∈ Finset.range (m + 1), (ascPochhammer ℂ k).eval (-(m : ℂ)) *
          (a.map fun x => (ascPochhammer ℂ k).eval x).prod /
        ((b.map fun x => (ascPochhammer ℂ k).eval x).prod * (k ! : ℂ)) * z ^ k := by
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem (Multiset.mem_cons_self _ _) z,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Off the poles, `Γ(bᵢ + k) = (bᵢ)ₖ Γ(bᵢ)` with both factors nonzero.
  have hΓ : (b.map fun x => Gamma (x + k)) =
      b.map fun x => (ascPochhammer ℂ k).eval x * Gamma x :=
    List.map_congr_left fun x hx => Gamma_add_natCast_eq_ascPochhammer_eval_mul (hb x hx) k
  have hG : (b.map Gamma).prod ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨x, hx, h0⟩ := List.mem_map.1 h
    exact Gamma_ne_zero (hb x hx) h0
  have hP : (b.map fun x => (ascPochhammer ℂ k).eval x).prod ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨x, hx, h0⟩ := List.mem_map.1 h
    exact TauCeti.ascPochhammer_eval_ne_zero (hb x hx) k h0
  have hc : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, Multiset.map_coe,
    Multiset.prod_coe, hΓ, List.prod_map_mul]
  field_simp

open Polynomial in
/-- If $`-n` is an upper parameter, {lean}`regularizedHGFun a b` is a polynomial of degree at most
{lean}`n`, whatever the other upper and the lower parameters are. -/
theorem exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem {a b : Multiset ℂ} {n : ℕ}
    (ha : -(n : ℂ) ∈ a) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, regularizedHGFun a b z = p.eval z := by
  refine ⟨ofFn (n + 1) fun k => regularizedHGFunCoeff a b k,
    Nat.lt_succ_iff.mp (ofFn_natDegree_lt n.succ_pos _), fun z => ?_⟩
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem ha z,
    eval_eq_sum_range' (ofFn_natDegree_lt n.succ_pos _)]
  exact Finset.sum_congr rfl fun k hk => by
    rw [ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp hk)]

end Complex
