/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Coefficients
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Integrals.ExponentialSqrt
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.Summatory.CompensatedMellin
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Taylor
import TauCeti.NumberTheory.LSeries.Twist
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficients $`\eta_j` as limits of prime-power sums

The coefficients $`\eta_j` = {forward_lean (ns := TauCeti)}`TauCeti.zetaLogDerivCoeff j` of
$`-\zeta'/\zeta(1 + t) = 1/t + \sum \eta_j t^j` are limits of explicit sums over prime powers: there
is one $`c > 0` such that for every $`j`,
$`\sum_{m \le x} \Lambda(m) (\log m)^j / m - (\log x)^{j + 1} / (j + 1) = (-1)^j j! \eta_j + O(\exp(-c \sqrt{\log x}))`.
At $`j = 0` this is $`\sum_{m \le x} \Lambda(m) / m = \log x - \gamma + O(\exp(-c \sqrt{\log x}))`.
This is the arithmetic expression for $`\eta_j` of Bombieri and Lagarias, with a remainder whose
exponent does not depend on $`j`. In particular each $`\eta_j` is real.

The proof has two steps.

* Abel summation against $`\psi(x) = x + R(x)` with the weight $`f(t) = (\log t)^j / t` writes the
  sum minus $`(\log x)^{j + 1} / (j + 1)` as $`[j = 0] + R(x) f(x) - \int_1^x R f'`. With the de la
  Vallée Poussin remainder $`R(x) = O(x \exp(-c_0 \sqrt{\log x}))`
  ({name}`Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log_one_le`) this converges to
  $`[j = 0] - \int_1^{\infty} R f'` with an error $`O(\exp(-(c_0/4) \sqrt{\log x}))`.
* The limit is identified by an Abelian argument
  ({name}`TauCeti.LSeries.tendsto_sub_factorial_div_pow_of_integrable_summatory_error`): the
  Dirichlet series of $`\Lambda(m) (\log m)^j / m` at $`u > 0` is $`(-1)^j` times the $`j`th
  derivative of $`-\zeta'/\zeta` at $`1 + u`, which is $`j! / u^{j + 1} + (-1)^j j! \eta_j + o(1)`
  as $`u \to 0^+`.

## Main results

* {forward}`TauCeti.vonMangoldt_logPow_sum_sub_isBigO`: the uniform remainder estimate.
* {forward}`TauCeti.tendsto_sum_vonMangoldt_mul_log_pow_div_sub`: the limit $`(-1)^j j! \eta_j`.
* {forward}`TauCeti.zetaLogDerivCoeff_im`: each $`\eta_j` is real.

## References

* J. C. Lagarias, _Li coefficients for automorphic L-functions_, arXiv:math/0404394v4, the
  arithmetic expression for $`\eta_j` after (4.13), p. 16.
* E. Bombieri and J. C. Lagarias, _Complements to Li's criterion for the Riemann hypothesis_,
  J. Number Theory 77 (1999).
-/

public section

open ArithmeticFunction Asymptotics Filter MeasureTheory Set
open scoped Chebyshev LSeries.notation Topology

namespace TauCeti

/-! ### The weight $`(\log t)^j / t` -/

/-- On $`t \ge 1` the derivative of the weight is at most $`(j + 1) (1 + \log t)^j / t^2`. -/
private theorem abs_log_pow_div_deriv_le (j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    |(j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2| ≤
      (j + 1) * (1 + Real.log t) ^ j / t ^ 2 := by
  have hℓ := Real.log_nonneg ht
  have h₁ : Real.log t ^ (j - 1) ≤ (1 + Real.log t) ^ j :=
    (pow_le_pow_left₀ hℓ (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le j 1))
  have h₂ : Real.log t ^ j ≤ (1 + Real.log t) ^ j := pow_le_pow_left₀ hℓ (by linarith) _
  have h : |j * Real.log t ^ (j - 1) - Real.log t ^ j| ≤ (j + 1) * (1 + Real.log t) ^ j := by
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg hℓ (j - 1), pow_nonneg hℓ j]
  rw [abs_div, abs_of_nonneg (sq_nonneg t)]
  exact div_le_div_of_nonneg_right h (sq_nonneg t)

/-- The derivative $`(j (\log t)^{j - 1} - (\log t)^j) / t^2` of the weight is continuous on
$`(0, \infty)`. -/
private theorem continuousOn_log_pow_div_deriv (j : ℕ) :
    ContinuousOn (fun t ↦ (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2) (Ioi 0) :=
  ContinuousOn.div (by fun_prop (disch := exact fun t ht ↦ (mem_Ioi.mp ht).ne'))
    (by fun_prop) fun t ht ↦ pow_ne_zero _ (mem_Ioi.mp ht).ne'

/-- Integrating $`t f'(t)`, the derivative of $`(\log t)^j - (\log t)^{j + 1} / (j + 1)`, over
$`(1, x]`. -/
private theorem integral_log_pow_div_deriv_mul_self (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Ioc 1 x, (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 * t =
      Real.log x ^ j - Real.log x ^ (j + 1) / (j + 1) - 0 ^ j := by
  have hpos (t : ℝ) (ht : t ∈ uIcc 1 x) : 0 < t :=
    zero_lt_one.trans_le (by rw [uIcc_of_le hx] at ht; exact ht.1)
  have hG (t : ℝ) (ht : t ∈ uIcc 1 x) : HasDerivAt
      (fun t ↦ Real.log t ^ j - Real.log t ^ (j + 1) / (j + 1))
      ((j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 * t) t := by
    have ht₀ := hpos t ht
    convert ((Real.hasDerivAt_log ht₀.ne').pow j).sub
      (((Real.hasDerivAt_log ht₀.ne').pow (j + 1)).div_const (j + 1)) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have hcont : ContinuousOn (fun t ↦ (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 * t)
      (uIcc 1 x) :=
    ((continuousOn_log_pow_div_deriv j).mul continuousOn_id).mono hpos
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG hcont.intervalIntegrable]
  simp

/-! ### Abel summation against Chebyshev's function -/

/-- Abel summation: for $`x \ge 1`, the prime-power sum minus $`(\log x)^{j + 1} / (j + 1)` is
$`0^j + R(x) (\log x)^j / x - \int_1^x R f'`, where $`R(t) = \psi(t) - t` and
$`f(t) = (\log t)^j / t`. -/
private theorem sum_vonMangoldt_mul_log_pow_div_eq (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m =
      Real.log x ^ (j + 1) / (j + 1) + 0 ^ j + (ψ x - x) * (Real.log x ^ j / x) -
        ∫ t in Ioc 1 x, (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 * (ψ t - t) := by
  set f' : ℝ → ℝ := fun t ↦ (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 with hf'_def
  have hpos {t : ℝ} (ht : t ∈ Icc 1 x) : 0 < t := zero_lt_one.trans_le ht.1
  have hf' : ContinuousOn f' (Icc 1 x) :=
    (continuousOn_log_pow_div_deriv j).mono fun t ht ↦ hpos ht
  have hderiv : EqOn (deriv fun t ↦ Real.log t ^ j / t) f' (Icc 1 x) := fun t ht ↦
    (Real.hasDerivAt_log_pow_div j (hpos ht).ne').deriv
  have habel := sum_mul_eq_sub_sub_integral_mul (fun k ↦ Λ k) zero_le_one hx
    (fun t ht ↦ (Real.hasDerivAt_log_pow_div j (hpos ht).ne').differentiableAt)
    ((hf'.integrableOn_Icc).congr_fun hderiv.symm measurableSet_Icc)
  have hψ₁ : ∑ k ∈ Finset.Icc 0 ⌊(1 : ℝ)⌋₊, Λ k = 0 := by
    rw [← Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_zero_of_le_one le_rfl]
  rw [hψ₁, mul_zero, sub_zero, Nat.floor_one] at habel
  simp only [← Chebyshev.psi_eq_sum_Icc] at habel
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by rw [hderiv (Ioc_subset_Icc_self ht)])]
    at habel
  -- Split `ψ t = t + (ψ t - t)` inside the integral.
  have hR : IntegrableOn (fun t ↦ f' t * (ψ t - t)) (Icc 1 x) :=
    IntegrableOn.continuousOn_mul hf' ((Chebyshev.psi_mono.locallyIntegrable.integrableOn_isCompact
      isCompact_Icc).sub (continuous_id.integrableOn_Icc)) isCompact_Icc
  have hlin : IntegrableOn (fun t ↦ f' t * t) (Icc 1 x) :=
    (hf'.mul continuousOn_id).integrableOn_Icc
  have hsplit : ∫ t in Ioc 1 x, f' t * ψ t =
      (∫ t in Ioc 1 x, f' t * t) + ∫ t in Ioc 1 x, f' t * (ψ t - t) := by
    rw [← integral_add (hlin.mono_set Ioc_subset_Icc_self) (hR.mono_set Ioc_subset_Icc_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  have hsum : ∑ m ∈ Finset.Ioc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m =
      ∑ k ∈ Finset.Ioc 1 ⌊x⌋₊, Real.log k ^ j / k * Λ k :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.le_floor (by simpa using hx))]
  simp only [vonMangoldt_apply_one, zero_mul, zero_div, zero_add]
  rw [hsum, habel, hsplit, integral_log_pow_div_deriv_mul_self j hx]
  have hx₀ : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  simp only [hf'_def]
  generalize (∫ t in Ioc 1 x, (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 * (ψ t - t)) = I
  field_simp
  ring

/-! ### The remainder estimate -/

/-- Pointwise bounds from the de la Vallée Poussin remainder
$`|\psi t - t| \le C t \exp (-c \sqrt{\log t})`: the boundary term $`R(t) f(t)` is
$`O(\exp (-(c/2) \sqrt{\log t}))` and the integrand $`R(t) f'(t)` is
$`O(t^{-1} \exp (-(c/2) \sqrt{\log t}))` on $`t \ge 1`. -/
private theorem exists_abs_psi_sub_mul_le {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hψ : ∀ t : ℝ, 1 ≤ t → |ψ t - t| ≤ C * t * Real.exp (-c * √(Real.log t))) (j : ℕ) :
    ∃ K, ∀ t : ℝ, 1 ≤ t →
      |(ψ t - t) * (Real.log t ^ j / t)| ≤ K * Real.exp (-(c / 2) * √(Real.log t)) ∧
      |(j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 * (ψ t - t)| ≤
        K * (t⁻¹ * Real.exp (-(c / 2) * √(Real.log t))) := by
  obtain ⟨K, hK⟩ := exists_one_add_pow_le_mul_exp_mul_sqrt j (half_pos hc)
  refine ⟨C * (j + 1) * K, fun t ht ↦ ?_⟩
  have hℓ := Real.log_nonneg ht
  -- `(1 + log t)^j exp (-c √(log t)) ≤ K exp (-(c / 2) √(log t))`.
  have hdecay : (1 + Real.log t) ^ j * Real.exp (-c * √(Real.log t)) ≤
      K * Real.exp (-(c / 2) * √(Real.log t)) := by
    calc (1 + Real.log t) ^ j * Real.exp (-c * √(Real.log t))
        ≤ K * Real.exp (c / 2 * √(Real.log t)) * Real.exp (-c * √(Real.log t)) :=
          mul_le_mul_of_nonneg_right (hK _ hℓ) (Real.exp_pos _).le
      _ = K * Real.exp (-(c / 2) * √(Real.log t)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hK₀ : 0 ≤ K * Real.exp (-(c / 2) * √(Real.log t)) :=
    (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le).trans hdecay
  have hle : |ψ t - t| * (1 + Real.log t) ^ j / t ≤ C * K * Real.exp (-(c / 2) * √(Real.log t)) :=
    calc |ψ t - t| * (1 + Real.log t) ^ j / t
        ≤ C * t * Real.exp (-c * √(Real.log t)) * (1 + Real.log t) ^ j / t := by
          gcongr
          exact hψ t ht
      _ = C * ((1 + Real.log t) ^ j * Real.exp (-c * √(Real.log t))) := by field_simp
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdecay hC.le
  constructor
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log t ^ j / t), ← mul_div_assoc]
    calc |ψ t - t| * Real.log t ^ j / t ≤ |ψ t - t| * (1 + Real.log t) ^ j / t := by
          gcongr
          linarith
      _ ≤ C * K * Real.exp (-(c / 2) * √(Real.log t)) := hle
      _ ≤ C * (j + 1) * K * Real.exp (-(c / 2) * √(Real.log t)) := by
          nlinarith [mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg j)) hK₀]
  · rw [abs_mul]
    calc _ ≤ (j + 1) * (1 + Real.log t) ^ j / t ^ 2 * |ψ t - t| :=
          mul_le_mul_of_nonneg_right (abs_log_pow_div_deriv_le j ht) (abs_nonneg _)
      _ = (j + 1) * t⁻¹ * (|ψ t - t| * (1 + Real.log t) ^ j / t) := by field_simp
      _ ≤ (j + 1) * t⁻¹ * (C * K * Real.exp (-(c / 2) * √(Real.log t))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring

/-- For each $`j`, the prime-power sum minus $`(\log x)^{j + 1} / (j + 1)` converges, with a
remainder $`O(\exp (-c \sqrt{\log x}))` on $`x \ge 1` whose exponent $`c` does not depend on $`j`.
-/
private theorem exists_abs_sum_vonMangoldt_mul_log_pow_div_sub_le :
    ∃ c > 0, ∀ j : ℕ, ∃ A K : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m - Real.log x ^ (j + 1) / (j + 1) - A| ≤
        K * Real.exp (-c * √(Real.log x)) := by
  obtain ⟨c₀, hc₀, C, hC, hψ⟩ := Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log_one_le
  have hb : 0 < c₀ / 2 := half_pos hc₀
  refine ⟨c₀ / 2 / 2, half_pos hb, fun j ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_abs_psi_sub_mul_le hc₀ hC hψ j
  set f' : ℝ → ℝ := fun t ↦ (j * Real.log t ^ (j - 1) - Real.log t ^ j) / t ^ 2 with hf'_def
  have hint : IntegrableOn (fun t ↦ f' t * (ψ t - t)) (Ioi 1) := by
    have hm : Measurable fun t ↦ f' t * (ψ t - t) :=
      (by fun_prop : Measurable f').mul (Chebyshev.psi_mono.measurable.sub measurable_id)
    exact ((integrableOn_inv_mul_exp_neg_mul_sqrt_log hb).const_mul K).mono'
      hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hK t ht.le).2)
  refine ⟨0 ^ j - ∫ t in Ioi 1, f' t * (ψ t - t), K + K * (4 / (c₀ / 2) ^ 2), fun x hx ↦ ?_⟩
  have hsplit : ∫ t in Ioi 1, f' t * (ψ t - t) =
      (∫ t in Ioc 1 x, f' t * (ψ t - t)) + ∫ t in Ioi x, f' t * (ψ t - t) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx)),
      Ioc_union_Ioi_eq_Ioi hx]
  rw [sum_vonMangoldt_mul_log_pow_div_eq j hx, hsplit]
  -- The error is the boundary term plus the tail of the integral.
  have hexp : Real.exp (-(c₀ / 2) * √(Real.log x)) ≤ Real.exp (-(c₀ / 2 / 2) * √(Real.log x)) := by
    gcongr
    nlinarith [Real.sqrt_nonneg (Real.log x)]
  have hK₀ : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hK x hx).1) (Real.exp_pos _)
  have htail : |∫ t in Ioi x, f' t * (ψ t - t)| ≤
      K * (4 / (c₀ / 2) ^ 2) * Real.exp (-(c₀ / 2 / 2) * √(Real.log x)) := by
    rw [← Real.norm_eq_abs, mul_assoc]
    have hg := (integrableOn_inv_mul_exp_neg_mul_sqrt_log hb).mono_set (Ioi_subset_Ioi hx)
    refine (norm_integral_le_of_norm_le (hg.const_mul K) (ae_restrict_of_forall_mem
      measurableSet_Ioi fun t ht ↦ (hK t (hx.trans ht.le)).2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_Ioi_inv_mul_exp_neg_mul_sqrt_log_le hb hx) hK₀
  calc _ = |(ψ x - x) * (Real.log x ^ j / x) + ∫ t in Ioi x, f' t * (ψ t - t)| := by
        simp only [hf'_def]
        congr 1
        ring
    _ ≤ |(ψ x - x) * (Real.log x ^ j / x)| + |∫ t in Ioi x, f' t * (ψ t - t)| := abs_add_le _ _
    _ ≤ K * Real.exp (-(c₀ / 2 / 2) * √(Real.log x)) +
        K * (4 / (c₀ / 2) ^ 2) * Real.exp (-(c₀ / 2 / 2) * √(Real.log x)) := by
      exact add_le_add ((hK x hx).1.trans (mul_le_mul_of_nonneg_left hexp hK₀)) htail
    _ = _ := by ring

/-! ### Identification of the limit -/

/-- The coefficients $`\Lambda(m) (\log m)^j / m` are those of $`\Lambda(m) (\log m)^j` twisted by
$`m^{-1}`. -/
private theorem ofReal_vonMangoldt_mul_log_pow_div (j : ℕ) :
    (fun m ↦ ((Λ m * Real.log m ^ j / m : ℝ) : ℂ)) =
      fun m ↦ LSeries.logMul^[j] ↗Λ m * (m : ℂ) ^ (-1 : ℂ) := by
  funext m
  rw [LSeries.logMul_iterate_apply, Complex.cpow_neg_one]
  push_cast
  ring

/-- The Dirichlet series of $`\Lambda(m) (\log m)^j / m`, less its pole $`j! / u^{j + 1}`, tends to
$`(-1)^j j! \eta_j` as $`u \to 0^+`. -/
private theorem tendsto_LSeries_vonMangoldt_mul_log_pow_div_sub (j : ℕ) :
    Tendsto (fun u : ℝ ↦ LSeries (fun m ↦ ((Λ m * Real.log m ^ j / m : ℝ) : ℂ)) u -
      j.factorial / (u : ℂ) ^ (j + 1)) (𝓝[>] 0)
      (𝓝 ((-1) ^ j * j.factorial * zetaLogDerivCoeff j)) := by
  have hD : ContinuousAt (iteratedDeriv j (logDeriv riemannZeta₁)) 1 := by
    rw [iteratedDeriv_eq_iterate]
    exact (((differentiable_riemannZeta₁.analyticAt 1).logDeriv (by simp)).iterated_deriv
      j).continuousAt
  have h₁ : Tendsto (fun u : ℝ ↦ 1 + (u : ℂ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add Complex.continuous_ofReal).tendsto' 0 1 (by simp))
  have hlim := ((hD.tendsto.comp h₁).const_mul ((-1) ^ j)).neg
  have hval : -((-1) ^ j * (-(j.factorial : ℂ) * zetaLogDerivCoeff j)) =
      (-1) ^ j * j.factorial * zetaLogDerivCoeff j := by ring
  rw [iteratedDeriv_logDeriv_riemannZeta₁_one, hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have hs : 1 < (1 + (u : ℂ)).re := by simpa using hu
  rw [ofReal_vonMangoldt_mul_log_pow_div, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
    add_comm (u : ℂ), Function.comp_apply, LSeries_logPowMul_vonMangoldt_eq j hs,
    add_sub_cancel_left]
  ring

/-- If the prime-power sums minus $`(\log x)^{j + 1} / (j + 1)` approach {lean}`A` at the rate
$`\exp (-c \sqrt{\log x})` on $`x \ge 1`, then $`A = (-1)^j j! \eta_j`. -/
private theorem ofReal_eq_of_abs_sum_vonMangoldt_mul_log_pow_div_sub_le {j : ℕ} {A K c : ℝ}
    (hc : 0 < c) (h : ∀ x : ℝ, 1 ≤ x →
      |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m - Real.log x ^ (j + 1) / (j + 1) - A| ≤
        K * Real.exp (-c * √(Real.log x))) :
    (A : ℂ) = (-1) ^ j * j.factorial * zetaLogDerivCoeff j := by
  let S (x : ℝ) : ℝ := ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m
  have hS : Measurable S :=
    (measurable_from_nat (f := fun n ↦ ∑ m ∈ Finset.Icc 1 n, Λ m * Real.log m ^ j / m)).comp
      Nat.measurable_floor
  have hE : IntegrableOn (fun t : ℝ ↦ (S t - Real.log t ^ (j + 1) / (j + 1) - A) / t)
      (Ioi 1) := by
    refine ((integrableOn_inv_mul_exp_neg_mul_sqrt_log hc).const_mul K).mono'
      (((hS.sub (by fun_prop)).sub_const _).div measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht₀ : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
    calc _ ≤ K * Real.exp (-c * √(Real.log t)) := h t ht.le
      _ = _ := by field_simp
  have hsum : ∀ᶠ u : ℝ in 𝓝[>] 0,
      LSeriesSummable (fun m ↦ ((Λ m * Real.log m ^ j / m : ℝ) : ℂ)) (u : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [ofReal_vonMangoldt_mul_log_pow_div]
    exact (TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff _ 1 u).mpr
      (add_comm (u : ℂ) 1 ▸ LSeriesSummable_logPowMul_vonMangoldt j (by simpa using hu))
  have hE' : IntegrableOn
      (fun t : ℝ ↦ (((S t - Real.log t ^ (j + 1) / (j + 1) - A) / t : ℝ) : ℂ)) (Ioi 1) :=
    hE.ofReal
  have hlim := TauCeti.LSeries.tendsto_sub_factorial_div_pow_of_integrable_summatory_error j
    (A : ℂ) hsum (hE'.congr_fun (fun t _ ↦ by simp only [S]; push_cast; ring) measurableSet_Ioi)
  exact tendsto_nhds_unique hlim (tendsto_LSeries_vonMangoldt_mul_log_pow_div_sub j)

/-! ### Main results -/

/-- *The arithmetic limit for $`\eta_j`* (Bombieri–Lagarias), with a remainder whose exponent is
uniform in $`j`: there is $`c > 0` such that for every $`j`,
$`\sum_{m \le x} \Lambda(m) (\log m)^j / m - (\log x)^{j + 1} / (j + 1) - (-1)^j j! \eta_j = O(\exp(-c \sqrt{\log x}))`
as $`x \to \infty`, the implied constant depending on $`j`. -/
theorem vonMangoldt_logPow_sum_sub_isBigO :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      (fun x : ℝ ↦ (((∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m -
            Real.log x ^ (j + 1) / (j + 1) : ℝ)) : ℂ) -
          (-1) ^ j * (j.factorial : ℂ) * zetaLogDerivCoeff j)
        =O[atTop] fun x : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, h⟩ := exists_abs_sum_vonMangoldt_mul_log_pow_div_sub_le
  refine ⟨c, hc, fun j ↦ ?_⟩
  obtain ⟨A, K, hK⟩ := h j
  rw [← ofReal_eq_of_abs_sum_vonMangoldt_mul_log_pow_div_sub_le hc hK]
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hK x hx

/-- The prime-power sums minus $`(\log x)^{j + 1} / (j + 1)` tend to $`(-1)^j j! \eta_j`; that is,
$`\eta_j = ((-1)^j / j!) \lim_{x \to \infty} (\sum_{m \le x} \Lambda(m) (\log m)^j / m - (\log x)^{j + 1} / (j + 1))`.
-/
theorem tendsto_sum_vonMangoldt_mul_log_pow_div_sub (j : ℕ) :
    Tendsto (fun x : ℝ ↦ (((∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m * Real.log m ^ j / m -
        Real.log x ^ (j + 1) / (j + 1) : ℝ)) : ℂ)) atTop
      (𝓝 ((-1) ^ j * j.factorial * zetaLogDerivCoeff j)) := by
  obtain ⟨c, hc, h⟩ := vonMangoldt_logPow_sum_sub_isBigO
  have h₀ : Tendsto (fun x : ℝ ↦ Real.exp (-c * √(Real.log x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((Real.tendsto_sqrt_atTop.comp
      Real.tendsto_log_atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  simpa using ((h j).trans_tendsto h₀).add_const ((-1) ^ j * j.factorial * zetaLogDerivCoeff j)

/-- Each coefficient $`\eta_j` is real: up to the factor $`(-1)^j j!` it is a limit of real
prime-power sums. -/
@[simp] theorem zetaLogDerivCoeff_im (j : ℕ) : (zetaLogDerivCoeff j).im = 0 := by
  obtain ⟨c, hc, h⟩ := exists_abs_sum_vonMangoldt_mul_log_pow_div_sub_le
  obtain ⟨A, K, hK⟩ := h j
  have hA := ofReal_eq_of_abs_sum_vonMangoldt_mul_log_pow_div_sub_le hc hK
  have hj : ((-1) ^ j * j.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have hη : zetaLogDerivCoeff j = ((A / ((-1) ^ j * j.factorial) : ℝ) : ℂ) := by
    push_cast
    rw [hA, mul_div_cancel_left₀ _ hj]
  rw [hη, Complex.ofReal_im]

end TauCeti
