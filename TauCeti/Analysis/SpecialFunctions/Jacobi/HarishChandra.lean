/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Pow
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import scripts.DocRoles

set_option doc.verso true

/-!
# The Harish-Chandra series of the Jacobi equation

For complex $`\alpha`, $`\beta`, $`\lambda` put $`\rho = \alpha + \beta + 1`. The Harish-Chandra
series is

$`\Phi_\lambda(t) = (2 \cosh t)^{i\lambda - \rho} F\left(\frac{\rho - i\lambda}{2}, \frac{\alpha - \beta + 1 - i\lambda}{2}; 1 - i\lambda; \cosh^{-2} t\right)`

(DLMF 15.9.14), with $`F = \Gamma(c) \mathbf{F}` the Gauss function in terms of the regularized
series {name}`Complex.regularizedGaussHGFun`. For $`t \ne 0` the argument $`\cosh^{-2} t` lies in
$`(0, 1)`, inside the unit disc. Mathlib's $`\Gamma` is $`0` at its poles, so
$`\Phi_\lambda \equiv 0` is a junk value when $`i\lambda \in \{1, 2, \dots\}`. At $`t = 0` the
argument is $`1`, on the circle of convergence, where the value is that of Mathlib's series and is
not used below.

For $`t \ne 0` and $`w` analytic on the unit disc, put $`z(t) = \cosh^{-2} t` and
$`p(t) = (2 \cosh t)^{i\lambda - \rho}`. The substitution gives
$`(L + \lambda^2 + \rho^2)[p(t) w(z(t))] = 4z(t) p(t) H[w](z(t))`, where
$`H[w](z) = z(1 - z) w''(z) + (c - (a + b + 1)z) w'(z) - ab\, w(z)`, with
$`a = (\rho - i\lambda)/2`, $`b = (\alpha - \beta + 1 - i\lambda)/2` and $`c = 1 - i\lambda`. Thus
$`\Phi_\lambda` is an eigenfunction of the Jacobi operator. As $`t \to \infty`,
$`\cosh^{-2} t \to 0` and $`e^t / (2 \cosh t) \to 1`, which gives the leading behaviour
$`\Phi_\lambda(t) \sim e^{(i\lambda - \rho) t}` for $`i\lambda \notin \{1, 2, \dots\}`.

## Main definitions

* {forward}`Complex.harishChandraSeries`, applied to $`\alpha`, $`\beta`, $`\lambda`, $`t`:
  the Harish-Chandra series $`\Phi_\lambda(t)`.

## Main results

* {forward}`Complex.harishChandraSeries_eq_zero_of_I_mul_eq`: the junk value
  $`\Phi_\lambda \equiv 0` for $`i\lambda \in \{1, 2, \dots\}`.
* {forward}`Complex.jacobiOperator_harishChandraSeries`: the Jacobi equation
  $`L \Phi_\lambda = -(\lambda^2 + \rho^2) \Phi_\lambda` at every $`t \ne 0`, for all complex
  $`\alpha`, $`\beta`, $`\lambda`.
* {forward}`Complex.tendsto_harishChandraSeries`: $`\Phi_\lambda(t) e^{(\rho - i\lambda) t} \to 1`
  as $`t \to \infty`, for $`i\lambda \notin \{1, 2, \dots\}`.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, 15.9.14 and 15.10.1.
* A. U. Klimyk and N. Ja. Vilenkin, _Representations of Lie groups and special functions_, in
  _Representation Theory and Noncommutative Harmonic Analysis II_, Encyclopaedia of
  Mathematical Sciences 59, Springer, 1995, Part II, Ch. 5, §2.4, (15), p. 233.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1, (8.4)–(8.5), p. 172.

The definition and both theorems are adapted from B. Braams,
[lean-SFVK](https://github.com/bjbraams/lean-SFVK) ({url}`https://github.com/bjbraams/lean-SFVK`),
files SFVK/RankOne/HarishChandra.lean
({forward (full := Complex.harishChandraSeries)}`harishChandraSeries`,
{forward (full := Complex.jacobiOperator_harishChandraSeries)}`jacobiOperator_harishChandraSeries`)
and SFVK/RankOne/JacobiAsymptotics.lean
({forward (full := Complex.tendsto_harishChandraSeries)}`tendsto_harishChandraSeries`), rewritten
for the regularized Gauss function {name}`Complex.regularizedGaussHGFun` on the unit disc. The proof
of the Jacobi equation follows the structure of {name}`Complex.jacobiOperator_jacobiFunction`.
-/

public section

open scoped Topology

namespace Complex

/-- The Harish-Chandra series
$`\Phi_\lambda(t) = (2 \cosh t)^{i\lambda - \rho} F\left(\frac{\rho - i\lambda}{2}, \frac{\alpha - \beta + 1 - i\lambda}{2}; 1 - i\lambda; \cosh^{-2} t\right)`,
$`\rho = \alpha + \beta + 1` (DLMF 15.9.14), with $`F = \Gamma(c) \mathbf{F}`. It is the junk value
$`0` when $`i\lambda \in \{1, 2, \dots\}`; at $`t = 0` the Gauss series is evaluated on its circle
of convergence.
-/
noncomputable def harishChandraSeries (α β lam : ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) *
    (Gamma (1 - I * lam) * regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
      ((α - β + 1 - I * lam) / 2) (1 - I * lam) ((Real.cosh t : ℂ) ^ 2)⁻¹)

/-- The Harish-Chandra series as a power of $`2 \cosh t` times
$`\Gamma(c) \mathbf{F}(a, b; c; \cosh^{-2} t)`. -/
theorem harishChandraSeries_def (α β lam : ℂ) (t : ℝ) :
    harishChandraSeries α β lam t =
      ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) *
        (Gamma (1 - I * lam) * regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
          ((α - β + 1 - I * lam) / 2) (1 - I * lam) ((Real.cosh t : ℂ) ^ 2)⁻¹) :=
  (rfl)

/-- The junk value of the Harish-Chandra series: $`\Phi_\lambda \equiv 0` when $`i\lambda = k + 1`
for a natural number {lean}`k`, since $`\Gamma(1 - i\lambda) = \Gamma(-k) = 0`. -/
theorem harishChandraSeries_eq_zero_of_I_mul_eq (α β lam : ℂ) {k : ℕ} (hk : I * lam = k + 1)
    (t : ℝ) : harishChandraSeries α β lam t = 0 := by
  have harg : (1 : ℂ) - (k + 1) = -k := by ring
  rw [harishChandraSeries_def, hk, harg, Gamma_neg_nat_eq_zero, zero_mul, mul_zero]

/-- *$`\Phi_\lambda` solves the Jacobi equation*:
$`L \Phi_\lambda = -(\lambda^2 + \rho^2) \Phi_\lambda` with $`\rho = \alpha + \beta + 1`, at every
$`t \ne 0` and for all complex {lean}`α`, {lean}`β`, $`\lambda`. At the junk values
$`i\lambda \in \{1, 2, \dots\}` both sides are $`0`. -/
theorem jacobiOperator_harishChandraSeries (α β lam : ℂ) {t : ℝ} (ht : t ≠ 0) :
    jacobiOperator α β (harishChandraSeries α β lam) t =
      -(lam ^ 2 + (α + β + 1) ^ 2) * harishChandraSeries α β lam t := by
  -- `Φ_λ(s) = p(s) Γ(c) F(q(s))` with `p(s) = (2 cosh s)^σ`, `q(s) = cosh⁻² s`.
  set F := regularizedGaussHGFun ((α + β + 1 - I * lam) / 2) ((α - β + 1 - I * lam) / 2)
    (1 - I * lam)
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 1) := analyticOnNhd_regularizedGaussHGFun _ _ _
  have hΦ : harishChandraSeries α β lam = fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^
      (I * lam - (α + β + 1)) * (Gamma (1 - I * lam) * F ((Real.cosh s : ℂ) ^ 2)⁻¹) :=
    funext (harishChandraSeries_def α β lam)
  -- Gauss's equation at `q = cosh⁻² t`, `tanh² = 1 - cosh⁻²` and `coth · tanh = 1`.
  have hode := regularizedGaussHGFun_ode ((α + β + 1 - I * lam) / 2) ((α - β + 1 - I * lam) / 2)
    (1 - I * lam) (norm_inv_ofReal_cosh_sq_lt_one ht)
  have hT2 : (Real.tanh t : ℂ) ^ 2 = 1 - ((Real.cosh t : ℂ) ^ 2)⁻¹ := by
    norm_cast
    rw [← one_div, ← Real.one_sub_tanh_sq]
    ring
  have hC : (Real.coth t : ℂ) * Real.tanh t = 1 := by
    rw [← ofReal_mul, Real.coth_eq_cosh_div_sinh, Real.tanh_eq_sinh_div_cosh,
      div_mul_div_cancel₀ (Real.sinh_ne_zero.mpr ht), div_self (Real.cosh_pos t).ne', ofReal_one]
  have hFt := hF _ (mem_ball_zero_iff.2 (norm_inv_ofReal_cosh_sq_lt_one ht))
  rw [jacobiOperator_def, hΦ, deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq _ _ hFt,
    (hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq _ _ hFt.differentiableAt).deriv]
  set p := ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1))
  set q := ((Real.cosh t : ℂ) ^ 2)⁻¹
  set T := (Real.tanh t : ℂ)
  linear_combination (4 * Gamma (1 - I * lam) * p * q) * hode +
    Gamma (1 - I * lam) * p * (F q * I ^ 2 * lam ^ 2 - 2 * F q * I * α * lam - F q * I * lam +
      F q * α ^ 2 + F q * α - F q * β ^ 2 - F q * β - 4 * deriv F q * I * q * lam +
      4 * deriv F q * q * α + 6 * deriv F q * q + 4 * deriv^[2] F q * q ^ 2) * hT2 +
    Gamma (1 - I * lam) * p * (2 * α + 1) *
      (F q * I * lam - F q * α - F q * β - F q - 2 * deriv F q * q) * hC +
    F q * Gamma (1 - I * lam) * lam ^ 2 * p * I_sq

/-- *Leading behaviour of $`\Phi_\lambda`*: $`\Phi_\lambda(t) e^{(\rho - i\lambda) t} \to 1` as
$`t \to \infty`, with $`\rho = \alpha + \beta + 1`, for $`i\lambda \notin \{1, 2, \dots\}`. -/
theorem tendsto_harishChandraSeries (α β lam : ℂ) (hlam : ∀ k : ℕ, I * lam ≠ k + 1) :
    Filter.Tendsto
      (fun t : ℝ => harishChandraSeries α β lam t * exp ((α + β + 1 - I * lam) * t))
      Filter.atTop (𝓝 1) := by
  set w := α + β + 1 - I * lam
  have hc : Gamma (1 - I * lam) ≠ 0 :=
    Gamma_ne_zero fun k hk => hlam k (by linear_combination -hk)
  -- `cosh⁻² t → 0`, so the Gauss factor tends to `Γ(c) 𝐅(a, b; c; 0) = 1`.
  have hq : Filter.Tendsto (fun t : ℝ => ((Real.cosh t : ℂ) ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop).ofReal).pow 2
    simpa only [Function.comp_apply, ofReal_inv, inv_pow, ofReal_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h
  have hF := ((analyticAt_regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
    ((α - β + 1 - I * lam) / 2) (1 - I * lam) (by simp)).continuousAt.tendsto.comp hq).const_mul
    (Gamma (1 - I * lam))
  -- `e^t / (2 cosh t) = (1 + tanh t)/2 → 1`.
  have hr : Filter.Tendsto (fun t : ℝ => ((Real.exp t / (2 * Real.cosh t) : ℝ) : ℂ) ^ w)
      Filter.atTop (𝓝 1) := by
    have h : Filter.Tendsto (fun t : ℝ => Real.exp t / (2 * Real.cosh t)) Filter.atTop (𝓝 1) := by
      have h := (Real.tendsto_tanh_atTop.const_add 1).div_const 2
      norm_num only at h
      refine h.congr fun t => ?_
      rw [Real.one_add_tanh, div_div, mul_comm]
    simpa only [ofReal_one, one_cpow, Function.comp_def] using
      ((continuousAt_cpow_const (b := w) (by simp)).tendsto.comp h.ofReal)
  have h := hr.mul hF
  rw [Function.comp_def, regularizedGaussHGFun_zero, mul_inv_cancel₀ hc, mul_one] at h
  refine h.congr fun t => ?_
  -- `(2 cosh t)^{iλ - ρ} e^{w t} = (e^t / (2 cosh t))^w`.
  have hpos : 0 < 2 * Real.cosh t := mul_pos two_pos (Real.cosh_pos t)
  have hexp : ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) * exp (w * t) =
      ((Real.exp t / (2 * Real.cosh t) : ℝ) : ℂ) ^ w := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos (Real.exp_pos t) hpos).ne'),
      ← ofReal_log hpos.le, ← ofReal_log (div_pos (Real.exp_pos t) hpos).le,
      Real.log_div (Real.exp_pos t).ne' hpos.ne', Real.log_exp, ← exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp, harishChandraSeries_def]
  ring

end Complex
