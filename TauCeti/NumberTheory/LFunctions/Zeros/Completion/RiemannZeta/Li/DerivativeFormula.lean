/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.ArithmeticFormula
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Coefficients
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Hadamard
import scripts.DocRoles

set_option doc.verso true

/-!
# Li's derivative formula and the arithmetic formula for Li's coefficients

Li's coefficient $`\lambda_n` = {forward_lean (ns := TauCeti.LFunctions)}`liCoeff n`, a sum over the
nontrivial zeros of $`\zeta`, is a derivative of $`\log \xi` at $`s = 1`, with Riemann's $`\xi`
({name}`TauCeti.LFunctions.riemannXi`): for $`n \ge 1`,

  $`\lambda_n = \frac{1}{(n-1)!} \frac{d^n}{ds^n} \left[ s^{n-1} \log \xi(s) \right]_{s = 1}`.

Evaluating that derivative arithmetically gives the Bombieri–Lagarias formula, which expresses
$`\lambda_n` through Euler's constant $`\gamma`, $`\log 4\pi`, the values
$`\zeta(2), \ldots, \zeta(n)` and the coefficients $`\eta_j` of
$`-\zeta'/\zeta(1 + t) = 1/t + \sum \eta_j t^j` ({name}`TauCeti.zetaLogDerivCoeff`), without
mentioning the zeros:

  $`\lambda_n = 1 - (n/2)(\gamma + \log 4\pi) + \sum_{j=2}^{n} (-1)^j C(n, j)(1 - 2^{-j}) \zeta(j)`
  $`- \sum_{j=1}^n C(n, j) \eta_{j-1}`.

The proof of the derivative formula reads the derivatives of $`\xi'/\xi` at $`1` off the Hadamard
product of $`\xi`. For $`k \ge 1` the partial-fraction expansion differentiates termwise to
$`(\xi'/\xi)^{(k)}(1) = \sum_{\rho} m_{\rho} (-1)^k k!/(1 - \rho)^{k+1}`, an absolutely convergent
sum. For $`k = 0` only the real part has a constant-free expansion,
$`\operatorname{Re} \xi'/\xi(1) = \sum_{\rho} m_{\rho} \operatorname{Re} (1/(1 - \rho))`. Leibniz's
rule writes the derivative as $`\sum_{k=0}^{n-1} C(n, k + 1) (\xi'/\xi)^{(k)}(1)/k!`, and for each
zero the binomial theorem collects $`\sum_{k=0}^{n-1} C(n, k + 1) (-1)^k/(1 - \rho)^{k+1}` into
$`1 - (\rho/(\rho - 1))^n`. So the real part of the derivative is
$`\sum_{\rho} m_{\rho} \operatorname{Re} (1 - (\rho/(\rho - 1))^n) = \lambda_n`, while its imaginary
part vanishes because $`\xi'/\xi` is real on the real axis.

## Main results

* {forward}`TauCeti.LFunctions.liCoeff_eq_iteratedDeriv`: Li's derivative formula.
* {forward}`TauCeti.LFunctions.liCoeff_eq_arithmetic`: the Bombieri–Lagarias arithmetic formula.

## References

* X.-J. Li, _The positivity of a sequence of numbers and the Riemann hypothesis_, J. Number Theory
  65 (1997), 325–333.
* J. C. Lagarias, _Li coefficients for automorphic L-functions_, Ann. Inst. Fourier 57 (2007),
  arXiv:math/0404394, (1.1)–(1.3) and Lemma 4.2.
* E. Bombieri and J. C. Lagarias, _Complements to Li's criterion for the Riemann hypothesis_,
  J. Number Theory 77 (1999), Theorem 2.
-/

public section

open Complex Finset
open scoped Nat Real

namespace TauCeti.LFunctions

/-- For $`k \ge 1`, $`(\xi'/\xi)^{(k)}(1) = \sum_{\rho} m_{\rho} (-1)^k k!/(1 - \rho)^{k+1}`, summed
over the zeros. -/
private theorem hasSum_iteratedDeriv_logDeriv_riemannXi_one {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℂ) *
          ((-1) ^ k * k ! / (1 - ρ) ^ (k + 1)))
      (iteratedDeriv k (logDeriv riemannXi) 1) := by
  rw [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion]
  exact orderLE_zetaEntireCompletion.hasSum_iteratedDeriv_logDeriv
    differentiable_zetaEntireCompletion (by simp [zetaEntireCompletion_zero]) hk
    (by simp [zetaEntireCompletion_one])

/-- $`\operatorname{Re} \xi'/\xi(1) = \sum_{\rho} m_{\rho} \operatorname{Re} (1/(1 - \rho))`, summed
over the zeros. -/
private theorem hasSum_re_logDeriv_riemannXi_one :
    HasSum (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (1 / (1 - (ρ : ℂ))).re)
      (logDeriv riemannXi 1).re := by
  rw [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion,
    re_logDeriv_zetaEntireCompletion_eq_tsum (by simp [zetaEntireCompletion_one])]
  refine (orderLE_zetaEntireCompletion.summable_divisor_toNat_mul_re_one_div_sub
    differentiable_zetaEntireCompletion (by norm_num) (B := 1) (fun ρ hρ ↦ ?_) 1).hasSum
  have h := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ
  exact abs_le.mpr ⟨by linarith [h.1], h.2.le⟩

/-- The derivatives of $`\xi'/\xi` at $`1` are real, since $`\xi'/\xi` is real on the real axis. -/
private theorem im_iteratedDeriv_logDeriv_riemannXi_one (k : ℕ) :
    (iteratedDeriv k (logDeriv riemannXi) 1).im = 0 := by
  have hξ : ∀ x : ℝ, riemannXi x ≠ 0 := fun x hx ↦
    zetaEntireCompletion_ofReal_ne_zero x (by rw [← two_mul_riemannXi, hx, mul_zero])
  have h := DifferentiableOn.iteratedDeriv_ofReal (U := {z | riemannXi z ≠ 0}) (s := Set.univ)
    (g := fun x : ℝ ↦ (logDeriv riemannXi x).re)
    (fun z hz ↦ ((differentiable_riemannXi.analyticAt z).logDeriv hz).differentiableAt
      |>.differentiableWithinAt)
    (isOpen_ne_fun differentiable_riemannXi.continuous continuous_const) isOpen_univ
    (fun x _ ↦ hξ x)
    (fun x _ ↦ Complex.ext (by simp)
      (by simp [logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion]))
    k (Set.mem_univ 1)
  rw [ofReal_one] at h
  rw [h, ofReal_im]

/-- For each zero $`\rho \ne 1`, the binomial theorem collects the zero's contributions to Leibniz's
rule: $`1 - (\rho/(\rho - 1))^{N+1}` is
$`(N + 1)/(1 - \rho) + \sum_{k < N} C(N + 1, k + 2)/(k + 1)! \cdot (-1)^{k+1} (k + 1)!/(1 - \rho)^{k+2}`.
-/
private theorem one_sub_div_sub_one_pow_eq (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1) :
    1 - (ρ / (ρ - 1)) ^ (N + 1) =
      (N + 1) * (1 / (1 - ρ)) + ∑ k ∈ range N, ((N + 1).choose (k + 1 + 1) / (k + 1)! : ℂ) *
        ((-1) ^ (k + 1) * (k + 1)! / (1 - ρ) ^ (k + 1 + 1)) := by
  rw [← liTestFunction_one_sub (N + 1) hρ, liTestFunction_eq_sum_range, sum_range_succ',
    add_comm]
  simp

/-- The real parts of the zero contributions: summed over the zeros, they give the real part of
the Leibniz sum $`\sum_{k=0}^N C(N + 1, k + 1) (\xi'/\xi)^{(k)}(1)/k!`. -/
private theorem hasSum_re_one_sub_div_sub_one_pow (N : ℕ) :
    HasSum (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (1 - ((ρ : ℂ) / (ρ - 1)) ^ (N + 1)).re)
      (∑ k ∈ range (N + 1), ((N + 1).choose (k + 1) / k ! : ℂ) *
        iteratedDeriv k (logDeriv riemannXi) 1).re := by
  -- the terms `k ≥ 1` sum absolutely, the term `k = 0` only in real part
  have H1 := hasSum_re <| hasSum_sum fun k (_ : k ∈ range N) ↦
    (hasSum_iteratedDeriv_logDeriv_riemannXi_one (k := k + 1) (by omega)).mul_left
      ((N + 1).choose (k + 1 + 1) / (k + 1)! : ℂ)
  have H := H1.add (hasSum_re_logDeriv_riemannXi_one.mul_left ((N : ℝ) + 1))
  rw [sum_range_succ']
  convert H using 1
  · funext ρ
    -- `1` is not a zero, as `ξ(1) = 1/2`
    have hρ : (ρ : ℂ) ≠ 1 := fun h ↦ ρ.property
      ((differentiable_zetaEntireCompletion.analyticAt _).divisor_apply_eq_zero
        (by simp [h, zetaEntireCompletion_one]))
    rw [one_sub_div_sub_one_pow_eq N hρ]
    simp only [mul_left_comm _ ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℂ),
      ← mul_sum]
    -- take real parts: the multiplicity and `N + 1` are real
    rw [← ofReal_natCast ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat),
      show (N + 1 : ℂ) = ((N + 1 : ℝ) : ℂ) by push_cast; rfl, add_re, re_ofReal_mul,
      re_ofReal_mul]
    ring
  · simp [re_sum, mul_re]

/-- *Li's derivative formula.* For $`n \ge 1`, the {lean}`n`-th Li coefficient is
$`\lambda_n = \frac{1}{(n-1)!} \frac{d^n}{ds^n} \left[ s^{n-1} \log \xi(s) \right]` at $`s = 1`,
with {name}`log` the principal branch ($`\xi(1) = 1/2`). At $`n = 0` the formula fails:
$`\lambda_0 = 0`, while the right side is $`\log \xi(1) = -\log 2`. -/
theorem liCoeff_eq_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) :
    (liCoeff n : ℂ) =
      iteratedDeriv n (fun s ↦ s ^ (n - 1) * log (riemannXi s)) 1 / ((n - 1)! : ℂ) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial_eq_sum]
  have hsupp : Function.support (fun ρ : ℂ ↦
      ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
        (1 - (ρ / (ρ - 1)) ^ (N + 1)).re) ⊆
          (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support := fun ρ hρ h0 ↦
    hρ (by simp [h0])
  refine Complex.ext ?_ ?_
  -- the real part is the sum over the zeros defining `λ_{N+1}`
  · rw [ofReal_re, liCoeff_eq_tsum, ← (hasSum_re_one_sub_div_sub_one_pow N).tsum_eq]
    simp only [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion]
    exact (tsum_subtype_eq_of_support_subset hsupp).symm
  -- the imaginary part vanishes, since the derivatives of `ξ'/ξ` at `1` are real
  simp [im_sum, mul_im, im_iteratedDeriv_logDeriv_riemannXi_one]

/-- *The Bombieri–Lagarias arithmetic formula* for Li's coefficients: for $`n \ge 1`,
$`\lambda_n = 1 - (n/2)(\gamma + \log 4\pi) + \sum_{j=2}^{n} (-1)^j C(n, j)(1 - 2^{-j}) \zeta(j) - \sum_{j=1}^{n} C(n, j) \eta_{j-1}`,
with $`\eta_j = \operatorname{zetaLogDerivCoeff}(j)`. The hypothesis $`n \ge 1` is needed: at
$`n = 0` the left side is $`0` and the right side is $`1`. -/
theorem liCoeff_eq_arithmetic {n : ℕ} (hn : 1 ≤ n) :
    (liCoeff n : ℂ) =
      1 - (n : ℂ) / 2 * ((Real.eulerMascheroniConstant + Real.log (4 * π) : ℝ) : ℂ) +
        ∑ j ∈ Icc 2 n, (-1) ^ j * (n.choose j : ℂ) * (1 - 1 / 2 ^ j) * riemannZeta j -
        ∑ j ∈ range n, (n.choose (j + 1) : ℂ) * zetaLogDerivCoeff j :=
  (liCoeff_eq_iteratedDeriv hn).trans (iteratedDeriv_pow_mul_log_riemannXi_one_div_factorial hn)

end TauCeti.LFunctions
