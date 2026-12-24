/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.CFunction
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Pow
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Growth of the Jacobi function at infinity

For complex $`\alpha`, $`\beta`, $`\lambda` put $`\rho = \alpha + \beta + 1`. In the half-plane
$`\operatorname{Im} \lambda < 0` the Jacobi function $`\varphi_\lambda^{(\alpha,\beta)}` grows like
$`c(\lambda) e^{(i\lambda - \rho) t}` as $`t \to \infty`:

$`\varphi_\lambda(t) e^{(\rho - i\lambda) t} \to c(\lambda)`,

where $`c` is the Harish-Chandra $`c`-function {name}`TauCeti.cFunction`. At the parameters where
$`c(\lambda) = 0` the limit is $`0`, and the function is of smaller order than
$`e^{(i\lambda - \rho) t}`. If $`\alpha + 1 \in \{0, -1, -2, \ldots\}` both $`\varphi_\lambda` and
$`c(\lambda)` are the junk value $`0` of $`\Gamma(\alpha + 1)`.

Since $`\varphi_{-\lambda} = \varphi_\lambda`, the same statement at $`-\lambda` gives the behaviour
$`\varphi_\lambda(t) e^{(\rho + i\lambda) t} \to c(-\lambda)` in the half-plane
$`\operatorname{Im} \lambda > 0`. On the real line neither exponential dominates, and there is no
limit in general.

The proof does not use the connection formula
$`\varphi_\lambda = c(\lambda) \Phi_\lambda + c(-\lambda) \Phi_{-\lambda}`. Pfaff's transformation
puts the Gauss function at the argument $`\tanh^2 t`, with a power of
{forward_lean (ns := Complex)}`cosh t` that combines with the exponential to
$`(1 + \tanh t)^{\rho - i\lambda}`:

$`\varphi_\lambda(t) e^{(\rho - i\lambda) t} = (1 + \tanh t)^{\rho - i\lambda} F\left(\frac{\rho - i\lambda}{2}, \frac{\alpha - \beta + 1 - i\lambda}{2}; \alpha + 1; \tanh^2 t\right)`.

As $`t \to \infty` the power tends to $`2^{\rho - i\lambda}`, and the Gauss function tends to its
value at $`1`, given by Gauss's summation theorem since
$`\operatorname{Re}(i\lambda) = -\operatorname{Im} \lambda > 0`.

## Main results

* {forward}`Complex.jacobiFunction_mul_exp`: the product
  $`\varphi_\lambda(t) e^{(\rho - i\lambda) t}` as a function of
  {forward_lean (ns := Complex)}`tanh t`.
* {forward}`Complex.tendsto_jacobiFunction_mul_exp`:
  $`\varphi_\lambda(t) e^{(\rho - i\lambda) t} \to c(\lambda)` for $`\operatorname{Im} \lambda < 0`.

## References

* A. U. Klimyk and N. Ja. Vilenkin, _Representations of Lie groups and special functions_, in
  _Representation Theory and Noncommutative Harmonic Analysis II_, Encyclopaedia of
  Mathematical Sciences 59, Springer, 1995, Part II, Ch. 5, §2.4.
* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 2,
  Kluwer, 1993, §11.4.6, (4)–(10), pp. 348–350.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1, (8.4)–(8.5), p. 172.

The limit and its proof are adapted from B. Braams,
[lean-SFVK](https://github.com/bjbraams/lean-SFVK) ({url}`https://github.com/bjbraams/lean-SFVK`),
file SFVK/RankOne/JacobiAsymptotics.lean
({forward (full := Complex.tendsto_jacobiFunction_mul_exp)}`tendsto_jacobiFunction_mul_exp`),
rewritten for the regularized Gauss function {name}`Complex.regularizedGaussHGFun` on the unit disc.
-/

public section

open Filter TauCeti
open scoped Topology

namespace Complex

/-- The Jacobi function times $`e^{(\rho - i\lambda) t}`, with $`\rho = \alpha + \beta + 1`, as a
function of {lean}`tanh t`:
$`\varphi_\lambda(t) e^{(\rho - i\lambda) t} = (1 + \tanh t)^{\rho - i\lambda} \Gamma(\alpha + 1) \mathbf{F}(a, b; \alpha + 1; \tanh^2 t)`
with $`a = (\rho - i\lambda)/2` and $`b = (\alpha - \beta + 1 - i\lambda)/2`, for all complex
{lean}`α`, {lean}`β`, $`\lambda` and real {lean}`t`. -/
theorem jacobiFunction_mul_exp (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t) =
      (1 + (Real.tanh t : ℂ)) ^ (α + β + 1 - I * lam) *
        (Gamma (α + 1) * regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
          ((α - β + 1 - I * lam) / 2) (α + 1) ((Real.tanh t : ℂ) ^ 2)) := by
  -- By evenness in `λ`, Pfaff's form at `-λ` has the parameters `(ρ - iλ)/2` and
  -- `(α - β + 1 - iλ)/2`, and the prefactor `(cosh t)^{-(ρ - iλ)}`.
  have ha : (α + β + 1 + I * -lam) / 2 = (α + β + 1 - I * lam) / 2 := by ring
  have hb : α + 1 - (α + β + 1 - I * -lam) / 2 = (α - β + 1 - I * lam) / 2 := by ring
  have he : exp (-(2 * Real.log (Real.cosh t)) * ((α + β + 1 - I * lam) / 2)) =
      exp (-((α + β + 1 - I * lam) * Real.log (Real.cosh t))) := by
    congr 1
    ring
  rw [← jacobiFunction_neg_spectral, jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha,
    hb, he, one_add_ofReal_tanh_cpow]
  ring

/-- *Growth of the Jacobi function at infinity*: for complex {lean}`α`, {lean}`β` and
$`\operatorname{Im} \lambda < 0`, $`\varphi_\lambda(t) e^{(\rho - i\lambda) t} \to c(\lambda)` as
$`t \to \infty`, where $`\rho = \alpha + \beta + 1` and $`c` is the Harish-Chandra $`c`-function. If
$`\alpha + 1` is a pole of $`\Gamma`, both sides are the junk value $`0`. -/
theorem tendsto_jacobiFunction_mul_exp (α β lam : ℂ) (hlam : lam.im < 0) :
    Tendsto (fun t : ℝ => jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t))
      atTop (𝓝 (cFunction α β lam)) := by
  simp only [jacobiFunction_mul_exp]
  -- the power of `1 + tanh t` tends to the power of `2`
  have hpow : Tendsto (fun t : ℝ => (1 + (Real.tanh t : ℂ)) ^ (α + β + 1 - I * lam)) atTop
      (𝓝 (2 ^ (α + β + 1 - I * lam))) := by
    have h : Tendsto (fun t : ℝ => 1 + (Real.tanh t : ℂ)) atTop (𝓝 2) := by
      simpa only [ofReal_one, one_add_one_eq_two] using
        Real.tendsto_tanh_atTop.ofReal.const_add 1
    exact (continuousAt_cpow_const (by simp)).tendsto.comp h
  -- the Gauss function tends to its value at `1`
  have htanh : Tendsto (fun t : ℝ => (Real.tanh t : ℂ) ^ 2) atTop (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · simpa only [ofReal_one, one_pow] using Real.tendsto_tanh_atTop.ofReal.pow 2
    · rw [mem_ball_zero_iff, ← ofReal_pow, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact Real.tanh_sq_lt_one t
  -- the parameters of the Gauss function and of `c(λ)`
  have hsum : (α + β + 1 - I * lam) / 2 + (α - β + 1 - I * lam) / 2 = α + 1 - I * lam := by ring
  have h₁ : α + 1 - (α + β + 1 - I * lam) / 2 - (α - β + 1 - I * lam) / 2 = I * lam := by ring
  have h₂ : α + 1 - (α + β + 1 - I * lam) / 2 = (I * lam + α - β + 1) / 2 := by ring
  have h₃ : α + 1 - (α - β + 1 - I * lam) / 2 = (I * lam + (α + β + 1)) / 2 := by ring
  have hre : ((α + β + 1 - I * lam) / 2 + (α - β + 1 - I * lam) / 2).re < (α + 1).re := by
    rw [hsum, sub_re, I_mul_re]
    linarith
  have hGauss := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one hre).comp htanh
  rw [Function.comp_def] at hGauss
  convert hpow.mul (hGauss.const_mul (Gamma (α + 1))) using 2
  rw [cFunction_def, h₁, h₂, h₃]
  ring

end Complex
