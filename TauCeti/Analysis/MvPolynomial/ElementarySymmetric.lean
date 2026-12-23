/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of the elementary symmetric functions

Over a nontrivially normed field $`\mathbb{k}`, the elementary symmetric function
$`\sigma_{k+1}(\mu) = e_{k+1}(\mu)` of $`\mu : \sigma \to \mathbb{k}` is differentiable, and its
partial derivative in the $`i`-th coordinate is $`\sigma_{k;i}(\mu)`, the value of $`e_k` with the
$`i`-th entry of $`\mu` set to zero:

$`\partial\sigma_{k+1}/\partial\mu_i = \sigma_{k;i}`.

This is the analytic form of {name}`TauCeti.eval_pderiv_esymm_succ`. It is the gradient of
$`\sigma_{k+1}` that enters the ellipticity of the Hessian operators $`\sigma_k^{1/k}` on the
Gårding cones and the concavity of Hessian quotients. The derivative of $`\sigma_0 = 1` is zero
({name}`MvPolynomial.esymm_zero`).

## Main results

* {forward}`TauCeti.hasFDerivAt_eval_esymm_succ`: the Fréchet derivative of $`\sigma_{k+1}` at
  $`\mu` is $`v \mapsto \sum_i \sigma_{k;i}(\mu) v_i`.
* {forward}`TauCeti.fderiv_eval_esymm_succ_single`: the partial derivative
  $`\partial\sigma_{k+1}/\partial\mu_i (\mu)` is $`\sigma_{k;i}(\mu)`.
-/

public section

open Function MvPolynomial

namespace TauCeti

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ] [DecidableEq σ]

/-- *The derivative of an elementary symmetric function*: the Fréchet derivative of $`\sigma_{k+1}`
at {lean}`μ` is $`v \mapsto \sum_i \sigma_{k;i}(\mu) v_i`, where $`\sigma_{k;i}(\mu)` is the value
of $`e_k` with the $`i`-th entry of {lean}`μ` set to zero. -/
theorem hasFDerivAt_eval_esymm_succ (μ : σ → 𝕜) (k : ℕ) :
    HasFDerivAt (fun ν ↦ eval ν (esymm σ 𝕜 (k + 1)))
      (∑ i, eval (update μ i 0) (esymm σ 𝕜 k) •
        (ContinuousLinearMap.proj i : (σ → 𝕜) →L[𝕜] 𝕜)) μ := by
  simpa only [eval_pderiv_esymm_succ] using (esymm σ 𝕜 (k + 1)).hasFDerivAt_eval μ

/-- *The partial derivatives of an elementary symmetric function*:
$`\partial\sigma_{k+1}/\partial\mu_i (\mu) = \sigma_{k;i}(\mu)`, the value of $`e_k` with the
{lean}`i`-th entry of {lean}`μ` set to zero. -/
@[simp]
theorem fderiv_eval_esymm_succ_single (μ : σ → 𝕜) (i : σ) (k : ℕ) :
    fderiv 𝕜 (fun ν ↦ eval ν (esymm σ 𝕜 (k + 1))) μ (Pi.single i 1) =
      eval (update μ i 0) (esymm σ 𝕜 k) := by
  simp [(hasFDerivAt_eval_esymm_succ μ k).fderiv, Pi.single_apply]

/-- The restriction of the elementary symmetric function of degree $`j + 1` to the coordinate
line through {lean}`μ` in direction {lean}`i` has derivative $`\sigma_{j;i}(\mu)` at zero. -/
theorem hasDerivAt_esymm_coordinate (μ : σ → 𝕜) (i : σ) (j : ℕ) :
    HasDerivAt (fun t : 𝕜 ↦ eval (μ + t • Pi.single i 1) (esymm σ 𝕜 (j + 1)))
      (eval (update μ i 0) (esymm σ 𝕜 j)) 0 := by
  simp_rw [eval_add_smul_single_esymm_succ]
  simpa only [id_eq, one_mul] using
    ((HasDerivAt.const_add (μ i) (hasDerivAt_id (0 : 𝕜))).mul_const
      (eval (update μ i 0) (esymm σ 𝕜 j))).add_const
      (eval (update μ i 0) (esymm σ 𝕜 (j + 1)))

end TauCeti
