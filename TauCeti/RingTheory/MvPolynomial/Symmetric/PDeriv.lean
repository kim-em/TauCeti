/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial derivatives of the elementary symmetric polynomials

For a family $`\mu : \sigma \to R` and a variable $`i`, write $`\sigma_k(\mu)` for the value of the
elementary symmetric polynomial $`e_k` at $`\mu`, and
$`\sigma_{k;i}(\mu) = \sigma_k(\mu)|_{\mu_i = 0}` for its value with the $`i`-th entry set to zero,
which is $`e_k` of the remaining entries. Since $`e_{k+1}` is affine in each variable,

$`\sigma_{k+1}(\mu) = \mu_i \sigma_{k;i}(\mu) + \sigma_{k+1;i}(\mu)`

({name}`TauCeti.aeval_esymm_succ_eq_mul_add`), and the partial derivative of $`e_{k+1}` in $`X_i` is
$`e_k` with $`X_i` set to zero, that is $`\partial \sigma_{k+1}/\partial \mu_i = \sigma_{k;i}`.
Summing the partial derivatives against the variables gives Euler's identity
$`\sum_i \mu_i \sigma_{k;i}(\mu) = (k + 1) \sigma_{k+1}(\mu)`, and summing them alone gives
$`\sum_i \sigma_{k;i}(\mu) = (n - k) \sigma_k(\mu)` for $`n` variables
({name}`TauCeti.sum_eval_update_zero_esymm`). The recurrence and this last sum are purely algebraic
and live with the other identities of the elementary symmetric functions in
{module}`TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary`.

These are the identities through which the elementary symmetric functions enter the theory of the
Gårding cones $`\Gamma_k = \{\sigma_1 > 0, \ldots, \sigma_k > 0\}` and of the complex Hessian
equations, whose linearisation involves the partial derivatives $`\sigma_{k-1;i}` of $`\sigma_k`.

## Main results

* {forward}`TauCeti.pderiv_esymm_succ` and {forward}`TauCeti.eval_pderiv_esymm_succ`:
  $`\partial e_{k+1}/\partial X_i` is $`e_k` with $`X_i` set to zero, and its value at $`\mu` is
  $`\sigma_{k;i}(\mu)`.
* {forward}`TauCeti.sum_pderiv_esymm_succ`: $`\sum_i \partial e_{k+1}/\partial X_i = (n - k) e_k` in
  $`n` variables.
* {forward}`TauCeti.sum_mul_eval_update_zero_esymm`: Euler's identity
  $`\sum_i \mu_i \sigma_{k;i}(\mu) = (k + 1) \sigma_{k+1}(\mu)`.
* {forward}`MvPolynomial.IsSymmetric.rename_pderiv`: for symmetric $`f`, renaming
  $`\partial f/\partial X_i` by a permutation $`\tau` gives $`\partial f/\partial X_{\tau i}`.

## References

* J. Spruck, _Geometric aspects of the theory of fully nonlinear elliptic equations_, in *Global
  theory of minimal surfaces*, Clay Math. Proc. *2* (2005), 283–309, §2.
* S. Dinew and S. Kołodziej, _A priori estimates for complex Hessian equations_, Anal. PDE *7*
  (2014), 227–244, §1.
-/

public section

open Finset Function MvPolynomial

namespace TauCeti

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- *The partial derivatives of the elementary symmetric polynomials*:
$`\partial e_{k+1}/\partial X_i` is $`e_k` with the variable $`X_i` set to zero, that is, $`e_k` of
the variables other than $`X_i`. -/
theorem pderiv_esymm_succ (i : σ) (k : ℕ) :
    pderiv i (esymm σ R (k + 1)) = aeval (update X i 0 : σ → MvPolynomial σ R) (esymm σ R k) := by
  have h0 : ∀ m, pderiv i (aeval (update X i 0 : σ → MvPolynomial σ R) (esymm σ R m)) = 0 := by
    intro m
    rw [pderiv_aeval]
    refine sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [update_of_ne hj, pderiv_X_of_ne hj]
  conv_lhs => rw [← aeval_X_left_apply (esymm σ R (k + 1)), aeval_esymm_succ_eq_mul_add X i k]
  simp [h0]

/-- *The partial derivatives of the elementary symmetric functions*, evaluated:
$`\partial \sigma_{k+1}/\partial \mu_i (\mu) = \sigma_{k;i}(\mu)`, the value of $`e_k` with the
{lean}`i`-th entry of {lean}`μ` set to zero. -/
@[simp]
theorem eval_pderiv_esymm_succ (μ : σ → R) (i : σ) (k : ℕ) :
    eval μ (pderiv i (esymm σ R (k + 1))) = eval (update μ i 0) (esymm σ R k) := by
  have h : (fun j ↦ aeval μ (update X i 0 j : MvPolynomial σ R)) = update μ i 0 := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [pderiv_esymm_succ, ← aeval_eq_eval, comp_aeval_apply, h, aeval_eq_eval]

omit [DecidableEq σ] in
/-- *The derivative of $`e_{k+1}` in the direction $`(1, \ldots, 1)`*: in $`n` variables,
$`\sum_i \partial e_{k+1}/\partial X_i = (n - k) e_k`. -/
theorem sum_pderiv_esymm_succ (k : ℕ) :
    ∑ i, pderiv i (esymm σ R (k + 1)) = ((Fintype.card σ - k : ℕ) : R) • esymm σ R k := by
  classical
  -- Evaluate `∑_i σ_{k;i}(μ) = (n - k) σ_k(μ)` at the variables, in the ring of polynomials.
  have h := sum_eval_update_zero_esymm (X : σ → MvPolynomial σ R) k
  simp_rw [pderiv_esymm_succ]
  simp only [esymm, map_sum, map_prod, eval_X, aeval_X] at h ⊢
  rw [h, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- *Euler's identity for the elementary symmetric functions*:
$`\sum_i \mu_i \sigma_{k;i}(\mu) = (k + 1) \sigma_{k+1}(\mu)`, where $`\sigma_{k;i}(\mu)` is the
value of $`e_k` with the $`i`-th entry of {lean}`μ` set to zero. -/
theorem sum_mul_eval_update_zero_esymm (μ : σ → R) (k : ℕ) :
    ∑ i, μ i * eval (update μ i 0) (esymm σ R k) = (k + 1) * eval μ (esymm σ R (k + 1)) := by
  have h := congrArg (MvPolynomial.eval μ)
    (isHomogeneous_esymm (σ := σ) (R := R) (k + 1)).sum_X_mul_pderiv
  simpa [nsmul_eq_mul] using h

end TauCeti

namespace MvPolynomial.IsSymmetric

variable {σ R : Type*} [CommSemiring R]

/-- *Partial derivatives of a symmetric polynomial are permuted with the variables*: renaming
$`\partial f/\partial X_i` by a permutation {lean}`τ` gives $`\partial f/\partial X_{\tau i}`. -/
theorem rename_pderiv {f : MvPolynomial σ R} (hf : f.IsSymmetric) (τ : Equiv.Perm σ) (i : σ) :
    rename τ (pderiv i f) = pderiv (τ i) f := by
  rw [← pderiv_rename τ.injective, hf τ]

end MvPolynomial.IsSymmetric
