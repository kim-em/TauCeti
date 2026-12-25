/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Ensemble
public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Vandermonde
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinantal ensembles of polynomials times a weight

An orthogonal polynomial ensemble is the finite determinantal ensemble of functions
$`\varphi_i(x) = p_i(x) g(x)`, $`i < n`, where $`p_i` is a polynomial of degree at most $`i` and
$`g` is the square root of a weight. Since the coefficient of $`x^j` in $`p_i` vanishes for
$`j > i`, the evaluation determinant reduces to a Vandermonde determinant
({name}`Matrix.det_eval_mul_eq_prod_coeff_mul_prod_mul_det_vandermonde`):

$`\det [p_i(x_j) g(x_j)] = \prod_i c_i \prod_j g(x_j) \prod_{i<j} (x_j - x_i)`,

where $`c_i` is the coefficient of $`x^i` in $`p_i`. So the determinantal density
$`|\det [\varphi_i(x_j)]|^2 / n!` is
$`|\prod_i c_i|^2 \prod_j |g(x_j)|^2 \prod_{i<j} |x_i - x_j|^2 / n!`: up to a constant, the weight
$`\prod_j |g(x_j)|^2` times the squared Vandermonde determinant, the eigenvalue density of the
classical unitary ensembles (Anderson–Guionnet–Zeitouni, Lemma 3.2.2 and its proof). The scalars are
real or complex ({name}`RCLike`), so particles on the line and in the plane are covered.

When the functions are normalized, $`\varphi_i(x) = p_i(x) g(x) / a_i`, the constant moves into the
denominator, and when $`a_i = \sqrt{h}_i` for the squared norms $`h_i` of an orthogonal system
$`(p_i)` on the line, the finite-rank kernel $`\sum_{k \le n} \varphi_k(x) \varphi_k(y)` of the
ensemble is the Christoffel–Darboux kernel of the $`p_k` between the weights $`g(x)` and $`g(y)`.

## Main results

* {forward}`TauCeti.determinantalDensity_eval_mul`: the determinantal density of the functions
  $`p_i(x) g(x)`.
* {forward}`TauCeti.determinantalDensity_of_eq_eval_mul_div`: the determinantal density of the
  functions $`p_i(x) g(x) / a_i`.
* {forward}`TauCeti.finiteRankKernel_eq_mul_cdKernel`: the finite-rank kernel of the functions
  $`p_k(x) g(x) / \sqrt{h}_k` is $`g(x) g(y)` times the Christoffel–Darboux kernel.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_,
  Cambridge University Press (2010), §3.2.1, Lemma 3.2.2.
-/

public section

noncomputable section

open Matrix MeasureTheory Polynomial
open scoped Nat

namespace TauCeti

variable {n : ℕ}

/-- *The determinantal density of polynomials times a weight*: if $`p_i` has degree at most $`i`,
the density of the functions $`p_i(x) g(x)` is
$`|\prod_i c_i|^2 \prod_j |g(x_j)|^2 |\det V(x)|^2 / n!`, where $`c_i` is the coefficient of $`x^i`
in $`p_i`. -/
theorem determinantalDensity_eval_mul {𝕜 : Type*} [RCLike 𝕜] (p : Fin n → 𝕜[X])
    (hp : ∀ i, (p i).natDegree ≤ i) (g : 𝕜 → 𝕜) (x : Fin n → 𝕜) :
    determinantalDensity (fun i y ↦ (p i).eval y * g y) x =
      ‖∏ i, (p i).coeff i‖ ^ 2 * (∏ j, ‖g (x j)‖ ^ 2) * ‖det (vandermonde x)‖ ^ 2 / n ! := by
  rw [determinantalDensity_def, det_eval_mul_eq_prod_coeff_mul_prod_mul_det_vandermonde p hp,
    Fintype.card_fin, norm_mul, norm_mul, norm_prod _ fun j ↦ g (x j), mul_pow, mul_pow,
    Finset.prod_pow]

/-- *The determinantal density of normalized polynomials times a weight*: if $`p_i` has degree at
most $`i` and $`f_i(y) = p_i(y) g(y) / a_i`, the density of the $`f_i` is
$`\prod_j |g(x_j)|^2 |\det V(x)|^2 / (n! \prod_i |a_i|^2 / |c_i|^2)`, where $`c_i` is the
coefficient of $`x^i` in $`p_i`. -/
theorem determinantalDensity_of_eq_eval_mul_div {𝕜 : Type*} [RCLike 𝕜] {p : Fin n → 𝕜[X]}
    (hp : ∀ i, (p i).natDegree ≤ i) {g : 𝕜 → 𝕜} {a : Fin n → 𝕜} {f : Fin n → 𝕜 → 𝕜}
    (hf : ∀ i y, f i y = (p i).eval y * g y / a i) (x : Fin n → 𝕜) :
    determinantalDensity f x =
      (∏ j, ‖g (x j)‖ ^ 2) * ‖det (vandermonde x)‖ ^ 2 /
        (n ! * ∏ i, ‖a i‖ ^ 2 / ‖(p i).coeff i‖ ^ 2) := by
  have hf' : f = fun i y ↦ (C (a i)⁻¹ * p i).eval y * g y := by
    funext i y
    rw [hf, eval_mul, eval_C]
    ring
  have hc : ‖∏ i, (C (a i)⁻¹ * p i).coeff i‖ ^ 2 =
      (∏ i, ‖a i‖ ^ 2 / ‖(p i).coeff i‖ ^ 2)⁻¹ := by
    rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coeff_C_mul, norm_mul, norm_inv, inv_div]
    ring
  rw [hf', determinantalDensity_eval_mul _ (fun i ↦ (natDegree_C_mul_le _ _).trans (hp i)), hc]
  ring

/-- *The kernel of normalized orthogonal polynomials times a weight*: if
$`f_k(z) = p_k(z) g(z) / \sqrt{h}_k` for $`k \le n`, where $`h_k` is the squared norm of $`p_k` for
{lean}`μ`, then $`\sum_{k \le n} f_k(x) f_k(y) = g(x) g(y) K_n(x, y)` for the Christoffel–Darboux
kernel $`K_n` of the $`p_k`. -/
theorem finiteRankKernel_eq_mul_cdKernel {μ : Measure ℝ} {p : ℕ → ℝ[X]} {g : ℝ → ℝ}
    {f : Fin (n + 1) → ℝ → ℝ}
    (hf : ∀ k z, f k z = (p k).eval z * g z / √(OrthogonalPolynomials.normSq μ p k)) (x y : ℝ) :
    finiteRankKernel f x y = g x * g y * OrthogonalPolynomials.cdKernel μ p n x y := by
  rw [finiteRankKernel_def, OrthogonalPolynomials.cdKernel_def, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hf, hf, star_trivial, div_mul_div_comm,
    Real.mul_self_sqrt (OrthogonalPolynomials.normSq_nonneg μ p k)]
  ring

end TauCeti
