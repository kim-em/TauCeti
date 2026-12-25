/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Fourier.MeanSquare
import scripts.DocRoles

set_option doc.verso true

/-!
# Bernstein's inequality in $`L^2` for trigonometric polynomials

The trigonometric polynomial of degree $`N` with coefficients $`c : \mathbb{Z} \to \mathbb{C}` is
$`\operatorname{fourierPoly}(N, c, x) = \sum_{|j| \le N} c_j e^{ijx}`. Its derivatives are again
trigonometric polynomials, $`\varphi^{(m)} = \sum_{|j| \le N} (ij)^m c_j e^{ijx}`, and Parseval's
identity for finite sums $`\int_0^{2\pi} |\varphi|^2 = 2\pi \sum_{|j| \le N} |c_j|^2` is the case of
a full period of the mean-square identity
{name}`TauCeti.ofReal_intervalIntegral_norm_sum_mul_exp_sq`. Hence *Bernstein's inequality in
$`L^2`*: $`\int_0^{2\pi} |\varphi^{(m)}|^2 \le N^{2m} \int_0^{2\pi} |\varphi|^2`, the inverse
inequality of Fourier spectral methods.

## Main results

* {forward}`TauCeti.fourierPoly`: the trigonometric polynomial $`\sum_{|j| \le N} c_j e^{ijx}`, with
  {forward}`TauCeti.fourierPoly_def`, {forward}`TauCeti.differentiable_fourierPoly` and
  {forward}`TauCeti.continuous_fourierPoly`;
* {forward}`TauCeti.iteratedDeriv_fourierPoly`: its $`m`-th derivative has coefficients
  $`(ij)^m c_j`;
* {forward}`TauCeti.integral_norm_fourierPoly_sq`:
  $`\int_0^{2\pi} |\varphi|^2 = 2\pi \sum_{|j| \le N} |c_j|^2`;
* {forward}`TauCeti.bernstein_fourierPoly`:
  $`\int_0^{2\pi} |\varphi^{(m)}|^2 \le N^{2m} \int_0^{2\pi} |\varphi|^2`.

## References

* J. Shen, T. Tang, L.-L. Wang, _Spectral Methods: Algorithms, Analysis and Applications_,
  Springer, 2011, Lemma 2.5, (2.44), p. 33.
* C. Canuto, M. Y. Hussaini, A. Quarteroni, T. A. Zang, *Spectral Methods: Fundamentals in Single
  Domains*, Springer, 2006, (5.1.5), p. 268.
-/

public section

noncomputable section

open Complex Finset
open scoped Real ComplexConjugate

namespace TauCeti

/-- The trigonometric polynomial $`x \mapsto \sum_{|j| \le N} c_j e^{ijx}`. -/
def fourierPoly (N : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(N : ℤ)) N, c j * exp (j * x * I)

/-- {lean}`fourierPoly N c x` is the sum $`\sum_{|j| \le N} c_j e^{ijx}`. -/
theorem fourierPoly_def (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierPoly N c x = ∑ j ∈ Icc (-(N : ℤ)) N, c j * exp (j * x * I) := (rfl)

/-- The derivative of $`\sum_{|j| \le N} c_j e^{ijx}` is $`\sum_{|j| \le N} ij c_j e^{ijx}`. -/
theorem hasDerivAt_fourierPoly (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fourierPoly N c) (fourierPoly N (fun j ↦ j * I * c j) x) x := by
  have h (j : ℤ) : HasDerivAt (fun y : ℝ ↦ c j * exp (j * y * I))
      (j * I * c j * exp (j * x * I)) x := by
    have := ((((hasDerivAt_id' x).ofReal_comp).const_mul (j : ℂ)).mul_const I).cexp.const_mul (c j)
    convert this using 1
    push_cast
    ring
  exact HasDerivAt.fun_sum fun j _ ↦ h j

/-- A trigonometric polynomial is differentiable. -/
@[fun_prop]
theorem differentiable_fourierPoly (N : ℕ) (c : ℤ → ℂ) : Differentiable ℝ (fourierPoly N c) :=
  fun x ↦ (hasDerivAt_fourierPoly N c x).differentiableAt

/-- A trigonometric polynomial is continuous. -/
@[fun_prop]
theorem continuous_fourierPoly (N : ℕ) (c : ℤ → ℂ) : Continuous (fourierPoly N c) :=
  (differentiable_fourierPoly N c).continuous

/-- The {lean}`m`-th derivative of $`\sum_{|j| \le N} c_j e^{ijx}` is
$`\sum_{|j| \le N} (ij)^m c_j e^{ijx}`. -/
theorem iteratedDeriv_fourierPoly (N : ℕ) (c : ℤ → ℂ) (m : ℕ) :
    iteratedDeriv m (fourierPoly N c) = fourierPoly N fun j ↦ (j * I) ^ m * c j := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', funext fun x ↦ (hasDerivAt_fourierPoly N c x).deriv, ih]
    congr 1
    funext j
    ring

/-- *Parseval's identity for trigonometric polynomials*:
$`\int_0^{2\pi} \left|\sum_{|j| \le N} c_j e^{ijx}\right|^2 dx = 2\pi \sum_{|j| \le N} |c_j|^2`. -/
theorem integral_norm_fourierPoly_sq (N : ℕ) (c : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..2 * π, ‖fourierPoly N c x‖ ^ 2 =
      2 * π * ∑ j ∈ Icc (-(N : ℤ)) N, ‖c j‖ ^ 2 := by
  apply ofReal_injective
  -- Over a full period every phase `e^{2πij}` equals `1`, so the boundary terms cancel.
  have he (j : ℤ) : exp ((j : ℂ) * ((2 * π : ℝ) : ℂ) * I) = 1 := by
    convert exp_int_mul_two_pi_mul_I j using 2
    push_cast
    ring
  have h := ofReal_intervalIntegral_norm_sum_mul_exp_sq (Icc (-(N : ℤ)) N) c (fun j ↦ (j : ℝ))
    Int.cast_injective.injOn 0 (2 * π)
  simp only [he, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one, sub_self, zero_div,
    add_zero, sub_zero, ofReal_intCast] at h
  simp only [fourierPoly_def]
  rw [h]
  push_cast
  ring

/-- *Bernstein's inequality in $`L^2`*: for a trigonometric polynomial $`\varphi` of degree
{lean}`N`, $`\int_0^{2\pi} |\varphi^{(m)}|^2 \le N^{2m} \int_0^{2\pi} |\varphi|^2`. -/
theorem bernstein_fourierPoly (N : ℕ) (c : ℤ → ℂ) (m : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, ‖iteratedDeriv m (fourierPoly N c) x‖ ^ 2 ≤
      (N : ℝ) ^ (2 * m) * ∫ x in (0 : ℝ)..2 * π, ‖fourierPoly N c x‖ ^ 2 := by
  rw [iteratedDeriv_fourierPoly, integral_norm_fourierPoly_sq, integral_norm_fourierPoly_sq,
    mul_left_comm]
  gcongr 2 * π * ?_
  rw [mul_sum]
  gcongr with j hj
  simp only [norm_mul, norm_pow, norm_I, norm_intCast, mul_pow, one_pow, mul_one, ← pow_mul,
    mul_comm m 2]
  gcongr
  exact_mod_cast abs_le.2 (mem_Icc.1 hj)

end TauCeti
