/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gamma kernel of the affine group and its composition law

The affine group of the line acts on functions on the half-line $`(0, \infty)` by
$`(R_\lambda(a, b) f)(x) = e^{\lambda b x} f(a x)`. Under the Mellin transform this action becomes
an integral operator along a vertical line, whose kernel is the *Gamma kernel*

$`K_\lambda(a, b; w, z) = \Gamma(w - z) a^{-w} (-\lambda b/a)^{z-w} / (2\pi i)`

(Vilenkin–Klimyk, Vol. 1, §3.4.2 (10), p. 131), with the principal power. This file defines the
kernel and proves its composition law along $`g(1, b) g(1, 1) = g(1, b + 1)`: for $`b > 0`, every
complex $`\lambda` and real $`c` with $`\operatorname{Re} z < c < \operatorname{Re} w`,

$`K_\lambda(1, b + 1; w, z) = i \int K_\lambda(1, b; w, c + is) K_\lambda(1, 1; c + is, z)\, ds`

(Vilenkin–Klimyk, Vol. 1, §3.4.5 (1)–(2), p. 135). The principal powers factor as
$`(-\lambda\beta)^s = \beta^s (-\lambda)^s` for real $`\beta > 0`, which removes $`\lambda`; after
the shift $`s \mapsto s + \operatorname{Im} w` the identity is the Mellin–Barnes integral of
$`(1 + b)^{-(w-z)}` ({name}`Complex.integral_Gamma_add_mul_Gamma_neg_mul_cpow`), which is the
addition formula of the Gamma function,
$`\Gamma(W) (t/(t + 1))^W = (1/2\pi) \int \Gamma(W - c' - is) \Gamma(c' + is) t^{c' + is}\, ds` for
$`t > 0` and $`0 < c' < \operatorname{Re} W` (§3.4.5 (3)). At $`\lambda = 0` both sides vanish.

## Main declarations

* {forward}`TauCeti.affineGammaKernel`: the Gamma kernel
  $`\Gamma(w - z) a^{-w} (-\lambda b/a)^{z-w} / (2\pi i)`, with its form at $`a = 1`
  ({forward}`TauCeti.affineGammaKernel_one`).
* {forward}`TauCeti.affineGammaKernel_composition`: the composition law of the Gamma kernels.

## References

* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §3.4.2 (10), p. 131, and §3.4.5 (1)–(5), p. 135.
* A. U. Klimyk and N. Ja. Vilenkin, _Representations of Lie groups and special functions_, in
  _Representation Theory and Noncommutative Harmonic Analysis II_, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §3.1, p. 218.

The definition of the kernel is adapted from the lean-SFVK project (B. Braams,
[bjbraams/lean-SFVK](https://github.com/bjbraams/lean-SFVK),
{url}`https://github.com/bjbraams/lean-SFVK`),
[SFVK/AffineHeisenberg/Basic/Models.lean](https://github.com/bjbraams/lean-SFVK/blob/main/SFVK/AffineHeisenberg/Basic/Models.lean)
({forward (full := TauCeti.affineGammaKernel)}`affineGammaKernel`); the composition law is proved
here from the Mellin–Barnes integral.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

/-- The *Gamma kernel* of the affine group (Vilenkin–Klimyk, Vol. 1, §3.4.2 (10)):
$`\Gamma(w - z) a^{-w} (-\lambda b/a)^{z-w} / (2\pi i)`, with the principal power. It is the kernel
along a vertical line of the Mellin transform of the action $`f(x) \mapsto e^{\lambda b x} f(a x)`.
-/
def affineGammaKernel (lam : ℂ) (a b : ℝ) (w z : ℂ) : ℂ :=
  Gamma (w - z) * (a : ℂ) ^ (-w) * (-lam * b / a) ^ (z - w) / (2 * π * I)

/-- The defining formula of {name}`TauCeti.affineGammaKernel`. -/
theorem affineGammaKernel_def (lam : ℂ) (a b : ℝ) (w z : ℂ) :
    affineGammaKernel lam a b w z =
      Gamma (w - z) * (a : ℂ) ^ (-w) * (-lam * b / a) ^ (z - w) / (2 * π * I) := (rfl)

/-- At $`a = 1` the Gamma kernel is $`\Gamma(w - z) (-\lambda b)^{z-w} / (2\pi i)`. -/
@[simp]
theorem affineGammaKernel_one (lam : ℂ) (b : ℝ) (w z : ℂ) :
    affineGammaKernel lam 1 b w z = Gamma (w - z) * (-lam * b) ^ (z - w) / (2 * π * I) := by
  rw [affineGammaKernel_def, ofReal_one, one_cpow, mul_one, div_one]

/-- The product of the two Gamma kernels in {forward}`TauCeti.affineGammaKernel_composition` at the
point $`w + \mu` of the contour, after the factorization $`(-\lambda b)^s = b^s (-\lambda)^s` of the
principal powers. -/
private theorem affineGammaKernel_mul_affineGammaKernel {lam : ℂ} (hlam : lam ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) (w z μ : ℂ) :
    affineGammaKernel lam 1 b w (w + μ) * affineGammaKernel lam 1 1 (w + μ) z =
      ((2 * π * I) ^ 2)⁻¹ * (-lam) ^ (z - w) *
        (Gamma ((w - z) + μ) * Gamma (-μ) * (b : ℂ) ^ μ) := by
  rw [affineGammaKernel_one, affineGammaKernel_one, ofReal_one, mul_one, mul_comm (-lam),
    ofReal_mul_cpow hb, show w - (w + μ) = -μ by ring, show w + μ - w = μ by ring,
    show w + μ - z = (w - z) + μ by ring]
  have hcpow : (-lam) ^ μ * (-lam) ^ (z - (w + μ)) = (-lam) ^ (z - w) := by
    rw [← cpow_add _ _ (neg_ne_zero.2 hlam)]
    congr 1
    ring
  rw [← hcpow]
  field_simp

/-- *Composition of Gamma kernels* (Vilenkin–Klimyk, Vol. 1, §3.4.5 (1)–(2)): for $`b > 0`, every
complex $`\lambda` and real {lean}`c` with $`\operatorname{Re} z < c < \operatorname{Re} w`, the
kernels compose along $`g(1, b) g(1, 1) = g(1, b + 1)`:
$`K_\lambda(1, b + 1; w, z) = i \int K_\lambda(1, b; w, c + is) K_\lambda(1, 1; c + is, z)\, ds`.
This is the addition formula of the Gamma function (§3.4.5 (3)). -/
theorem affineGammaKernel_composition (lam w z : ℂ) (b c : ℝ) (hb : 0 < b) (hzc : z.re < c)
    (hcw : c < w.re) :
    affineGammaKernel lam 1 (b + 1) w z =
      I * ∫ s : ℝ, affineGammaKernel lam 1 b w (c + s * I) *
        affineGammaKernel lam 1 1 (c + s * I) z := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · -- At `λ = 0` both kernels vanish, since `0^s = 0` for `s ≠ 0`.
    have hne : ∀ u v : ℂ, u.re < v.re → u - v ≠ 0 := fun u v h huv ↦ by
      have := congrArg re huv
      simp only [sub_re, zero_re] at this
      linarith
    have hint : ∀ s : ℝ, affineGammaKernel 0 1 b w (c + s * I) = 0 := fun s ↦ by
      rw [affineGammaKernel_one, neg_zero, zero_mul,
        zero_cpow (hne _ _ (by simpa using hcw)), mul_zero, zero_div]
    rw [affineGammaKernel_one, neg_zero, zero_mul,
      zero_cpow (hne _ _ (by linarith)), mul_zero, zero_div]
    simp only [hint, zero_mul, integral_zero, mul_zero]
  have hν (y : ℝ) : (c : ℂ) + ((y + w.im : ℝ) : ℂ) * I = w + (((c - w.re : ℝ) : ℂ) + y * I) := by
    apply Complex.ext <;> simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im] <;> ring
  have hMB := integral_Gamma_add_mul_Gamma_neg_mul_cpow (a := w - z) (z := (b : ℂ))
    (σ := c - w.re) (by linarith) (by simp only [sub_re]; linarith) (ofReal_mem_slitPlane.2 hb)
  rw [← integral_add_right_eq_self _ w.im]
  simp only [hν, affineGammaKernel_mul_affineGammaKernel hlam hb.le]
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))] at hMB
  rw [integral_const_mul, hMB, affineGammaKernel_one, show (-(w - z)) = z - w by ring,
    mul_comm (-lam), ofReal_mul_cpow (by positivity), ofReal_add, ofReal_one, add_comm (b : ℂ)]
  field_simp

end TauCeti
