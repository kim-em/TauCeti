/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
public import Mathlib.RingTheory.Polynomial.Wronskian
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wronskian of the $`x`-coordinate of an isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves, with $`x \circ \varphi = r(x)` for
the rational function $`r = N / D`, the {name}`TauCeti.Isogeny.xRatFunc` of $`\varphi` in lowest
terms, and suppose that $`\varphi` pulls the invariant differential $`\omega_2 = dx / u_2` back to
$`c \omega_1`, where $`u = 2y + a_1x + a_3`. Pulling $`\omega_2` back coordinate by coordinate gives
$`\varphi^*\omega_2 = d(r(x)) / \varphi^*u_2 = r'(x)\, dx / \varphi^*u_2`, and comparing with
$`c dx / u_1` yields

  $`w(x) u_1 = c D(x)^2 \varphi^*u_2`,  where  $`w = D N' - D' N`

is the *Wronskian* {name}`Polynomial.wronskian` $`(D, N)` of the denominator and numerator, so that
$`r' = w / D^2`. In the language of Silverman III.4, when $`\varphi` is separable ($`c \ne 0`),
$`\varphi^*u_2 = s(x) u_1` for the odd part $`s = w / (c D^2)` of $`\varphi`, and the identity says
$`r' = c s`. For inseparable $`\varphi` both $`c` and $`w` vanish, and the identity carries no
information about $`s`.

Squaring it and using $`u^2 = \Psi_2\mathrm{Sq}(x) = 4x^3 + b_2x^2 + 2b_4x + b_6` on both curves
turns it into an identity of polynomials, with no reference to $`y`:

  $`w^2 \Psi_2\mathrm{Sq}_1 = c^2 D \cdot D^3 \Psi_2\mathrm{Sq}_2(N / D)`,

where $`D^3 \Psi_2\mathrm{Sq}_2(N / D) = 4N^3 + b_2'N^2D + 2b_4'ND^2 + b_6'D^3`. Evaluated at a
point where $`D` does not vanish, and when $`c \ne 0`, this is
$`\Psi_2\mathrm{Sq}_2(r(x)) = s(x)^2 \Psi_2\mathrm{Sq}_1(x)` with $`s = w / (c D^2)`. These are the
two identities by which the real period integral transforms under $`x \mapsto r(x)`
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic")}`WeierstrassCurve.ofReal_abs_mul_realPeriodLIntegral_eq_setLIntegral_encard`).

For $`\varphi = [n]` the first identity is
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Wronskian")}`TauCeti.Isogeny.wronskian_Φ_ΨSq_mul_invariantDifferentialDenom`,
there stated with the division polynomials $`\Phi_n` and $`\Psi\mathrm{Sq}_n` in place of $`N` and
$`D`.

## Main results

* {forward}`TauCeti.Isogeny.aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom`:
  $`w(x) u_1 = c D(x)^2 \varphi^*u_2` in the function field of $`W_1`.
* {forward}`TauCeti.Isogeny.wronskian_xRatFunc_ne_zero`: for a separable isogeny ($`c \ne 0`) the
  Wronskian is nonzero.
* {forward}`TauCeti.Isogeny.wronskian_xRatFunc_sq_mul_Ψ₂Sq`: the polynomial identity
  $`w^2 \Psi_2\mathrm{Sq}_1 = c^2 D (4N^3 + b_2'N^2D + 2b_4'ND^2 + b_6'D^3)`.
* {forward}`TauCeti.Isogeny.eval_wronskian_xRatFunc_sq_mul_eval_Ψ₂Sq`: its value at a point $`x_0`,
  $`w(x_0)^2 \Psi_2\mathrm{Sq}_1(x_0) = c^2 D(x_0)^4 \Psi_2\mathrm{Sq}_2(r(x_0))`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.4 (the shape
  $`\varphi(x, y) = (r(x), y s(x) + t(x))` of an isogeny) and III.5
  ($`\varphi^*\omega_2 = c \omega_1`).
-/

public section

open Polynomial WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
  [W₂.IsElliptic]

private theorem aeval_denom_ne_zero (φ : Isogeny W₁ W₂) :
    aeval (genericX W₁) φ.xRatFunc.denom ≠ 0 := fun h ↦ φ.xRatFunc.denom_ne_zero <|
  transcendental_iff_injective.mp (transcendental_genericX W₁) (h.trans (map_zero _).symm)

variable {φ : Isogeny W₁ W₂} {c : F}
  (hc : φ.pullbackDifferential (invariantDifferential W₂) = c • invariantDifferential W₁)
include hc

/-- *The Wronskian identity of an isogeny*: if $`\varphi^*\omega_2 = c \omega_1`, then

  $`w(x) u_1 = c D(x)^2 \varphi^*u_2`,

where $`w` is the Wronskian of {lean}`φ.xRatFunc` $`= N / D` and $`u = 2y + a_1x + a_3` is the
denominator of the invariant differential. -/
-- Proof: `φ^*ω₂ = d(N(x) / D(x)) / φ^*u₂` by the quotient rule is `w(x) / (D(x)² φ^*u₂) dx`, and
-- `c ω₁ = c / u₁ dx`; the common factor `dx` cancels.
theorem aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom :
    aeval (genericX W₁) (wronskian φ.xRatFunc.denom φ.xRatFunc.num) *
        invariantDifferentialDenom W₁ =
      algebraMap F W₁.FunctionField c * aeval (genericX W₁) φ.xRatFunc.denom ^ 2 *
        φ.fieldPullback (invariantDifferentialDenom W₂) := by
  have hD := aeval_denom_ne_zero φ
  have hu : invariantDifferentialDenom W₁ ≠ 0 := invariantDifferentialDenom_ne_zero W₁
  have hpu : φ.fieldPullback (invariantDifferentialDenom W₂) ≠ 0 :=
    (map_ne_zero φ.fieldPullback).2 (invariantDifferentialDenom_ne_zero W₂)
  have hDx : KaehlerDifferential.D F W₁.FunctionField (genericX W₁) ≠ 0 :=
    TauCeti.D_ne_zero_of_separating (transcendental_genericX W₁)
  rw [invariantDifferential_def, invariantDifferential_def, pullbackDifferential_smul,
    pullbackDifferential_D, map_inv₀, fieldPullback_genericX_eq_aeval_div, Derivation.leibniz_div,
    Derivation.map_aeval, Derivation.map_aeval, ← algebraMap_smul W₁.FunctionField c] at hc
  simp only [smul_smul, ← sub_smul] at hc
  have hscal := smul_left_injective W₁.FunctionField hDx hc
  rw [wronskian, map_sub, map_mul, map_mul]
  field_simp at hscal
  linear_combination hscal

/-- *The Wronskian of a separable isogeny is nonzero*: if $`\varphi^*\omega_2 = c \omega_1` with
$`c \ne 0`, then $`D N' - D' N \ne 0`, so the $`x`-coordinate $`r = N / D` of {lean}`φ` has nonzero
derivative. -/
theorem wronskian_xRatFunc_ne_zero (hc0 : c ≠ 0) :
    wronskian φ.xRatFunc.denom φ.xRatFunc.num ≠ 0 := by
  intro h
  have h' := aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom hc
  rw [h, map_zero, zero_mul, eq_comm] at h'
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 (aeval_denom_ne_zero φ)))
    ((map_ne_zero φ.fieldPullback).2 (invariantDifferentialDenom_ne_zero W₂)) h'
  exact (map_ne_zero_iff _ (algebraMap F W₁.FunctionField).injective).2 hc0

/-- *The Wronskian identity with $`y` eliminated*: if $`\varphi^*\omega_2 = c \omega_1`, then

  $`w^2 \Psi_2\mathrm{Sq}_1 = c^2 D (4N^3 + b_2'N^2D + 2b_4'ND^2 + b_6'D^3)`,

an identity of polynomials, for $`N / D =` {lean}`φ.xRatFunc` in lowest terms, $`w` its Wronskian,
$`\Psi_2\mathrm{Sq}_1 = 4X^3 + b_2X^2 + 2b_4X + b_6` that of {lean}`W₁`, and $`b_2', b_4', b_6'` the
invariants of {lean}`W₂`. The last factor is $`D^3 \Psi_2\mathrm{Sq}_2(N / D)`. -/
-- Proof: square `aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom`, use `u² = Ψ₂Sq(x)` on
-- both curves, and conclude since `x` is transcendental over `F`.
theorem wronskian_xRatFunc_sq_mul_Ψ₂Sq :
    wronskian φ.xRatFunc.denom φ.xRatFunc.num ^ 2 * W₁.Ψ₂Sq =
      C (c ^ 2) * φ.xRatFunc.denom *
        (C 4 * φ.xRatFunc.num ^ 3 + C W₂.b₂ * φ.xRatFunc.num ^ 2 * φ.xRatFunc.denom +
          C (2 * W₂.b₄) * φ.xRatFunc.num * φ.xRatFunc.denom ^ 2 +
            C W₂.b₆ * φ.xRatFunc.denom ^ 3) := by
  have hD := aeval_denom_ne_zero φ
  have h := congrArg (· ^ 2) (aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom hc)
  simp only [mul_pow, ← map_pow φ.fieldPullback, invariantDifferentialDenom_sq] at h
  rw [← Polynomial.aeval_algHom_apply, fieldPullback_genericX_eq_aeval_div] at h
  refine (transcendental_iff_injective.mp (transcendental_genericX W₁)) ?_
  simp only [WeierstrassCurve.Ψ₂Sq, map_add, map_mul, map_pow, aeval_X, aeval_C] at h ⊢
  field_simp at h
  linear_combination h

/-- *$`\Psi_2\mathrm{Sq}_2(r(x_0)) = s(x_0)^2 \Psi_2\mathrm{Sq}_1(x_0)`, cleared of denominators*:
if $`\varphi^*\omega_2 = c \omega_1`, then at every {lean}`x₀`, for the denominator $`D` of $`r =`
{lean}`φ.xRatFunc`,

  $`w(x_0)^2 \Psi_2\mathrm{Sq}_1(x_0) = c^2 D(x_0)^4 \Psi_2\mathrm{Sq}_2(N(x_0) / D(x_0))`.

When $`c \ne 0` ({lean}`φ` separable) and $`D(x_0) \ne 0`, with $`s = w / (c D^2)` this is
$`\Psi_2\mathrm{Sq}_2(r(x_0)) = s(x_0)^2 \Psi_2\mathrm{Sq}_1(x_0)`. -/
theorem eval_wronskian_xRatFunc_sq_mul_eval_Ψ₂Sq (x₀ : F) :
    (wronskian φ.xRatFunc.denom φ.xRatFunc.num).eval x₀ ^ 2 * W₁.Ψ₂Sq.eval x₀ =
      c ^ 2 * φ.xRatFunc.denom.eval x₀ ^ 4 *
        W₂.Ψ₂Sq.eval (φ.xRatFunc.num.eval x₀ / φ.xRatFunc.denom.eval x₀) := by
  have h := congrArg (eval x₀) (wronskian_xRatFunc_sq_mul_Ψ₂Sq hc)
  simp only [eval_mul, eval_pow, eval_C, eval_add] at h
  rw [h, WeierstrassCurve.Ψ₂Sq]
  by_cases hx₀ : φ.xRatFunc.denom.eval x₀ = 0
  · simp [hx₀]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp

end TauCeti.Isogeny
