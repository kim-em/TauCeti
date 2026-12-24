/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Periods
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's zeta and epsilon functions

For $`0 < \operatorname{Im}(\tau)`, with $`K = K(\tau) = (\pi/2) \theta_3^2(0|\tau)` and Neville's
$`\theta_n(u|\tau) = \theta_4(\zeta|\tau)/\theta_4(0|\tau)`, $`\zeta = u/\theta_3^2(0|\tau)`,
*Jacobi's zeta function* is the logarithmic derivative
$`Z(u|\tau) = \theta_n'(u|\tau)/\theta_n(u|\tau)`, *Jacobi's epsilon function* is
$`\mathcal{E}(u|\tau) = Z(u|\tau) + (1 - Z'(0|\tau)) u`, and the *complete integral of the second
kind* is $`E(\tau) = \mathcal{E}(K|\tau)` (DLMF 22.16.17, 22.16.28, 22.16.30, 22.16.32).

Differentiating the addition formula
$`\theta_4(z + w)\theta_4(z - w)\theta_4^2(0) = \theta_4^2(z)\theta_4^2(w) - \theta_1^2(z)\theta_1^2(w)`
twice in $`w` at $`w = 0` gives $`(\log \theta_4)''(z)` as a constant minus a multiple of
$`\theta_1^2(z)/\theta_4^2(z)`; in the variable $`u` this says $`Z'(u) = Z'(0) - k^2 sn^2(u)` with
$`k = \theta_2^2(0)/\theta_3^2(0)`, so that $`\mathcal{E}' = 1 - k^2 sn^2 = dn^2`. Since
$`\theta_4'(\pi/2) = \theta_3'(0) = 0`, $`Z(K) = 0` and $`E = K(1 - Z'(0))`. The quasi-periodicity
of $`\theta_n` gives the quasi-periods of $`Z` and $`\mathcal{E}` for the periods $`2K` and
$`2iK' = 2\tau K`.

At the zeros of $`\theta_n`, $`Z` and $`\mathcal{E}` take Lean's junk values ($`Z = 0` there); for
$`\operatorname{Im}(\tau) \le 0`, $`Z = 0`, $`\mathcal{E}(u) = u` and $`E = 0`.

## Main definitions

* {forward_lean}`TauCeti.jacobiZetaTau τ u`: Jacobi's zeta function $`Z(u|\tau)`.
* {forward_lean}`TauCeti.jacobiEpsilonTau τ u`: Jacobi's epsilon function $`\mathcal{E}(u|\tau)`.
* {forward_lean}`TauCeti.jacobiETau τ`: the complete integral of the second kind
  $`E(\tau) = \mathcal{E}(K|\tau)`.

## Main results

* {forward}`TauCeti.jacobiZetaTau_eq`:
  $`Z(u|\tau) = \theta_4'(\zeta)/(\theta_3^2(0)\theta_4(\zeta))`, $`\zeta = u/\theta_3^2(0|\tau)`.
* {forward}`TauCeti.deriv_jacobiZetaTau_zero`: $`Z'(0) = \theta_4''(0)/(\theta_3^4(0)\theta_4(0))`;
  {forward}`TauCeti.hasDerivAt_jacobiZetaTau`: $`Z'(u) = Z'(0) - k^2 sn^2(u)` where
  $`\theta_n(u|\tau) \ne 0`.
* {forward}`TauCeti.jacobiZetaTau_zero`, {forward}`TauCeti.jacobiEpsilonTau_zero`,
  {forward}`TauCeti.jacobiZetaTau_jacobiK`: $`Z(0) = \mathcal{E}(0) = 0` and $`Z(K) = 0`;
  {forward}`TauCeti.jacobiETau_eq_jacobiK_mul`: $`E = K(1 - Z'(0))`.
* {forward}`TauCeti.hasDerivAt_jacobiEpsilonTau`: $`\mathcal{E}' = dn^2` where
  $`\theta_n(u|\tau) \ne 0`, and $`E = K(1 - Z'(0))`.
* {forward}`TauCeti.jacobiZetaTau_add_two_mul_jacobiK`: the quasi-periods $`Z(u + 2K) = Z(u)`,
  $`Z(u + 2\tau K) = Z(u) - i\pi/K`, $`\mathcal{E}(u + 2K) = \mathcal{E}(u) + 2E` and
  $`\mathcal{E}(u + 2\tau K) = \mathcal{E}(u) + 2\tau E - i\pi/K` where $`\theta_n(u|\tau) \ne 0`,
  assembled from {forward}`TauCeti.jacobiZetaTau_periodic`,
  {forward}`TauCeti.jacobiZetaTau_add_two_mul_mul_jacobiK`,
  {forward}`TauCeti.jacobiEpsilonTau_add_two_mul_jacobiK` and
  {forward}`TauCeti.jacobiEpsilonTau_add_two_mul_mul_jacobiK` (the first and third for every $`u`).

## References

* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (3.5.1)–(3.5.8),
  pp. 63–64, and (3.6.14), p. 66.
* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §22.73, p. 517.
* J. V. Armitage, W. F. Eberlein, _Elliptic Functions_, Cambridge University Press, 2006, §5.6,
  pp. 129–130.
* NIST _Digital Library of Mathematical Functions_, 22.16.17, 22.16.29, 22.16.30, 22.16.34.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### Definitions -/

/-- *Jacobi's zeta function* $`Z(u|\tau) = \theta_n'(u|\tau)/\theta_n(u|\tau)`, the logarithmic
derivative of Neville's $`\theta_n` (DLMF 22.16.30, 22.16.32). It takes the junk value $`0` at the
zeros of $`\theta_n` and for {lean}`τ.im ≤ 0`. -/
noncomputable def jacobiZetaTau (τ u : ℂ) : ℂ := logDeriv (nevilleTheta .n τ) u

/-- *Jacobi's epsilon function* $`\mathcal{E}(u|\tau) = Z(u|\tau) + (1 - Z'(0|\tau)) u`; where
$`\theta_n` does not vanish its derivative is $`dn^2(u|\tau)` (DLMF 22.16.17, 22.16.30). -/
noncomputable def jacobiEpsilonTau (τ u : ℂ) : ℂ :=
  jacobiZetaTau τ u + (1 - deriv (jacobiZetaTau τ) 0) * u

/-- The *complete integral of the second kind* $`E(\tau) = \mathcal{E}(K(\tau)|\tau)` (DLMF 22.16.28
at $`x = 0`). -/
noncomputable def jacobiETau (τ : ℂ) : ℂ := jacobiEpsilonTau τ (jacobiK τ)

/-- The defining formula of Jacobi's zeta function. -/
theorem jacobiZetaTau_def (τ u : ℂ) : jacobiZetaTau τ u = logDeriv (nevilleTheta .n τ) u :=
  (rfl)

/-- The defining formula of Jacobi's epsilon function. -/
theorem jacobiEpsilonTau_def (τ u : ℂ) :
    jacobiEpsilonTau τ u = jacobiZetaTau τ u + (1 - deriv (jacobiZetaTau τ) 0) * u :=
  (rfl)

/-- The defining formula of the complete integral of the second kind. -/
theorem jacobiETau_def (τ : ℂ) : jacobiETau τ = jacobiEpsilonTau τ (jacobiK τ) :=
  (rfl)

/-- Jacobi's zeta function vanishes for {lean}`τ.im ≤ 0`. -/
theorem jacobiZetaTau_undef {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) : jacobiZetaTau τ u = 0 := by
  rw [jacobiZetaTau_def, logDeriv_apply, nevilleTheta_undef .n hτ, div_zero]

/-- Jacobi's epsilon function is the identity for {lean}`τ.im ≤ 0`. -/
theorem jacobiEpsilonTau_undef {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) : jacobiEpsilonTau τ u = u := by
  simp [jacobiEpsilonTau_def, funext (jacobiZetaTau_undef hτ)]

/-- The complete integral of the second kind vanishes for {lean}`τ.im ≤ 0`. -/
theorem jacobiETau_undef {τ : ℂ} (hτ : τ.im ≤ 0) : jacobiETau τ = 0 := by
  simp [jacobiETau_def, jacobiEpsilonTau_undef hτ, jacobiK_def, jacobiThetaThree_undef _ hτ]

/-! ### $`Z` in terms of $`\theta_4` -/

/-- $`Z(u|\tau) = \theta_4'(\zeta|\tau)/(\theta_3^2(0|\tau) \theta_4(\zeta|\tau))` with
$`\zeta = u/\theta_3^2(0|\tau)`, the prime being the derivative in $`\zeta`, for all {lean}`τ` and
{lean}`u` (both sides are $`0` at the zeros of $`\theta_4(\zeta|\tau)` and for {lean}`τ.im ≤ 0`). -/
theorem jacobiZetaTau_eq (τ u : ℂ) :
    jacobiZetaTau τ u = deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) /
      (jacobiThetaThree 0 τ ^ 2 * jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiZetaTau_undef hτ, jacobiThetaThree_undef _ hτ]
  set c := jacobiThetaThree 0 τ ^ 2
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hd : HasDerivAt (nevilleTheta .n τ)
      (deriv (jacobiThetaFour · τ) (u / c) * (1 / c) / jacobiThetaFour 0 τ) u := by
    rw [funext (nevilleTheta_n τ)]
    exact ((differentiable_jacobiThetaFour hτ _).hasDerivAt.comp u
      ((hasDerivAt_id u).div_const c)).div_const _
  rw [jacobiZetaTau_def, logDeriv_apply, hd.deriv, nevilleTheta_n,
    div_div_div_cancel_right₀ h4, mul_one_div, div_div, mul_comm c]

/-! ### The derivative of $`Z` and of $`\mathcal{E}` -/

/-- The derivative of Jacobi's zeta function in terms of theta constants: where
$`\theta_n(u|\tau) \ne 0`, $`Z'(u) = \theta_4''(0)/(\theta_3^4(0)\theta_4(0)) - k^2 sn^2(u)`, with
{forward_lean}`k = thetaModulus τ`. -/
private lemma hasDerivAt_jacobiZetaTau_aux {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiZetaTau τ)
      (deriv (deriv (jacobiThetaFour · τ)) 0 /
          (jacobiThetaThree 0 τ ^ 4 * jacobiThetaFour 0 τ) -
        thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) u := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hF := (nevilleTheta_n_ne_zero_iff τ u).1 hu
  have hf : Differentiable ℂ (jacobiThetaFour · τ) := differentiable_jacobiThetaFour hτ
  have hζ : HasDerivAt (fun v ↦ v / jacobiThetaThree 0 τ ^ 2) (1 / jacobiThetaThree 0 τ ^ 2) u :=
    (hasDerivAt_id u).div_const _
  have hN := (hf.deriv _).hasDerivAt.comp u hζ
  have hD := ((hf _).hasDerivAt.comp u hζ).const_mul (jacobiThetaThree 0 τ ^ 2)
  have hA := jacobiThetaFour_mul_deriv_deriv_sub_deriv_sq (u / jacobiThetaThree 0 τ ^ 2) τ
  rw [deriv_jacobiThetaOne_zero] at hA
  refine ((hN.div hD (mul_ne_zero (pow_ne_zero 2 h3) hF)).congr_of_eventuallyEq
    (.of_forall (jacobiZetaTau_eq τ))).congr_deriv ?_
  simp only [jacobiGlaisherTau_def, nevilleTheta_s, nevilleTheta_n, thetaModulus_def,
    Function.comp_apply, deriv_jacobiThetaOne_zero]
  generalize jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ = F at *
  generalize deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) = F₁ at *
  generalize deriv (deriv (jacobiThetaFour · τ)) (u / jacobiThetaThree 0 τ ^ 2) = F₂ at *
  have hA' : jacobiThetaFour 0 τ * (F * F₂ - F₁ ^ 2) =
      F ^ 2 * deriv (deriv (jacobiThetaFour · τ)) 0 -
      jacobiThetaOne (u / jacobiThetaThree 0 τ ^ 2) τ ^ 2 *
        (jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ) ^ 2 * jacobiThetaFour 0 τ :=
    mul_left_cancel₀ h4 (by linear_combination hA)
  field_simp
  linear_combination hA'

/-- $`Z'(0|\tau) = \theta_4''(0|\tau)/(\theta_3^4(0|\tau) \theta_4(0|\tau))`, the prime on
$`\theta_4` being the derivative in the first argument, for every {lean}`τ` (both sides are $`0` for
{lean}`τ.im ≤ 0`). -/
theorem deriv_jacobiZetaTau_zero (τ : ℂ) :
    deriv (jacobiZetaTau τ) 0 =
      deriv (deriv (jacobiThetaFour · τ)) 0 / (jacobiThetaThree 0 τ ^ 4 * jacobiThetaFour 0 τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [funext (jacobiZetaTau_eq τ), jacobiThetaThree_undef _ hτ]
  have h0 := (hasDerivAt_jacobiZetaTau_aux (τ := τ) (u := 0)
    (by simp [nevilleTheta_n_zero hτ])).deriv
  rwa [jacobiSnTau_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h0

/-- *The derivative of Jacobi's zeta function*: where $`\theta_n(u|\tau) \ne 0`,
$`Z'(u) = Z'(0) - k^2 sn^2(u)`, with {forward_lean}`k = thetaModulus τ` (DLMF 22.16.30 with
22.16.17). -/
theorem hasDerivAt_jacobiZetaTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiZetaTau τ)
      (deriv (jacobiZetaTau τ) 0 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) u := by
  rw [deriv_jacobiZetaTau_zero]
  exact hasDerivAt_jacobiZetaTau_aux hu

/-- $`Z(0) = 0`, for every {lean}`τ`: $`\theta_4'(0) = 0` since $`\theta_4` is even. -/
@[simp]
theorem jacobiZetaTau_zero (τ : ℂ) : jacobiZetaTau τ 0 = 0 := by
  rw [jacobiZetaTau_eq, zero_div, Function.Even.deriv_zero fun x ↦ jacobiThetaFour_neg x τ,
    zero_div]

/-- $`\mathcal{E}(0) = 0`, for every {lean}`τ`. -/
@[simp]
theorem jacobiEpsilonTau_zero (τ : ℂ) : jacobiEpsilonTau τ 0 = 0 := by
  simp [jacobiEpsilonTau_def]

/-- $`Z(K) = 0`, for every {lean}`τ`: $`\theta_4'(\pi/2) = \theta_3'(0) = 0`. -/
@[simp]
theorem jacobiZetaTau_jacobiK (τ : ℂ) : jacobiZetaTau τ (jacobiK τ) = 0 := by
  rw [jacobiZetaTau_eq, jacobiK_def]
  rcases eq_or_ne (jacobiThetaThree 0 τ ^ 2) 0 with hc | hc
  · simp [hc]
  have h : deriv (jacobiThetaFour · τ) (0 + π / 2) = 0 := by
    rw [← deriv_comp_add_const]
    simp only [jacobiThetaFour_add_pi_div_two]
    exact Function.Even.deriv_zero fun x ↦ jacobiThetaThree_neg x τ
  rw [mul_div_cancel_right₀ _ hc, ← zero_add (π / 2 : ℂ), h, zero_div]

/-- $`E = K(1 - Z'(0))`, for every {lean}`τ` (DLMF 22.16.30 at $`u = K`, with $`Z(K) = 0`). -/
theorem jacobiETau_eq_jacobiK_mul (τ : ℂ) :
    jacobiETau τ = jacobiK τ * (1 - deriv (jacobiZetaTau τ) 0) := by
  rw [jacobiETau_def, jacobiEpsilonTau_def, jacobiZetaTau_jacobiK, zero_add, mul_comm]

/-- *$`\mathcal{E}' = dn^2`*: where $`\theta_n(u|\tau) \ne 0`, Jacobi's epsilon function has
derivative $`dn^2(u|\tau)`; and $`E = K(1 - Z'(0))`, which holds for every {lean}`τ` by
{name}`TauCeti.jacobiETau_eq_jacobiK_mul` (DLMF 22.16.17, 22.16.30). -/
theorem hasDerivAt_jacobiEpsilonTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiEpsilonTau τ) (jacobiDnTau τ u ^ 2) u ∧
      jacobiETau τ = jacobiK τ * (1 - deriv (jacobiZetaTau τ) 0) := by
  refine ⟨?_, jacobiETau_eq_jacobiK_mul τ⟩
  refine (((hasDerivAt_jacobiZetaTau hu).add ((hasDerivAt_id u).const_mul _)).congr_of_eventuallyEq
    (.of_forall (jacobiEpsilonTau_def τ))).congr_deriv ?_
  linear_combination -jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu

/-! ### Quasi-periodicity -/

/-- $`Z` has the period $`2K`: $`Z(u + 2K) = Z(u)`, for all {lean}`τ` and $`u` (DLMF 22.16.34). -/
theorem jacobiZetaTau_periodic (τ : ℂ) : Function.Periodic (jacobiZetaTau τ) (2 * jacobiK τ) := by
  rw [funext (jacobiZetaTau_def τ)]
  apply Function.Periodic.logDeriv
  intro u
  simpa [JacobiLetter.latticeExponent_n] using nevilleTheta_add_lattice .n τ u 1 0

/-- $`Z(u + 2\tau K) = Z(u) - i\pi/K` where $`\theta_n(u|\tau) \ne 0` (DLMF 22.16.34, Lawden
(3.6.14)). -/
theorem jacobiZetaTau_add_two_mul_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiZetaTau τ (u + 2 * τ * jacobiK τ) = jacobiZetaTau τ u - π * I / jacobiK τ := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  let L := fun v : ℂ ↦ -(2 * I * (v / jacobiThetaThree 0 τ ^ 2))
  have h (v : ℂ) : nevilleTheta .n τ (v + 2 * τ * jacobiK τ) =
      -cexp (-(π * I * τ)) * (cexp (L v) * nevilleTheta .n τ v) := by
    simpa [JacobiLetter.latticeExponent_n, L, mul_assoc] using nevilleTheta_add_lattice .n τ v 0 1
  have hL : HasDerivAt L (-(2 * I * (1 / jacobiThetaThree 0 τ ^ 2))) u :=
    (((hasDerivAt_id u).div_const _).const_mul (2 * I)).neg
  have hshift : jacobiZetaTau τ (u + 2 * τ * jacobiK τ) =
      logDeriv (fun v ↦ nevilleTheta .n τ (v + 2 * τ * jacobiK τ)) u := by
    rw [jacobiZetaTau_def, logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  rw [hshift, funext h, jacobiZetaTau_def,
    logDeriv_const_mul _ _ (neg_ne_zero.mpr (exp_ne_zero _)),
    logDeriv_cexp_mul hu (differentiable_nevilleTheta .n τ u) hL.differentiableAt, hL.deriv,
    jacobiK_def]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  field_simp
  ring

/-- $`\mathcal{E}(u + 2K) = \mathcal{E}(u) + 2E`, for all {lean}`τ` and {lean}`u` (DLMF 22.16.29).
-/
theorem jacobiEpsilonTau_add_two_mul_jacobiK (τ u : ℂ) :
    jacobiEpsilonTau τ (u + 2 * jacobiK τ) = jacobiEpsilonTau τ u + 2 * jacobiETau τ := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_periodic,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- $`\mathcal{E}(u + 2\tau K) = \mathcal{E}(u) + 2\tau E - i\pi/K` where $`\theta_n(u|\tau) \ne 0`
(DLMF 22.16.29). -/
theorem jacobiEpsilonTau_add_two_mul_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiEpsilonTau τ (u + 2 * τ * jacobiK τ) =
      jacobiEpsilonTau τ u + 2 * τ * jacobiETau τ - π * I / jacobiK τ := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_add_two_mul_mul_jacobiK hu,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- *The quasi-periods of $`Z` and $`\mathcal{E}`*: where $`\theta_n(u|\tau) \ne 0`,
$`Z(u + 2K) = Z(u)`, $`Z(u + 2\tau K) = Z(u) - i\pi/K`, $`\mathcal{E}(u + 2K) = \mathcal{E}(u) + 2E`
and $`\mathcal{E}(u + 2\tau K) = \mathcal{E}(u) + 2\tau E - i\pi/K` (DLMF 22.16.29, 22.16.34; Lawden
(3.5.8), (3.6.14)). -/
theorem jacobiZetaTau_add_two_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    let K := jacobiK τ
    jacobiZetaTau τ (u + 2 * K) = jacobiZetaTau τ u ∧
      jacobiZetaTau τ (u + 2 * τ * K) = jacobiZetaTau τ u - π * I / K ∧
      jacobiEpsilonTau τ (u + 2 * K) = jacobiEpsilonTau τ u + 2 * jacobiETau τ ∧
      jacobiEpsilonTau τ (u + 2 * τ * K) =
        jacobiEpsilonTau τ u + 2 * τ * jacobiETau τ - π * I / K :=
  ⟨jacobiZetaTau_periodic τ u, jacobiZetaTau_add_two_mul_mul_jacobiK hu,
    jacobiEpsilonTau_add_two_mul_jacobiK τ u, jacobiEpsilonTau_add_two_mul_mul_jacobiK hu⟩

end TauCeti
