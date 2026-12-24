/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Neville's theta functions and the Jacobian elliptic functions of a complex variable

For $`0 < \operatorname{Im}(\tau)` and $`\zeta = u/\theta_3^2(0|\tau)` (that is,
$`\zeta = \pi u/(2K)` with $`K = (\pi/2) \theta_3^2(0|\tau)`), Neville's theta functions are (DLMF
22.2.11, Whittaker–Watson §22.11)

  $`\theta_s(u|\tau) = \theta_3^2(0|\tau) \theta_1(\zeta|\tau)/\theta_1'(0|\tau)`,
  $`\theta_c(u|\tau) = \theta_2(\zeta|\tau)/\theta_2(0|\tau)`,
  $`\theta_d(u|\tau) = \theta_3(\zeta|\tau)/\theta_3(0|\tau)`,
  $`\theta_n(u|\tau) = \theta_4(\zeta|\tau)/\theta_4(0|\tau)`,

and the twelve Jacobian elliptic functions are Glaisher's quotients
$`pq(u|\tau) = \theta_p(u|\tau)/\theta_q(u|\tau)` for letters $`p \ne q` among $`s, c, d, n`, among
them $`sn = \theta_s/\theta_n`, $`cn = \theta_c/\theta_n` and $`dn = \theta_d/\theta_n`. At a zero
of $`\theta_q` the quotient takes Lean's junk value $`0`. For $`\operatorname{Im}(\tau) \le 0` all
of them are $`0`.

The normalization makes $`\theta_s(u) = u + O(u^2)` and
$`\theta_c(0) = \theta_d(0) = \theta_n(0) = 1`, so that $`sn(u|\tau) = u + O(u^2)`. The Neville
thetas are entire, and two different ones have no common zero: the zeros of
$`\theta_s, \theta_c, \theta_d, \theta_n` lie on the four disjoint translates
$`(\Lambda + \omega)\cdot\theta_3^2(0|\tau)\pi` of the lattice
$`\Lambda = \mathbb{Z} + \tau\mathbb{Z}` by $`\omega = 0, 1/2, (1 + \tau)/2, \tau/2`. So each $`pq`
is a meromorphic function in lowest terms, and its junk values are exactly at its poles.

## Main definitions

* {forward}`TauCeti.JacobiLetter`: the four letters $`s, c, d, n` of Glaisher's notation.
* {forward_lean}`TauCeti.nevilleTheta p τ u`: Neville's theta function $`\theta_p(u|\tau)`.
* {forward_lean}`TauCeti.jacobiGlaisherTau p q τ u`: the quotient
  $`pq(u|\tau) = \theta_p(u|\tau)/\theta_q(u|\tau)`, and {forward}`TauCeti.jacobiSnTau`,
  {forward}`TauCeti.jacobiCnTau`, {forward}`TauCeti.jacobiDnTau`: $`\operatorname{sn}`,
  $`\operatorname{cn}`, $`\operatorname{dn}`.
* {forward_lean}`TauCeti.jacobiK τ`: the quarter period $`K(\tau) = (\pi/2) \theta_3^2(0|\tau)`.

## Main results

* {forward}`TauCeti.jacobiK_neg_inv`: $`K(-1/\tau) = -i\tau K(\tau)`, for every $`\tau`; for
  $`0 < \operatorname{Im}(\tau)` this is the complementary quarter period $`K'(\tau)`.

* {forward}`TauCeti.jacobiSnTau_jacobiThetaThree_zero_sq_mul`,
  {forward}`TauCeti.jacobiCnTau_jacobiThetaThree_zero_sq_mul`,
  {forward}`TauCeti.jacobiDnTau_jacobiThetaThree_zero_sq_mul`: $`\operatorname{sn}`,
  $`\operatorname{cn}`, $`\operatorname{dn}` at $`\theta_3^2(0|\tau) \zeta` as quotients of theta
  functions at $`\zeta`.
* {forward}`TauCeti.nevilleTheta_zero`: $`\theta_s(0) = 0`, $`\theta_s'(0) = 1` and
  $`\theta_c(0) = \theta_d(0) = \theta_n(0) = 1`, also as the separate lemmas
  {forward}`TauCeti.nevilleTheta_s_zero`, {forward}`TauCeti.nevilleTheta_c_zero`,
  {forward}`TauCeti.nevilleTheta_d_zero`, {forward}`TauCeti.nevilleTheta_n_zero` and
  {forward}`TauCeti.hasDerivAt_nevilleTheta_s_zero`; hence $`\operatorname{sn}(0) = 0`,
  $`\operatorname{cn}(0) = \operatorname{dn}(0) = 1` ({forward}`TauCeti.jacobiSnTau_zero`,
  {forward}`TauCeti.jacobiCnTau_zero`, {forward}`TauCeti.jacobiDnTau_zero`).
* {forward}`TauCeti.differentiable_nevilleTheta`: each $`\theta_p(\cdot|\tau)` is entire.
* {forward}`TauCeti.hasDerivAt_jacobiGlaisherTau`: the quotient rule for
  $`pq(\cdot|\tau) = \theta_p/\theta_q`.
* {forward}`TauCeti.nevilleTheta_n_ne_zero_iff`:
  $`\theta_n(u|\tau) \ne 0 \leftrightarrow \theta_4(u/\theta_3^2(0|\tau)|\tau) \ne 0`, for every
  $`\tau`.
* {forward}`TauCeti.nevilleTheta_eq_zero_iff_zeroOffset`: the zero set of each Neville theta, using
  {forward}`TauCeti.JacobiLetter.zeroOffset` for its half-period offset.
* {forward}`TauCeti.nevilleTheta_ne_zero_of_eq_zero`: two different Neville thetas have no common
  zero.
* {forward}`TauCeti.meromorphic_jacobiGlaisherTau`: these two facts, and each $`pq(\cdot|\tau)` is
  meromorphic.

## Attribution

Adapted from lean-DLMF (https://github.com/bjbraams/lean-DLMF),
[DLMF/JacobiElliptic/Basic/Definitions.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/JacobiElliptic/Basic/Definitions.lean)
({forward (full := TauCeti.JacobiLetter)}`JacobiLetter`, jacobiLetterTheta, jacobiGlaisher,
completeEllipticKOfTau) and
[DLMF/JacobiElliptic/AnalyticProperties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/JacobiElliptic/AnalyticProperties.lean)
(the source's joint differentiability lemma for jacobiLetterTheta, the source's meromorphy lemma for
the quotients), where the functions take the theta argument $`\zeta` and a modulus in place of $`u`
and $`\tau`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §§22.11, 22.122.
* D. F. Lawden, _Elliptic Functions and Applications_, (2.1.1)–(2.1.3).
* NIST _Digital Library of Mathematical Functions_, 22.2.4–22.2.11.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### Definitions -/

/-- The four letters $`s, c, d, n` of Glaisher's notation for the Jacobian elliptic functions,
labelling the theta functions $`\theta_1, \theta_2, \theta_3, \theta_4` and the lattice points
$`0, K, K + iK', iK'`. -/
inductive JacobiLetter
  | s
  | c
  | d
  | n
  deriving DecidableEq

/-- Neville's theta function $`\theta_p(u|\tau)` (DLMF 22.2.11): with
$`\zeta = u/\theta_3^2(0|\tau)`,
$`\theta_s(u|\tau) = \theta_3^2(0|\tau) \theta_1(\zeta|\tau)/\theta_1'(0|\tau)`,
$`\theta_c(u|\tau) = \theta_2(\zeta|\tau)/\theta_2(0|\tau)`,
$`\theta_d(u|\tau) = \theta_3(\zeta|\tau)/\theta_3(0|\tau)` and
$`\theta_n(u|\tau) = \theta_4(\zeta|\tau)/\theta_4(0|\tau)`. It is $`0` for
$`\operatorname{Im}(\tau) \le 0`. -/
noncomputable def nevilleTheta : JacobiLetter → ℂ → ℂ → ℂ
  | .s, τ, u => jacobiThetaThree 0 τ ^ 2 * jacobiThetaOne (u / jacobiThetaThree 0 τ ^ 2) τ /
      deriv (fun z ↦ jacobiThetaOne z τ) 0
  | .c, τ, u => jacobiThetaTwo (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaTwo 0 τ
  | .d, τ, u => jacobiThetaThree (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaThree 0 τ
  | .n, τ, u => jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaFour 0 τ

/-- The Jacobian elliptic function $`pq(u|\tau) = \theta_p(u|\tau)/\theta_q(u|\tau)` in Glaisher's
notation (DLMF 22.2.10), with Lean's junk value $`0` at the zeros of $`\theta_q`. -/
noncomputable def jacobiGlaisherTau (p q : JacobiLetter) (τ u : ℂ) : ℂ :=
  nevilleTheta p τ u / nevilleTheta q τ u

/-- The Jacobian elliptic function $`sn(u|\tau) = \theta_s(u|\tau)/\theta_n(u|\tau)`. -/
noncomputable abbrev jacobiSnTau (τ u : ℂ) : ℂ := jacobiGlaisherTau .s .n τ u

/-- The Jacobian elliptic function $`cn(u|\tau) = \theta_c(u|\tau)/\theta_n(u|\tau)`. -/
noncomputable abbrev jacobiCnTau (τ u : ℂ) : ℂ := jacobiGlaisherTau .c .n τ u

/-- The Jacobian elliptic function $`dn(u|\tau) = \theta_d(u|\tau)/\theta_n(u|\tau)`. -/
noncomputable abbrev jacobiDnTau (τ u : ℂ) : ℂ := jacobiGlaisherTau .d .n τ u

/-- The quarter period $`K(\tau) = (\pi/2) \theta_3^2(0|\tau)` of the Jacobian elliptic functions;
the other quarter period is $`iK' = \tau K`. -/
noncomputable def jacobiK (τ : ℂ) : ℂ := π / 2 * jacobiThetaThree 0 τ ^ 2

/-- The defining equation of $`\theta_s`. -/
theorem nevilleTheta_s (τ u : ℂ) :
    nevilleTheta .s τ u = jacobiThetaThree 0 τ ^ 2 *
      jacobiThetaOne (u / jacobiThetaThree 0 τ ^ 2) τ / deriv (fun z ↦ jacobiThetaOne z τ) 0 :=
  (rfl)

/-- The defining equation of $`\theta_c`. -/
theorem nevilleTheta_c (τ u : ℂ) :
    nevilleTheta .c τ u = jacobiThetaTwo (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaTwo 0 τ :=
  (rfl)

/-- The defining equation of $`\theta_d`. -/
theorem nevilleTheta_d (τ u : ℂ) : nevilleTheta .d τ u =
    jacobiThetaThree (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaThree 0 τ :=
  (rfl)

/-- The defining equation of $`\theta_n`. -/
theorem nevilleTheta_n (τ u : ℂ) : nevilleTheta .n τ u =
    jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ / jacobiThetaFour 0 τ :=
  (rfl)

/-- The defining equation of $`pq(u|\tau)`. -/
theorem jacobiGlaisherTau_def (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ u = nevilleTheta p τ u / nevilleTheta q τ u :=
  (rfl)

/-- $`pp(u|\tau) = 1` away from the zeros of $`\theta_p`. -/
@[simp]
theorem jacobiGlaisherTau_self (p : JacobiLetter) (τ u : ℂ)
    (hp : nevilleTheta p τ u ≠ 0) : jacobiGlaisherTau p p τ u = 1 := by
  simp [jacobiGlaisherTau_def, hp]

/-- Interchanging the letters takes the reciprocal, including at zeros of either theta. -/
theorem jacobiGlaisherTau_swap (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ u = (jacobiGlaisherTau q p τ u)⁻¹ := by
  simp [jacobiGlaisherTau_def]

/-- $`pq(u|\tau) \cdot qp(u|\tau) = 1` away from the zeros of both Neville thetas. -/
@[simp]
theorem jacobiGlaisherTau_mul_swap (p q : JacobiLetter) (τ u : ℂ)
    (hp : nevilleTheta p τ u ≠ 0) (hq : nevilleTheta q τ u ≠ 0) :
    jacobiGlaisherTau p q τ u * jacobiGlaisherTau q p τ u = 1 := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, div_mul_div_cancel₀ hq, div_self hp]

/-- The defining equation of $`K(\tau)`. -/
theorem jacobiK_def (τ : ℂ) : jacobiK τ = π / 2 * jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- *The quarter period at $`-1/\tau`*: $`K(-1/\tau) = -i\tau K(\tau)` for every {lean}`τ`. For
{lean}`τ` in the upper half-plane, $`-i\tau K(\tau)` is the complementary quarter period $`K'(\tau)`
attached to {lean}`τ`, the quarter period $`K` of the complementary modulus $`k'`. -/
theorem jacobiK_neg_inv (τ : ℂ) : jacobiK (-1 / τ) = -I * τ * jacobiK τ := by
  rw [jacobiK_def, jacobiK_def, jacobiThetaThree_zero_neg_inv, mul_pow, one_div, cpow_ofNat_inv_pow]
  ring

/-! ### Values at the origin and holomorphy -/

/-- The Neville thetas take the junk value $`0` for {lean}`τ.im ≤ 0`. -/
theorem nevilleTheta_undef (p : JacobiLetter) {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) :
    nevilleTheta p τ u = 0 := by
  cases p <;>
  simp [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, jacobiThetaOne_undef _ hτ,
    jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ, jacobiThetaFour_undef _ hτ]

/-- $`\theta_s(0|\tau) = 0`, for every {lean}`τ`. -/
@[simp]
theorem nevilleTheta_s_zero (τ : ℂ) : nevilleTheta .s τ 0 = 0 := by
  simp [nevilleTheta_s, jacobiThetaOne_zero]

/-- $`\theta_c(0|\tau) = 1` for {lean}`0 < τ.im`. -/
@[simp]
theorem nevilleTheta_c_zero {τ : ℂ} (hτ : 0 < τ.im) : nevilleTheta .c τ 0 = 1 := by
  simp [nevilleTheta_c, jacobiThetaTwo_zero_ne_zero hτ]

/-- $`\theta_d(0|\tau) = 1` for {lean}`0 < τ.im`. -/
@[simp]
theorem nevilleTheta_d_zero {τ : ℂ} (hτ : 0 < τ.im) : nevilleTheta .d τ 0 = 1 := by
  simp [nevilleTheta_d, jacobiThetaThree_zero_ne_zero hτ]

/-- $`\theta_n(0|\tau) = 1` for {lean}`0 < τ.im`. -/
@[simp]
theorem nevilleTheta_n_zero {τ : ℂ} (hτ : 0 < τ.im) : nevilleTheta .n τ 0 = 1 := by
  simp [nevilleTheta_n, jacobiThetaFour_zero_ne_zero hτ]

/-- $`sn(0|\tau) = 0`, for every {lean}`τ`. -/
@[simp]
theorem jacobiSnTau_zero (τ : ℂ) : jacobiSnTau τ 0 = 0 := by
  simp [jacobiGlaisherTau_def]

/-- $`cn(0|\tau) = 1` for {lean}`0 < τ.im`. -/
@[simp]
theorem jacobiCnTau_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiCnTau τ 0 = 1 := by
  simp [jacobiGlaisherTau_def, hτ]

/-- $`dn(0|\tau) = 1` for {lean}`0 < τ.im`. -/
@[simp]
theorem jacobiDnTau_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiDnTau τ 0 = 1 := by
  simp [jacobiGlaisherTau_def, hτ]

/-! ### The Jacobian elliptic functions as quotients of theta functions -/

/-- $`sn(\theta_3^2(0|\tau) \zeta | \tau)` equals
$`\theta_3(0|\tau)/\theta_2(0|\tau) \cdot \theta_1(\zeta|\tau)/\theta_4(\zeta|\tau)`
(DLMF 22.2.4). For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem jacobiSnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * (jacobiThetaOne ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_s, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3), deriv_jacobiThetaOne_zero]
  field_simp

/-- $`cn(\theta_3^2(0|\tau) \zeta | \tau)` equals
$`\theta_4(0|\tau)/\theta_2(0|\tau) \cdot \theta_2(\zeta|\tau)/\theta_4(\zeta|\tau)`
(DLMF 22.2.5). For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem jacobiCnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * (jacobiThetaTwo ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_c, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3)]
  field_simp

/-- $`dn(\theta_3^2(0|\tau) \zeta | \tau)` equals
$`\theta_4(0|\tau)/\theta_3(0|\tau) \cdot \theta_3(\zeta|\tau)/\theta_4(\zeta|\tau)`
(DLMF 22.2.6). For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem jacobiDnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ / jacobiThetaThree 0 τ *
        (jacobiThetaThree ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_d, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3)]
  field_simp

/-- $`\theta_s'(0|\tau) = 1` for {lean}`0 < τ.im`, so that $`\theta_s(u|\tau) = u + O(u^2)`. -/
theorem hasDerivAt_nevilleTheta_s_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (nevilleTheta .s τ) 1 0 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h1 := deriv_jacobiThetaOne_zero_ne_zero hτ
  -- the chain rule through `ζ = u/θ₃²(0|τ)`
  have hζ : HasDerivAt (fun u : ℂ ↦ u / jacobiThetaThree 0 τ ^ 2)
      (1 / jacobiThetaThree 0 τ ^ 2) 0 := (hasDerivAt_id 0).div_const _
  have hθ : HasDerivAt (fun z ↦ jacobiThetaOne z τ) (deriv (fun z ↦ jacobiThetaOne z τ) 0)
      (0 / jacobiThetaThree 0 τ ^ 2) := by
    rw [zero_div]
    exact (differentiable_jacobiThetaOne hτ 0).hasDerivAt
  have h := ((hθ.comp 0 hζ).const_mul (jacobiThetaThree 0 τ ^ 2)).div_const
    (deriv (fun z ↦ jacobiThetaOne z τ) 0)
  convert h using 1
  · exact funext (nevilleTheta_s τ)
  · field_simp

/-- The normalization of the Neville thetas (DLMF 22.2.4–22.2.9): $`\theta_s(0|\tau) = 0` with
$`\theta_s'(0|\tau) = 1`, and $`\theta_c(0|\tau) = \theta_d(0|\tau) = \theta_n(0|\tau) = 1`, so that
$`sn(u|\tau) = u + O(u^2)`. -/
theorem nevilleTheta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    nevilleTheta .s τ 0 = 0 ∧ HasDerivAt (nevilleTheta .s τ) 1 0 ∧
      nevilleTheta .c τ 0 = 1 ∧ nevilleTheta .d τ 0 = 1 ∧ nevilleTheta .n τ 0 = 1 :=
  ⟨nevilleTheta_s_zero τ, hasDerivAt_nevilleTheta_s_zero hτ, nevilleTheta_c_zero hτ,
    nevilleTheta_d_zero hτ, nevilleTheta_n_zero hτ⟩

/-- *Neville's thetas are entire*: each $`\theta_p(\cdot|\tau)` is differentiable on $`\mathbb{C}`
(for {lean}`τ.im ≤ 0` it is the constant $`0`). -/
theorem differentiable_nevilleTheta (p : JacobiLetter) (τ : ℂ) :
    Differentiable ℂ (nevilleTheta p τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [funext (nevilleTheta_undef p hτ)]
    exact differentiable_const 0
  have hζ : Differentiable ℂ fun u : ℂ ↦ u / jacobiThetaThree 0 τ ^ 2 :=
    differentiable_id.div_const _
  cases p
  · simp only [funext (nevilleTheta_s τ)]
    exact (((differentiable_jacobiThetaOne hτ).comp hζ).const_mul _).div_const _
  · simp only [funext (nevilleTheta_c τ)]
    exact ((differentiable_jacobiThetaTwo hτ).comp hζ).div_const _
  · simp only [funext (nevilleTheta_d τ)]
    exact ((differentiable_jacobiThetaThree hτ).comp hζ).div_const _
  · simp only [funext (nevilleTheta_n τ)]
    exact ((differentiable_jacobiThetaFour hτ).comp hζ).div_const _

/-- The quotient rule for $`pq(\cdot|\tau) = \theta_p/\theta_q` at a point where $`\theta_q` does
not vanish. -/
theorem hasDerivAt_jacobiGlaisherTau (p q : JacobiLetter) {τ u : ℂ}
    (hu : nevilleTheta q τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau p q τ)
      ((deriv (nevilleTheta p τ) u * nevilleTheta q τ u -
        nevilleTheta p τ u * deriv (nevilleTheta q τ) u) / nevilleTheta q τ u ^ 2) u := by
  rw [funext (jacobiGlaisherTau_def p q τ)]
  exact (differentiable_nevilleTheta p τ u).hasDerivAt.div
    (differentiable_nevilleTheta q τ u).hasDerivAt hu

/-! ### Zeros -/

namespace JacobiLetter

/-- The half-period $`\omega_p = a + b\tau` with $`(a, b)` returned here, such that the zeros of
$`\theta_p` in the theta argument $`\zeta` are the points $`(\Lambda + \omega_p)\pi`,
$`\Lambda = \mathbb{Z} + \tau\mathbb{Z}`. -/
noncomputable def zeroOffset : JacobiLetter → ℝ × ℝ
  | .s => (0, 0)
  | .c => (1 / 2, 0)
  | .d => (1 / 2, 1 / 2)
  | .n => (0, 1 / 2)

/-- The zero offset of $`\theta_s` is $`0`. -/
@[simp]
theorem zeroOffset_s : zeroOffset .s = (0, 0) := (rfl)

/-- The zero offset of $`\theta_c` is $`1/2`. -/
@[simp]
theorem zeroOffset_c : zeroOffset .c = (1 / 2, 0) := (rfl)

/-- The zero offset of $`\theta_d` is $`(1 + \tau)/2`. -/
@[simp]
theorem zeroOffset_d : zeroOffset .d = (1 / 2, 1 / 2) := (rfl)

/-- The zero offset of $`\theta_n` is $`\tau/2`. -/
@[simp]
theorem zeroOffset_n : zeroOffset .n = (0, 1 / 2) := (rfl)

end JacobiLetter

/-- $`\theta_n(u|\tau) \ne 0` if and only if $`\theta_4(u/\theta_3^2(0|\tau)|\tau) \ne 0`, for all
{lean}`τ` and {lean}`u`. -/
theorem nevilleTheta_n_ne_zero_iff (τ u : ℂ) :
    nevilleTheta .n τ u ≠ 0 ↔ jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ ≠ 0 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  rw [nevilleTheta_n, div_ne_zero_iff, and_iff_left (jacobiThetaFour_zero_ne_zero hτ)]

/-- The zeros of the Neville thetas: $`\theta_p(u|\tau) = 0` exactly when $`u/\theta_3^2(0|\tau)` is
$`(m + a + (n + b)\tau)\pi` with {forward_lean}`(a, b) = JacobiLetter.zeroOffset p` and
$`m, n \in \mathbb{Z}`. -/
theorem nevilleTheta_eq_zero_iff_zeroOffset {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter)
    (u : ℂ) : nevilleTheta p τ u = 0 ↔ ∃ m n : ℤ, u / jacobiThetaThree 0 τ ^ 2 =
      (((m + p.zeroOffset.1 : ℝ) : ℂ) + ((n + p.zeroOffset.2 : ℝ) : ℂ) * τ) * π := by
  cases p
  · simp [nevilleTheta_s, JacobiLetter.zeroOffset, jacobiThetaThree_zero_ne_zero hτ,
      deriv_jacobiThetaOne_zero_ne_zero hτ, jacobiThetaOne_eq_zero_iff hτ]
  · simp [nevilleTheta_c, JacobiLetter.zeroOffset, jacobiThetaTwo_zero_ne_zero hτ,
      jacobiThetaTwo_eq_zero_iff hτ]
  · simp [nevilleTheta_d, JacobiLetter.zeroOffset, jacobiThetaThree_zero_ne_zero hτ,
      jacobiThetaThree_eq_zero_iff hτ]
  · simp [nevilleTheta_n, JacobiLetter.zeroOffset, jacobiThetaFour_zero_ne_zero hτ,
      jacobiThetaFour_eq_zero_iff hτ]

/-- *Two different Neville thetas have no common zero*: the zeros of
$`\theta_s, \theta_c, \theta_d, \theta_n` are the four disjoint translates of the lattice
$`2K\mathbb{Z} + 2iK'\mathbb{Z}` by $`0, K, K + iK', iK'`. -/
theorem nevilleTheta_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {p q : JacobiLetter}
    (hpq : p ≠ q) {u : ℂ} (hp : nevilleTheta p τ u = 0) : nevilleTheta q τ u ≠ 0 := by
  intro hq
  obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff_zeroOffset hτ p u).1 hp
  obtain ⟨m', n', hmn'⟩ := (nevilleTheta_eq_zero_iff_zeroOffset hτ q u).1 hq
  -- `1` and `τ` are linearly independent over `ℝ`
  have key : ∀ a b c d : ℝ, ((a : ℂ) + b * τ) * π = (c + d * τ) * π → a = c ∧ b = d := by
    intro a b c d h
    have h' := mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) h
    have him := congrArg im h'
    have hre := congrArg re h'
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add, add_re,
      mul_re, sub_zero] at him hre
    obtain rfl := mul_right_cancel₀ hτ.ne' him
    exact ⟨by linarith, rfl⟩
  obtain ⟨h1, h2⟩ := key _ _ _ _ (hmn.symm.trans hmn')
  have half : ∀ k l : ℤ, (k : ℝ) + 1 / 2 ≠ l := by
    intro k l h
    have : ((2 * (l - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * (l - k) = 1 := by exact_mod_cast this
    omega
  cases p <;> cases q <;> simp only [JacobiLetter.zeroOffset, add_zero] at h1 h2 <;>
    first
    | exact hpq rfl
    | exact half _ _ h1 | exact half _ _ h1.symm | exact half _ _ h2 | exact half _ _ h2.symm

/-- Each Glaisher quotient is meromorphic on $`\mathbb{C}`, for every {lean}`τ`. -/
theorem meromorphic_jacobiGlaisherTau_of_any (p q : JacobiLetter) (τ : ℂ) :
    Meromorphic (jacobiGlaisherTau p q τ) := by
  rw [funext (jacobiGlaisherTau_def p q τ)]
  exact fun u ↦ ((differentiable_nevilleTheta p τ).analyticAt u).meromorphicAt.div
    ((differentiable_nevilleTheta q τ).analyticAt u).meromorphicAt

/-- *The Jacobian elliptic functions are meromorphic*: for {lean}`0 < τ.im`, each Neville theta
$`\theta_p(\cdot|\tau)` is entire, two different Neville thetas have no common zero, and each
quotient $`pq(\cdot|\tau)` is meromorphic on $`\mathbb{C}`. -/
theorem meromorphic_jacobiGlaisherTau {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) :
    Differentiable ℂ (nevilleTheta p τ) ∧
      (p ≠ q → ∀ u, nevilleTheta p τ u = 0 → nevilleTheta q τ u ≠ 0) ∧
      Meromorphic (jacobiGlaisherTau p q τ) :=
  ⟨differentiable_nevilleTheta p τ, fun hpq _ ↦ nevilleTheta_ne_zero_of_eq_zero hτ hpq,
    meromorphic_jacobiGlaisherTau_of_any p q τ⟩

end TauCeti
