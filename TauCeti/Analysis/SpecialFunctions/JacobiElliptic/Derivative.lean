/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriods
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives and differential equations of the Jacobian elliptic functions

With {forward_lean (ns := TauCeti)}`k = thetaModulus τ` and
{forward_lean (ns := TauCeti)}`k' = thetaComplModulus τ`, at every $`u` with
$`\theta_n(u|\tau) \ne 0` (DLMF Table 22.13.1, Whittaker–Watson §22.11)

  $`\operatorname{sn}' = \operatorname{cn} \operatorname{dn}`,
  $`\operatorname{cn}' = -\operatorname{sn} \operatorname{dn}`, $`dn' = -k^2 sn cn`,

and hence (DLMF 22.13.1–22.13.3, 22.13.13)

  $`(sn')^2 = (1 - sn^2)(1 - k^2 sn^2)`,  $`(cn')^2 = (1 - cn^2)(k'^2 + k^2 cn^2)`,
  $`(dn')^2 = (1 - dn^2)(dn^2 - k'^2)`,  $`sn'' = -(1 + k^2) sn + 2 k^2 sn^3`.

The second-order equation holds at every $`u`: at a zero of $`\theta_n` both sides take Lean's junk
value $`0`, since $`\operatorname{sn}'` is not differentiable there.

The derivatives are quotient-rule consequences of three identities between Neville's theta
functions that hold at every $`u`, zeros included:

  $`\theta_c' \theta_n - \theta_c \theta_n' = -\theta_s \theta_d`,
  $`\theta_s' \theta_n - \theta_s \theta_n' = \theta_c \theta_d`,
  $`\theta_d' \theta_n - \theta_d \theta_n' = -k^2 \theta_s \theta_c`.

The first is {name}`TauCeti.deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub` at
$`\zeta = u/\theta_3^2(0|\tau)`. Its translate by the quarter period $`K` is
$`\theta_s' \theta_d - \theta_s \theta_d' = \theta_c \theta_n`. The other two follow from these and
the derivatives of the quadratic relations $`\theta_s^2 + \theta_c^2 = \theta_n^2` and
$`\theta_d^2 + k^2 \theta_s^2 = \theta_n^2`: these determine the second identity after
multiplication by $`\theta_s` and the third after multiplication by $`\theta_d`, and $`\theta_s` and
$`\theta_d` have no common zero.

## Main results

* {forward}`TauCeti.hasDerivAt_jacobiSnTau`, {forward}`TauCeti.hasDerivAt_jacobiCnTau`,
  {forward}`TauCeti.hasDerivAt_jacobiDnTau`: the derivatives of $`\operatorname{sn}`,
  $`\operatorname{cn}`, $`\operatorname{dn}`.
* {forward}`TauCeti.sq_deriv_jacobiSnTau`, {forward}`TauCeti.sq_deriv_jacobiCnTau`,
  {forward}`TauCeti.sq_deriv_jacobiDnTau`: the first-order differential equations.
* {forward}`TauCeti.deriv_deriv_jacobiSnTau`: the second-order differential equation of
  $`\operatorname{sn}`.
* {forward}`TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_n_sub`,
  {forward}`TauCeti.deriv_nevilleTheta_c_mul_nevilleTheta_n_sub`,
  {forward}`TauCeti.deriv_nevilleTheta_d_mul_nevilleTheta_n_sub`: the three identities between
  Neville's theta functions.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §22.11.
* D. F. Lawden, _Elliptic Functions and Applications_, (2.5.2)–(2.5.4).
* NIST _Digital Library of Mathematical Functions_, Table 22.13.1, 22.13.1–22.13.3, 22.13.13.
-/

public section

open Complex

namespace TauCeti

/-! ### Identities between Neville's theta functions and their derivatives -/

/-- For all {lean}`u` and {lean}`τ`,
$`\theta_c'(u|\tau) \theta_n(u|\tau) - \theta_c(u|\tau) \theta_n'(u|\tau) = -\theta_s(u|\tau) \theta_d(u|\tau)`,
the primes being derivatives in {lean}`u`. For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem deriv_nevilleTheta_c_mul_nevilleTheta_n_sub (τ u : ℂ) :
    deriv (nevilleTheta .c τ) u * nevilleTheta .n τ u -
        nevilleTheta .c τ u * deriv (nevilleTheta .n τ) u =
      -(nevilleTheta .s τ u * nevilleTheta .d τ u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hζ : HasDerivAt (fun v : ℂ ↦ v / jacobiThetaThree 0 τ ^ 2)
      (1 / jacobiThetaThree 0 τ ^ 2) u := (hasDerivAt_id' u).div_const _
  have hc : deriv (nevilleTheta .c τ) u =
      deriv (jacobiThetaTwo · τ) (u / jacobiThetaThree 0 τ ^ 2) *
        (1 / jacobiThetaThree 0 τ ^ 2) / jacobiThetaTwo 0 τ := by
    rw [funext (nevilleTheta_c τ)]
    exact (((differentiable_jacobiThetaTwo hτ _).hasDerivAt.comp u hζ).div_const _).deriv
  have hn : deriv (nevilleTheta .n τ) u =
      deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) *
        (1 / jacobiThetaThree 0 τ ^ 2) / jacobiThetaFour 0 τ := by
    rw [funext (nevilleTheta_n τ)]
    exact (((differentiable_jacobiThetaFour hτ _).hasDerivAt.comp u hζ).div_const _).deriv
  have key := deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub (u / jacobiThetaThree 0 τ ^ 2) τ
  rw [hc, hn, nevilleTheta_c, nevilleTheta_n, nevilleTheta_s, nevilleTheta_d,
    deriv_jacobiThetaOne_zero]
  field_simp
  linear_combination key

/-- For all {lean}`u` and {lean}`τ`,
$`\theta_s'(u|\tau) \theta_d(u|\tau) - \theta_s(u|\tau) \theta_d'(u|\tau) = \theta_c(u|\tau) \theta_n(u|\tau)`,
the primes being derivatives in {lean}`u`: the translate of
{name}`TauCeti.deriv_nevilleTheta_c_mul_nevilleTheta_n_sub` by the quarter period $`K`. For
{lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem deriv_nevilleTheta_s_mul_nevilleTheta_d_sub (τ u : ℂ) :
    deriv (nevilleTheta .s τ) u * nevilleTheta .d τ u -
        nevilleTheta .s τ u * deriv (nevilleTheta .d τ) u =
      nevilleTheta .c τ u * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hc : deriv (nevilleTheta .c τ) (u + jacobiK τ) =
      -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * deriv (nevilleTheta .s τ) u := by
    rw [← deriv_comp_add_const, funext (nevilleTheta_c_add_jacobiK τ), deriv_const_mul_field]
  have hn : deriv (nevilleTheta .n τ) (u + jacobiK τ) =
      jacobiThetaThree 0 τ / jacobiThetaFour 0 τ * deriv (nevilleTheta .d τ) u := by
    rw [← deriv_comp_add_const, funext (nevilleTheta_n_add_jacobiK τ), deriv_const_mul_field]
  have key := deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ (u + jacobiK τ)
  rw [hc, hn, nevilleTheta_c_add_jacobiK, nevilleTheta_n_add_jacobiK, nevilleTheta_s_add_jacobiK,
    nevilleTheta_d_add_jacobiK] at key
  field_simp at key
  linear_combination -key

/-- For all {lean}`u` and {lean}`τ`,
$`\theta_s'(u|\tau) \theta_n(u|\tau) - \theta_s(u|\tau) \theta_n'(u|\tau) = \theta_c(u|\tau) \theta_d(u|\tau)`,
the primes being derivatives in {lean}`u`. For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem deriv_nevilleTheta_s_mul_nevilleTheta_n_sub (τ u : ℂ) :
    deriv (nevilleTheta .s τ) u * nevilleTheta .n τ u -
        nevilleTheta .s τ u * deriv (nevilleTheta .n τ) u =
      nevilleTheta .c τ u * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have hs := (differentiable_nevilleTheta .s τ u).hasDerivAt
  have hc := (differentiable_nevilleTheta .c τ u).hasDerivAt
  have hn := (differentiable_nevilleTheta .n τ u).hasDerivAt
  -- the derivative of `θ_s² + θ_c² = θ_n²`
  have q := ((hs.mul hs).add (hc.mul hc)).unique
    ((hn.mul hn).congr_of_eventuallyEq (.of_forall fun v ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (nevilleTheta_sq_add_sq τ v).1))
  have r := nevilleTheta_sq_add_sq τ u
  have f₁ := deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u
  have f₂ := deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_s`, and by `θ_d` at a zero of `θ_s`
  rcases eq_or_ne (nevilleTheta .s τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) h)
    linear_combination
      (deriv (nevilleTheta .d τ) u * nevilleTheta .n τ u -
        nevilleTheta .d τ u * deriv (nevilleTheta .n τ) u +
        thetaModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .c τ u) * h +
      nevilleTheta .n τ u * f₂ - nevilleTheta .c τ u * r.2.1
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination (nevilleTheta .n τ u / 2) * q - nevilleTheta .c τ u * f₁ -
      deriv (nevilleTheta .n τ) u * r.1

/-- For all {lean}`u` and {lean}`τ`, with {forward_lean}`k = thetaModulus τ`,
$`\theta_d'(u|\tau) \theta_n(u|\tau) - \theta_d(u|\tau) \theta_n'(u|\tau) = -k^2 \theta_s(u|\tau) \theta_c(u|\tau)`,
the primes being derivatives in {lean}`u`. For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem deriv_nevilleTheta_d_mul_nevilleTheta_n_sub (τ u : ℂ) :
    deriv (nevilleTheta .d τ) u * nevilleTheta .n τ u -
        nevilleTheta .d τ u * deriv (nevilleTheta .n τ) u =
      -(thetaModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .c τ u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have hs := (differentiable_nevilleTheta .s τ u).hasDerivAt
  have hd := (differentiable_nevilleTheta .d τ u).hasDerivAt
  have hn := (differentiable_nevilleTheta .n τ u).hasDerivAt
  -- the derivative of `θ_d² + k² θ_s² = θ_n²`
  have q := ((hd.mul hd).add ((hs.mul hs).const_mul (thetaModulus τ ^ 2))).unique
    ((hn.mul hn).congr_of_eventuallyEq (.of_forall fun v ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (nevilleTheta_sq_add_sq τ v).2.1))
  have r := (nevilleTheta_sq_add_sq τ u).2.1
  have f₂ := deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u
  have f₃ := deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_d` and by `θ_s`
  rcases eq_or_ne (nevilleTheta .s τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) h)
    linear_combination (nevilleTheta .n τ u / 2) * q -
      thetaModulus τ ^ 2 * nevilleTheta .s τ u * f₃ - deriv (nevilleTheta .n τ) u * r
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination nevilleTheta .d τ u * f₃ - nevilleTheta .n τ u * f₂ +
      nevilleTheta .c τ u * r

/-! ### The derivatives of $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}` -/

/-- $`\operatorname{sn}' = \operatorname{cn} \operatorname{dn}` where $`\theta_n(u|\tau) \ne 0`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiSnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiSnTau τ) (jacobiCnTau τ u * jacobiDnTau τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .s .n hu).congr_deriv ?_
  rw [deriv_nevilleTheta_s_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- $`\operatorname{cn}' = -\operatorname{sn} \operatorname{dn}` where $`\theta_n(u|\tau) \ne 0`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiCnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiCnTau τ) (-(jacobiSnTau τ u * jacobiDnTau τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .c .n hu).congr_deriv ?_
  rw [deriv_nevilleTheta_c_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- $`dn' = -k^2 sn cn` where $`\theta_n(u|\tau) \ne 0`, with {forward_lean}`k = thetaModulus τ`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiDnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiDnTau τ)
      (-(thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiCnTau τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .d .n hu).congr_deriv ?_
  rw [deriv_nevilleTheta_d_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-! ### The differential equations -/

/-- $`(sn')^2 = (1 - sn^2)(1 - k^2 sn^2)` where $`\theta_n(u|\tau) \ne 0`, with
{forward_lean}`k = thetaModulus τ` (DLMF 22.13.1). -/
theorem sq_deriv_jacobiSnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    deriv (jacobiSnTau τ) u ^ 2 =
      (1 - jacobiSnTau τ u ^ 2) * (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) := by
  rw [(hasDerivAt_jacobiSnTau hu).deriv]
  linear_combination jacobiDnTau τ u ^ 2 * jacobiSnTau_sq_add_jacobiCnTau_sq hu +
    (1 - jacobiSnTau τ u ^ 2) * jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu

/-- $`(cn')^2 = (1 - cn^2)(k'^2 + k^2 cn^2)` where $`\theta_n(u|\tau) \ne 0`, with
{forward_lean}`k = thetaModulus τ` and {forward_lean}`k' = thetaComplModulus τ` (DLMF 22.13.2). -/
theorem sq_deriv_jacobiCnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    deriv (jacobiCnTau τ) u ^ 2 =
      (1 - jacobiCnTau τ u ^ 2) *
        (thetaComplModulus τ ^ 2 + thetaModulus τ ^ 2 * jacobiCnTau τ u ^ 2) := by
  rw [(hasDerivAt_jacobiCnTau hu).deriv]
  linear_combination jacobiDnTau τ u ^ 2 * jacobiSnTau_sq_add_jacobiCnTau_sq hu +
    (1 - jacobiCnTau τ u ^ 2) * jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq hu

/-- $`(dn')^2 = (1 - dn^2)(dn^2 - k'^2)` where $`\theta_n(u|\tau) \ne 0`, with
{forward_lean}`k' = thetaComplModulus τ` (DLMF 22.13.3). -/
theorem sq_deriv_jacobiDnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    deriv (jacobiDnTau τ) u ^ 2 =
      (1 - jacobiDnTau τ u ^ 2) * (jacobiDnTau τ u ^ 2 - thetaComplModulus τ ^ 2) := by
  rw [(hasDerivAt_jacobiDnTau hu).deriv]
  linear_combination
    thetaModulus τ ^ 2 * jacobiCnTau τ u ^ 2 *
      jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu -
    (1 - jacobiDnTau τ u ^ 2) * jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq hu

/-- For {lean}`0 < τ.im`, the derivative $`\operatorname{sn}'`, with Lean's junk value at the poles
of $`\operatorname{sn}`, is not differentiable at a zero of $`\theta_n`: nearby
$`sn' \theta_n^2 = \theta_c \theta_d`, which does not vanish there. -/
theorem not_differentiableAt_deriv_jacobiSnTau {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ}
    (hu : nevilleTheta .n τ u = 0) : ¬DifferentiableAt ℂ (deriv (jacobiSnTau τ)) u := by
  intro hdiff
  have hcont (p : JacobiLetter) : ContinuousAt (nevilleTheta p τ) u :=
    (differentiable_nevilleTheta p τ).continuous.continuousAt
  have hF : ContinuousAt (fun v ↦ deriv (jacobiSnTau τ) v * nevilleTheta .n τ v ^ 2 -
      nevilleTheta .c τ v * nevilleTheta .d τ v) u :=
    (hdiff.continuousAt.mul ((hcont .n).pow 2)).sub ((hcont .c).mul (hcont .d))
  have hne : deriv (jacobiSnTau τ) u * nevilleTheta .n τ u ^ 2 -
      nevilleTheta .c τ u * nevilleTheta .d τ u ≠ 0 := by
    simpa [hu] using And.intro (nevilleTheta_ne_zero_of_eq_zero hτ (q := .c) (by decide) hu)
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) hu)
  -- this function vanishes wherever `θ_n` does not, so `θ_n` vanishes near `u`, hence everywhere
  have hzero : nevilleTheta .n τ =ᶠ[nhds u] 0 := by
    filter_upwards [hF.eventually_ne hne] with v hv
    by_contra hnv
    replace hnv : nevilleTheta .n τ v ≠ 0 := hnv
    refine hv ?_
    rw [(hasDerivAt_jacobiSnTau hnv).deriv]
    simp only [jacobiGlaisherTau_def]
    rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hnv), sub_self]
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ ↦ (differentiable_nevilleTheta .n τ).analyticAt z) isPreconnected_univ
    (Set.mem_univ u) hzero (Set.mem_univ 0)
  simp [nevilleTheta_n_zero hτ] at h0

/-- $`sn'' = -(1 + k^2) sn + 2 k^2 sn^3` for all {lean}`u` and {lean}`τ`, with
{forward_lean}`k = thetaModulus τ` (DLMF 22.13.13). At a zero of $`\theta_n`, and for
{lean}`τ.im ≤ 0`, both sides are $`0`. -/
theorem deriv_deriv_jacobiSnTau (τ u : ℂ) :
    deriv (deriv (jacobiSnTau τ)) u =
      -(1 + thetaModulus τ ^ 2) * jacobiSnTau τ u +
        2 * thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 3 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : jacobiSnTau τ = fun _ ↦ 0 :=
      funext fun v ↦ by simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
    rw [h0]
    simp
  by_cases hu : nevilleTheta .n τ u = 0
  · rw [deriv_zero_of_not_differentiableAt (not_differentiableAt_deriv_jacobiSnTau hτ hu)]
    simp [jacobiGlaisherTau_def, hu]
  -- `sn' = cn dn` on the open set where `θ_n` does not vanish
  have hev : deriv (jacobiSnTau τ) =ᶠ[nhds u] fun v ↦ jacobiCnTau τ v * jacobiDnTau τ v := by
    filter_upwards [(differentiable_nevilleTheta .n τ).continuous.continuousAt.eventually_ne hu]
      with v hv using (hasDerivAt_jacobiSnTau hv).deriv
  rw [(((hasDerivAt_jacobiCnTau hu).mul (hasDerivAt_jacobiDnTau hu)).congr_of_eventuallyEq
    hev).deriv]
  linear_combination
    -jacobiSnTau τ u * jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu -
    thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiSnTau_sq_add_jacobiCnTau_sq hu

end TauCeti
