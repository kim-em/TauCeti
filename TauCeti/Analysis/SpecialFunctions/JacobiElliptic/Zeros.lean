/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriods
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeros, poles, residues and special values of the Jacobian elliptic functions

For $`0 < \operatorname{Im}(\tau)`, with the quarter periods
{forward_lean (ns := TauCeti)}`K = jacobiK τ` and $`iK' = \tau K`, the Neville thetas vanish exactly
on four translates of the lattice $`2K\mathbb{Z} + 2iK'\mathbb{Z}` (DLMF Tables 22.4.1–22.4.2):
$`\theta_s` at $`2mK + 2niK'`, $`\theta_c` at $`(2m + 1)K + 2niK'`, $`\theta_d` at
$`(2m + 1)K + (2n + 1)iK'` and $`\theta_n` at $`2mK + (2n + 1)iK'`. Every zero is simple, so each
Glaisher quotient $`pq` ($`p \ne q`) has simple zeros at the zeros of $`\theta_p` and simple poles
at the zeros of $`\theta_q`.

At the pole $`iK'`, the functions $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}`
have the residues $`k^{-1}`, $`-ik^{-1}` and $`-i` (DLMF Table 22.5.1), where
{forward_lean (ns := TauCeti)}`k = thetaModulus τ`; at $`K` and $`K + iK'` they take the special
values $`\operatorname{sn}(K) = 1`, $`\operatorname{cn}(K) = 0`, $`dn K = k'`,
$`\operatorname{sn}(K + iK') = k^{-1}`, $`\operatorname{cn}(K + iK') = -ik'k^{-1}` and
$`\operatorname{dn}(K + iK') = 0` (Lawden (2.2.20)–(2.2.22); DLMF Table 22.5.1), with
$`k' = \operatorname{thetaComplModulus}(\tau)`.

The zeros are those of the theta functions at $`\zeta = u/\theta_3^2(0|\tau)`, with
$`\pi \theta_3^2(0|\tau) = 2K`. The residues and the special values follow from the quarter-period
translations $`\operatorname{sn}(u + iK') = k^{-1} \operatorname{ns}(u)`,
$`\operatorname{cn}(u + iK') = -ik^{-1} \operatorname{ds}(u)`,
$`\operatorname{dn}(u + iK') = -i \operatorname{cs}(u)` and $`\theta_s(u) = u + O(u^2)`.

## Main results

* {forward}`TauCeti.nevilleTheta_eq_zero_iff`: the zeros of the four Neville thetas.
* {forward}`TauCeti.deriv_nevilleTheta_ne_zero_of_eq_zero`,
  {forward}`TauCeti.analyticOrderAt_nevilleTheta_eq_one`: the zeros of the Neville thetas are
  simple.
* {forward}`TauCeti.meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_left`,
  {forward}`TauCeti.meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_right`: every zero and every
  pole of $`pq` is simple.
* {forward}`TauCeti.tendsto_mul_jacobiGlaisherTau_s`: $`u \cdot rs(u) \to \theta_r(0)` as
  $`u \to 0`, the residue of $`rs` at $`0`.
* {forward}`TauCeti.tendsto_sub_mul_jacobiSnTau`: the residues of $`\operatorname{sn}`,
  $`\operatorname{cn}`, $`\operatorname{dn}` at $`iK'`.
* {forward}`TauCeti.jacobiSnTau_jacobiK`, {forward}`TauCeti.jacobiCnTau_jacobiK`,
  {forward}`TauCeti.jacobiDnTau_jacobiK`,
  {forward}`TauCeti.jacobiSnTau_jacobiK_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiCnTau_jacobiK_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiDnTau_jacobiK_add_tau_mul_jacobiK`: the special values at $`K` and
  $`K + iK'`.
* {forward}`TauCeti.nevilleTheta_n_jacobiK_ne_zero`: $`\theta_n` does not vanish at $`K`.

## References

* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (2.1.22)–(2.1.23),
  p. 26, (2.2.9)–(2.2.10), pp. 27–28, (2.2.20)–(2.2.22), p. 28, and §2.8, (2.8.5), p. 42.
* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §22.341, p. 504.
* NIST _Digital Library of Mathematical Functions_, Tables 22.4.1, 22.4.2 and 22.5.1.
-/

public section

open Complex Filter Topology
open scoped Real

namespace TauCeti

/-! ### Zeros -/

/-- A point {lean}`u` scaled by $`\theta_3^2(0|\tau)` is the lattice point $`(x + y\tau)\pi` exactly
when $`u = 2xK + 2y\tau K`, where $`K = (\pi/2) \theta_3^2(0|\tau)`. -/
private theorem div_jacobiThetaThree_sq_eq_iff {τ : ℂ} (hτ : 0 < τ.im) (u x y : ℂ) :
    u / jacobiThetaThree 0 τ ^ 2 = (x + y * τ) * π ↔
      u = 2 * x * jacobiK τ + 2 * y * τ * jacobiK τ := by
  rw [div_eq_iff (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ)), jacobiK_def]
  constructor <;> intro h <;> linear_combination h

/-- *The zeros of the Neville thetas* (DLMF Tables 22.4.1–22.4.2): for {lean}`0 < τ.im`, with
{forward_lean}`K = jacobiK τ` and $`iK' = \tau K`, $`\theta_s` vanishes exactly at $`2mK + 2niK'`,
$`\theta_c` at $`(2m + 1)K + 2niK'`, $`\theta_d` at $`(2m + 1)K + (2n + 1)iK'` and $`\theta_n` at
$`2mK + (2n + 1)iK'`, $`m, n \in \mathbb{Z}`. These are the zeros ($`\theta_p`) and the poles
($`\theta_q`) of $`pq`. -/
theorem nevilleTheta_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    let K := jacobiK τ
    (nevilleTheta .s τ u = 0 ↔ ∃ m n : ℤ, u = 2 * m * K + 2 * n * τ * K) ∧
      (nevilleTheta .c τ u = 0 ↔ ∃ m n : ℤ, u = (2 * m + 1) * K + 2 * n * τ * K) ∧
      (nevilleTheta .d τ u = 0 ↔ ∃ m n : ℤ, u = (2 * m + 1) * K + (2 * n + 1) * τ * K) ∧
      (nevilleTheta .n τ u = 0 ↔ ∃ m n : ℤ, u = 2 * m * K + (2 * n + 1) * τ * K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [nevilleTheta_eq_zero_iff_zeroOffset hτ]
    refine exists_congr fun m ↦ exists_congr fun n ↦ ?_
    rw [div_jacobiThetaThree_sq_eq_iff hτ]
    simp only [JacobiLetter.zeroOffset_s, JacobiLetter.zeroOffset_c, JacobiLetter.zeroOffset_d,
      JacobiLetter.zeroOffset_n]
    push_cast
    constructor <;> intro h <;> linear_combination h

/-- Neville's $`\theta_p(\cdot|\tau)` is $`u \mapsto c \theta(u/\theta_3^2(0|\tau))` with $`c \ne 0`
and $`\theta` one of the four entire theta functions, whose zeros are simple. -/
private theorem exists_nevilleTheta_eq_const_mul_comp {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) :
    ∃ (c : ℂ) (θ : ℂ → ℂ), c ≠ 0 ∧ Differentiable ℂ θ ∧ (∀ z, θ z = 0 → deriv θ z ≠ 0) ∧
      nevilleTheta p τ = fun u ↦ c * θ (u / jacobiThetaThree 0 τ ^ 2) := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  cases p
  · refine ⟨jacobiThetaThree 0 τ ^ 2 / deriv (jacobiThetaOne · τ) 0, (jacobiThetaOne · τ),
      div_ne_zero (pow_ne_zero 2 h3) (deriv_jacobiThetaOne_zero_ne_zero hτ),
      differentiable_jacobiThetaOne hτ, fun _ ↦ deriv_jacobiThetaOne_ne_zero_of_eq_zero hτ,
      funext fun u ↦ ?_⟩
    rw [nevilleTheta_s]
    ring
  · refine ⟨(jacobiThetaTwo 0 τ)⁻¹, (jacobiThetaTwo · τ),
      inv_ne_zero (jacobiThetaTwo_zero_ne_zero hτ), differentiable_jacobiThetaTwo hτ,
      fun _ ↦ deriv_jacobiThetaTwo_ne_zero_of_eq_zero hτ, funext fun u ↦ ?_⟩
    rw [nevilleTheta_c, div_eq_inv_mul]
  · refine ⟨(jacobiThetaThree 0 τ)⁻¹, (jacobiThetaThree · τ), inv_ne_zero h3,
      differentiable_jacobiThetaThree hτ, fun _ ↦ deriv_jacobiThetaThree_ne_zero_of_eq_zero hτ,
      funext fun u ↦ ?_⟩
    rw [nevilleTheta_d, div_eq_inv_mul]
  · refine ⟨(jacobiThetaFour 0 τ)⁻¹, (jacobiThetaFour · τ),
      inv_ne_zero (jacobiThetaFour_zero_ne_zero hτ), differentiable_jacobiThetaFour hτ,
      fun _ ↦ deriv_jacobiThetaFour_ne_zero_of_eq_zero hτ, funext fun u ↦ ?_⟩
    rw [nevilleTheta_n, div_eq_inv_mul]

/-- *The zeros of the Neville thetas are simple*: for {lean}`0 < τ.im`, $`\theta_p'(u|\tau) \ne 0`
wherever $`\theta_p(u|\tau) = 0`. -/
theorem deriv_nevilleTheta_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {p : JacobiLetter}
    {u : ℂ} (hu : nevilleTheta p τ u = 0) : deriv (nevilleTheta p τ) u ≠ 0 := by
  obtain ⟨c, θ, hc, hθ, hθ', hp⟩ := exists_nevilleTheta_eq_const_mul_comp hτ p
  have h3 := pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ)
  rw [hp] at hu ⊢
  have hu' : θ (u / jacobiThetaThree 0 τ ^ 2) = 0 := (mul_eq_zero.1 hu).resolve_left hc
  -- the chain rule through `ζ = u/θ₃²(0|τ)`
  have hd : HasDerivAt (fun u ↦ c * θ (u / jacobiThetaThree 0 τ ^ 2))
      (c * (deriv θ (u / jacobiThetaThree 0 τ ^ 2) * (1 / jacobiThetaThree 0 τ ^ 2))) u :=
    ((hθ _).hasDerivAt.comp u ((hasDerivAt_id' u).div_const _)).const_mul c
  rw [hd.deriv]
  exact mul_ne_zero hc (mul_ne_zero (hθ' _ hu') (div_ne_zero one_ne_zero h3))

/-- The analytic order of $`\theta_p(\cdot|\tau)` at each of its zeros is $`1`, for
{lean}`0 < τ.im`. -/
theorem analyticOrderAt_nevilleTheta_eq_one {τ : ℂ} (hτ : 0 < τ.im) {p : JacobiLetter}
    {u : ℂ} (hu : nevilleTheta p τ u = 0) : analyticOrderAt (nevilleTheta p τ) u = 1 :=
  ((differentiable_nevilleTheta p τ).analyticAt u).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    hu (deriv_nevilleTheta_ne_zero_of_eq_zero hτ hu)

/-- The meromorphic order of $`\theta_p(\cdot|\tau)` at {lean}`u` is $`1` at a zero and $`0`
elsewhere. -/
private theorem meromorphicOrderAt_nevilleTheta {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter)
    (u : ℂ) :
    meromorphicOrderAt (nevilleTheta p τ) u = if nevilleTheta p τ u = 0 then 1 else 0 := by
  have ha := (differentiable_nevilleTheta p τ).analyticAt u
  rw [ha.meromorphicOrderAt_eq]
  split_ifs with hu
  · simp [analyticOrderAt_nevilleTheta_eq_one hτ hu]
  · simp [ha.analyticOrderAt_eq_zero.2 hu]

/-- The meromorphic order of $`pq(\cdot|\tau)` is the order of $`\theta_p` minus the order of
$`\theta_q`. -/
private theorem meromorphicOrderAt_jacobiGlaisherTau {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter)
    (u : ℂ) : meromorphicOrderAt (jacobiGlaisherTau p q τ) u =
      (if nevilleTheta p τ u = 0 then 1 else 0) - (if nevilleTheta q τ u = 0 then 1 else 0) := by
  rw [show jacobiGlaisherTau p q τ = nevilleTheta p τ / nevilleTheta q τ from
      funext (jacobiGlaisherTau_def p q τ),
    meromorphicOrderAt_div ((differentiable_nevilleTheta p τ).analyticAt u).meromorphicAt
      ((differentiable_nevilleTheta q τ).analyticAt u).meromorphicAt,
    meromorphicOrderAt_nevilleTheta hτ, meromorphicOrderAt_nevilleTheta hτ]

/-- *The zeros of $`pq` are simple*: for {lean}`0 < τ.im` and $`p \ne q`, $`pq(\cdot|\tau)` has a
zero of order $`1` at every zero of $`\theta_p`. -/
theorem meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_left {τ : ℂ} (hτ : 0 < τ.im)
    {p q : JacobiLetter} (hpq : p ≠ q) {u : ℂ} (hu : nevilleTheta p τ u = 0) :
    meromorphicOrderAt (jacobiGlaisherTau p q τ) u = 1 := by
  simp [meromorphicOrderAt_jacobiGlaisherTau hτ, hu, nevilleTheta_ne_zero_of_eq_zero hτ hpq hu]

/-- *The poles of $`pq` are simple*: for {lean}`0 < τ.im` and $`p \ne q`, $`pq(\cdot|\tau)` has a
pole of order $`1` at every zero of $`\theta_q`. -/
theorem meromorphicOrderAt_jacobiGlaisherTau_of_eq_zero_right {τ : ℂ} (hτ : 0 < τ.im)
    {p q : JacobiLetter} (hpq : p ≠ q) {u : ℂ} (hu : nevilleTheta q τ u = 0) :
    meromorphicOrderAt (jacobiGlaisherTau p q τ) u = -1 := by
  simp [meromorphicOrderAt_jacobiGlaisherTau hτ, hu,
    nevilleTheta_ne_zero_of_eq_zero hτ (Ne.symm hpq) hu]

/-! ### Residues -/

/-- *The residue of $`rs` at $`0`*: for every letter {lean}`r`,
$`u \cdot rs(u|\tau) \to \theta_r(0|\tau)` as $`u \to 0`, $`u \ne 0`, since
$`\theta_s(u|\tau) = u + O(u^2)` for {lean}`0 < τ.im` (for {lean}`τ.im ≤ 0` both sides are $`0`). -/
theorem tendsto_mul_jacobiGlaisherTau_s (τ : ℂ) (r : JacobiLetter) :
    Tendsto (fun u ↦ u * jacobiGlaisherTau r .s τ u) (𝓝[≠] 0) (𝓝 (nevilleTheta r τ 0)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  -- `θ_s(u)/u → 1`, the slope of `θ_s` at `0`
  have hs : Tendsto (fun u ↦ nevilleTheta .s τ u / u) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_nevilleTheta_s_zero hτ).tendsto_slope.congr fun u ↦ ?_
    rw [slope_def_field, nevilleTheta_s_zero, sub_zero, sub_zero]
  have hr : Tendsto (nevilleTheta r τ) (𝓝[≠] 0) (𝓝 (nevilleTheta r τ 0)) :=
    ((differentiable_nevilleTheta r τ).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hr.mul (hs.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  simp only [jacobiGlaisherTau_def, inv_div]
  field_simp [hu]

/-- *The residues of $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}` at
$`iK' = \tau K`* (DLMF Table 22.5.1): for {lean}`0 < τ.im`,
$`(u - iK') \operatorname{sn}(u) \to k^{-1}`, $`(u - iK') \operatorname{cn}(u) \to -ik^{-1}` and
$`(u - iK') \operatorname{dn}(u) \to -i` as $`u \to iK'`, $`u \ne iK'`, where
{forward_lean}`k = thetaModulus τ`. -/
theorem tendsto_sub_mul_jacobiSnTau {τ : ℂ} (hτ : 0 < τ.im) :
    let p := τ * jacobiK τ
    Tendsto (fun u ↦ (u - p) * jacobiSnTau τ u) (𝓝[≠] p) (𝓝 (thetaModulus τ)⁻¹) ∧
      Tendsto (fun u ↦ (u - p) * jacobiCnTau τ u) (𝓝[≠] p) (𝓝 (-I * (thetaModulus τ)⁻¹)) ∧
      Tendsto (fun u ↦ (u - p) * jacobiDnTau τ u) (𝓝[≠] p) (𝓝 (-I)) := by
  dsimp only
  -- move the pole to the origin: `𝓝[≠] (τK)` is the image of `𝓝[≠] 0` under `v ↦ v + τK`
  have hp : 𝓝[≠] (τ * jacobiK τ) = map (· + τ * jacobiK τ) (𝓝[≠] 0) := by
    rw [map_add_right_nhdsNE, zero_add]
  simp only [hp, tendsto_map'_iff, Function.comp_def, add_sub_cancel_right,
    jacobiSnTau_add_tau_mul_jacobiK, jacobiCnTau_add_tau_mul_jacobiK,
    jacobiDnTau_add_tau_mul_jacobiK]
  have hn := tendsto_mul_jacobiGlaisherTau_s τ .n
  have hd := tendsto_mul_jacobiGlaisherTau_s τ .d
  have hc := tendsto_mul_jacobiGlaisherTau_s τ .c
  rw [nevilleTheta_n_zero hτ] at hn
  rw [nevilleTheta_d_zero hτ] at hd
  rw [nevilleTheta_c_zero hτ] at hc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one, mul_left_comm] using hn.const_mul (thetaModulus τ)⁻¹
  · simpa only [mul_one, mul_left_comm] using hd.const_mul (-I * (thetaModulus τ)⁻¹)
  · simpa only [mul_one, mul_left_comm] using hc.const_mul (-I)

/-! ### Special values -/

/-- $`sn(K|\tau) = 1` for {lean}`0 < τ.im` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiSnTau_jacobiK {τ : ℂ} (hτ : 0 < τ.im) : jacobiSnTau τ (jacobiK τ) = 1 := by
  simpa [jacobiGlaisherTau_def, hτ] using jacobiSnTau_add_jacobiK τ 0

/-- $`\theta_n` does not vanish at the quarter period $`K` for {lean}`0 < τ.im`, as
$`\operatorname{sn}(K) = 1`. -/
theorem nevilleTheta_n_jacobiK_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    nevilleTheta .n τ (jacobiK τ) ≠ 0 := fun h ↦ by
  have h1 := jacobiSnTau_jacobiK hτ
  simp [jacobiGlaisherTau_def, h] at h1

/-- $`cn(K|\tau) = 0`, for every {lean}`τ` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiCnTau_jacobiK (τ : ℂ) : jacobiCnTau τ (jacobiK τ) = 0 := by
  simpa [jacobiGlaisherTau_def] using jacobiCnTau_add_jacobiK τ 0

/-- $`dn(K|\tau) = k'`, for every {lean}`τ`, where $`k' = \operatorname{thetaComplModulus}(\tau)`
(DLMF Table 22.5.1). -/
@[simp]
theorem jacobiDnTau_jacobiK (τ : ℂ) : jacobiDnTau τ (jacobiK τ) = thetaComplModulus τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaComplModulus_undef hτ]
  simpa [jacobiGlaisherTau_def, hτ] using jacobiDnTau_add_jacobiK τ 0

/-- $`\operatorname{sn}(K + iK'|\tau) = k^{-1}`, for every {lean}`τ`, with $`iK' = \tau K` and
{forward_lean}`k = thetaModulus τ` (DLMF Table 22.5.1). -/
@[simp]
theorem jacobiSnTau_jacobiK_add_tau_mul_jacobiK (τ : ℂ) :
    jacobiSnTau τ (jacobiK τ + τ * jacobiK τ) = (thetaModulus τ)⁻¹ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaModulus_undef hτ]
  -- `jacobiSnTau` is the abbreviation `jacobiGlaisherTau .s .n`
  have h : jacobiGlaisherTau .s .n τ (jacobiK τ) = 1 := jacobiSnTau_jacobiK hτ
  rw [jacobiSnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_swap, h, inv_one, mul_one]

/-- $`\operatorname{cn}(K + iK'|\tau) = -ik'k^{-1}`, for every {lean}`τ`, with $`iK' = \tau K`,
{forward_lean}`k = thetaModulus τ` and $`k' = \operatorname{thetaComplModulus}(\tau)` (DLMF Table
22.5.1). -/
@[simp]
theorem jacobiCnTau_jacobiK_add_tau_mul_jacobiK (τ : ℂ) :
    jacobiCnTau τ (jacobiK τ + τ * jacobiK τ) =
      -I * thetaComplModulus τ * (thetaModulus τ)⁻¹ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaModulus_undef hτ]
  have hs := nevilleTheta_s_add_jacobiK τ 0
  have hd := nevilleTheta_d_add_jacobiK τ 0
  rw [zero_add] at hs hd
  rw [jacobiCnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_def, hs, hd, nevilleTheta_c_zero hτ,
    nevilleTheta_n_zero hτ, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`\operatorname{dn}(K + iK'|\tau) = 0`, for every {lean}`τ`, with $`iK' = \tau K` (DLMF Table
22.5.1). -/
@[simp]
theorem jacobiDnTau_jacobiK_add_tau_mul_jacobiK (τ : ℂ) :
    jacobiDnTau τ (jacobiK τ + τ * jacobiK τ) = 0 := by
  have hc := nevilleTheta_c_add_jacobiK τ 0
  rw [zero_add, nevilleTheta_s_zero, mul_zero] at hc
  rw [jacobiDnTau_add_tau_mul_jacobiK, jacobiGlaisherTau_def, hc, zero_div, mul_zero]

end TauCeti
