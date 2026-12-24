/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.RicciFlow.Equation
public import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# Einstein metrics as explicit Ricci flows

A family of metrics $`g \tau = \varphi(\tau) g_0`, a time-dependent constant multiple of a fixed
metric $`g_0`, has the Ricci tensor of $`g_0` at every time, because constant rescaling does not
change the Ricci tensor. Its time derivative is $`\varphi'(\tau) g_0`. Hence it satisfies the Ricci
flow equation $`\partial_\tau g = -2 \operatorname{Ric}(g)` when
$`\operatorname{Ric}(g_0) = -(\varphi'/2) g_0`, that is, when $`g_0` is Einstein with constant
$`-\varphi'/2`; conversely, at a time where the time set has unique derivatives (for instance an
interior time), the flow equation forces this Einstein condition.

In particular, if $`\operatorname{Ric}(g_0) = c g_0` then the Einstein solution
{forward}`Bundle.ContMDiffRiemannianMetric.einsteinFlow`, which is $`g \tau = (1 - 2 c \tau) g_0` on
its positive-scale interval $`2 c \tau < 1` and starts at $`g_0`, is a Ricci flow on that interval.
For $`c > 0` this interval ends at $`T = 1 / (2 c)`, and there the flow dies: its scalar curvature
$`\operatorname{Scal}(g \tau) = n c / (1 - 2 c \tau)` tends to $`+\infty` as $`\tau \to T^-`, where
$`n \ge 1` is the dimension. The round unit $`n`-sphere has $`\operatorname{Ric} = (n - 1) g`, so
its Ricci flow lives for time $`1 / (2 (n - 1))` when $`n \ge 2`. For $`\varphi = 1` the family is
constant, and a constant family is a Ricci flow at a time with unique derivatives exactly when
$`g_0` is Ricci-flat; in dimension at most one every metric is Ricci-flat.

The smooth Einstein family satisfies the Ricci flow equation on the regular interval. For a
compact reference metric and nonnegative Einstein coefficient, its full curvature norm is
uniformly bounded on slices before each regular terminal time. Nonnegative curvature operator
of the reference metric also persists through the regular interval.

The flow equation is stated pointwise, as for
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Variation")}`TauCeti.hasDerivWithinAt_chartVolumeDensity_of_ricciFlow`.
The general statements concern any family known only through its inner products on a time set $`s`
(for the extinction statement, on a punctured left neighbourhood of the extinction time), so the
factor $`\varphi` need not be positive off $`s`, and the flow equation is a derivative within $`s`.

## Main results

* {forward}`TauCeti.hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_smul` and its
  converse {forward}`TauCeti.hasDerivWithinAt_inner_neg_two_mul_ricciTensor_iff_of_inner_eq_smul`:
  $`\tau \mapsto \varphi(\tau) g_0` satisfies the Ricci flow equation at $`x` at a time $`t` where
  $`s` has unique derivatives exactly when $`\operatorname{Ric}(g_0) = -(\varphi'/2) g_0` at $`x`.
* {forward}`TauCeti.hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_one_sub_two_mul_smul`
  and its converse
  {forward}`TauCeti.hasDerivWithinAt_inner_neg_two_mul_ricciTensor_iff_of_inner_eq_one_sub_two_mul_smul`:
  a family with $`g \tau = (1 - 2 c \tau) g_0` on $`s` is a Ricci flow on $`s` when
  $`\operatorname{Ric}(g_0) = c g_0`, and conversely at each time $`t \in s` where $`s` has unique
  derivatives.
* {forward}`TauCeti.tendsto_scalarCurvature_nhdsLT_atTop_of_inner_eq_one_sub_two_mul_smul`: along
  $`(1 - 2 c \tau) g_0` with $`\operatorname{Ric}(g_0) = c g_0` and $`c > 0`, the scalar curvature
  $`n c / (1 - 2 c \tau)` blows up at the extinction time $`1 / (2 c)`.
* {forward}`Bundle.ContMDiffRiemannianMetric.einsteinFlow`, the Einstein solution itself, with, in
  the same namespace,
  {forward (full := Bundle.ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_einsteinFlow)}`ricciTensor_leviCivitaConnection_einsteinFlow`
  and
  {forward (full := Bundle.ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_einsteinFlow_eq_smul_inner)}`ricciTensor_leviCivitaConnection_einsteinFlow_eq_smul_inner`
  (its Ricci tensor),
  {forward (full := Bundle.ContMDiffRiemannianMetric.hasDerivAt_inner_einsteinFlow)}`hasDerivAt_inner_einsteinFlow`
  and
  {forward (full := Bundle.ContMDiffRiemannianMetric.hasDerivAt_inner_einsteinFlow_iff)}`hasDerivAt_inner_einsteinFlow_iff`
  (its flow equation),
  {forward (full := Bundle.ContMDiffRiemannianMetric.scalarCurvature_einsteinFlow)}`scalarCurvature_einsteinFlow`,
  {forward (full := Bundle.ContMDiffRiemannianMetric.scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner)}`scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner`
  and
  {forward (full := Bundle.ContMDiffRiemannianMetric.tendsto_scalarCurvature_einsteinFlow_nhdsLT_atTop)}`tendsto_scalarCurvature_einsteinFlow_nhdsLT_atTop`
  (its scalar curvature and extinction).
* In the same namespace,
  {forward (full := Bundle.ContMDiffRiemannianMetric.isRicciFlowOn_einsteinFlow)}`isRicciFlowOn_einsteinFlow`
  gives the smooth flow equation, and
  {forward (full := Bundle.ContMDiffRiemannianMetric.exists_pos_riemannCurvatureNorm_einsteinFlow_le)}`exists_pos_riemannCurvatureNorm_einsteinFlow_le`
  bounds the curvature norm on earlier slices.
* {forward}`TauCeti.hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_ricciTensor_eq_zero` and
  {forward}`TauCeti.hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_iff_ricciTensor_eq_zero`: a
  constant family is a Ricci flow at a time with unique derivatives exactly when the metric is
  Ricci-flat, and
  {forward}`TauCeti.hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_finrank_le_one` shows
  that every metric in dimension at most one is stationary.
* {forward}`TauCeti.hasDerivAt_inner_einsteinFlow_sphereRoundMetric`,
  {forward}`TauCeti.scalarCurvature_einsteinFlow_sphereRoundMetric` and
  {forward}`TauCeti.tendsto_scalarCurvature_einsteinFlow_sphereRoundMetric_nhdsLT_atTop`: the
  shrinking round sphere $`(1 - 2 (n - 1) \tau) g_{\mathrm{round}}` and its extinction at
  $`1 / (2 (n - 1))`.
* {forward}`TauCeti.isRicciFlowOn_einsteinFlow_sphereRoundMetric`,
  {forward}`TauCeti.hasNonnegativeCurvatureOperatorAt_einsteinFlow_sphereRoundMetric`, and
  {forward}`TauCeti.exists_pos_riemannCurvatureNorm_einsteinFlow_sphereRoundMetric_le` give the
  sphere's smooth flow equation, nonnegative curvature operator, and earlier-slice curvature bound.

## References

* P. Topping, _Lectures on the Ricci flow_, LMS Lecture Note Series 325, Cambridge University
  Press (2006), §1.2.1 (Einstein solutions and the round sphere).
-/

public section

open Bundle CovariantDerivative Filter Metric Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {c τ : ℝ}

/-- The *Einstein solution* $`\tau \mapsto (1 - 2 c \tau) g_0` starting at a metric {lean}`g₀`. It
is defined as $`(1 - 2 c \tau) g_0` on the positive-scale interval $`2 c \tau < 1`, and as
{lean}`g₀` off it, where $`(1 - 2 c \tau) g_0` is not a metric. When
$`\operatorname{Ric}(g_0) = c g_0` it is a Ricci flow on its positive-scale interval, see
{forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_inner_einsteinFlow`. -/
def einsteinFlow (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (c τ : ℝ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  if h : 2 * c * τ < 1 then
    g₀.rescale (fun _ ↦ 1 - 2 * c * τ) contMDiff_const fun _ ↦ by linarith
  else g₀

/-- On its positive-scale interval $`2 c \tau < 1` the Einstein solution is the rescaled metric
$`(1 - 2 c \tau) g_0`. -/
theorem einsteinFlow_of_lt (h : 2 * c * τ < 1) :
    g₀.einsteinFlow c τ = g₀.rescale (fun _ ↦ 1 - 2 * c * τ) contMDiff_const
      (fun _ ↦ sub_pos.2 h) := by
  simp [einsteinFlow, h]

/-- Off its positive-scale interval, where $`1 \le 2 c \tau`, the Einstein solution is {lean}`g₀`.
-/
@[simp]
theorem einsteinFlow_of_le (h : 1 ≤ 2 * c * τ) : g₀.einsteinFlow c τ = g₀ := by
  simp [einsteinFlow, h.not_gt]

/-- On its positive-scale interval $`2 c \tau < 1` the Einstein solution has inner products
$`(1 - 2 c \tau) g_0`. -/
@[simp]
theorem einsteinFlow_inner (h : 2 * c * τ < 1) (y : M) :
    (g₀.einsteinFlow c τ).inner y = (1 - 2 * c * τ) • g₀.inner y := by
  ext v w
  simp [einsteinFlow_of_lt h]

/-- The Einstein solution starts at {lean}`g₀`. -/
@[simp]
theorem einsteinFlow_zero : g₀.einsteinFlow c 0 = g₀ := by
  ext y v w
  simp

/-- The Einstein solution with constant $`0` is the constant family {lean}`g₀`. -/
@[simp]
theorem einsteinFlow_zero_left : g₀.einsteinFlow 0 τ = g₀ := by
  ext y v w
  simp

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {s : Set ℝ} {t : ℝ} {x : M}

section Homothetic

variable {φ : ℝ → ℝ} {φ' : ℝ}

/-- *Homothetic Ricci flows.* Let $`g \tau = \varphi(\tau) g_0` for $`\tau \in s`, and let {lean}`φ`
have derivative {lean}`φ'` at $`t \in s` within {lean}`s`. If
$`\operatorname{Ric}(g_0) = -(\varphi'/2) g_0` at {lean}`x`, then the family satisfies the Ricci
flow equation $`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` at time {lean}`t` within
{lean}`s`. -/
theorem hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_smul
    (hg : ∀ τ ∈ s, ∀ y, (g τ).inner y = φ τ • g₀.inner y) (hφ : HasDerivWithinAt φ φ' s t)
    (ht : t ∈ s)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = (-(φ' / 2)) • innerₗ (TangentSpace I x))
    (u v : TangentSpace I x) :
    HasDerivWithinAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t := by
  have hd : HasDerivWithinAt (fun τ ↦ (g τ).inner x u v) (φ' * g₀.inner x u v) s t :=
    (hφ.mul_const _).congr_of_mem (fun τ hτ ↦ by simp [hg τ hτ]) ht
  convert hd using 1
  rw [ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_eq_of_inner_eq_smul (hg t ht) x,
    hRic]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
  rw [ContMDiffRiemannianMetric.inner_riemannianBundle]
  ring

/-- *Homothetic Ricci flows are Einstein.* Let $`g \tau = \varphi(\tau) g_0` for $`\tau \in s`, let
{lean}`φ` have derivative {lean}`φ'` at $`t \in s` within {lean}`s`, and let {lean}`s` have unique
derivatives at {lean}`t`. Then the family satisfies the Ricci flow equation
$`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` at time {lean}`t` exactly when
$`\operatorname{Ric}(g_0) = -(\varphi'/2) g_0` at {lean}`x`. -/
theorem hasDerivWithinAt_inner_neg_two_mul_ricciTensor_iff_of_inner_eq_smul
    (hg : ∀ τ ∈ s, ∀ y, (g τ).inner y = φ τ • g₀.inner y) (hφ : HasDerivWithinAt φ φ' s t)
    (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) :
    (∀ u v : TangentSpace I x, HasDerivWithinAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t) ↔
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = (-(φ' / 2)) • innerₗ (TangentSpace I x)) := by
  refine ⟨fun hflow ↦ ?_,
    hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_smul hg hφ ht⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  refine LinearMap.ext₂ fun u v ↦ ?_
  have h := hs.eq_deriv _
    ((hφ.mul_const (g₀.inner x u v)).congr_of_mem (fun τ hτ ↦ by simp [hg τ hτ]) ht) (hflow u v)
  rw [ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_eq_of_inner_eq_smul (hg t ht)
    x] at h
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
    ContMDiffRiemannianMetric.inner_riemannianBundle]
  linarith

end Homothetic

section Einstein

variable {c : ℝ}

/-- *Einstein solutions of the Ricci flow.* If $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x` and
$`g \tau = (1 - 2 c \tau) g_0` for $`\tau \in s`, then the family satisfies the Ricci flow equation
$`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` at every time $`t \in s`, within
{lean}`s`. -/
theorem hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_one_sub_two_mul_smul
    (hg : ∀ τ ∈ s, ∀ y, (g τ).inner y = (1 - 2 * c * τ) • g₀.inner y) (ht : t ∈ s)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x))
    (u v : TangentSpace I x) :
    HasDerivWithinAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t := by
  have hφ : HasDerivWithinAt (fun τ ↦ 1 - 2 * c * τ) (-(2 * c)) s t := by
    simpa using ((hasDerivWithinAt_id t s).const_mul (2 * c)).const_sub 1
  exact hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_smul hg hφ ht
    (by rw [hRic]; congr 1; ring) u v

/-- *Einstein solutions are the homothetic Ricci flows $`(1 - 2 c \tau) g_0`.* Let
$`g \tau = (1 - 2 c \tau) g_0` for $`\tau \in s`, and let {lean}`s` have unique derivatives at
$`t \in s`. Then the family satisfies the Ricci flow equation
$`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` at time {lean}`t` within {lean}`s`
exactly when $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x`. -/
theorem hasDerivWithinAt_inner_neg_two_mul_ricciTensor_iff_of_inner_eq_one_sub_two_mul_smul
    (hg : ∀ τ ∈ s, ∀ y, (g τ).inner y = (1 - 2 * c * τ) • g₀.inner y) (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) :
    (∀ u v : TangentSpace I x, HasDerivWithinAt (fun τ ↦ (g τ).inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t) ↔
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) := by
  have hφ : HasDerivWithinAt (fun τ ↦ 1 - 2 * c * τ) (-(2 * c)) s t := by
    simpa using ((hasDerivWithinAt_id t s).const_mul (2 * c)).const_sub 1
  rw [hasDerivWithinAt_inner_neg_two_mul_ricciTensor_iff_of_inner_eq_smul hg hφ ht hs]
  congr! 2
  ring

/-- *Extinction of an Einstein solution.* Let $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x` with
$`c > 0`, in positive dimension, and let $`g \tau = (1 - 2 c \tau) g_0` for all $`\tau` in a
punctured left neighbourhood of $`T = (2 c)^{-1}`. Then the scalar curvature
$`\operatorname{Scal}(g \tau)` at {lean}`x` tends to $`+\infty` as $`\tau \to T^-`. -/
theorem tendsto_scalarCurvature_nhdsLT_atTop_of_inner_eq_one_sub_two_mul_smul (hc : 0 < c)
    (hE : 0 < finrank ℝ E)
    (hg : ∀ᶠ τ in 𝓝[<] (2 * c)⁻¹, ∀ y, (g τ).inner y = (1 - 2 * c * τ) • g₀.inner y)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    Tendsto (fun τ ↦ (g τ).scalarCurvature x) (𝓝[<] (2 * c)⁻¹) atTop := by
  -- The scale factor `1 - 2 c τ` tends to `0` from above as `τ → (2 c)⁻¹` from below.
  have hscale : Tendsto (fun τ ↦ 1 - 2 * c * τ) (𝓝[<] (2 * c)⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_⟩
    · have hcont : Continuous fun τ : ℝ ↦ 1 - 2 * c * τ := by fun_prop
      have h0 : 1 - 2 * c * (2 * c)⁻¹ = 0 := by field_simp; ring
      exact h0 ▸ hcont.continuousWithinAt.tendsto
    · have : 2 * c * τ < 1 := (lt_inv_mul_iff₀ (by positivity)).1 (by rwa [mul_one])
      simp only [mem_Ioi]
      linarith
  have hnc : 0 < finrank ℝ E * c := by positivity
  refine ((tendsto_inv_nhdsGT_zero.comp hscale).atTop_mul_const hnc).congr' ?_
  filter_upwards [hg] with τ hτ
  rw [ContMDiffRiemannianMetric.scalarCurvature_eq_of_inner_eq_smul_of_ricciTensor_eq_smul_inner
    hτ hRic, Function.comp_apply, div_eq_inv_mul]

end Einstein

section Stationary

/-- *Ricci-flat metrics are stationary Ricci flows.* If {lean}`g₀` is Ricci-flat at {lean}`x`, the
constant family {lean}`g₀` satisfies the Ricci flow equation
$`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` at every time. -/
theorem hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_ricciTensor_eq_zero
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = 0)
    (u v : TangentSpace I x) :
    HasDerivWithinAt (fun _ : ℝ ↦ g₀.inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  simpa [hRic] using hasDerivWithinAt_const t s (g₀.inner x u v)

/-- *Stationary Ricci flows.* If {lean}`s` has unique derivatives at {lean}`t`, the constant family
{lean}`g₀` satisfies the Ricci flow equation $`\partial_\tau g = -2 \operatorname{Ric}(g)` at
{lean}`x` at time {lean}`t` within {lean}`s` exactly when {lean}`g₀` is Ricci-flat at {lean}`x`. -/
theorem hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_iff_ricciTensor_eq_zero
    (hs : UniqueDiffWithinAt ℝ s t) :
    (∀ u v : TangentSpace I x, HasDerivWithinAt (fun _ : ℝ ↦ g₀.inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t) ↔
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = 0) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  refine ⟨fun hflow ↦ LinearMap.ext₂ fun u v ↦ ?_,
    hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_ricciTensor_eq_zero⟩
  have := hs.eq_deriv _ (hasDerivWithinAt_const t s _) (hflow u v)
  simp only [LinearMap.zero_apply]
  linarith

/-- *Ricci flow in dimension at most one.* In dimension at most one the Ricci tensor vanishes,
so the constant family of every metric is a Ricci flow. -/
theorem hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_finrank_le_one
    (hE : finrank ℝ E ≤ 1) (u v : TangentSpace I x) :
    HasDerivWithinAt (fun _ : ℝ ↦ g₀.inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) s t :=
  hasDerivWithinAt_const_inner_neg_two_mul_ricciTensor_of_ricciTensor_eq_zero
    (ricciTensor_eq_zero_of_finrank_le_one _ x hE) u v

end Stationary

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {c t : ℝ} {x : M}

section EinsteinFlow

/-- The Ricci tensor of the Einstein solution is the Ricci tensor of {lean}`g₀` at every time. -/
theorem ricciTensor_leviCivitaConnection_einsteinFlow (x : M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g₀.einsteinFlow c t).toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x) =
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x) := by
  by_cases ht : 2 * c * t < 1
  · exact ricciTensor_leviCivitaConnection_eq_of_inner_eq_smul (einsteinFlow_inner ht) x
  · rw [einsteinFlow_of_le (not_lt.1 ht)]

/-- If $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x`, then the Einstein solution has
$`\operatorname{Ric}(g t) = (c / (1 - 2 c t)) g t` at {lean}`x` at every time {lean}`t` of its
positive-scale interval {lean}`2 * c * t < 1`. -/
theorem ricciTensor_leviCivitaConnection_einsteinFlow_eq_smul_inner (ht : 2 * c * t < 1)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g₀.einsteinFlow c t).toRiemannianMetric⟩
    (leviCivitaConnection I M).ricciTensor x =
      (c / (1 - 2 * c * t)) • innerₗ (TangentSpace I x) :=
  ricciTensor_leviCivitaConnection_eq_smul_inner_of_inner_eq_smul (einsteinFlow_inner ht) hRic

/-- *The Einstein solution is a Ricci flow.* If $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x`,
then the Einstein solution $`g \tau = (1 - 2 c \tau) g_0` satisfies the Ricci flow equation
$`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` at every time {lean}`t` of its
positive-scale interval {lean}`2 * c * t < 1`. -/
theorem hasDerivAt_inner_einsteinFlow (ht : 2 * c * t < 1)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x))
    (u v : TangentSpace I x) :
    HasDerivAt (fun τ ↦ (g₀.einsteinFlow c τ).inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g₀.einsteinFlow c t).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) t :=
  (TauCeti.hasDerivWithinAt_inner_neg_two_mul_ricciTensor_of_inner_eq_one_sub_two_mul_smul
    (s := {τ | 2 * c * τ < 1}) (fun _ hτ ↦ einsteinFlow_inner hτ) ht
    hRic u v).hasDerivAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ht)

/-- *The Einstein solution is a Ricci flow exactly for Einstein metrics.* At a time {lean}`t` of its
positive-scale interval {lean}`2 * c * t < 1`, the Einstein solution satisfies the Ricci flow
equation $`\partial_\tau g = -2 \operatorname{Ric}(g)` at {lean}`x` exactly when
$`\operatorname{Ric}(g_0) = c g_0` at {lean}`x`. -/
theorem hasDerivAt_inner_einsteinFlow_iff (ht : 2 * c * t < 1) :
    (∀ u v : TangentSpace I x, HasDerivAt (fun τ ↦ (g₀.einsteinFlow c τ).inner x u v)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g₀.einsteinFlow c t).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x u v)) t) ↔
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :=
  ⟨fun hflow ↦
    (TauCeti.hasDerivWithinAt_inner_neg_two_mul_ricciTensor_iff_of_inner_eq_one_sub_two_mul_smul
      (s := {τ | 2 * c * τ < 1}) (fun _ hτ ↦ einsteinFlow_inner hτ) ht
      ((isOpen_lt (by fun_prop) continuous_const).uniqueDiffWithinAt ht)).1
      fun u v ↦ (hflow u v).hasDerivWithinAt,
    fun hRic ↦ hasDerivAt_inner_einsteinFlow ht hRic⟩

/-- On its positive-scale interval {lean}`2 * c * t < 1` the Einstein solution has scalar curvature
$`\operatorname{Scal}(g t) = (1 - 2 c t)^{-1} \operatorname{Scal}(g_0)`. -/
@[simp]
theorem scalarCurvature_einsteinFlow (ht : 2 * c * t < 1) (x : M) :
    (g₀.einsteinFlow c t).scalarCurvature x = (1 - 2 * c * t)⁻¹ * g₀.scalarCurvature x :=
  scalarCurvature_eq_inv_mul_of_inner_eq_smul (einsteinFlow_inner ht) x

/-- Along the Einstein solution of a metric with $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x`,
the scalar curvature at {lean}`x` is $`\operatorname{Scal}(g \tau) = n c / (1 - 2 c \tau)` on the
positive-scale interval, where $`n` is the dimension. -/
theorem scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner (ht : 2 * c * t < 1)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    (g₀.einsteinFlow c t).scalarCurvature x = finrank ℝ E * c / (1 - 2 * c * t) :=
  scalarCurvature_eq_of_inner_eq_smul_of_ricciTensor_eq_smul_inner
    (einsteinFlow_inner ht) hRic

/-- *Extinction of the Einstein solution.* Let $`\operatorname{Ric}(g_0) = c g_0` at {lean}`x` with
$`c > 0`, in positive dimension. Then the scalar curvature at {lean}`x` of the Einstein solution
tends to $`+\infty` as $`\tau` tends from below to the end $`T = (2 c)^{-1}` of its positive-scale
interval.
-/
theorem tendsto_scalarCurvature_einsteinFlow_nhdsLT_atTop (hc : 0 < c) (hE : 0 < finrank ℝ E)
    (hRic : letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    Tendsto (fun τ ↦ (g₀.einsteinFlow c τ).scalarCurvature x) (𝓝[<] (2 * c)⁻¹) atTop :=
  TauCeti.tendsto_scalarCurvature_nhdsLT_atTop_of_inner_eq_one_sub_two_mul_smul hc hE
    (eventually_nhdsWithin_of_forall fun τ (hτ : τ < (2 * c)⁻¹) ↦
      einsteinFlow_inner ((lt_inv_mul_iff₀ (by positivity)).1 (by rwa [mul_one])))
    hRic

/-- The explicit Einstein metric family is a smooth Ricci flow on its positive-scale domain. -/
theorem isRicciFlowOn_einsteinFlow {c : ℝ}
    (hRic : ∀ x : M, letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g₀.toRiemannianMetric⟩
      (leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x)) :
    TauCeti.IsRicciFlowOn (g₀.einsteinFlow c) {t | 2 * c * t < 1} := by
  constructor
  · exact (TauCeti.isSmoothMetricFamilyOn_const g₀ _).of_inner_eq_const_smul
      (by fun_prop) (fun _ ht x ↦ g₀.einsteinFlow_inner ht x)
  · intro t ht x u v
    rw [ricciTensor_def]
    exact (g₀.hasDerivAt_inner_einsteinFlow ht (hRic x) u v).hasDerivWithinAt

/-- The Einstein metric family of a compact smooth reference metric has uniformly bounded
full curvature on all slices before any regular terminal time, when its scale is decreasing. -/
theorem exists_pos_riemannCurvatureNorm_einsteinFlow_le [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {c T : ℝ} (hc : 0 ≤ c) (hT : 2 * c * T < 1) :
    ∃ C > 0, ∀ t ≤ T, ∀ x : M, (g.einsteinFlow c t).riemannCurvatureNorm x ≤ C := by
  have hTpos : 0 < 1 - 2 * c * T := sub_pos.2 hT
  obtain ⟨C, hC, hbound⟩ := g.exists_riemannCurvatureNorm_le_of_isCompact isCompact_univ
  refine ⟨(1 - 2 * c * T)⁻¹ * C, mul_pos (inv_pos.2 hTpos) hC, ?_⟩
  intro t ht x
  have hscale : 1 - 2 * c * T ≤ 1 - 2 * c * t :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) hc)) 1
  have htpos := hTpos.trans_le hscale
  rw [einsteinFlow_of_lt (g₀ := g) (sub_pos.1 htpos), g.riemannCurvatureNorm_rescale_const htpos]
  exact mul_le_mul (inv_anti₀ hTpos hscale) (hbound x (mem_univ x))
    (g.riemannCurvatureNorm_nonneg x) (inv_nonneg.2 hTpos.le)

/-- Positive homothetic scaling preserves nonnegative curvature operator. -/
theorem hasNonnegativeCurvatureOperatorAt_einsteinFlow
    (h : g₀.HasNonnegativeCurvatureOperatorAt x) (ht : 2 * c * t < 1) :
    (g₀.einsteinFlow c t).HasNonnegativeCurvatureOperatorAt x := by
  rw [einsteinFlow_of_lt (g₀ := g₀) ht, hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm]
  have hscale := g₀.curvatureOperatorForm_lowerBound_rescale_const_iff (sub_pos.2 ht) x 0
  simp only [zero_div, zero_mul] at hscale
  exact hscale.2 ((hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm g₀ x).1 h)

/-- A constant-curvature metric with nonnegative curvature has nonnegative curvature operator
on every regular Einstein slice. -/
theorem hasNonnegativeCurvatureOperatorAt_einsteinFlow_of_isConstantCurvatureTensor {k : ℝ}
    (hk : g₀.IsConstantCurvatureTensor k) (hk₀ : 0 ≤ k) (ht : 2 * c * t < 1) (x : M) :
    (g₀.einsteinFlow c t).HasNonnegativeCurvatureOperatorAt x := by
  apply hasNonnegativeCurvatureOperatorAt_einsteinFlow _ ht
  rw [hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm,
    curvatureOperatorForm_eq_smul_bivectorInner_of_isConstantCurvatureTensor hk]
  intro z
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hk₀ (g₀.bivectorInner_self_nonneg x z)

end EinsteinFlow

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

section Sphere

open ContMDiffRiemannianMetric

variable {t : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)]

local notation "gRound" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := F) (n := n)) le_top
local notation "gShrink" => ContMDiffRiemannianMetric.einsteinFlow gRound ((n : ℝ) - 1)

/-- The round shrinking sphere solves the native Ricci-flow equation throughout its entire
positive-scale time interval. -/
theorem isRicciFlowOn_einsteinFlow_sphereRoundMetric :
    IsRicciFlowOn gShrink {t | 2 * ((n : ℝ) - 1) * t < 1} :=
  ContMDiffRiemannianMetric.isRicciFlowOn_einsteinFlow
    (g₀ := gRound) ricciTensor_sphereRoundMetric_ofLE

/-- The round shrinking sphere has nonnegative curvature operator on every regular slice. -/
theorem hasNonnegativeCurvatureOperatorAt_einsteinFlow_sphereRoundMetric
    (ht : 2 * ((n : ℝ) - 1) * t < 1) (x : sphere (0 : F) 1) :
    (gShrink t).HasNonnegativeCurvatureOperatorAt x :=
  hasNonnegativeCurvatureOperatorAt_einsteinFlow_of_isConstantCurvatureTensor
    (g₀ := gRound) isConstantCurvatureTensor_sphereRoundMetric_ofLE zero_le_one ht x

/-- At every regular terminal time the round shrinking family has a uniform full
curvature bound for all earlier slices. -/
theorem exists_pos_riemannCurvatureNorm_einsteinFlow_sphereRoundMetric_le {T : ℝ}
    (hT : 2 * ((n : ℝ) - 1) * T < 1) :
    ∃ C > 0, ∀ t ≤ T, ∀ x : sphere (0 : F) 1, (gShrink t).riemannCurvatureNorm x ≤ C := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  by_cases hn : 1 ≤ n
  · have hnonneg : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
    exact ContMDiffRiemannianMetric.exists_pos_riemannCurvatureNorm_einsteinFlow_le
      gRound hnonneg hT
  · have hn₀ : n = 0 := by omega
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ 1 := by simp [hn₀]
    exact ⟨1, one_pos, fun τ _ x ↦
      ((gShrink τ).riemannCurvatureNorm_eq_zero_of_finrank_le_one x hd).le.trans zero_le_one⟩

/-- *The shrinking round sphere.* The Einstein solution
$`g \tau = (1 - 2 (n - 1) \tau) g_{\mathrm{round}}` of the round metric on the unit {lean}`n`-sphere
satisfies the Ricci flow equation $`\partial_\tau g = -2 \operatorname{Ric}(g)` at every point and
at every time {lean}`t` with {lean}`2 * ((n : ℝ) - 1) * t < 1`. -/
theorem hasDerivAt_inner_einsteinFlow_sphereRoundMetric (ht : 2 * ((n : ℝ) - 1) * t < 1)
    (p : sphere (0 : F) 1) (u v : TangentSpace (𝓡 n) p) :
    HasDerivAt (fun τ ↦ ((sphereRoundMetric (E := F) (n := n)).ofLE (m := ∞) le_top
        |>.einsteinFlow ((n : ℝ) - 1) τ).inner p u v)
      (-2 * (letI : RiemannianBundle (fun p : sphere (0 : F) 1 ↦ TangentSpace (𝓡 n) p) :=
          ⟨((sphereRoundMetric (E := F) (n := n)).ofLE (m := ∞) le_top
            |>.einsteinFlow ((n : ℝ) - 1) t).toRiemannianMetric⟩;
        (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)).ricciTensor p u v)) t :=
  ContMDiffRiemannianMetric.hasDerivAt_inner_einsteinFlow ht (ricciTensor_sphereRoundMetric_ofLE p)
    u v

/-- Along the shrinking round sphere $`g \tau = (1 - 2 (n - 1) \tau) g_{\mathrm{round}}`, the scalar
curvature is $`n (n - 1) / (1 - 2 (n - 1) \tau)` at every point and at every time with
$`2 (n - 1) \tau < 1`. -/
theorem scalarCurvature_einsteinFlow_sphereRoundMetric (ht : 2 * ((n : ℝ) - 1) * t < 1)
    (p : sphere (0 : F) 1) :
    ((sphereRoundMetric (E := F) (n := n)).ofLE (m := ∞) le_top
        |>.einsteinFlow ((n : ℝ) - 1) t).scalarCurvature p =
      n * ((n : ℝ) - 1) / (1 - 2 * ((n : ℝ) - 1) * t) := by
  rw [ContMDiffRiemannianMetric.scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner ht
    (ricciTensor_sphereRoundMetric_ofLE p), finrank_euclideanSpace_fin]

/-- *Extinction of the shrinking round sphere.* For $`n \ge 2`, along the Einstein solution
$`g \tau = (1 - 2 (n - 1) \tau) g_{\mathrm{round}}` of the unit {lean}`n`-sphere, the scalar
curvature at every point tends to $`+\infty` as $`\tau` tends to $`T = (2 (n - 1))^{-1}` from below:
the flow starting at the unit sphere becomes extinct at time $`1 / (2 (n - 1))`. -/
theorem tendsto_scalarCurvature_einsteinFlow_sphereRoundMetric_nhdsLT_atTop (hn : 2 ≤ n)
    (p : sphere (0 : F) 1) :
    Tendsto (fun τ ↦ ((sphereRoundMetric (E := F) (n := n)).ofLE (m := ∞) le_top
        |>.einsteinFlow ((n : ℝ) - 1) τ).scalarCurvature p)
      (𝓝[<] (2 * ((n : ℝ) - 1))⁻¹) atTop := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  refine ContMDiffRiemannianMetric.tendsto_scalarCurvature_einsteinFlow_nhdsLT_atTop
    (by linarith) ?_ (ricciTensor_sphereRoundMetric_ofLE p)
  rw [finrank_euclideanSpace_fin]
  omega

end Sphere

end TauCeti
