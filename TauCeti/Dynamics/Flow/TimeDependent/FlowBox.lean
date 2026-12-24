/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.Calculus.VectorField
public import TauCeti.Dynamics.Flow.Variational
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The flow box of a time-dependent vector field

Let $`v : \mathbb{R} \to E \to E` be a time-dependent vector field on a Banach space whose
suspension $`(\tau, y) \mapsto (1, v \tau y)` ({name}`TauCeti.timeDependentSuspension`) is globally
Lipschitz, and let $`\varphi` be its time-dependent flow ({name}`TauCeti.timeDependentFlow`). For a
base time $`\tau_0`, the map

$`\Psi (\tau, z) = (\tau, \varphi(\tau_0, \tau) z)` ({forward}`TauCeti.timeDependentFlowBox`)

is a homeomorphism of $`\mathbb{R} \times E` preserving the time coordinate, with inverse
$`(\tau, y) \mapsto (\tau, \varphi(\tau, \tau_0) y)`, and it is a $`C^{n+1}` diffeomorphism when
$`v` is jointly $`C^{n+1}` ({forward}`TauCeti.timeDependentFlowBoxDiffeomorph`). It is the flow box
of the suspension of $`v`: it carries the lines $`t \mapsto (t, z)`, the integral curves of the
constant field $`(1, 0)`, to the integral curves of $`(1, v)`.

More generally, $`\Psi` carries the suspension $`(1, w)` of any time-dependent field $`w` to the
suspension $`(1, \Psi_* w)` of the field

$`(\Psi_* w)(\tau, y) = v(\tau, y) + D\varphi(\tau_0, \tau)(z)(w(\tau, z))`, where
$`z = \varphi(\tau, \tau_0) y`

({forward}`TauCeti.timeDependentFlowBoxPushforward`), which agrees with $`v` wherever $`w` vanishes.
For a jointly $`C^1` field $`v` the differential of $`\Psi` sends $`(1, w \tau z)` at $`(\tau, z)`
to $`(1, (\Psi_* w)(\tau, y))` at $`\Psi (\tau, z) = (\tau, y)`
({forward}`TauCeti.fderiv_timeDependentFlowBox_timeDependentSuspension`), so that $`(1, \Psi_* w)`
is Mathlib's {name}`VectorField.pullback` of $`(1, w)` along $`\Psi^{-1}`
({forward}`TauCeti.timeDependentSuspension_timeDependentFlowBoxPushforward`), and the integral
curves of the suspension of $`\Psi_* w` are exactly the images under $`\Psi` of those of the
suspension of $`w` ({forward}`TauCeti.isIntegralCurveOn_timeDependentFlowBox_comp_iff`). So a
modification $`w` of the straightened field $`(1, 0)` in flow-box coordinates is carried back to a
modification $`\Psi_* w - v` of $`v`, with the same transit behaviour, and it is $`C^n` when $`v` is
$`C^{n+1}` and $`w` is $`C^n` ({forward}`TauCeti.contDiff_timeDependentFlowBoxPushforward`).

The size of that modification is controlled by the size of $`w`. Jointly in $`(\tau, y)`, for a
jointly $`C^{n+1}` field $`v` and compact sets $`T` of times and $`B` of points, the derivatives of
orders $`0` to $`n` of $`\Psi_* w - v` at the times of $`T` are at most a constant times those of a
jointly $`C^n` field $`w` whose slices are supported in $`B`
({forward}`TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le`). The
difference is $`G \circ \Psi^{-1}` with $`G(\tau, x) = D\varphi(\tau_0, \tau)(x)(w(\tau, x))`. The
derivatives of $`(\tau, x) \mapsto D\varphi(\tau_0, \tau)(x)` on $`T \times B`
({name}`TauCeti.contDiff_fderiv_timeDependentFlow_uncurry`), and those of $`\Psi^{-1}` on
$`\Psi (T \times B)`, are bounded by continuity and compactness, and Leibniz' rule for $`G` and the
chain rule for $`G \circ \Psi^{-1}` give the estimate.

## Main definitions

* {forward}`TauCeti.timeDependentFlowBox`: the flow box
  $`(\tau, z) \mapsto (\tau, \varphi(\tau_0, \tau) z)`, as a homeomorphism.
* {forward}`TauCeti.timeDependentFlowBoxDiffeomorph`: the flow box of a jointly $`C^{n+1}` field, as
  a $`C^{n+1}` diffeomorphism.
* {forward}`TauCeti.timeDependentFlowBoxPushforward`: the time-dependent field $`\Psi_* w` whose
  suspension is the image of the suspension of $`w` under the flow box.

## Main results

* {forward}`TauCeti.contDiff_timeDependentFlowBox`,
  {forward}`TauCeti.contDiff_timeDependentFlowBox_symm`: the flow box and its inverse are $`C^{n+1}`
  for a jointly $`C^{n+1}` field.
* {forward}`TauCeti.fderiv_timeDependentFlowBox_timeDependentSuspension`: the differential of the
  flow box carries the suspension of $`w` to the suspension of $`\Psi_* w`.
* {forward}`TauCeti.timeDependentSuspension_timeDependentFlowBoxPushforward`: the suspension of
  $`\Psi_* w` is the pullback of the suspension of $`w` along $`\Psi^{-1}`.
* {forward}`TauCeti.isIntegralCurveOn_timeDependentFlowBox_comp_iff`: a curve is an integral curve
  of the suspension of $`w` exactly when its image under the flow box is an integral curve of the
  suspension of $`\Psi_* w`.
* {forward}`TauCeti.timeDependentFlowBoxPushforward_apply_of_eq_zero`: $`\Psi_* w` agrees with $`v`
  where $`w` vanishes.
* {forward}`TauCeti.contDiff_timeDependentFlowBoxPushforward`: $`\Psi_* w` is $`C^n` for a
  $`C^{n+1}` field $`v` and a $`C^n` field $`w`.
* {forward}`TauCeti.norm_timeDependentFlowBoxPushforward_sub_le`,
  {forward}`TauCeti.norm_fderiv_timeDependentFlowBoxPushforward_sub_le`:
  $`(\Psi_* w)(\tau) - v(\tau)` and its derivative are bounded in terms of $`w \tau` and its
  derivative at the flow-box coordinate, the bound $`\exp (K |\tau - \tau_0|)` on the derivatives of
  the time maps, and the second derivative of $`\varphi(\tau_0, \tau)`.
* {forward}`TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le`: the joint
  $`C^n` size of $`\Psi_* w - v` is at most a constant times that of a field $`w` with slices
  supported in a fixed compact set.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.22 (flow-box coordinates) and Theorem 9.48 (time-dependent flows).
-/

public section

noncomputable section

open Set Function
open scoped NNReal Manifold ContDiff Nat Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)

/-- The *flow box* of a time-dependent field {lean}`v` based at the time {lean}`τ₀`: the
time-preserving homeomorphism $`(\tau, z) \mapsto (\tau, \varphi(\tau_0, \tau) z)` of
$`\mathbb{R} \times E`, where $`\varphi` is the time-dependent flow of {lean}`v`. It carries the
line $`t \mapsto (t, z)` to the integral curve of the suspension of {lean}`v` through
$`(\tau_0, z)`. -/
def timeDependentFlowBox (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ) :
    ℝ × E ≃ₜ ℝ × E where
  toFun p := (p.1, timeDependentFlow v hv τ₀ p.1 p.2)
  invFun p := (p.1, timeDependentFlow v hv p.1 τ₀ p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk <| (continuous_timeDependentFlow v hv).comp
    (by fun_prop : Continuous fun p : ℝ × E ↦ ((τ₀, p.1), p.2))
  continuous_invFun := continuous_fst.prodMk <| (continuous_timeDependentFlow v hv).comp
    (by fun_prop : Continuous fun p : ℝ × E ↦ ((p.1, τ₀), p.2))

@[simp]
theorem timeDependentFlowBox_apply (p : ℝ × E) :
    timeDependentFlowBox hv τ₀ p = (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
  (rfl)

@[simp]
theorem timeDependentFlowBox_symm_apply (p : ℝ × E) :
    (timeDependentFlowBox hv τ₀).symm p = (p.1, timeDependentFlow v hv p.1 τ₀ p.2) :=
  (rfl)

/-- The flow box is the identity on the slice $`\{\tau_0\} \times E` of its base time. -/
theorem timeDependentFlowBox_base (z : E) : timeDependentFlowBox hv τ₀ (τ₀, z) = (τ₀, z) := by
  simp

/-- The flow box of a jointly $`C^{n+1}` time-dependent field is $`C^{n+1}`. -/
theorem contDiff_timeDependentFlowBox (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (n + 1) (timeDependentFlowBox hv τ₀) := by
  have h : ⇑(timeDependentFlowBox hv τ₀) =
      fun p : ℝ × E ↦ (p.1, timeDependentFlow v hv τ₀ p.1 p.2) :=
    funext (timeDependentFlowBox_apply hv τ₀)
  rw [h]
  exact contDiff_fst.prodMk <| (contDiff_succ_timeDependentFlow hv n hvs).comp
    (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((τ₀, p.1), p.2))

/-- The inverse of the flow box of a jointly $`C^{n+1}` time-dependent field is $`C^{n+1}`. -/
theorem contDiff_timeDependentFlowBox_symm (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (n + 1) (timeDependentFlowBox hv τ₀).symm := by
  have h : ⇑(timeDependentFlowBox hv τ₀).symm =
      fun p : ℝ × E ↦ (p.1, timeDependentFlow v hv p.1 τ₀ p.2) :=
    funext (timeDependentFlowBox_symm_apply hv τ₀)
  rw [h]
  exact contDiff_fst.prodMk <| (contDiff_succ_timeDependentFlow hv n hvs).comp
    (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((p.1, τ₀), p.2))

/-- The flow box of a jointly $`C^{n+1}` time-dependent field, as a $`C^{n+1}` diffeomorphism of
$`\mathbb{R} \times E`. -/
def timeDependentFlowBoxDiffeomorph (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)
    (n : ℕ) (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    (ℝ × E) ≃ₘ^(n + 1)⟮𝓘(ℝ, ℝ × E), 𝓘(ℝ, ℝ × E)⟯ ℝ × E where
  toEquiv := (timeDependentFlowBox hv τ₀).toEquiv
  contMDiff_toFun := (contDiff_timeDependentFlowBox hv τ₀ n hvs).contMDiff
  contMDiff_invFun := (contDiff_timeDependentFlowBox_symm hv τ₀ n hvs).contMDiff

@[simp]
theorem coe_timeDependentFlowBoxDiffeomorph (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ⇑(timeDependentFlowBoxDiffeomorph hv τ₀ n hvs) = timeDependentFlowBox hv τ₀ :=
  (rfl)

@[simp]
theorem coe_timeDependentFlowBoxDiffeomorph_symm (n : ℕ)
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) :
    ⇑(timeDependentFlowBoxDiffeomorph hv τ₀ n hvs).symm = (timeDependentFlowBox hv τ₀).symm :=
  (rfl)

/-- The *pushforward of a time-dependent field {lean}`w` by the flow box* of {lean}`v` based at
{lean}`τ₀`:

$`(\Psi_* w)(\tau, y) = v(\tau, y) + D\varphi(\tau_0, \tau)(z)(w(\tau, z))`, where
$`z = \varphi(\tau, \tau_0) y`.

Its suspension $`(1, \Psi_* w)` is the image of the suspension $`(1, w)` under the flow box $`\Psi`.
-/
def timeDependentFlowBoxPushforward (hv : LipschitzWith K (timeDependentSuspension v)) (τ₀ : ℝ)
    (w : ℝ → E → E) : ℝ → E → E := fun τ y ↦
  v τ y + fderiv ℝ (timeDependentFlow v hv τ₀ τ) (timeDependentFlow v hv τ τ₀ y)
    (w τ (timeDependentFlow v hv τ τ₀ y))

theorem timeDependentFlowBoxPushforward_apply (w : ℝ → E → E) (τ : ℝ) (y : E) :
    timeDependentFlowBoxPushforward hv τ₀ w τ y =
      v τ y + fderiv ℝ (timeDependentFlow v hv τ₀ τ) (timeDependentFlow v hv τ τ₀ y)
        (w τ (timeDependentFlow v hv τ τ₀ y)) :=
  (rfl)

/-- The pushforward read in flow-box coordinates: at $`y = \varphi(\tau_0, \tau) z` it is
$`v(\tau, y) + D\varphi(\tau_0, \tau)(z)(w(\tau, z))`. -/
@[simp]
theorem timeDependentFlowBoxPushforward_apply_timeDependentFlow (w : ℝ → E → E) (τ : ℝ) (z : E) :
    timeDependentFlowBoxPushforward hv τ₀ w τ (timeDependentFlow v hv τ₀ τ z) =
      v τ (timeDependentFlow v hv τ₀ τ z) +
        fderiv ℝ (timeDependentFlow v hv τ₀ τ) z (w τ z) := by
  simp [timeDependentFlowBoxPushforward_apply]

/-- The pushforward of {lean}`w` agrees with {lean}`v` at the points whose flow-box coordinates are
a zero of {lean}`w`. -/
theorem timeDependentFlowBoxPushforward_apply_of_eq_zero {w : ℝ → E → E} {τ : ℝ} {y : E}
    (hw : w τ (timeDependentFlow v hv τ τ₀ y) = 0) :
    timeDependentFlowBoxPushforward hv τ₀ w τ y = v τ y := by
  simp [timeDependentFlowBoxPushforward_apply, hw]

/-- The pushforward of {lean}`w` agrees with {lean}`v` at every time at which {lean}`w` vanishes
identically. -/
theorem timeDependentFlowBoxPushforward_of_eq_zero {w : ℝ → E → E} {τ : ℝ} (hw : w τ = 0) :
    timeDependentFlowBoxPushforward hv τ₀ w τ = v τ :=
  funext fun _ ↦ timeDependentFlowBoxPushforward_apply_of_eq_zero hv τ₀ (by simp [hw])

/-- The pushforward of the zero field, the field of the straightened flow $`(1, 0)`, is {lean}`v`.
-/
@[simp]
theorem timeDependentFlowBoxPushforward_zero :
    timeDependentFlowBoxPushforward hv τ₀ (fun _ _ ↦ 0) = v :=
  funext fun _ ↦ timeDependentFlowBoxPushforward_of_eq_zero hv τ₀ rfl

/-- The pushforward of a $`C^n` field {lean}`w` by the flow box of a jointly $`C^{n+1}` field
{lean}`v` is jointly $`C^n`. -/
theorem contDiff_timeDependentFlowBoxPushforward (n : ℕ) {w : ℝ → E → E}
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2)
    (hws : ContDiff ℝ n fun p : ℝ × E ↦ w p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 := by
  have hφ := contDiff_succ_timeDependentFlow hv n hvs
  -- The flow-box coordinate `z = φ(τ, τ₀) y` and the derivative `Dφ(τ₀, τ)` there.
  have hz : ContDiff ℝ n fun p : ℝ × E ↦ timeDependentFlow v hv p.1 τ₀ p.2 :=
    (hφ.comp (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((p.1, τ₀), p.2))).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hD : ContDiff ℝ n fun p : ℝ × E ↦
      fderiv ℝ (timeDependentFlow v hv τ₀ p.1) (timeDependentFlow v hv p.1 τ₀ p.2) :=
    (contDiff_fderiv_timeDependentFlow_uncurry hv n hvs τ₀).comp (contDiff_fst.prodMk hz)
  simp only [timeDependentFlowBoxPushforward_apply]
  exact (hvs.of_le (by exact_mod_cast Nat.le_succ n)).add
    (hD.clm_apply (hws.comp (contDiff_fst.prodMk hz)))

variable {hv τ₀}

/-- *The differential of the flow box carries the suspension of {lean}`w` to that of its
pushforward.* For a jointly $`C^1` field {lean}`v`, the differential of the flow box at {lean}`p`
sends {lean}`(1, w p.1 p.2)` to $`(1, (\Psi_* w)(\tau, y))` at $`\Psi p = (\tau, y)`. -/
theorem fderiv_timeDependentFlowBox_timeDependentSuspension
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (w : ℝ → E → E) (p : ℝ × E) :
    fderiv ℝ (timeDependentFlowBox hv τ₀) p (timeDependentSuspension w p) =
      timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)
        (timeDependentFlowBox hv τ₀ p) := by
  obtain ⟨τ, z⟩ := p
  -- The second component `F (t, x) = φ(τ₀, t) x` of the flow box is differentiable.
  set F : ℝ × E → E := fun q ↦ timeDependentFlow v hv τ₀ q.1 q.2
  have hF : DifferentiableAt ℝ F (τ, z) :=
    ((contDiff_succ_timeDependentFlow hv 0 (by simpa using hvs)).comp
      (by fun_prop : ContDiff ℝ 1 fun q : ℝ × E ↦ ((τ₀, q.1), q.2))).differentiable
      one_ne_zero _
  -- Its partial derivative in time is the field, ...
  have htime : fderiv ℝ F (τ, z) (1, 0) = v τ (timeDependentFlow v hv τ₀ τ z) := by
    have h := hF.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ z))
    exact h.unique (hasDerivAt_timeDependentFlow v hv τ₀ τ z)
  -- ... and its partial derivative in space is the derivative of the time-`τ` map.
  have hspace (u : E) : fderiv ℝ F (τ, z) (0, u) =
      fderiv ℝ (timeDependentFlow v hv τ₀ τ) z u := by
    have h := hF.hasFDerivAt.comp z ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))
    rw [← h.unique (differentiable_timeDependentFlow hv hvs τ₀ τ z).hasFDerivAt]
    simp
  have hΨ : ⇑(timeDependentFlowBox hv τ₀) = fun q : ℝ × E ↦ (q.1, F q) :=
    funext (timeDependentFlowBox_apply hv τ₀)
  have hdecomp : ((1 : ℝ), w τ z) = (1, 0) + (0, w τ z) := by simp
  rw [hΨ, DifferentiableAt.fderiv_prodMk differentiableAt_fst hF]
  simp only [timeDependentSuspension_apply, ContinuousLinearMap.prod_apply, fderiv_fst,
    ContinuousLinearMap.coe_fst']
  rw [hdecomp, map_add, htime, hspace, timeDependentFlowBoxPushforward_apply_timeDependentFlow]

/-- *The suspension of the pushforward is the pullback along the inverse flow box*: for a jointly
$`C^1` field {lean}`v`, $`(1, \Psi_* w)` is the vector field
$`\operatorname{pullback}_{\mathbb{R}}(\Psi^{-1}, (1, w))`, the image of $`(1, w)` under the
diffeomorphism $`\Psi`. -/
theorem timeDependentSuspension_timeDependentFlowBoxPushforward
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (w : ℝ → E → E) :
    timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w) =
      VectorField.pullback ℝ (timeDependentFlowBox hv τ₀).symm (timeDependentSuspension w) := by
  funext q
  obtain ⟨p, rfl⟩ := (timeDependentFlowBox hv τ₀).surjective q
  set D := timeDependentFlowBoxDiffeomorph hv τ₀ 0 (by simpa using hvs)
  have hd := D.differentiable one_ne_zero p
  have hds := D.symm.differentiable one_ne_zero (D p)
  simp only [D, coe_timeDependentFlowBoxDiffeomorph, coe_timeDependentFlowBoxDiffeomorph_symm]
    at hd hds
  have h := (timeDependentFlowBox hv τ₀).toOpenPartialHomeomorph.vectorFieldPullback_symm_apply
    (timeDependentSuspension w) (mem_univ p) hd hds
  simp only [Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_symm_apply] at h
  rw [h, fderiv_timeDependentFlowBox_timeDependentSuspension hvs]

/-- *The flow box carries the integral curves of the suspension of {lean}`w` to those of its
pushforward, and no others.* For a jointly $`C^1` field {lean}`v`, a curve {lean}`γ` is an integral
curve of $`(1, w)` on {lean}`s` exactly when $`\Psi \circ \gamma` is an integral curve of
$`(1, \Psi_* w)` on {lean}`s`. -/
theorem isIntegralCurveOn_timeDependentFlowBox_comp_iff
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {γ : ℝ → ℝ × E}
    {s : Set ℝ} :
    IsIntegralCurveOn (timeDependentFlowBox hv τ₀ ∘ γ)
        (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s ↔
      IsIntegralCurveOn γ (fun _ ↦ timeDependentSuspension w) s := by
  set D := timeDependentFlowBoxDiffeomorph hv τ₀ 0 (by simpa using hvs)
  have hXY (p : ℝ × E) : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) D p (timeDependentSuspension w p) =
      timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w) (D p) := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_timeDependentFlowBox_timeDependentSuspension hvs w p
  exact isMIntegralCurveOn_iff_isIntegralCurveOn.symm.trans <|
    (D.isMIntegralCurveOn_comp_iff (by simp) hXY).trans isMIntegralCurveOn_iff_isIntegralCurveOn

/-- The image under the flow box of an integral curve of the suspension of {lean}`w` is an integral
curve of the suspension of its pushforward. -/
theorem _root_.IsIntegralCurveOn.timeDependentFlowBox_comp
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2)
    {w : ℝ → E → E} {γ : ℝ → ℝ × E} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ timeDependentSuspension w) s) :
    IsIntegralCurveOn (timeDependentFlowBox hv τ₀ ∘ γ)
      (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s :=
  (isIntegralCurveOn_timeDependentFlowBox_comp_iff hvs).2 hγ

/-- The image under the inverse flow box of an integral curve of the suspension of the pushforward
of {lean}`w` is an integral curve of the suspension of {lean}`w`. -/
theorem _root_.IsIntegralCurveOn.timeDependentFlowBox_symm_comp
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {η : ℝ → ℝ × E} {s : Set ℝ}
    (hη : IsIntegralCurveOn η
      (fun _ ↦ timeDependentSuspension (timeDependentFlowBoxPushforward hv τ₀ w)) s) :
    IsIntegralCurveOn ((timeDependentFlowBox hv τ₀).symm ∘ η)
      (fun _ ↦ timeDependentSuspension w) s := by
  rw [← isIntegralCurveOn_timeDependentFlowBox_comp_iff hvs, ← comp_assoc,
    (timeDependentFlowBox hv τ₀).self_comp_symm, id_comp]
  exact hη

/-- *Size of a flow-box pushforward*: the pushforward of {lean}`w` differs from {lean}`v` at
$`(\tau, y)` by at most $`\exp (K |\tau - \tau_0|) \|w \tau z\|`, where
$`z = \varphi(\tau, \tau_0) y` is the flow-box coordinate of {lean}`y`. -/
theorem norm_timeDependentFlowBoxPushforward_sub_le (w : ℝ → E → E) (τ : ℝ) (y : E) :
    ‖timeDependentFlowBoxPushforward hv τ₀ w τ y - v τ y‖ ≤
      Real.exp (K * |τ - τ₀|) * ‖w τ (timeDependentFlow v hv τ τ₀ y)‖ := by
  rw [timeDependentFlowBoxPushforward_apply, add_sub_cancel_left]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_timeDependentFlow_le v hv τ₀ τ _) (norm_nonneg _))

/-- *Derivative of a flow-box pushforward*: for a jointly $`C^2` field {lean}`v` and a field
{lean}`w τ` which is differentiable in space, the derivative of $`(\Psi_* w)(\tau) - v(\tau)` at
{lean}`y` has norm at most
$`\exp (K |\tau - \tau_0|) (\exp (K |\tau - \tau_0|) \|D(w \tau)(z)\| + \|D^2\varphi(\tau_0, \tau)(z)\| \|w \tau z\|)`,
where $`z = \varphi(\tau, \tau_0) y` is the flow-box coordinate of {lean}`y`. -/
theorem norm_fderiv_timeDependentFlowBoxPushforward_sub_le
    (hvs : ContDiff ℝ 2 fun p : ℝ × E ↦ v p.1 p.2) {w : ℝ → E → E} {τ : ℝ}
    (hw : Differentiable ℝ (w τ)) (y : E) :
    ‖fderiv ℝ (fun y ↦ timeDependentFlowBoxPushforward hv τ₀ w τ y - v τ y) y‖ ≤
      Real.exp (K * |τ - τ₀|) * (Real.exp (K * |τ - τ₀|) *
        ‖fderiv ℝ (w τ) (timeDependentFlow v hv τ τ₀ y)‖ +
        ‖fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) (timeDependentFlow v hv τ τ₀ y)‖ *
          ‖w τ (timeDependentFlow v hv τ τ₀ y)‖) := by
  set z := timeDependentFlow v hv τ τ₀ y
  -- `Ψ_* w τ - v τ = G ∘ φ(τ, τ₀)` for `G x = Dφ(τ₀, τ)(x) (w τ x)`.
  have hsub : (fun y ↦ timeDependentFlowBoxPushforward hv τ₀ w τ y - v τ y) =
      (fun x ↦ fderiv ℝ (timeDependentFlow v hv τ₀ τ) x (w τ x)) ∘
        timeDependentFlow v hv τ τ₀ := by
    funext y
    simp [timeDependentFlowBoxPushforward_apply]
  have hA : Differentiable ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) :=
    ((contDiff_timeDependentFlow_apply hv (r := 2) (by simpa using hvs) τ₀ τ).fderiv_right
      (m := 1) le_rfl).differentiable one_ne_zero
  have hφ := differentiable_timeDependentFlow hv (hvs.of_le (by norm_num)) τ τ₀ y
  rw [hsub, fderiv_comp y ((hA z).clm_apply (hw z)) hφ, fderiv_clm_apply (hA z) (hw z), mul_comm]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
    (norm_fderiv_timeDependentFlow_le v hv τ τ₀ y |>.trans_eq (by rw [abs_sub_comm]))
    (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_timeDependentFlow_le v hv τ₀ τ z) (norm_nonneg _)))
    ?_)
  calc ‖(fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) z).flip (w τ z)‖
      ≤ ‖(fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) z).flip‖ * ‖w τ z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [ContinuousLinearMap.opNorm_flip]

/-- *The flow-box pushforward is $`C^n`-continuous at the zero field, jointly in the time and the
point.* Let {lean}`v` be jointly $`C^{n+1}`, let {lean}`T` be a compact set of times and {lean}`B` a
compact subset of {lean}`E`. There is a constant $`C` such that, for every jointly $`C^n` field $`w`
whose slices are supported in {lean}`B` and whose derivatives of orders $`0` to {lean}`n` in
$`(\tau, z)` are bounded by $`\varepsilon` at the times of {lean}`T`, the derivatives of orders $`0`
to {lean}`n` in $`(\tau, y)` of the difference $`(\Psi_* w)(\tau, y) - v(\tau, y)` are bounded by
$`C \varepsilon` at the times of {lean}`T`. -/
theorem exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le {n : ℕ}
    (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) {T : Set ℝ} (hT : IsCompact T)
    {B : Set E} (hB : IsCompact B) :
    ∃ C, 0 ≤ C ∧ ∀ {w : ℝ → E → E} {ε : ℝ}, ContDiff ℝ n (fun p : ℝ × E ↦ w p.1 p.2) →
      (∀ τ, support (w τ) ⊆ B) →
      (∀ τ ∈ T, ∀ z, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℝ × E ↦ w p.1 p.2) (τ, z)‖ ≤ ε) →
      ∀ τ ∈ T, ∀ y, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun p : ℝ × E ↦
        timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 - v p.1 p.2) (τ, y)‖ ≤ C * ε := by
  -- The derivatives of `(τ, x) ↦ Dφ(τ₀, τ)(x)` on `T × B` and of `Ψ⁻¹` on `Ψ (T × B)` are bounded.
  have hDφ := contDiff_fderiv_timeDependentFlow_uncurry hv n hvs τ₀
  have hΦc : ContDiff ℝ n (timeDependentFlowBox hv τ₀).symm :=
    (contDiff_timeDependentFlowBox_symm hv τ₀ n hvs).of_le (by exact_mod_cast Nat.le_succ n)
  obtain ⟨A, -, hA⟩ := hDφ.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    (hT.prod hB) (subset_univ _)
  obtain ⟨D, -, hD⟩ := hΦc.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    ((hT.prod hB).image (timeDependentFlowBox hv τ₀).continuous) (subset_univ _)
  refine ⟨n ! * (2 ^ n * |A|) * max 1 D ^ n, by positivity, ?_⟩
  intro w ε hw hsupp hε τ hτ y j hj
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε τ hτ y 0 (Nat.zero_le n))
  set z := timeDependentFlow v hv τ τ₀ y
  -- The difference is `G ∘ Ψ⁻¹` with `G (τ, x) = Dφ(τ₀, τ)(x) (w τ x)`, both `C^n`.
  set G : ℝ × E → E := fun p ↦ fderiv ℝ (timeDependentFlow v hv τ₀ p.1) p.2 (w p.1 p.2)
  have hG : ContDiff ℝ n G := hDφ.clm_apply hw
  have hfun : (fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 - v p.1 p.2) =
      G ∘ (timeDependentFlowBox hv τ₀).symm := by
    funext p
    simp [timeDependentFlowBoxPushforward_apply, G]
  by_cases hz : z ∈ B
  · -- Leibniz' rule bounds the derivatives of `G` at `Ψ⁻¹ (τ, y) = (τ, z)`.
    have hΨy : (timeDependentFlowBox hv τ₀).symm (τ, y) = (τ, z) := by simp [z]
    have hGz : ∀ k ≤ n,
        ‖iteratedFDeriv ℝ k G ((timeDependentFlowBox hv τ₀).symm (τ, y))‖ ≤ 2 ^ n * (|A| * ε) := by
      intro k hk
      rw [hΨy]
      refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
        ContinuousLinearMap.norm_id_le hDφ hw
        (fun i hi ↦ (hA i hi (τ, z) ⟨hτ, hz⟩).trans (le_abs_self _)) (fun i hi ↦ hε τ hτ z i hi)
        hk).trans ?_
      gcongr
      norm_num
    -- The chain rule through `Ψ⁻¹`, whose derivatives are bounded at `(τ, y) = Ψ (τ, z)`.
    have hy : timeDependentFlowBox hv τ₀ (τ, z) = (τ, y) := by simp [z]
    rw [hfun]
    refine (norm_iteratedFDeriv_comp_le_factorial_mul_pow hG hΦc hj (τ, y) (le_max_left 1 D)
      hGz fun k _ hk ↦ hy ▸ (hD k hk _ ⟨(τ, z), ⟨hτ, hz⟩, rfl⟩).trans (le_max_right _ _)).trans_eq
        (by ring)
  · -- Off `φ(τ₀, τ) B` the difference vanishes near `(τ, y)`, since `w` vanishes off `B`.
    have hopen : IsOpen ((fun p : ℝ × E ↦ timeDependentFlow v hv p.1 τ₀ p.2) ⁻¹' Bᶜ) :=
      hB.isClosed.isOpen_compl.preimage ((continuous_snd.comp hΦc.continuous).congr fun _ ↦ by simp)
    have hev : (fun p : ℝ × E ↦ timeDependentFlowBoxPushforward hv τ₀ w p.1 p.2 - v p.1 p.2)
        =ᶠ[𝓝 (τ, y)] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hz] with p hp
      have hw0 : w p.1 (timeDependentFlow v hv p.1 τ₀ p.2) = 0 :=
        notMem_support.1 fun hs ↦ hp (hsupp p.1 hs)
      simp [timeDependentFlowBoxPushforward_apply, hw0]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, norm_zero]
    positivity

end TauCeti
