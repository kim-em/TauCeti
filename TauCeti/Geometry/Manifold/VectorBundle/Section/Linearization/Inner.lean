/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
import TauCeti.Analysis.Complex.NondegenerateZeroDegree
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The metric pairing of a section at a zero

Let $`V` be a real vector bundle over a manifold $`M` with a continuous Riemannian metric, and let
$`\sigma` be a section of $`V`. This file proves a product rule at a zero
({forward}`MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero`): if $`\sigma` is
differentiable at $`x` and vanishes there, and $`\tau` is a section continuous at $`x`, then
$`y \mapsto \langle \sigma(y), \tau(y) \rangle` is differentiable at $`x` with derivative
$`v \mapsto \langle \tau(x), D(v) \rangle`, where $`D`, given by
{name}`TauCeti.sectionLinearization` applied to $`IM`, $`\operatorname{id}`, $`\sigma` and $`x`, is
the linearization of $`\sigma` at its zero. Since $`\sigma x = 0`, the variation of the metric and
of $`\tau` does not contribute, so only the continuity of the metric and of $`\tau` is needed. Near
$`x`, the pairing is a continuous family of linear maps applied to the fibre coordinate of $`\sigma`
in the trivialization at $`x`, so both results follow from the zero-value derivative rule
{name}`TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply` and its differentiability companion
{name}`TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply`.

For a vector field, read as a section of the tangent bundle, the linearization at a point is the
chart derivative
({name (scope := "TauCeti.Geometry.Manifold.VectorField.Chart.Linearization")}`TauCeti.sectionLinearization_apply_eq_vectorFieldChartDerivative`).

For a pair of sections $`(t_0, t_1)`, continuous at a zero $`x` of $`\sigma`, the frame coordinates
$`\langle t_0, \sigma \rangle + \langle t_1, \sigma \rangle i` of $`\sigma`, read along a map
$`\gamma` of the complex plane with $`\gamma 0 = x`, therefore have derivative
$`A \circ D \circ d\gamma` at $`0`, where
$`A(v) = \langle t_0(x), v \rangle + \langle t_1(x), v \rangle i` is the frame coordinate at $`x`
({forward}`MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`). This is the map of
the plane whose direction loops around $`0` measure the winding number of $`\sigma` around its zero.
When this derivative has nonzero determinant, the planar theorem
{name}`HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det` computes that winding number as the
sign of the determinant
({forward}`MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero`).

## Main results

* {forward}`MDifferentiableAt.inner_bundle_of_eq_zero`,
  {forward}`MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero`: the derivative of the metric
  pairing of a section with another at a zero of the first.
* {forward}`MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`: the derivative at
  a zero of the frame coordinates of a section, read along a map of the complex plane.
* {forward}`MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero`: around a zero
  with invertible frame-coordinate derivative, the loops of directions of a section have degree the
  sign of its determinant.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology RealInnerProductSpace

namespace TauCeti

variable {EM HM M F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V] {σ τ : Π x, V x} {x : M}

/-- Near a zero {lean}`x` of {lean}`σ`, the metric pairing of {lean}`σ` with a section {lean}`τ`
continuous at {lean}`x` is $`y \mapsto c(y)(u(y))`, where $`u` is the fibre coordinate of {lean}`σ`
in the trivialization at {lean}`x` and $`c(y) = \langle \tau(y), \cdot \rangle` is read through the
inverse trivialization. Here $`u` is differentiable and vanishes at {lean}`x`, $`c` is continuous at
{lean}`x`, and $`c(x)` applied to the derivative of $`u` is $`\langle \tau(x), D(\cdot) \rangle`,
where $`D` is the linearization of {lean}`σ` at {lean}`x`. -/
private theorem exists_eventuallyEq_clm_apply_inner_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x) :
    ∃ (c : M → F →L[ℝ] ℝ) (u : M → F),
      (fun y ↦ c y (u y)) =ᶠ[𝓝 x] (fun y ↦ ⟪σ y, τ y⟫) ∧ ContinuousAt c x ∧
        MDifferentiableAt IM 𝓘(ℝ, F) u x ∧ u x = 0 ∧
        ∀ v, c x (mvfderiv IM u x v) = ⟪τ x, sectionLinearization (F := F) IM id σ x v⟫ := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine ⟨fun y ↦ innerSL ℝ (τ y) ∘L e.symmL ℝ y, fun y ↦ (e ⟨y, σ y⟩).2, ?_,
    e.continuousAt_innerSL_comp_symmL hx hτ,
    ((mdifferentiableAt_totalSpace_iff IM _).1 hσ).2, ?_, fun v ↦ ?_⟩
  · filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Trivialization.symmL_apply _ hy,
      e.symm_apply_apply_mk hy, real_inner_comm]
  · beta_reduce
    rw [hσ₀]
    exact congrArg Prod.snd (e.zeroSection ℝ hx)
  · rw [sectionLinearization_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    -- The linearization is read in the trivialization at `id x`, which is `e`.
    rfl

/-- *The metric pairing at a zero is differentiable.* If a section {lean}`σ` of a continuous
Riemannian bundle is differentiable at a zero {lean}`x` and {lean}`τ` is continuous at {lean}`x`,
then the pairing $`y \mapsto \langle \sigma(y), \tau(y) \rangle` is differentiable at {lean}`x`. -/
theorem _root_.MDifferentiableAt.inner_bundle_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x) :
    MDifferentiableAt IM 𝓘(ℝ) (fun y ↦ ⟪σ y, τ y⟫) x := by
  obtain ⟨c, u, hf, hc, hu, hu₀, -⟩ := exists_eventuallyEq_clm_apply_inner_of_eq_zero hσ hσ₀ hτ
  exact mdifferentiableAt_of_eventuallyEq_clm_apply hf hc hu hu₀

/-- *The product rule at a zero.* If a section {lean}`σ` of a continuous Riemannian bundle is
differentiable at a zero {lean}`x` and {lean}`τ` is continuous at {lean}`x`, then the derivative at
{lean}`x` of the pairing $`y \mapsto \langle \sigma(y), \tau(y) \rangle` in the direction {lean}`v`
is $`\langle \tau(x), D(v) \rangle`, where $`D` is the linearization of {lean}`σ` at {lean}`x`.
Neither the metric nor {lean}`τ` needs to be differentiable. -/
theorem _root_.MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) (hτ : ContinuousAt (fun y ↦ TotalSpace.mk' F y (τ y)) x)
    (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ ⟪σ y, τ y⟫) x v = ⟪τ x, sectionLinearization (F := F) IM id σ x v⟫ := by
  obtain ⟨c, u, hf, hc, hu, hu₀, hcu⟩ := exists_eventuallyEq_clm_apply_inner_of_eq_zero hσ hσ₀ hτ
  rw [mvfderiv_eq_comp_of_eventuallyEq_clm_apply hf hc hu hu₀]
  exact hcu v

/-- *The frame coordinates of a section at a zero.* Let {lean}`σ` be a section of a continuous
Riemannian bundle, differentiable at a zero {lean}`x`, and let $`t_0, t_1` be sections continuous at
{lean}`x`. Along a map {lean}`γ` of the complex plane with {lean}`γ 0 = x`, differentiable at $`0`,
the frame coordinates $`w \mapsto \langle t_0, \sigma \rangle + \langle t_1, \sigma \rangle i` at
$`\gamma w` have derivative $`A \circ D \circ d\gamma` at $`0`, where $`D` is the linearization of
{lean}`σ` at {lean}`x` and $`A(v) = \langle t_0(x), v \rangle + \langle t_1(x), v \rangle i`. -/
theorem _root_.MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hσ₀ : σ x = 0) {t : Fin 2 → Π x, V x}
    (ht : ∀ i, ContinuousAt (fun y ↦ TotalSpace.mk' F y (t i y)) x)
    {γ : ℂ → M} (hγ : MDifferentiableAt 𝓘(ℝ, ℂ) IM γ 0) (hγ₀ : γ 0 = x) :
    HasFDerivAt (fun w ↦ (⟪t 0 (γ w), σ (γ w)⟫ : ℂ) + ⟪t 1 (γ w), σ (γ w)⟫ * Complex.I)
      (((innerSL ℝ (t 0 x)).smulRight (1 : ℂ) + (innerSL ℝ (t 1 x)).smulRight Complex.I).comp
        ((sectionLinearization (F := F) IM id σ x).comp (mfderiv 𝓘(ℝ, ℂ) IM γ 0))) 0 := by
  subst hγ₀
  have hd (i : Fin 2) : HasFDerivAt ((fun y ↦ ⟪σ y, t i y⟫) ∘ γ)
      ((mvfderiv IM (fun y ↦ ⟪σ y, t i y⟫) (γ 0)).comp
        (@id (ℂ →L[ℝ] EM) (mfderiv 𝓘(ℝ, ℂ) IM γ 0))) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1
      ((hσ.inner_bundle_of_eq_zero hσ₀ (ht i)).hasMFDerivAt.comp 0 hγ.hasMFDerivAt)
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp 0 (hd 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 (hd 1)).mul_const Complex.I)
  refine (hc.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  · ext w
    -- The composites are evaluated by `change`: the composition lemmas do not fire through the
    -- tangent-space instances of `TangentSpace IM (γ 0)`, which is `EM` by definition.
    change ((mvfderiv IM (fun y ↦ ⟪σ y, t 0 y⟫) (γ 0) (mfderiv 𝓘(ℝ, ℂ) IM γ 0 w) : ℝ) : ℂ) +
        Complex.I * (mvfderiv IM (fun y ↦ ⟪σ y, t 1 y⟫) (γ 0) (mfderiv 𝓘(ℝ, ℂ) IM γ 0 w) : ℝ) =
      ((innerSL ℝ (t 0 (γ 0))).smulRight (1 : ℂ) + (innerSL ℝ (t 1 (γ 0))).smulRight Complex.I)
        (sectionLinearization (F := F) IM id σ (γ 0) (mfderiv 𝓘(ℝ, ℂ) IM γ 0 w))
    rw [hσ.mvfderiv_inner_bundle_apply_of_eq_zero hσ₀ (ht 0),
      hσ.mvfderiv_inner_bundle_apply_of_eq_zero hσ₀ (ht 1)]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      Complex.real_smul, mul_one]
    ring
  · simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, real_inner_comm]

/-- *The winding number of a section around a zero.* Let {lean}`σ` be a section of a continuous
Riemannian bundle, differentiable at a zero {lean}`p`, let $`t_0, t_1` be sections continuous at
{lean}`p`, and let $`g : \mathbb{R}^2 \to M` be differentiable at $`0` with {lean}`g 0 = p`. Let
{lean}`L` be the real-linear map
$`w \mapsto \langle t_0(p), D(dg(e(w))) \rangle + \langle t_1(p), D(dg(e(w))) \rangle i` of
$`\mathbb{C}`, where $`D` is the linearization of {lean}`σ` at {lean}`p` and $`e` identifies
$`\mathbb{C}` with $`\mathbb{R}^2` by {name}`Complex.orthonormalBasisOneI`. If $`\det L \ne 0`, then
for every small $`r > 0`, every loop $`d` of directions of {lean}`σ` in the frame {lean}`t` along
the circle of radius $`r`,
$`d(\zeta) = \langle t_0, \sigma / \|\sigma\| \rangle + \langle t_1, \sigma / \|\sigma\| \rangle i`
at $`g(e(r \zeta))`, has degree $`\operatorname{sign}(\det L)`. -/
theorem _root_.MDifferentiableAt.eventually_degree_toBasedLoop_eq_sign_det_of_eq_zero {p : M}
    (hσ : MDifferentiableAt IM (IM.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) p)
    (hσ₀ : σ p = 0) {t : Fin 2 → Π x, V x}
    (ht : ∀ i, ContinuousAt (fun y ↦ TotalSpace.mk' F y (t i y)) p)
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IM g 0)
    (hg₀ : g 0 = p) {L : ℂ →L[ℝ] ℂ}
    (hL : ∀ w, L w = ((innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 p)).smulRight Complex.I) (sectionLinearization (F := F) IM id σ p
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IM g 0 (Complex.orthonormalBasisOneI.repr w))))
    (hL₀ : L.det ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d : C(Circle, Circle), (∀ ζ : Circle,
      (d ζ : ℂ) = ⟪t 0 (g (Complex.orthonormalBasisOneI.repr (r * ζ))),
          ‖σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))⟫ +
        ⟪t 1 (g (Complex.orthonormalBasisOneI.repr (r * ζ))),
          ‖σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))⟫ * Complex.I) →
      Circle.degree d.toBasedLoop = SignType.sign L.det := by
  subst hg₀
  set e := Complex.orthonormalBasisOneI.repr
  -- `g ∘ e` has derivative `dg ∘ e` at `0`.
  have hge : HasMFDerivAt 𝓘(ℝ, ℂ) IM (fun w ↦ g (e w)) 0
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IM g 0).comp
        (e.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    rw [← map_zero e] at hg
    have h := hg.hasMFDerivAt.comp 0 e.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    rwa [map_zero] at h
  -- The frame coordinates of `σ` along `g ∘ e` vanish at `0`, with derivative `L` there.
  have hc : HasFDerivAt (fun w ↦ (⟪t 0 (g (e w)), σ (g (e w))⟫ : ℂ) +
      ⟪t 1 (g (e w)), σ (g (e w))⟫ * Complex.I) L 0 := by
    refine (hσ.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero hσ₀ ht hge.mdifferentiableAt
      (by rw [map_zero])).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    -- The composite is evaluated by `change`: the composition lemmas do not fire through the
    -- tangent-space instances.
    change ((innerSL ℝ (t 0 (g 0))).smulRight (1 : ℂ) + (innerSL ℝ (t 1 (g 0))).smulRight Complex.I)
      (sectionLinearization (F := F) IM id σ (g 0)
        (mfderiv 𝓘(ℝ, ℂ) IM (fun w ↦ g (e w)) 0 w)) = L w
    rw [hge.mfderiv, hL]
    rfl
  have hc₀ : (⟪t 0 (g (e 0)), σ (g (e 0))⟫ : ℂ) + ⟪t 1 (g (e 0)), σ (g (e 0))⟫ * Complex.I = 0 := by
    rw [map_zero, hσ₀]
    simp
  -- By the planar theorem, small direction loops of the frame coordinates have degree
  -- `sign (det L)`; the loop `d` is such a direction loop.
  filter_upwards [hc.eventually_degree_toBasedLoop_eq_sign_det hc₀ hL₀] with r hr d hd
  refine hr d fun ζ ↦ ?_
  rw [zero_add]
  exact eq_inner_add_inner_mul_I_div_norm_of_norm_eq_one (Circle.norm_coe (d ζ)) (hd ζ)

end TauCeti
