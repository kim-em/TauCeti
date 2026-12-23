/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.CauchyFormula
public import TauCeti.Analysis.PDE.Incompressible.Circulation
public import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
public import TauCeti.Dynamics.Flow.Volume
import scripts.DocRoles

set_option doc.verso true

/-!
# The flow of an $`H^s` solution of the Euler equations and the transport of vorticity

Let $`u` with pressure $`p` be an $`H^s` solution of the Euler equations on $`[a, b]`
({name}`TauCeti.IsEulerHsSolution`), so $`s > d / 2 + 1` and
$`u \in C([a, b]; H^s) \cap C^1([a, b]; H^{s-1})`. Since $`s - 1 > d / 2`, the Sobolev embedding
into $`C^1` with derivatives bounded by the $`H^s` norm
({name}`BesselPotentialSpace.exists_lipschitzWith_toZeroAtInfty`,
{name}`BesselPotentialSpace.continuous_fderiv_toZeroAtInfty`) turns the continuity of
$`t \mapsto u t` in $`H^s` into the classical regularity of the velocity on $`[a, b] \times E`:

* $`u(t)` is Lipschitz in space, uniformly in $`t \in [a, b]`
  ({forward}`TauCeti.IsEulerHsSolution.exists_lipschitzWith`);
* $`u` and its spatial derivative $`\nabla u` are jointly continuous on $`[a, b] \times E`
  ({forward}`TauCeti.IsEulerHsSolution.continuousOn_uncurry`,
  {forward}`TauCeti.IsEulerHsSolution.continuousOn_fderiv`);
* the pressure gradient, $`\nabla p = -\partial_t u - (u \cdot \nabla) u` by the momentum equation,
  is jointly continuous on $`[a, b] \times E`
  ({forward}`TauCeti.IsEulerHsSolution.continuousOn_gradient`).

These are the hypotheses of the classical theory of particle trajectories. An $`H^s` solution
therefore has a unique flow on the whole interval $`[a, b]`, starting at the identity at time $`a`
({forward}`TauCeti.IsEulerHsSolution.exists_isFlowOn`,
{forward}`TauCeti.IsEulerHsSolution.eqOn_of_isFlowOn`), with Jacobian determinant $`1`, so each time
map preserves volume. The vorticity is transported by this flow: Cauchy's formula holds in every
dimension and takes its classical forms in $`\mathbb{R}^3` and in the plane, and Kelvin's theorem
holds for loops carried by the flow. In the plane the scalar vorticity is constant along
trajectories, so the distribution of the vorticity, the integral $`\int \Phi(\omega)` of every
function of it and every $`L^q` norm of it are conserved.

## Main results

* {forward}`TauCeti.IsEulerHsSolution.exists_isFlowOn` and
  {forward}`TauCeti.IsEulerHsSolution.eqOn_of_isFlowOn`: the flow exists on $`[a, b]` and is unique.
* {forward}`TauCeti.IsEulerHsSolution.measurePreserving`: each time map of the flow preserves
  volume.
* {forward}`TauCeti.IsEulerHsSolution.adjoint_comp_vorticity_comp_fderiv`: Cauchy's vorticity
  formula.
* {forward}`TauCeti.IsEulerHsSolution.eq_fderiv_apply_of_vorticity_eq`: Cauchy's formula in
  $`\mathbb{R}^3`, $`\omega(X(t, x), t) = DX_t(x) \, \omega(x, a)`.
* {forward}`TauCeti.IsEulerHsSolution.curveIntegral_map_innerSL_eq`: Kelvin's circulation theorem.
* {forward}`TauCeti.IsEulerHsSolution.scalarVorticity_flow_eq`: in the plane,
  $`\omega(X t x, t) = \omega(x, a)`.
* {forward}`TauCeti.IsEulerHsSolution.map_scalarVorticity_eq`,
  {forward}`TauCeti.IsEulerHsSolution.integral_comp_scalarVorticity_eq` and
  {forward}`TauCeti.IsEulerHsSolution.eLpNorm_scalarVorticity_eq`: in the plane, conservation of the
  distribution of the vorticity, of $`\int \Phi(\omega)` and of $`\|\omega\|_q` for
  $`0 \le q \le \infty`.

## References

* A. J. Majda, A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University Press,
  2002, Proposition 1.8 and Section 1.6 (Cauchy's formula and Kelvin's theorem), and Chapter 4
  (the particle-trajectory method).
* T. Kato, _Nonstationary flows of viscous and ideal fluids in $`\mathbb{R}^3`_, J. Funct. Anal. 9
  (1972), 296–305.
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Module Set WithLp
open scoped BesselPotentialSpace ENNReal Gradient NNReal

namespace TauCeti.IsEulerHsSolution

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ} {hs : (finrank ℝ E : ℝ) / 2 + 1 < s}
  {a b t : ℝ} {u X : ℝ → E → E} {p : ℝ → E → ℝ}

/-! ### Classical regularity of the velocity and the pressure -/

/-- The velocity of an $`H^s` solution is Lipschitz in space, uniformly in time on $`[a, b]`. -/
theorem exists_lipschitzWith (h : IsEulerHsSolution hs a b u p) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (u t) := by
  obtain ⟨w, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  obtain ⟨C, hC⟩ := exists_lipschitzWith_toZeroAtInfty
    (F := WithLp 2 (Complexification E)) (E := E) (s := s) (by linarith)
  -- The path `w` is bounded in `Hˢ` on the compact interval.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨‖complexificationReCLM E‖₊ * (C * M.toNNReal), fun t ht ↦ ?_⟩
  rw [eq_complexificationReCLM_comp_toZeroAtInfty _ (hu t ht)]
  refine ((complexificationReCLM E).lipschitzWith.comp (hC (w t))).weaken ?_
  gcongr
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hM t ht).trans (Real.le_coe_toNNReal M)

/-- For a path {lean}`w` in $`H^s`, continuous on $`[a, b]`, the real part of the continuous
representative of $`w(t)` at {lean}`x` is jointly continuous on $`[a, b] \times E`. -/
private theorem continuousOn_re_toZeroAtInfty {σ : ℝ} (hσ : (finrank ℝ E : ℝ) < 2 * σ)
    {w : ℝ → H^{σ}(E, WithLp 2 (Complexification E))} (hw : ContinuousOn w (Icc a b)) :
    ContinuousOn (fun q : ℝ × E ↦ complexificationReCLM E (toZeroAtInfty hσ (w q.1) q.2))
      (Icc a b ×ˢ univ) :=
  (complexificationReCLM E).continuous.comp_continuousOn
    ((continuous_toZeroAtInfty_apply hσ).comp_continuousOn (hw.prodMap continuousOn_id))

/-- The velocity of an $`H^s` solution is jointly continuous on $`[a, b] \times E`. -/
theorem continuousOn_uncurry (h : IsEulerHsSolution hs a b u p) :
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ) := by
  obtain ⟨w, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  refine (continuousOn_re_toZeroAtInfty (by linarith) hw).congr fun ⟨t, x⟩ hq ↦ ?_
  simp [hu t hq.1]

/-- The spatial derivative of the velocity of an $`H^s` solution is jointly continuous on
$`[a, b] \times E`. -/
theorem continuousOn_fderiv (h : IsEulerHsSolution hs a b u p) :
    ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ (u q.1) q.2) (Icc a b ×ˢ univ) := by
  obtain ⟨w, -, hw, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  have hs₂ : (finrank ℝ E : ℝ) + 2 < 2 * s := by linarith
  refine ((continuousOn_const (c := complexificationReCLM E)).clm_comp
    ((continuous_fderiv_toZeroAtInfty hs₂).comp_continuousOn
      (hw.prodMap continuousOn_id))).congr fun q hq ↦ ?_
  exact fderiv_eq_of_toZeroAtInfty_eq_complexificationOfReal hs₂ (hu q.1 hq.1) q.2

/-- The pressure gradient of an $`H^s` solution is jointly continuous on $`[a, b] \times E`. -/
theorem continuousOn_gradient (h : IsEulerHsSolution hs a b u p) :
    ContinuousOn (fun q : ℝ × E ↦ ∇ (p q.1) q.2) (Icc a b ×ˢ univ) := by
  obtain ⟨w, w', -, hw', -, -, heq⟩ := h.exists_hasDerivWithinAt
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  -- The real field `-((u·∇)u + ∇p)` is represented by `w'`.
  refine ((continuousOn_re_toZeroAtInfty hs₁ hw').neg.sub
    (h.continuousOn_fderiv.clm_apply h.continuousOn_uncurry)).congr fun ⟨t, x⟩ hq ↦ ?_
  simp only [Pi.sub_apply, Pi.neg_apply, Function.uncurry_apply_pair, heq t hq.1,
    complexificationReCLM_complexificationOfRealₗᵢ]
  abel

/-- The momentum equation {name}`TauCeti.IsEulerHsSolution.hasDerivWithinAt`, quantified over
$`[a, b] \times E` in the form taken as a hypothesis by the classical theorems on the flow. -/
private theorem hasDerivWithinAt_velocity (h : IsEulerHsSolution hs a b u p) :
    ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (u · x) (-(fderiv ℝ (u t) x (u t x) + ∇ (p t) x))
      (Icc a b) t := fun _ ht ↦ h.hasDerivWithinAt ht

/-! ### The flow -/

/-- *The flow of an $`H^s` solution.* The velocity of an $`H^s` solution of the Euler equations on
$`[a, b]` has a flow on $`[a, b]` starting at the identity at time {lean}`a`, jointly continuous in
time and space. -/
theorem exists_isFlowOn (h : IsEulerHsSolution hs a b u p) :
    ∃ X : ℝ → E → E, IsFlowOn u X a b ∧ Continuous (Function.uncurry X) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact TauCeti.exists_isFlowOn h.continuousOn_velocity hK

/-- The flow of an $`H^s` solution is unique on $`[a, b]`. -/
theorem eqOn_of_isFlowOn (h : IsEulerHsSolution hs a b u p) {Y : ℝ → E → E}
    (hX : IsFlowOn u X a b) (hY : IsFlowOn u Y a b) : EqOn X Y (Icc a b) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact hX.eqOn hY hK

/-- Each time map of the flow of an $`H^s` solution is continuous. -/
theorem continuous_of_isFlowOn (h : IsEulerHsSolution hs a b u p) (hX : IsFlowOn u X a b)
    (ht : t ∈ Icc a b) : Continuous (X t) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact (hX.lipschitzWith hK ht).continuous

/-- The flow of an $`H^s` solution has Jacobian determinant $`1`, since the velocity is
divergence-free. -/
theorem det_fderiv_eq_one (h : IsEulerHsSolution hs a b u p) (hX : IsFlowOn u X a b)
    (ht : t ∈ Icc a b) (x : E) : (fderiv ℝ (X t) x).det = 1 := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact hX.det_fderiv_eq_one h.continuousOn_velocity hK h.differentiable_velocity
    h.continuousOn_fderiv h.trace_fderiv_eq_zero ht x

/-- *The flow of an $`H^s` solution preserves volume.* Each time map of the flow preserves every
additive Haar measure. -/
theorem measurePreserving (h : IsEulerHsSolution hs a b u p) (hX : IsFlowOn u X a b)
    (ht : t ∈ Icc a b) (μ : Measure E) [μ.IsAddHaarMeasure] : MeasurePreserving (X t) μ μ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact hX.measurePreserving h.continuousOn_velocity hK h.differentiable_velocity
    h.continuousOn_fderiv h.trace_fderiv_eq_zero ht μ

/-! ### Transport of vorticity -/

/-- *Cauchy's vorticity formula for $`H^s` solutions.* If {lean}`X` is the flow of an $`H^s`
solution of the Euler equations, the vorticity tensor $`\Omega = \nabla u - (\nabla u)^\dagger` is
transported as a two-form: $`(DX_t)^\dagger \, \Omega_t(X_t(x)) \, DX_t = \Omega_a(x)`, where
$`DX_t` is the derivative of {lean}`X t` at {lean}`x`. -/
theorem adjoint_comp_vorticity_comp_fderiv (h : IsEulerHsSolution hs a b u p)
    (hX : IsFlowOn u X a b) (ht : t ∈ Icc a b) (x : E) :
    ContinuousLinearMap.adjoint (fderiv ℝ (X t) x) ∘L vorticity (u t) (X t x) ∘L
        fderiv ℝ (X t) x = vorticity (u a) x := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact hX.adjoint_comp_vorticity_comp_fderiv hK h.differentiable_velocity h.continuousOn_fderiv
    h.differentiable h.continuousOn_gradient h.hasDerivWithinAt_velocity ht x

/-- *Kelvin's circulation theorem for $`H^s` solutions.* If {lean}`X` is the flow of an $`H^s`
solution of the Euler equations, then for a $`C^1` loop {lean}`γ`, the circulation of {lean}`u t`
around the loop {lean}`X t ∘ γ` carried by the flow is the circulation of {lean}`u a` around
{lean}`γ`. -/
theorem curveIntegral_map_innerSL_eq (h : IsEulerHsSolution hs a b u p)
    (hX : IsFlowOn u X a b) (ht : t ∈ Icc a b) {x : E} (γ : Path x x)
    (hγ : ContDiffOn ℝ 1 γ.extend unitInterval) :
    ∫ᶜ y in γ.map (h.continuous_of_isFlowOn hX ht), innerSL ℝ (u t y) =
      ∫ᶜ y in γ, innerSL ℝ (u a y) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact hX.curveIntegral_map_innerSL_eq hK h.differentiable_velocity h.continuousOn_fderiv
    h.differentiable h.continuousOn_gradient h.hasDerivWithinAt_velocity ht γ hγ

end General

section Three

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {s : ℝ} {hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s} {a b t : ℝ} {u X : ℝ → ℝ³ → ℝ³}
  {p : ℝ → ℝ³ → ℝ}

/-- *Cauchy's vorticity formula in $`\mathbb{R}^3` for $`H^s` solutions.* If {lean}`X` is the flow
of an $`H^s` solution of the Euler equations in $`\mathbb{R}^3`, and {lean}`ω₀` and {lean}`ω` are
the vorticity vectors at {lean}`x` at time {lean}`a` and at {lean}`X t x` at time {lean}`t`, so that
the vorticity tensor is the cross product with them, then $`\omega = DX_t(x) \, \omega_0`. -/
theorem eq_fderiv_apply_of_vorticity_eq (h : IsEulerHsSolution hs a b u p)
    (hX : IsFlowOn u X a b) (ht : t ∈ Icc a b) {x ω₀ ω : ℝ³}
    (hω₀ : ∀ k, vorticity (u a) x k = euclideanCrossProduct ω₀ k)
    (hω : ∀ k, vorticity (u t) (X t x) k = euclideanCrossProduct ω k) :
    ω = fderiv ℝ (X t) x ω₀ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact hX.eq_fderiv_apply_of_vorticity_eq hK h.differentiable_velocity h.continuousOn_fderiv
    h.differentiable h.continuousOn_gradient h.hasDerivWithinAt_velocity
    h.trace_fderiv_eq_zero ht hω₀ hω

end Three

section Plane

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Fact (finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) {s : ℝ}
  {hs : (finrank ℝ E : ℝ) / 2 + 1 < s} {a b t : ℝ} {u X : ℝ → E → E} {p : ℝ → E → ℝ}

/-- *The vorticity of a planar $`H^s` solution is constant along trajectories.* If {lean}`X` is the
flow of an $`H^s` solution of the Euler equations in the plane, the scalar vorticity satisfies
$`\omega_t(X_t x) = \omega_a(x)`. -/
theorem scalarVorticity_flow_eq (h : IsEulerHsSolution hs a b u p) (hX : IsFlowOn u X a b)
    (ht : t ∈ Icc a b) (x : E) :
    o.scalarVorticity (u t) (X t x) = o.scalarVorticity (u a) x := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  exact o.scalarVorticity_flow_eq hX hK h.differentiable_velocity h.continuousOn_fderiv
    h.differentiable h.continuousOn_gradient h.hasDerivWithinAt_velocity
    h.trace_fderiv_eq_zero ht x

/-- *Conservation of the distribution of the vorticity of a planar $`H^s` solution.* The
distribution of the scalar vorticity of an $`H^s` solution of the Euler equations in the plane does
not depend on time. -/
theorem map_scalarVorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.map (o.scalarVorticity (u t)) = μ.map (o.scalarVorticity (u a)) := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  obtain ⟨X, hX, -⟩ := h.exists_isFlowOn
  exact o.map_scalarVorticity_eq hX hK h.differentiable_velocity h.continuousOn_fderiv
    h.differentiable h.continuousOn_gradient h.hasDerivWithinAt_velocity
    h.trace_fderiv_eq_zero μ ht

/-- For an $`H^s` solution of the Euler equations in the plane, a function {lean}`Φ` of the scalar
vorticity is integrable at time {lean}`t` exactly when it is integrable at the initial time. -/
theorem integrable_comp_scalarVorticity_iff (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    (μ : Measure E) [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] (Φ : ℝ → G) :
    Integrable (fun x ↦ Φ (o.scalarVorticity (u t) x)) μ ↔
      Integrable (fun x ↦ Φ (o.scalarVorticity (u a) x)) μ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  obtain ⟨X, hX, -⟩ := h.exists_isFlowOn
  exact o.integrable_comp_scalarVorticity_iff hX hK h.differentiable_velocity
    h.continuousOn_fderiv h.differentiable h.continuousOn_gradient
    h.hasDerivWithinAt_velocity h.trace_fderiv_eq_zero μ ht Φ

/-- *Conservation of the integrals of functions of the vorticity of a planar $`H^s` solution.* For
an $`H^s` solution of the Euler equations in the plane, the integral $`\int \Phi(\omega)` of a
function {lean}`Φ` of the scalar vorticity does not depend on time. -/
theorem integral_comp_scalarVorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    (μ : Measure E) [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : ℝ → G) :
    ∫ x, Φ (o.scalarVorticity (u t) x) ∂μ = ∫ x, Φ (o.scalarVorticity (u a) x) ∂μ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  obtain ⟨X, hX, -⟩ := h.exists_isFlowOn
  exact o.integral_comp_scalarVorticity_eq hX hK h.differentiable_velocity
    h.continuousOn_fderiv h.differentiable h.continuousOn_gradient
    h.hasDerivWithinAt_velocity h.trace_fderiv_eq_zero μ ht Φ

/-- *Conservation of the $`L^q` norms of the vorticity of a planar $`H^s` solution.* For an $`H^s`
solution of the Euler equations in the plane, the $`L^q` norm of the scalar vorticity,
$`0 \le q \le \infty`, does not depend on time. -/
theorem eLpNorm_scalarVorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    (μ : Measure E) [μ.IsAddHaarMeasure] (q : ℝ≥0∞) :
    eLpNorm (o.scalarVorticity (u t)) q μ = eLpNorm (o.scalarVorticity (u a)) q μ := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzWith
  obtain ⟨X, hX, -⟩ := h.exists_isFlowOn
  exact o.eLpNorm_scalarVorticity_eq hX hK h.differentiable_velocity h.continuousOn_fderiv
    h.differentiable h.continuousOn_gradient h.hasDerivWithinAt_velocity
    h.trace_fderiv_eq_zero μ ht q

end Plane

end TauCeti.IsEulerHsSolution
