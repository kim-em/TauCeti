/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Manifold
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation formula on a manifold

Let $`M` be a smooth manifold without boundary and $`L : \mathbb{R} \to TM \to \mathbb{R}` a
possibly time-dependent Lagrangian. This file proves the first variation formula for the action
$`S(\gamma) = \int_a^b L(t, \gamma'(t)) dt` ({name}`TauCeti.Manifold.lagrangianAction`) in intrinsic
form: along a $`C^2` variation $`F` of the curve $`\gamma = F 0`, with variation field
$`V(t) = \partial_s F(0, t) \in T_{\gamma(t)} M` ({name}`TauCeti.Manifold.variationField`),

$`\frac{d}{ds} S(F(s))\big|_0 = \operatorname{FL}_b(\gamma'(b))(V(b)) - \operatorname{FL}_a(\gamma'(a))(V(a)) + \int_a^b \operatorname{EL}(t)(V(t))\, dt`

({forward}`TauCeti.Manifold.hasDerivAt_lagrangianAction_eulerLagrangeCovector`). Here
$`\operatorname{FL}_t` is the Legendre map, or fibre derivative, of $`L(t)`
({name}`TauCeti.legendreMap`), so the boundary term is
$`[\langle \operatorname{FL}(\gamma'), V \rangle]_a^b`, and $`\operatorname{EL}(t)` is the
*Euler–Lagrange covector* of $`\gamma` at time $`t`, a covector at $`\gamma t`
({forward}`TauCeti.Manifold.eulerLagrangeCovector`).

The Euler–Lagrange covector is read in the chart at the point itself. Let $`\psi` be the extended
chart of $`M` at $`\gamma t` and $`\Phi` the chart of $`TM` over it (the chart at the zero vector at
$`\gamma t`), so that the local Lagrangian is $`\mathcal{l}(r, y, u) = L(r, \Phi^{-1}(y, u))` and
the chart curve is $`q = \psi \circ \gamma`. Then

$`\operatorname{EL}(t) = \partial_y \ell(t, q(t), q'(t)) - \frac{d}{dr} \partial_u \ell(r, q(r), q'(r))\big|_{r = t}`,

the Euler–Lagrange expression of the chart curve, as a covector on $`E`. The chart $`\Phi` reads the
tangent vectors at $`\gamma t` without change of coordinates, so this is a covector on
$`T_{\gamma t} M`. Its pairings with the variation field are the integrands of the first variation
formula.

*The proof.* By the first variation of the manifold action
({name}`TauCeti.Manifold.hasDerivAt_lagrangianAction`), the derivative of the action is the integral
of the derivative $`D(t)` at $`s = 0` of the action density $`L(t, (F(s))'(t))`. At each time
$`t_0`, read everything in the charts of $`M` and $`TM` at $`\gamma t_0`: with
$`Q(s, t) = \psi(F(s, t))`, the momentum $`p(t) = \partial_u \ell(t, q, q')` and the chart variation
field $`\eta(t) = \partial_s Q(0, t)`,

* the pairing $`g(t) = \operatorname{FL}_t(\gamma'(t))(V(t))` is $`p(t)(\eta(t))` for $`t` near
  $`t_0`, since the fibre derivative is linear on the fibres of $`\Phi`
  ({name}`TauCeti.legendreMap_snd_extChartAt_symm_apply`); so $`g` is $`C^1` near $`t_0`
  ({forward}`TauCeti.Manifold.contDiffAt_legendreMap_snd_variationField`);
* the density $`D(t_0)` is $`\partial_y \ell(\eta) + p(\eta')` at $`t_0`, by the normed computation
  {name}`TauCeti.hasDerivAt_lagrangian_variation`, and $`V(t_0) = \eta(t_0)`.

Hence $`D(t_0) = \operatorname{EL}(t_0)(V(t_0)) + g'(t_0)`
({forward}`TauCeti.Manifold.hasDerivAt_legendreMap_snd_variationField`), and the fundamental theorem
of calculus for $`g`, which is $`C^1` along $`[a, b]`, gives the boundary term.

*Hamilton's principle.* For a variation with fixed endpoints the boundary term vanishes
({forward}`TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction_eulerLagrangeCovector`).
Consequently a $`C^n` curve, $`2 \le n \le \infty`, along whose velocity $`L` is jointly $`C^2`, is
a stationary point of the action among $`C^n` variations with fixed endpoints exactly when its
Euler–Lagrange covector vanishes at every time strictly between $`a` and $`b`
({forward}`TauCeti.Manifold.isActionStationary_iff_eulerLagrangeCovector_eq_zero`). This is the
chart-free form of {name}`TauCeti.Manifold.isActionStationary_iff_forall_eulerLagrange_extChartAt`.

## Main definitions

* {forward_lean}`TauCeti.Manifold.eulerLagrangeCovector I L γ t`: the Euler–Lagrange covector
  of $`\gamma` at $`t`.

## Main results

* {forward}`TauCeti.Manifold.hasDerivAt_lagrangianAction_eulerLagrangeCovector`: the first variation
  formula with its boundary term.
* {forward}`TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction_eulerLagrangeCovector`:
  the first variation formula for variations with fixed endpoints.
* {forward}`TauCeti.Manifold.isActionStationary_iff_eulerLagrangeCovector_eq_zero`: Hamilton's
  principle, stationarity of the action is the vanishing of the Euler–Lagrange covector.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 12.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 7.1 and 8.1.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The Euler–Lagrange covector -/

variable (I) in
/-- The *Euler–Lagrange covector* of a curve {lean}`γ` at time {lean}`t` for a time-dependent
Lagrangian $`L : \mathbb{R} \to TM \to \mathbb{R}`: the Euler–Lagrange expression

$`\partial_y \ell(t, q(t), q'(t)) - \frac{d}{dr} \partial_u \ell(r, q(r), q'(r))\big|_{r = t}`

of the chart curve $`q = \psi \circ \gamma` for the local Lagrangian
$`\mathcal{l}(r, y, u) = L(r, \Phi^{-1}(y, u))`, where $`\psi` is the extended chart of {lean}`M` at
{lean}`γ t` and $`\Phi` the chart of $`TM` at the zero vector at {lean}`γ t`, which depends only on
{lean}`γ t`. These charts read the tangent vectors at {lean}`γ t` without change of coordinates, so
this is a covector at {lean}`γ t`. Its pairings with variation fields are the integrands of the
first variation formula
{forward}`TauCeti.Manifold.hasDerivAt_lagrangianAction_eulerLagrangeCovector`. -/
def eulerLagrangeCovector [IsManifold I 1 M] (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (t : ℝ) :
    TangentSpace I (γ t) →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).symm
      (y, deriv (extChartAt I (γ t) ∘ γ) t))) (extChartAt I (γ t) (γ t)) -
    deriv (fun r ↦ fderiv ℝ (fun u ↦ L r ((extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).symm
      (extChartAt I (γ t) (γ r), u))) (deriv (extChartAt I (γ t) ∘ γ) r)) t

/-- The defining formula of the Euler–Lagrange covector, in the charts of {lean}`M` and $`TM` at
{lean}`γ t`. -/
theorem eulerLagrangeCovector_def [IsManifold I 1 M] (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M)
    (t : ℝ) :
    eulerLagrangeCovector I L γ t =
      fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).symm
          (y, deriv (extChartAt I (γ t) ∘ γ) t))) (extChartAt I (γ t) (γ t)) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ L r
          ((extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).symm
            (extChartAt I (γ t) (γ r), u))) (deriv (extChartAt I (γ t) ∘ γ) r)) t :=
  (rfl)

/-- The Euler–Lagrange covector evaluated on a tangent vector {lean}`v` at {lean}`γ t`: the
difference of the force and of the time derivative of the momentum of the chart curve, both
evaluated on {lean}`v`. -/
theorem eulerLagrangeCovector_apply [IsManifold I 1 M] (L : ℝ → TangentBundle I M → ℝ)
    (γ : ℝ → M) (t : ℝ) (v : TangentSpace I (γ t)) :
    eulerLagrangeCovector I L γ t v =
      fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).symm
          (y, deriv (extChartAt I (γ t) ∘ γ) t))) (extChartAt I (γ t) (γ t)) v -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ L r
          ((extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).symm
            (extChartAt I (γ t) (γ r), u))) (deriv (extChartAt I (γ t) ∘ γ) r)) t v :=
  (rfl)

/-! ### The boundary pairing in a chart -/

section Boundaryless

variable [I.Boundaryless] [IsManifold I ∞ M] {L : ℝ → TangentBundle I M → ℝ} {F : ℝ → ℝ → M}

omit [I.Boundaryless] in
/-- Along a $`C^1` family {lean}`F` of curves, the pairing $`\operatorname{FL}_t((F(0))'(t))(V(t))`
of the Legendre transform of the velocity with the variation field, read in the charts of {lean}`M`
and $`TM` at {lean}`F 0 t₀`, is $`p(t)(\eta(t))` near {lean}`t₀`, for the momentum
$`p(t) = \partial_u \ell(t, q, q')` of the chart curve $`q = \psi \circ F 0` and the chart variation
field $`\eta(t) = \partial_s \psi(F(s, t))\big|_0`. -/
private theorem legendreMap_snd_variationField_eventuallyEq {t₀ : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t₀)) :
    (fun t ↦ (legendreMap (L t) (curveVelocityLift I (F 0) t)).snd (variationField I F t)) =ᶠ[𝓝 t₀]
      fun t ↦ fderiv ℝ (fun u ↦ L t ((extChartAt I.tangent (⟨F 0 t₀, 0⟩ : TangentBundle I M)).symm
        (extChartAt I (F 0 t₀) (F 0 t), u))) (deriv (extChartAt I (F 0 t₀) ∘ F 0) t)
          (deriv (fun s ↦ extChartAt I (F 0 t₀) (F s t)) 0) := by
  set w₀ : TangentBundle I M := ⟨F 0 t₀, 0⟩
  set ψ := extChartAt I (F 0 t₀)
  set Φ := extChartAt I.tangent w₀
  have hsrc₀ : F 0 t₀ ∈ (extChartAt I w₀.proj).source := mem_extChartAt_source (F 0 t₀)
  -- Near `t₀`, the curve `F 0` is differentiable and in the chart source.
  have h₁ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) t ∧
      F 0 t ∈ (extChartAt I w₀.proj).source :=
    (eventually_eventually_mdifferentiableAt_mem_extChartAt_source hF one_ne_zero
      hsrc₀).self_of_nhds
  -- Near `t₀`, the transverse curves `s ↦ F s t` are differentiable at `s = 0`.
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.2 z.1) (t₀, 0) :=
    hF.comp (t₀, 0) (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  have h₂ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    (eventually_eventually_mdifferentiableAt_mem_extChartAt_source (F := fun t s ↦ F s t)
      (z₀ := (t₀, 0)) hG one_ne_zero hsrc₀).mono fun t ht ↦ ht.self_of_nhds.1
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  have hΦsrc : ∀ {c : ℝ → M} {r : ℝ}, c r ∈ (extChartAt I w₀.proj).source →
      curveVelocityLift I c r ∈ Φ.source :=
    curveVelocityLift_mem_extChartAt_tangent_source w₀
  -- The velocity and the variation field, as points of `TM`, in the chart `Φ`.
  have hv := extChartAt_tangent_curveVelocityLift ht₁.1 w₀ ht₁.2
  have hV := extChartAt_tangent_curveVelocityLift (c := fun s ↦ F s t) ht₂ w₀ ht₁.2
  have hmem : Φ (curveVelocityLift I (F 0) t) ∈ Φ.target := Φ.map_source (hΦsrc ht₁.2)
  rw [hv] at hmem
  have hvel : curveVelocityLift I (F 0) t = Φ.symm (ψ (F 0 t), deriv (ψ ∘ F 0) t) :=
    (Φ.left_inv (hΦsrc ht₁.2)).symm.trans (congrArg Φ.symm hv)
  have hcv : curveVelocityLift I (fun s ↦ F s t) 0 =
      Φ.symm (ψ (F 0 t), deriv (ψ ∘ fun s ↦ F s t) 0) :=
    (Φ.left_inv (hΦsrc (c := fun s ↦ F s t) ht₁.2)).symm.trans (congrArg Φ.symm hV)
  have hvar : (variationField I F t : E) =
      (Φ.symm (ψ (F 0 t), deriv (ψ ∘ fun s ↦ F s t) 0)).snd := by
    rw [variationField_apply, ← curveVelocityLift_snd]
    exact congrArg (fun w : TangentBundle I M ↦ (w.snd : E)) hcv
  have key := legendreMap_snd_extChartAt_symm_apply (L t) w₀ hmem (deriv (ψ ∘ fun s ↦ F s t) 0)
  rw [linearLegendreMap_snd] at key
  rw [hvar, hvel]
  exact key

/-- Along a $`C^2` family {lean}`F` of curves, with {lean}`L` jointly $`C^2` at
$`(t_0, (F 0)'(t_0))`, the family read in the extended chart $`\psi` at {lean}`F 0 t₀` is $`C^2` at
$`(0, t_0)`, and the local Lagrangian $`\mathcal{l}(t, y) = L(t, \Phi^{-1} y)`, for the chart
$`\Phi` of $`TM` at {lean}`F 0 t₀`, is $`C^2` at the coordinates of $`(t_0, (F 0)'(t_0))`. -/
private theorem contDiffAt_extChartAt_family_and_localLagrangian {t₀ : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t₀))
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t₀, curveVelocityLift I (F 0) t₀)) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ extChartAt I (F 0 t₀) (F z.1 z.2)) (0, t₀) ∧
      ContDiffAt ℝ 2 (uncurry fun t (y : E × E) ↦
          L t ((extChartAt I.tangent (⟨F 0 t₀, 0⟩ : TangentBundle I M)).symm y))
        (t₀, (extChartAt I (F 0 t₀) (F 0 t₀), deriv (extChartAt I (F 0 t₀) ∘ F 0) t₀)) :=
  ⟨contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (mem_chart_source H _)).comp _ hF),
    contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt _
      ((hF.comp t₀ (contDiff_prodMk_right (0 : ℝ)).contMDiff.contMDiffAt).mdifferentiableAt
        two_ne_zero) (mem_extChartAt_source _) hL⟩

omit [I.Boundaryless] in
/-- Along a $`C^2` family {lean}`F` of curves, the derivative at $`s = 0` of the action density
$`L(t_0, (F s)'(t_0))`, read in the charts of {lean}`M` and $`TM` at {lean}`F 0 t₀`, is the
derivative of the local Lagrangian $`\mathcal{l}(t_0, \cdot)` along the first prolongation
$`(\eta(t_0), \eta'(t_0))` of the chart variation field
$`\eta(t) = \partial_s \psi(F(s, t))\big|_0`. -/
private theorem hasDerivAt_lagrangian_curveVelocityLift {t₀ : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t₀))
    (hℓ : DifferentiableAt ℝ
      (fun y ↦ L t₀ ((extChartAt I.tangent (⟨F 0 t₀, 0⟩ : TangentBundle I M)).symm y))
      (extChartAt I (F 0 t₀) (F 0 t₀), deriv (extChartAt I (F 0 t₀) ∘ F 0) t₀)) :
    HasDerivAt (fun s ↦ L t₀ (curveVelocityLift I (F s) t₀))
      (fderiv ℝ (fun y ↦ L t₀ ((extChartAt I.tangent (⟨F 0 t₀, 0⟩ : TangentBundle I M)).symm y))
        (extChartAt I (F 0 t₀) (F 0 t₀), deriv (extChartAt I (F 0 t₀) ∘ F 0) t₀)
        (deriv (fun s ↦ extChartAt I (F 0 t₀) (F s t₀)) 0,
          deriv (fun r ↦ deriv (fun s ↦ extChartAt I (F 0 t₀) (F s r)) 0) t₀)) 0 := by
  set w₀ : TangentBundle I M := ⟨F 0 t₀, 0⟩
  set Φ := extChartAt I.tangent w₀
  have hsrc₀ : F 0 t₀ ∈ (extChartAt I w₀.proj).source := mem_extChartAt_source (F 0 t₀)
  -- Near `s = 0`, the curves `F s` are differentiable at `t₀` and pass through the chart there.
  have hP : ∀ᶠ s in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) I (F s) t₀ ∧
      F s t₀ ∈ (extChartAt I w₀.proj).source :=
    (eventually_eventually_mdifferentiableAt_mem_extChartAt_source hF two_ne_zero hsrc₀).mono
      fun s hs ↦ hs.self_of_nhds
  refine (_root_.TauCeti.hasDerivAt_lagrangian_variation
    (Q := fun s t ↦ extChartAt I (F 0 t₀) (F s t)) (L := fun t y ↦ L t (Φ.symm y))
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (mem_chart_source H _)).comp _ hF))
    hℓ).congr_of_eventuallyEq (hP.mono fun s hs ↦ ?_)
  have hsrc : curveVelocityLift I (F s) t₀ ∈ Φ.source :=
    curveVelocityLift_mem_extChartAt_tangent_source w₀ hs.2
  -- Both sides are now `L t₀ (Φ.symm (ψ (F s t₀), (ψ ∘ F s)'(t₀)))`, with `ψ` the chart at
  -- `w₀.proj = F 0 t₀`.
  beta_reduce
  rw [← Φ.left_inv hsrc, extChartAt_tangent_curveVelocityLift hs.1 w₀ hs.2, Function.comp_def]

/-- *The boundary pairing is $`C^1`.* Along a $`C^2` family {lean}`F` of curves, the pairing
$`t \mapsto \operatorname{FL}_t((F(0))'(t))(V(t))` of the Legendre transform of the velocity of
{lean}`F 0` with the variation field is $`C^1` at every time {lean}`t₀` at which {lean}`L` is
jointly $`C^2` at $`(t_0, (F 0)'(t_0))`. -/
theorem contDiffAt_legendreMap_snd_variationField {t₀ : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t₀))
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t₀, curveVelocityLift I (F 0) t₀)) :
    ContDiffAt ℝ 1 (fun t ↦
      (legendreMap (L t) (curveVelocityLift I (F 0) t)).snd (variationField I F t)) t₀ := by
  obtain ⟨hQ, hℓ⟩ := contDiffAt_extChartAt_family_and_localLagrangian hF hL
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (legendreMap_snd_variationField_eventuallyEq (hF.of_le one_le_two))
  exact (_root_.TauCeti.contDiffAt_momentum
    (hQ.comp t₀ (contDiff_prodMk_right (0 : ℝ)).contDiffAt) hℓ).clm_apply
      (contDiffAt_deriv_slice_left (n := 1) hQ)

/-- *The pointwise first variation identity.* Along a $`C^2` family {lean}`F` of curves, at a time
{lean}`t₀` at which {lean}`L` is jointly $`C^2` at $`(t_0, (F 0)'(t_0))`, the pairing
$`g(t) = \operatorname{FL}_t((F(0))'(t))(V(t))` of the Legendre transform of the velocity of
{lean}`F 0` with the variation field has derivative

$`g'(t_0) = D(t_0) - \operatorname{EL}(t_0)(V(t_0))`,

where $`D(t_0)` is the derivative at $`s = 0` of the action density $`L(t_0, (F s)'(t_0))` and
$`\operatorname{EL}` is the Euler–Lagrange covector of {lean}`F 0`. -/
theorem hasDerivAt_legendreMap_snd_variationField {t₀ : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t₀))
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t₀, curveVelocityLift I (F 0) t₀)) :
    HasDerivAt
      (fun t ↦ (legendreMap (L t) (curveVelocityLift I (F 0) t)).snd (variationField I F t))
      (deriv (fun s ↦ L t₀ (curveVelocityLift I (F s) t₀)) 0 -
        eulerLagrangeCovector I L (F 0) t₀ (variationField I F t₀)) t₀ := by
  -- Read everything in the chart `ψ` of `M` and the chart `Φ` of `TM` at `F 0 t₀`.
  set ψ := extChartAt I (F 0 t₀)
  set Φ := extChartAt I.tangent (⟨F 0 t₀, 0⟩ : TangentBundle I M)
  set Q : ℝ → ℝ → E := fun s t ↦ ψ (F s t)
  set ℓ : ℝ → E × E → ℝ := fun t y ↦ L t (Φ.symm y)
  obtain ⟨hQ, hℓ⟩ : ContDiffAt ℝ 2 (uncurry Q) (0, t₀) ∧
      ContDiffAt ℝ 2 (uncurry ℓ) (t₀, (Q 0 t₀, deriv (Q 0) t₀)) :=
    contDiffAt_extChartAt_family_and_localLagrangian hF hL
  have hℓd : DifferentiableAt ℝ (ℓ t₀) (Q 0 t₀, deriv (Q 0) t₀) :=
    (hℓ.differentiableAt two_ne_zero).comp (Q 0 t₀, deriv (Q 0) t₀)
      ((differentiableAt_const t₀).prodMk differentiableAt_id)
  -- The momentum `p` of the chart curve and the chart variation field `η` are `C¹`.
  have hq : ContDiffAt ℝ 2 (Q 0) t₀ := hQ.comp t₀ (contDiff_prodMk_right (0 : ℝ)).contDiffAt
  have hp := _root_.TauCeti.contDiffAt_momentum hq hℓ
  have hη : ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ Q s r) 0) t₀ :=
    contDiffAt_deriv_slice_left (n := 1) hQ
  -- The variation field at `t₀` is the chart variation field there.
  have hV : (variationField I F t₀ : E) = deriv (fun s ↦ Q s t₀) 0 := by
    have hFs : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t₀) 0 :=
      (hF.comp 0 (contDiff_prodMk_left t₀).contMDiff.contMDiffAt).mdifferentiableAt two_ne_zero
    rw [variationField_apply]
    exact (hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hFs)).deriv.symm
  have hEL : eulerLagrangeCovector I L (F 0) t₀ (variationField I F t₀) =
      fderiv ℝ (fun y ↦ ℓ t₀ (y, deriv (Q 0) t₀)) (Q 0 t₀) (deriv (fun s ↦ Q s t₀) 0) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ ℓ r (Q 0 r, u)) (deriv (Q 0) r)) t₀
          (deriv (fun s ↦ Q s t₀) 0) := by
    -- The right side is the defining formula, written with the local abbreviations `Q` and `ℓ`.
    rw [eulerLagrangeCovector_apply, hV]
    rfl
  -- Near `t₀` the pairing is `p(t)(η(t))`, whose derivative is `p'(η) + p(η')`.
  refine ((hp.differentiableAt one_ne_zero).hasDerivAt.clm_apply
    (hη.differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq
      (legendreMap_snd_variationField_eventuallyEq (hF.of_le one_le_two)) |>.congr_deriv ?_
  have hD : deriv (fun s ↦ L t₀ (curveVelocityLift I (F s) t₀)) 0 =
      fderiv ℝ (ℓ t₀) (Q 0 t₀, deriv (Q 0) t₀)
        (deriv (fun s ↦ Q s t₀) 0, deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t₀) :=
    (hasDerivAt_lagrangian_curveVelocityLift hF hℓd).deriv
  rw [hD, hEL, fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hℓd]
  abel

/-! ### The first variation formula -/

/-- *The first variation formula on a manifold.* Let the uncurried family $`(s, t) \mapsto F s t` be
$`C^2` at every point of $`\{0\} \times [a, b]`, and let {lean}`L` be jointly $`C^2` at
$`(t, (F(0))'(t))` for every $`t \in [a, b]`. Then the pairing of the Euler–Lagrange covector of
$`\gamma = F 0` with the variation field $`V` is interval integrable, and the action of $`F(s)`
between {lean}`a` and {lean}`b` is differentiable at $`s = 0`, with derivative

$`\operatorname{FL}_b(\gamma'(b))(V(b)) - \operatorname{FL}_a(\gamma'(a))(V(a)) + \int_a^b \operatorname{EL}(t)(V(t))\, dt`,

where $`\operatorname{FL}_t` is the Legendre map of $`L(t)`. -/
theorem hasDerivAt_lagrangianAction_eulerLagrangeCovector {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hL : ∀ t ∈ uIcc a b, ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I (F 0) t)) :
    IntervalIntegrable (fun t ↦ eulerLagrangeCovector I L (F 0) t (variationField I F t))
        volume a b ∧
      HasDerivAt (fun s ↦ lagrangianAction I L (F s) a b)
        ((legendreMap (L b) (curveVelocityLift I (F 0) b)).snd (variationField I F b) -
          (legendreMap (L a) (curveVelocityLift I (F 0) a)).snd (variationField I F a) +
          ∫ t in a..b, eulerLagrangeCovector I L (F 0) t (variationField I F t)) 0 := by
  set g : ℝ → ℝ :=
    fun t ↦ (legendreMap (L t) (curveVelocityLift I (F 0) t)).snd (variationField I F t)
  set D : ℝ → ℝ := fun t ↦ deriv (fun s ↦ L t (curveVelocityLift I (F s) t)) 0
  obtain ⟨hDi, hder⟩ := hasDerivAt_lagrangianAction hF fun t ht ↦ (hL t ht).of_le one_le_two
  have hg : ∀ t ∈ uIcc a b, HasDerivAt g (D t -
      eulerLagrangeCovector I L (F 0) t (variationField I F t)) t := fun t ht ↦
    hasDerivAt_legendreMap_snd_variationField (hF t ht) (hL t ht)
  -- The derivative of `g` is continuous on `[a, b]`, since `g` is `C¹` near every point.
  have hgi : IntervalIntegrable (fun t ↦ D t -
      eulerLagrangeCovector I L (F 0) t (variationField I F t)) volume a b := by
    refine (ContinuousOn.intervalIntegrable fun t ht ↦ ?_).congr fun t ht ↦
      (hg t (uIoc_subset_uIcc ht)).deriv
    exact ((contDiffAt_legendreMap_snd_variationField (hF t ht) (hL t ht)).derivWithin (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hELi : IntervalIntegrable
      (fun t ↦ eulerLagrangeCovector I L (F 0) t (variationField I F t)) volume a b :=
    (hDi.sub hgi).congr fun t _ ↦ sub_sub_cancel _ _
  refine ⟨hELi, hder.congr_deriv ?_⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgi,
    ← intervalIntegral.integral_add hgi hELi]
  exact intervalIntegral.integral_congr fun t _ ↦ (sub_add_cancel _ _).symm

/-- *The first variation formula for a variation with fixed endpoints.* For a $`C^2` variation
{lean}`F` of $`\gamma = F 0` with fixed endpoints between {lean}`a` and {lean}`b`, along whose
velocity {lean}`L` is jointly $`C^2`, the derivative at $`s = 0` of the action of $`F(s)` is the
integral of the Euler–Lagrange covector of $`\gamma` against the variation field. -/
theorem IsFixedEndpointVariation.hasDerivAt_lagrangianAction_eulerLagrangeCovector {a b : ℝ}
    (hF : IsFixedEndpointVariation I 2 F a b)
    (hL : ∀ t ∈ uIcc a b, ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I (F 0) t)) :
    HasDerivAt (fun s ↦ lagrangianAction I L (F s) a b)
      (∫ t in a..b, eulerLagrangeCovector I L (F 0) t (variationField I F t)) 0 := by
  have h :=
    (_root_.TauCeti.Manifold.hasDerivAt_lagrangianAction_eulerLagrangeCovector hF.contMDiffAt hL).2
  have ha :
      (legendreMap (L a) (curveVelocityLift I (F 0) a)).snd (variationField I F a) = 0 := by
    rw [hF.variationField_left_eq_zero]
    exact map_zero _
  have hb :
      (legendreMap (L b) (curveVelocityLift I (F 0) b)).snd (variationField I F b) = 0 := by
    rw [hF.variationField_right_eq_zero]
    exact map_zero _
  rwa [ha, hb, sub_zero, zero_add] at h

/-! ### Hamilton's principle -/

/-- *Hamilton's principle with the Euler–Lagrange covector.* For $`2 \le n \le \infty`, let
{lean}`γ` be $`C^n` at every point of $`[a, b]` and let {lean}`L` be jointly $`C^2` at
$`(t, \gamma'(t))` for every $`t \in [a, b]`. Then {lean}`γ` is a stationary point of the action of
{lean}`L` among $`C^n` variations with fixed endpoints between {lean}`a` and {lean}`b` exactly when
its Euler–Lagrange covector vanishes at every time strictly between {lean}`a` and {lean}`b`. -/
theorem isActionStationary_iff_eulerLagrangeCovector_eq_zero {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsActionStationary I n L γ a b ↔ ∀ t ∈ uIoo a b, eulerLagrangeCovector I L γ t = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨hγ, fun {F} hF0 hF ↦ ?_⟩⟩
  · -- The Euler–Lagrange equations hold in the chart at `γ t`.
    have hEL := h.eulerLagrange_extChartAt hn hn' hL ht (⟨γ t, 0⟩ : TangentBundle I M)
      (mem_extChartAt_source (γ t))
    rw [eulerLagrangeCovector_def, hEL.deriv]
    exact sub_self _
  · subst hF0
    have hint : (∫ t in a..b, eulerLagrangeCovector I L (F 0) t (variationField I F t)) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [Measure.ae_ne volume (max a b)] with t hne ht
      have hto : t ∈ uIoo a b := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
      simp [h t hto]
    simpa [hint] using
      (hF.of_le hn).hasDerivAt_lagrangianAction_eulerLagrangeCovector hL

end Boundaryless

end TauCeti.Manifold
