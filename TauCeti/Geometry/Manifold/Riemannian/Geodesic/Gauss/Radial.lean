/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import scripts.DocRoles

set_option doc.verso true

/-!
# Radial functions on a normal ball

Let $`p` be the centre of a normal ball of radius $`R`, and let $`\psi : \mathbb{R} \to \mathbb{R}`
be constant on $`(-\infty, \varepsilon]` and on $`[\delta, \infty)`, where $`0 < \varepsilon` and
$`\delta < R`. The radial function $`\psi (d(p, \cdot))` is locally constant off the closed annulus
$`\varepsilon \le d(p, \cdot) \le \delta`, and on that annulus the distance from $`p` is smooth with
unit gradient. Hence $`\psi (d(p, \cdot))` inherits the smoothness of $`\psi` on the whole manifold,
and its gradient has norm $`|\psi' (d(p, \cdot))|` everywhere.

## Main results

* {forward}`TauCeti.Manifold.IsNormalDomain.contMDiff_comp_dist_of_eqOn`: $`\psi (d(p, \cdot))` is
  $`C^n` if $`\psi` is.
* {forward}`TauCeti.Manifold.IsNormalDomain.norm_mgradient_comp_dist_of_eqOn`:
  $`|\operatorname{grad}(\psi \circ d(p, \cdot))| = |\psi' \circ d(p, \cdot)|` for differentiable
  $`\psi`.

## References

* Generalized from Giada Franz's logarithmic cutoff in ColdingMinicozziTheory at commit
  bd800bbeea7e. https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/bd800bbeea7e

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Chapter 6, for the
  distance from the centre of a normal ball.
-/

public noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

section RadialCases

variable {M : Type*} [PseudoMetricSpace M] {p : M} {ε δ R : ℝ}

private theorem radialCutoff_cases {ψ : ℝ → ℝ} {a b : ℝ}
    (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) (x : M) :
    (∃ c, (ψ ∘ (fun y ↦ dist p y)) =ᶠ[𝓝 x] (fun _ ↦ c) ∧
      deriv ψ (dist p x) = 0) ∨ (x ∈ Metric.ball p R ∧ x ≠ p) := by
  rcases lt_or_ge (dist p x) ε with hx | hx
  · have heq := hψε.eventuallyEq_of_mem (Iic_mem_nhds hx)
    exact Or.inl ⟨a, heq.comp_tendsto (continuous_const.dist continuous_id).continuousAt,
      heq.deriv_eq.trans (deriv_const _ _)⟩
  rcases lt_or_ge δ (dist p x) with hx' | hx'
  · have heq := hψδ.eventuallyEq_of_mem (Ici_mem_nhds hx')
    exact Or.inl ⟨b, heq.comp_tendsto (continuous_const.dist continuous_id).continuousAt,
      heq.deriv_eq.trans (deriv_const _ _)⟩
  refine Or.inr ⟨mem_ball'.2 (hx'.trans_lt hδR), ?_⟩
  rintro rfl
  rw [dist_self] at hx
  exact hε.not_ge hx

end RadialCases

variable {M : Type*} [MetricSpace M] {p : M} {ε δ R : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M] {U : Set (TangentSpace I p)}

/-- A $`C^n` radial profile constant below a positive inner radius and above an outer radius
strictly inside a normal ball gives a $`C^n` function on the whole manifold. -/
theorem IsNormalDomain.contMDiff_comp_dist_of_eqOn
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {n : ℕ∞} {ψ : ℝ → ℝ} {a b : ℝ} (hψ : ContDiff ℝ n ψ) (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) :
    ContMDiff I 𝓘(ℝ) n (ψ ∘ (fun x ↦ dist p x)) := by
  intro x
  rcases radialCutoff_cases (p := p) hε hδR hψε hψδ x with ⟨c, heq, -⟩ | ⟨hxR, hne⟩
  · exact contMDiffAt_const.congr_of_eventuallyEq heq
  · exact hψ.contMDiff.contMDiffAt.comp x
      ((h.contMDiffAt_dist hU hxR hne).of_le (WithTop.coe_le_coe.2 le_top))

/-- For a differentiable profile constant on the inner and outer regions of a normal ball, the
gradient norm of its radial composition at any point is the absolute value of the profile
derivative. -/
theorem IsNormalDomain.norm_mgradient_comp_dist_of_eqOn
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {ψ : ℝ → ℝ} {a b : ℝ} (hψ : Differentiable ℝ ψ) (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) (x : M) :
    ‖mgradient I (ψ ∘ (fun y ↦ dist p y)) x‖ = |deriv ψ (dist p x)| := by
  rcases radialCutoff_cases (p := p) hε hδR hψε hψδ x with ⟨c, heq, hd⟩ | ⟨hxR, hne⟩
  · simp only [heq.mgradient_eq, mgradient_const, Pi.zero_apply, norm_zero, hd, abs_zero]
  · rw [mgradient_comp_deriv (hψ _)
      ((h.contMDiffAt_dist hU hxR hne).mdifferentiableAt (by simp)),
      norm_smul, h.norm_mgradient_dist hU hxR hne, mul_one, Real.norm_eq_abs]

end TauCeti.Manifold
