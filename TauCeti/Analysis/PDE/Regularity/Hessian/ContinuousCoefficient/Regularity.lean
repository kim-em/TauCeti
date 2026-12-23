/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.Regularity.Hessian.Freezing
public import TauCeti.Analysis.PDE.Regularity.Hessian.IntegrabilityGain
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior $`W^{2,q}` regularity for continuous principal coefficients

Let $`E` be a finite-dimensional real inner product space, $`\Omega \subseteq E` open and
$`1 < p, q < \infty`. Let $`a` be a field of endomorphisms of $`E`, continuous on $`\Omega` and
elliptic at each point of $`\Omega`: $`\lambda_x \|\xi\|^2 \le \langle a(x) \xi, \xi \rangle` for
some $`\lambda_x > 0`. This file proves the interior part of Gilbarg–Trudinger, Lemma 9.16: a strong
solution $`u \in W^{2,p}(\Omega)` of

$`\operatorname{tr}(a D^2u) = f`

with $`f`, $`u` and the weak gradient $`\nabla u` in $`L^q(\Omega)` lies in $`W^{2,q}` near every
point of $`\Omega`
({forward}`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`). The
exponents $`p` and $`q` are unrelated: the statement improves integrability when $`q > p` and is a
localization statement when $`q < p`.

Lower-order terms are covered: if $`u` solves
$`\operatorname{tr}(a D^2u) + \langle b, \nabla u \rangle + c u = f` with bounded measurable $`b`
and $`c`, then $`\operatorname{tr}(a D^2u) = f - \langle b, \nabla u \rangle - c u`, and the right
side lies in $`L^q(\Omega)` because $`u` and $`\nabla u` do.

## The argument

Fix $`x_0 \in \Omega`, freeze the coefficient at $`A = a(x_0)` with ellipticity constant $`\lambda`,
and let $`\delta` be the constant of the whole-space integrability gain for a frozen elliptic
operator ({name}`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`).
By continuity there is $`\rho > 0` with
$`K = \operatorname{closedBall}(x_0, 2\rho) \subseteq \Omega` and $`\|a(x) - A\| \le \delta \lambda`
on $`K`. Let $`\zeta` be a smooth cutoff equal to $`1` on $`\operatorname{closedBall}(x_0, \rho)`
and supported in $`B(x_0, 2\rho)`. The product $`\zeta u`, extended by zero, is an element $`w` of
$`W^{2,p}(E)` with weak Hessian $`\zeta D^2u + T` on $`K` and $`0` off $`K`, where
$`T = \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta` is the Leibniz
remainder ({name}`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`). So $`w` solves

$`\operatorname{tr}(\tilde{a} D^2w) = 1_K (\zeta f + \operatorname{tr}(a T))`,

where {forward_lean}`ã = a` on $`K` and {forward_lean}`ã = A` off $`K`, so that
$`\|\tilde{a} - A\| \le \delta \lambda` everywhere. The right side lies in $`L^q(E)` since $`a` is
bounded on $`K` and $`u, \nabla u \in L^q(\Omega)`, and so does the value $`\zeta u` of $`w`. The
whole-space theorem places $`w` in $`W^{2,q}(E)`, and on $`B(x_0, \rho)`, where $`\zeta = 1`, $`w`
is $`u`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 9.16, and the proof of Theorem 9.11 (freezing the coefficients and localizing by a
  cutoff).
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {Omega : Opens E}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- By continuity, a coefficient continuous on $`\Omega` stays within {lean}`ε` of its value at
{lean}`x₀` on a closed ball $`\operatorname{closedBall}(x_0, 2\rho) \subseteq \Omega`. -/
private theorem exists_closedBall_subset_and_norm_sub_le {a : E → E →L[ℝ] E}
    (ha : ContinuousOn a Omega) {x₀ : E} (hx₀ : x₀ ∈ Omega) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, closedBall x₀ (2 * ρ) ⊆ Omega ∧
      ∀ x ∈ closedBall x₀ (2 * ρ), ‖a x - a x₀‖ ≤ ε := by
  obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨θ, hθ, hθa⟩ :=
    Metric.continuousAt_iff.1 (ha.continuousAt (Omega.isOpen.mem_nhds hx₀)) ε hε
  have hm : 0 < min η θ := lt_min hη hθ
  have hlt : ∀ x ∈ closedBall x₀ (2 * (min η θ / 3)), dist x x₀ < min η θ := fun x hx ↦ by
    rw [mem_closedBall] at hx
    linarith
  refine ⟨min η θ / 3, by positivity, fun x hx ↦ hηΩ ?_, fun x hx ↦ ?_⟩
  · exact mem_ball.2 ((hlt x hx).trans_le (min_le_left _ _))
  · rw [← dist_eq_norm]
    exact (hθa ((hlt x hx).trans_le (min_le_right _ _))).le

/-- *Interior $`W^{2,q}` regularity for continuous principal coefficients* (Gilbarg–Trudinger, Lemma
9.16). Let $`1 < p, q < \infty`, let $`\Omega \subseteq E` be open, and let {lean}`a` be a field of
endomorphisms of {lean}`E`, continuous on $`\Omega`, with
$`\lambda_x \|\xi\|^2 \le \langle a(x) \xi, \xi \rangle` for some $`\lambda_x > 0` at each
$`x \in \Omega`. Let $`u \in W^{2,p}(\Omega)` solve $`\operatorname{tr}(a D^2u) = f` almost
everywhere on $`\Omega`, where {lean}`f`, the value of {lean}`u` and its weak gradient $`\nabla u` =
{lean}`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` lie in $`L^q(\Omega)`. Then
every $`x_0 \in \Omega` has a ball $`B(x_0, \rho) \subseteq \Omega` on which {lean}`u` lies in
$`W^{2,q}`: some $`v \in W^{2,q}(B(x_0, \rho))` has the value and the weak Hessian of {lean}`u`
there.

No relation between {lean}`p` and {lean}`q` is assumed, and {lean}`a` need not be symmetric.
Lower-order terms $`\langle b, \nabla u \rangle + c u` with bounded measurable $`b` and $`c` are
covered by moving them into {lean}`f`, which keeps {lean}`f` in $`L^q(\Omega)` because {lean}`u` and
$`\nabla u` lie there.
-/
theorem exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) {a : E → E →L[ℝ] E}
    (ha : ContinuousOn a Omega) (hell : ∀ x ∈ Omega, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure E) Omega p 2) {f : E → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set E)))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set E)))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set E)))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 u x)) = f x)
    {x₀ : E} (hx₀ : x₀ ∈ Omega) :
    ∃ ρ > 0, ball x₀ ρ ⊆ Omega ∧
      ∃ v : Wkp (volume : Measure E) ⟨ball x₀ ρ, isOpen_ball⟩ q 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : E → IteratedGradient E 1) =ᵐ[volume.restrict (ball x₀ ρ)]
          Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hgain⟩ :=
    exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le (E := E) hp hp_top hq
      hq_top
  obtain ⟨lam, hlam, hA⟩ := hell x₀ hx₀
  obtain ⟨ρ, hρ, hKΩ, hosc⟩ := exists_closedBall_subset_and_norm_sub_le ha hx₀ (mul_pos hδ hlam)
  set K := closedBall x₀ (2 * ρ)
  have hKm : MeasurableSet K := isClosed_closedBall.measurableSet
  have hBK : ball x₀ ρ ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : ρ ≤ 2 * ρ))
  -- A cutoff `ζ`, equal to `1` on `closedBall x₀ ρ` and supported in `B(x₀, 2ρ)`.
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ :=
    (isCompact_closedBall x₀ ρ).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : ρ < 2 * ρ))
  have hzetaTop : MemLp zeta ∞ volume := hzeta.continuous.memLp_top_of_hasCompactSupport hcpt _
  obtain ⟨w, hwv, hwD, hR⟩ := Wkp.exists_value_ae_eq_indicator_mul hp_top hKΩ hzeta hcpt
    (hts.trans ball_subset_closedBall) u
  -- The whole-space integrability gain for `w = ζ u` and the coefficient `A + 1_K (a - A)`.
  obtain ⟨hb, hbδ⟩ := aestronglyMeasurable_add_indicator_sub_and_norm_sub_le (μ := volume) hKm
    ((ha.mono hKΩ).aestronglyMeasurable hKm) (mul_pos hδ hlam).le hosc
  obtain ⟨v₀, hv₀, -⟩ := hgain (a x₀) lam hlam hA _ hb (ae_of_all _ hbδ) w _
    (inter_eq_right.2 hKΩ ▸ memLp_indicator_mul_add_traceCLM_comp_leibnizRemainder
      (isCompact_closedBall x₀ (2 * ρ)) hzeta hzetaTop
      (ha.aestronglyMeasurable Omega.isOpen.measurableSet) (Λ := ‖a x₀‖ + δ * lam) (fun x hx ↦
        (norm_le_norm_add_norm_sub' (a x) (a x₀)).trans (by linarith [hosc x hx.2])) u hf huq hgq
      hR)
    (((memLp_indicator_iff_restrict hKm.nullMeasurableSet).2
      ((hzetaTop.restrict K).fun_mul (huq.mono_measure (Measure.restrict_mono hKΩ le_rfl)))).ae_eq
        hwv.symm)
    ((inter_eq_right.2 hKΩ ▸ ae_traceCLM_comp_eq_indicator_of_eqOn
      (hts.trans ball_subset_closedBall) (fun x hx ↦ by rw [indicator_of_mem hx.2, add_sub_cancel])
      ((ae_restrict_iff' Omega.isOpen.measurableSet).1
        (htr.mono fun x hx ↦ (traceCLM_apply _).trans hx)) hwD).mono
      fun x hx ↦ (traceCLM_apply _).symm.trans hx)
  -- On `B(x₀, ρ)`, where `ζ = 1`, the value of `w` is that of `u`.
  have hBΩ : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens E) ≤ Omega := fun x hx ↦ hKΩ (hBK hx)
  have hval : (Wkp.value 2 v₀ : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae (hv₀.trans hwv), ae_restrict_mem measurableSet_ball]
      with x h hx
    rw [h, indicator_of_mem (hBK hx), interior_subset (hone (ball_subset_closedBall hx)), one_mul]
  exact ⟨ρ, hρ, hBK.trans hKΩ, Wkp.restrictL le_top 2 v₀,
    (Wkp.value_restrictL_ae le_top 2 v₀).trans hval,
    Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq le_top hBΩ 1 hval⟩

end TauCeti
