/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The end charts near the centres of their ends

The end chart $`\varphi_q` ({forward_lean}`TauCeti.Floer.endChart q`) of the end $`q` of the pair of
pants $`S = \mathbb{C} \setminus \{0, 1\}` sends the height $`s` and the angle $`t` to the circle of
radius $`\|b_q\| \exp(-2\pi s)` about the centre $`c_q` of the end. As $`s \to \infty` the circles
shrink to $`c_q`, uniformly in the angle, and the derivative of $`\varphi_q`, which is
multiplication by $`-2\pi (\varphi_q - c_q)`, tends to $`0`. For the input ends $`0` and $`1` the
centre is the puncture itself.

This is what a map $`u` that extends across a puncture looks like along the end. Such maps arise
when a puncture is capped: in the capping families of the pair-of-pants product a negative PSS plane
is plumbed into an input end, the perturbation datum is smooth across the capped puncture, and the
solutions extend across it. The loops of $`u` along the end then converge to the constant loop at
$`u(c_q)`, and in $`C^1` through a chart at $`u(c_q)`: the loops
$`\Phi \circ u \circ \varphi_q(s, \cdot)` converge uniformly to the constant $`\Phi(u(c_q))` and the
derivatives of $`\Phi \circ u \circ \varphi_q` tend to $`0`. These are the hypotheses on the
asymptotic loops under which the energy of a pair of pants is computed at cap classes
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`
in the namespace
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.TwoForm")}`TauCeti.SmoothTwoForm.IsNondegenerate`).

## Main results

* {forward}`TauCeti.Floer.tendsto_endChart_atTop_prod_top`: $`\varphi_q(s, t) \to c_q` as
  $`s \to \infty`, uniformly in $`t`.
* {forward}`TauCeti.Floer.tendsto_fderiv_endChart_atTop_prod_top`: $`d\varphi_q(s, t) \to 0` as
  $`s \to \infty`.
* {forward}`TauCeti.Floer.tendsto_fderiv_comp_endChart_of_contDiffAt`: for a map $`f` that is $`C^1`
  at $`c_q`, $`d(f \circ \varphi_q)(s, t) \to 0` as $`s \to \infty`.
* {forward}`TauCeti.Floer.tendsto_comp_endChart_of_continuousAt`: for a map $`u` continuous at
  $`c_q`, the loops of $`u` along the end converge to the constant loop at $`u(c_q)`.
* {forward}`TauCeti.Floer.tendsto_endChart_inf_atBot_prod_top`: $`\varphi_{\infty}(s, t) \to \infty`
  as $`s \to -\infty`, uniformly in $`t`.
* {forward}`TauCeti.Floer.tendsto_comp_endChart_inf_of_tendsto_cocompact`: for a map $`u` tending to
  $`y` at $`\infty`, the loops of $`u` along the output end converge to the constant loop at $`y`.
* {forward}`TauCeti.Floer.tendsto_comp_endChart_of_continuousAt_family`,
  {forward}`TauCeti.Floer.tendsto_comp_endChart_inf_of_tendsto_cocompact_family`: the same for
  families of maps $`u \mu`, locally uniformly in $`\mu`, as along a path in a moduli space of maps
  of the sphere.
* {forward}`TauCeti.Floer.continuousOn_thricePuncturedSphereReal_of_ne_endCenter`,
  {forward}`TauCeti.Floer.continuousAt_endCenter_of_ne`: a map continuous on the cylinder
  $`\mathbb{C} \setminus \{c_r\}` is continuous on the pair of pants and at the center $`c_q` of the
  other input $`q`, so its loops along the end $`q` converge to a constant loop.
* {forward}`TauCeti.Floer.eventually_forall_mem_of_continuousAt_endCenter` and
  {forward}`TauCeti.Floer.eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_le`: for a map
  $`u` into a manifold, $`C^1` at $`c_q`, and a chart $`\Phi` at $`u(c_q)`, eventually the circles
  of the end are mapped into the source of $`\Phi`, and the loops of $`\Phi \circ u` along them are
  $`C^1`-close to the constant $`\Phi(u(c_q))`.
* {forward}`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le`: on a
  boundaryless manifold, a chart at $`u(c_q)` exists, and in it the loops of $`u` along the end
  converge in $`C^1` to the constant loop, in the form of the end hypotheses of the cap-class energy
  identity.

*The pole $`\infty`.* The output end is centred at the pole $`\infty`, a point of the sphere
$`\mathbb{C} \cup \{\infty\}` but not of the plane. Near it a map $`u` is read in the chart
$`y \mapsto y^{-1}`, as the map $`g = \operatorname{update}(u \circ \iota, 0, y)` with
{forward_lean}`ι = TauCeti.Complex.realChart (·⁻¹)`, given its value $`y` at the pole. The inversion
carries the end chart at $`0` onto the end chart at $`\infty` with both coordinates reversed
({forward}`TauCeti.Floer.realChart_inv_endChart_zero`), so the loops of $`u` along the output end
are the loops of $`g` along the end at $`0`, with the angle reversed
({forward}`TauCeti.Floer.update_realChart_inv_endChart_zero`), and the results above for the input
ends apply to $`g`.

* If $`g` is continuous at $`0`, then $`u` tends to $`y` at $`\infty`
  ({name}`TauCeti.Complex.tendsto_cocompact_of_continuousAt_update_realChart_inv`), so its loops
  along the output end converge to the constant loop at $`y`
  ({forward}`TauCeti.Floer.tendsto_comp_endChart_inf_of_tendsto_cocompact`).
* {forward}`TauCeti.Floer.eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_inf_le` and
  {forward}`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le_inf`: if $`g`
  is $`C^1` at $`0`, then in a chart at $`y` the loops of $`u` along the output end converge in
  $`C^1` to the constant loop, in the form of the output end hypotheses of the cap-class energy
  identity.
-/

public section

open Set Filter Function TauCeti.ThricePuncturedSphere
open scoped Topology Manifold

namespace TauCeti.Floer

/-- The end lift, read at the point $`(s, t)` of the plane, tends to the centre of its end as
$`s \to \infty`, uniformly in $`t`: it lies on the circle of radius $`\|b_q\| \exp(-2\pi s)` about
the centre. -/
private theorem tendsto_cylindricalEndLift_atTop_prod_top (q : Puncture) :
    Tendsto (fun z : ℝ × ℝ ↦ q.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
      (atTop ×ˢ ⊤) (𝓝 q.endCenter) := by
  have h : Tendsto (fun x : ℝ ↦ ‖q.endScale‖ * Real.exp (-(2 * Real.pi * x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)))).const_mul
        ‖q.endScale‖
  refine tendsto_iff_norm_sub_tendsto_zero.2 ((h.comp tendsto_fst).congr fun z ↦ ?_)
  rw [Puncture.norm_cylindricalEndLift_sub_endCenter, Complex.equivRealProdCLM_symm_apply_re,
    Puncture.endRadius_def, comp_apply]

/-- *The end chart converges to the centre of its end.* As the height $`s` tends to $`\infty`, the
end chart $`\varphi_q(s, t)` tends to the centre $`c_q` of the end, uniformly in the angle $`t`. -/
theorem tendsto_endChart_atTop_prod_top (q : Puncture) :
    Tendsto (endChart q) (atTop ×ˢ ⊤) (𝓝 (Complex.equivRealProdCLM q.endCenter)) :=
  ((Complex.equivRealProdCLM.continuous.tendsto _).comp
    (tendsto_cylindricalEndLift_atTop_prod_top q)).congr fun z ↦ (endChart_apply q z).symm

/-- *The derivative of the end chart tends to $`0`.* As the height $`s` tends to $`\infty`, the
derivative of the end chart at $`(s, t)`, which is multiplication by
$`-2\pi (\varphi_q(s, t) - c_q)`, tends to $`0`, uniformly in the angle $`t`. -/
theorem tendsto_fderiv_endChart_atTop_prod_top (q : Puncture) :
    Tendsto (fderiv ℝ (endChart q)) (atTop ×ˢ ⊤) (𝓝 0) := by
  -- The derivative of the end lift is `-2π` times the displacement from the centre.
  have hd : Tendsto (fun z : ℝ × ℝ ↦ deriv q.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
      (atTop ×ˢ ⊤) (𝓝 0) := by
    have h := (((tendsto_cylindricalEndLift_atTop_prod_top q).sub_const q.endCenter).const_mul
      (2 * (Real.pi : ℂ))).neg
    rw [sub_self, mul_zero, neg_zero] at h
    exact h.congr fun z ↦ (Puncture.deriv_cylindricalEndLift q _).symm
  -- In real coordinates the derivative of the end chart has norm at most a constant times it.
  set C := ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
    ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
  refine squeeze_zero_norm (a := fun z ↦ C * ‖deriv q.cylindricalEndLift
    (Complex.equivRealProdCLM.symm z)‖) (fun z ↦ ?_) (by simpa using (hd.norm.const_mul C))
  rw [(hasFDerivAt_endChart q z).fderiv]
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans_eq ?_
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
  ring

/-- *The derivative of a map $`C^1` at the centre of an end, read in the end chart, tends to $`0`.*
If {lean}`f` is $`C^1` at the centre $`c_q` of the end {lean}`q`, then the derivative of
$`f \circ \varphi_q` at $`(s, t)` tends to $`0` as $`s \to \infty`, uniformly in $`t`. -/
theorem tendsto_fderiv_comp_endChart_of_contDiffAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {q : Puncture} {f : ℝ × ℝ → V}
    (hf : ContDiffAt ℝ 1 f (Complex.equivRealProdCLM q.endCenter)) :
    Tendsto (fderiv ℝ (f ∘ endChart q)) (atTop ×ˢ ⊤) (𝓝 0) := by
  have hφ := tendsto_endChart_atTop_prod_top q
  -- Near the centre `f` is differentiable, so the chain rule applies along the end.
  have hdiff : ∀ᶠ z in atTop ×ˢ ⊤, fderiv ℝ (f ∘ endChart q) z =
      (fderiv ℝ f (endChart q z)).comp (fderiv ℝ (endChart q) z) := by
    filter_upwards [hφ.eventually (hf.eventually (by simp))] with z hz
    exact fderiv_comp z (hz.differentiableAt one_ne_zero)
      ((contDiff_endChart q 1).differentiable one_ne_zero z)
  have hf' : Tendsto (fun z ↦ ‖fderiv ℝ f (endChart q z)‖) (atTop ×ˢ ⊤)
      (𝓝 ‖fderiv ℝ f (Complex.equivRealProdCLM q.endCenter)‖) :=
    ((hf.continuousAt_fderiv one_ne_zero).tendsto.comp hφ).norm
  have hprod := hf'.mul (tendsto_fderiv_endChart_atTop_prod_top q).norm
  rw [norm_zero, mul_zero] at hprod
  refine squeeze_zero_norm' (a := fun z ↦ ‖fderiv ℝ f (endChart q z)‖ *
    ‖fderiv ℝ (endChart q) z‖) ?_ hprod
  filter_upwards [hdiff] with z hz
  rw [hz]
  exact ContinuousLinearMap.opNorm_comp_le _ _

section ContinuousOn

open Puncture

variable {X : Type*} [TopologicalSpace X] {q r : Puncture} {u : ℝ × ℝ → X}

/-- A map continuous on the cylinder $`\mathbb{C} \setminus \{c_r\}` is continuous on the pair of
pants $`S = \mathbb{C} \setminus \{0, 1\}`. -/
theorem continuousOn_thricePuncturedSphereReal_of_ne_endCenter
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ContinuousOn u thricePuncturedSphereReal :=
  hu.mono fun _ hz ↦ Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r

/-- A map continuous on the cylinder $`\mathbb{C} \setminus \{c_r\}`, for an input {lean}`r`, is
continuous at the center $`c_q` of the other input {lean}`q`. -/
theorem continuousAt_endCenter_of_ne (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ContinuousAt u (Complex.equivRealProdCLM q.endCenter) := by
  refine hu.continuousAt (IsOpen.mem_nhds
    (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const) fun h ↦ ?_)
  have h₁ := norm_endCenter_sub_endCenter hq hr hrq
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, sub_self, norm_zero] at h₁
  exact zero_ne_one h₁

end ContinuousOn

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Puncture} {u : ℝ × ℝ → M}

/-- *The circles of an end near its centre are mapped near the value at the centre.* If {lean}`u` is
continuous at the centre $`c_q` of the end {lean}`q`, then for every neighbourhood {lean}`U` of
$`u(c_q)`, all the circles of the end of large enough height are mapped into {lean}`U`. -/
theorem eventually_forall_mem_of_continuousAt_endCenter
    (hu : ContinuousAt u (Complex.equivRealProdCLM q.endCenter)) {U : Set M}
    (hU : U ∈ 𝓝 (u (Complex.equivRealProdCLM q.endCenter))) :
    ∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ U := by
  have h := (hu.tendsto.comp (tendsto_endChart_atTop_prod_top q)).eventually hU
  rw [← principal_univ, eventually_prod_principal_iff] at h
  exact h.mono fun s hs t ↦ hs t (mem_univ t)

/-- *The loops of a map continuous at the centre of an end converge to a constant loop.* If
{lean}`u` is continuous at the centre $`c_q` of the end {lean}`q`, then its loops along the circles
of the end converge to the constant loop at $`u(c_q)` as the height tends to $`\infty`. -/
theorem tendsto_comp_endChart_of_continuousAt
    (hu : ContinuousAt u (Complex.equivRealProdCLM q.endCenter)) (t : unitInterval) :
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (Path.refl (u (Complex.equivRealProdCLM q.endCenter)) t)) := by
  rw [Path.refl_apply]
  exact (hu.tendsto.comp (tendsto_endChart_atTop_prod_top q)).mono_left (prod_mono le_rfl le_top)

/-- *The loops of a continuous family of maps near the centre of an end converge to a constant
loop.* If maps $`u \mu`, for $`\mu` in a topological space {lean}`Λ`, are continuous jointly in
$`\mu` and the point at $`(\mu_0, c_q)`, then their loops along the circles of the end {lean}`q`
converge to the constant loop at $`u \mu_0 (c_q)` as the height tends to $`\infty` and $`\mu` tends
to {lean}`μ₀`. -/
theorem tendsto_comp_endChart_of_continuousAt_family {Λ X : Type*} [TopologicalSpace Λ]
    [TopologicalSpace X] {u : Λ → ℝ × ℝ → X} {μ₀ : Λ}
    (hu : ContinuousAt (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (μ₀, Complex.equivRealProdCLM q.endCenter)) (t : unitInterval) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart q z.2)) (𝓝 μ₀ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (Path.refl (u μ₀ (Complex.equivRealProdCLM q.endCenter)) t)) := by
  rw [Path.refl_apply]
  exact hu.tendsto.comp (tendsto_fst.prodMk_nhds
    (((tendsto_endChart_atTop_prod_top q).mono_left (prod_mono le_rfl le_top)).comp tendsto_snd))

open Puncture in
/-- *The output end chart tends to $`\infty`.* As the height $`s` tends to $`-\infty`, the output
end chart $`\varphi_{\infty}(s, t)` leaves every compact subset of the plane, uniformly in the angle
$`t`: it lies on the circle of radius $`2 \exp(-2\pi s)`. -/
theorem tendsto_endChart_inf_atBot_prod_top :
    Tendsto (endChart inf) (atBot ×ˢ ⊤) (cocompact (ℝ × ℝ)) := by
  -- The radius `2 exp (-2πs)` of the circle at the height `s` tends to `∞` as `s → -∞`.
  have hr : Tendsto (fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm (endChart inf z)‖)
      (atBot ×ˢ ⊤) atTop := by
    simp_rw [norm_equivRealProdCLM_symm_endChart_inf_eq_endRadius, endRadius_def]
    have hs : Tendsto (fun z : ℝ × ℝ ↦ -(2 * Real.pi * z.1)) (atBot ×ˢ ⊤) atTop :=
      (tendsto_neg_atBot_atTop.comp
        (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 2 * Real.pi))).comp tendsto_fst
    exact (Real.tendsto_exp_atTop.comp hs).const_mul_atTop (norm_pos_iff.2 inf.endScale_ne_zero)
  exact (Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
    ((tendsto_norm_atTop_iff_cobounded.1 hr).mono_right Metric.cobounded_le_cocompact)).congr
    fun z ↦ Complex.equivRealProdCLM.apply_symm_apply _

open Puncture in
/-- *The loops of a map tending to a point at $`\infty` along the output end converge to a constant
loop.* If {lean}`u` tends to {lean}`y` at $`\infty`, then its loops along the circles of the output
end converge to the constant loop at {lean}`y` as the height tends to $`-\infty`: the circles have
radius $`2 \exp(-2\pi s)`. -/
theorem tendsto_comp_endChart_inf_of_tendsto_cocompact {X : Type*} [TopologicalSpace X]
    {u : ℝ × ℝ → X} {y : X} (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) (t : unitInterval) :
    Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y t)) := by
  rw [Path.refl_apply]
  exact hy.comp (tendsto_endChart_inf_atBot_prod_top.mono_left (prod_mono le_rfl le_top))

open Puncture in
/-- *The loops of a family of maps tending to points at $`\infty` along the output end converge to a
constant loop.* If maps $`u \mu`, for $`\mu` in a topological space {lean}`Λ`, tend to {lean}`y` at
$`\infty` as $`\mu` tends to {lean}`μ₀`, then their loops along the circles of the output end
converge to the constant loop at {lean}`y` as the height tends to $`-\infty` and $`\mu` tends to
{lean}`μ₀`. -/
theorem tendsto_comp_endChart_inf_of_tendsto_cocompact_family {Λ X : Type*} [TopologicalSpace Λ]
    [TopologicalSpace X] {u : Λ → ℝ × ℝ → X} {μ₀ : Λ} {y : X}
    (hy : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (𝓝 μ₀ ×ˢ cocompact (ℝ × ℝ)) (𝓝 y))
    (t : unitInterval) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf z.2)) (𝓝 μ₀ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (Path.refl y t)) := by
  rw [Path.refl_apply]
  exact hy.comp (tendsto_fst.prodMk
    ((tendsto_endChart_inf_atBot_prod_top.mono_left (prod_mono le_rfl le_top)).comp tendsto_snd))

/-- *The loops of a map $`C^1` at the centre of an end converge in $`C^1` to a constant loop.* Let
{lean}`u` be a map into a manifold which is $`C^1` at the centre $`c_q` of the end {lean}`q`, and
{lean}`Φ` a chart of the manifold, a partial diffeomorphism onto a normed space, whose source
contains $`u(c_q)`. Then the loops $`\Phi \circ u \circ \varphi_q(s, \cdot)` of {lean}`u` along the
circles of the end converge uniformly to the constant $`\Phi(u(c_q))`, and the derivatives of
$`\Phi \circ u \circ \varphi_q` tend to $`0`, as $`s \to \infty`: for every $`\varepsilon > 0`,
eventually
$`\|\Phi(u(\varphi_q(s, t))) - \Phi(u(c_q))\| + \|d(\Phi \circ u \circ \varphi_q)(s, t)\| \le \varepsilon`
for all $`t`. -/
theorem eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_le {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM q.endCenter))
    (hΦ : u (Complex.equivRealProdCLM q.endCenter) ∈ Φ.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart q (s, t))) - Φ (u (Complex.equivRealProdCLM q.endCenter))‖ +
      ‖fderiv ℝ (Φ ∘ u ∘ endChart q) (s, t)‖ ≤ ε := by
  set c := Complex.equivRealProdCLM q.endCenter
  -- In the chart, `u` is a `C¹` map `f = Φ ∘ u` of the plane near `c`.
  have hf : ContDiffAt ℝ 1 (Φ ∘ u) c := contMDiffAt_iff_contDiffAt.1
    (((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hΦ)).of_le hn).comp c hu)
  have h₁ := ((hf.continuousAt.tendsto.comp (tendsto_endChart_atTop_prod_top q)).sub_const
    ((Φ ∘ u) c)).norm
  have h₂ := (tendsto_fderiv_comp_endChart_of_contDiffAt hf).norm
  rw [sub_self, norm_zero] at h₁
  rw [norm_zero] at h₂
  have h := (h₁.add h₂).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < ε by linarith))
  rw [← principal_univ, eventually_prod_principal_iff] at h
  exact h.mono fun s hs t ↦ (hs t (mem_univ t)).le

/-- *A chart in which the loops of a map $`C^1` at the centre of an end converge in $`C^1`.* Let
{lean}`u` be a map into a boundaryless manifold which is $`C^1` at the centre $`c_q` of the end
{lean}`q`. Then there is a chart $`\Phi`, a partial diffeomorphism onto {lean}`E`, containing
$`u(c_q)` in its source, such that eventually the circles of the end are mapped into its source, and
the loops $`\Phi \circ u \circ \varphi_q(s, \cdot)` converge in $`C^1` to the constant loop
$`\xi = \Phi(u(c_q))`, with the derivative $`d\xi = 0` written as $`\operatorname{deriv}(\xi)`, as
in the end hypotheses of the cap-class energy identity
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`
in the namespace
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.TwoForm")}`TauCeti.SmoothTwoForm.IsNondegenerate`).
-/
theorem exists_partialDiffeomorph_eventually_forall_mem_and_norm_le [I.Boundaryless]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM q.endCenter)) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ((⊤ : ℕ∞) : WithTop ℕ∞),
      u (Complex.equivRealProdCLM q.endCenter) ∈ Φ.source ∧
      (∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
        ‖Φ (u (endChart q (s, t))) - Φ (u (Complex.equivRealProdCLM q.endCenter))‖ +
          ‖fderiv ℝ (Φ ∘ u ∘ endChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (deriv (fun _ : ℝ ↦ Φ (u (Complex.equivRealProdCLM q.endCenter))) t)‖ ≤ ε := by
  have hΦ : u (Complex.equivRealProdCLM q.endCenter) ∈
      (extChartPartialDiffeomorph I ((⊤ : ℕ∞) : WithTop ℕ∞)
        (u (Complex.equivRealProdCLM q.endCenter))).source :=
    (mem_extChartPartialDiffeomorph_source _ _ _).2 BoundarylessManifold.isInteriorPoint
  refine ⟨_, hΦ, eventually_forall_mem_of_continuousAt_endCenter hu.continuousAt
    ((PartialDiffeomorph.open_source _).mem_nhds hΦ), fun ε hε ↦ ?_⟩
  simpa only [deriv_const, ContinuousLinearMap.smulRight_zero, sub_zero] using
    eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_le (by exact_mod_cast le_top) hu hΦ hε

/-! ### The pole $`\infty` -/

/-- *The inversion carries the end chart at $`0` to the end chart at $`\infty`.* The chart
$`y \mapsto y^{-1}` at the pole $`\infty` sends the end chart $`\varphi_0(z) = \exp(-2\pi z) / 2` of
the input end $`0` to the end chart $`\varphi_{\infty}(-z) = 2 \exp(2\pi z)` of the output end, read
with both coordinates reversed. -/
@[simp]
theorem realChart_inv_endChart_zero (z : ℝ × ℝ) :
    TauCeti.Complex.realChart (·⁻¹) (endChart .zero z) = endChart .inf (-z) := by
  rw [TauCeti.Complex.realChart_apply, endChart_apply, endChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, map_neg]
  congr 1
  simp only [Puncture.cylindricalEndLift_zero, Puncture.cylindricalEndLift_inf]
  rw [inv_div, div_eq_mul_inv, ← Complex.exp_neg]
  ring_nf

/-- *The output end read in the chart at $`\infty`.* For a map {lean}`u` of the plane, read in the
chart $`y \mapsto y^{-1}` at the pole $`\infty` and given the value {lean}`y` there, the end chart
at $`0` reads {lean}`u` along the output end with both coordinates reversed. -/
@[simp]
theorem update_realChart_inv_endChart_zero {X : Type*} (u : ℝ × ℝ → X) (y : X) (z : ℝ × ℝ) :
    update (fun w ↦ u (TauCeti.Complex.realChart (·⁻¹) w)) 0 y (endChart .zero z) =
      u (endChart .inf (-z)) := by
  rw [update_of_ne fun h ↦ equivRealProdCLM_symm_endChart_zero_ne_zero z (by rw [h, map_zero]),
    realChart_inv_endChart_zero]

/-- The map read in the chart $`y \mapsto y^{-1}` at the pole $`\infty` takes its given value
{lean}`y` at the centre of the end at $`0`. -/
theorem update_realChart_inv_apply_endCenter_zero {X : Type*} (u : ℝ × ℝ → X) (y : X) :
    update (fun w ↦ u (TauCeti.Complex.realChart (·⁻¹) w)) 0 y
      (Complex.equivRealProdCLM Puncture.zero.endCenter) = y := by
  rw [Puncture.endCenter_zero, map_zero, update_self]

open TauCeti.Complex in
/-- *The loops of a map $`C^1` at the pole $`\infty` converge in $`C^1` to a constant loop.* Let
{lean}`u` be a map of the plane into a manifold which, read in the chart $`y \mapsto y^{-1}` at the
pole $`\infty` and given the value {lean}`y` there, is $`C^1` at the pole, and {lean}`Φ` a chart of
the manifold whose source contains {lean}`y`. Then along the output end the loops
$`\Phi \circ u \circ \varphi_{\infty}(-s, \cdot)` converge uniformly to the constant $`\Phi(y)`, and
the derivatives of $`z \mapsto \Phi(u(\varphi_{\infty}(-z_1, z_2)))` tend to $`0`, as
$`s \to \infty`: for every $`\varepsilon > 0`, eventually
$`\|\Phi(u(\varphi_{\infty}(-s, t))) - \Phi(y)\| + \|d(\Phi \circ u \circ \varphi_{\infty} \circ (-\cdot, \cdot))(s, t)\| \le \varepsilon`
for all $`t`. -/
theorem eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_inf_le {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n} {y : M}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0)
    (hΦ : y ∈ Φ.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - Φ y‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t)‖ ≤ ε := by
  set g := update (fun w ↦ u (realChart (·⁻¹) w)) 0 y
  have hgy : g (Complex.equivRealProdCLM Puncture.zero.endCenter) = y :=
    update_realChart_inv_apply_endCenter_zero u y
  -- The output end of `u` is the end at `0` of `g`, read with the angle reversed by `e`.
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hF : (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) = (Φ ∘ g ∘ endChart .zero) ∘ e :=
    funext fun z ↦ by
      simp [e, g]
  have he : ‖(e : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [e, Prod.norm_def]
  filter_upwards [eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_le hn
    (by rwa [Puncture.endCenter_zero, map_zero]) (hgy ▸ hΦ) hε] with s hs t
  have hst := hs (-t)
  rw [hgy, show g (endChart .zero (s, -t)) = u (endChart .inf (-s, t)) by simp [g]] at hst
  rw [hF, ContinuousLinearEquiv.comp_right_fderiv]
  refine le_trans (add_le_add_right ?_ _) hst
  calc ‖(fderiv ℝ (Φ ∘ g ∘ endChart .zero) (e (s, t))).comp (e : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖
      ≤ ‖fderiv ℝ (Φ ∘ g ∘ endChart .zero) (e (s, t))‖ * ‖(e : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ (Φ ∘ g ∘ endChart .zero) (s, -t)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) he

open TauCeti.Complex in
/-- *A chart in which the loops of a map $`C^1` at the pole $`\infty` converge in $`C^1`.* Let
{lean}`u` be a map of the plane into a boundaryless manifold which, read in the chart
$`y \mapsto y^{-1}` at the pole $`\infty` and given the value {lean}`y` there, is $`C^1` at the
pole. Then there is a chart $`\Phi`, a partial diffeomorphism onto {lean}`E`, containing {lean}`y`
in its source, such that eventually the circles of the output end are mapped into its source, and
the loops $`\Phi \circ u \circ \varphi_{\infty}(-s, \cdot)` converge in $`C^1` to the constant loop
$`\xi = \Phi(y)`, with the derivative $`d\xi = 0` written as $`\operatorname{deriv}(\xi)`, as in the
output end hypotheses of the cap-class energy identity
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`
in the namespace
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.TwoForm")}`TauCeti.SmoothTwoForm.IsNondegenerate`).
-/
theorem exists_partialDiffeomorph_eventually_forall_mem_and_norm_le_inf [I.Boundaryless]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {y : M}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ((⊤ : ℕ∞) : WithTop ℕ∞), y ∈ Φ.source ∧
      (∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - Φ y‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (fun _ : ℝ ↦ Φ y) t)‖ ≤ ε := by
  set g := update (fun w ↦ u (realChart (·⁻¹) w)) 0 y
  have hgy : g (Complex.equivRealProdCLM Puncture.zero.endCenter) = y :=
    update_realChart_inv_apply_endCenter_zero u y
  have hΦ : y ∈ (extChartPartialDiffeomorph I ((⊤ : ℕ∞) : WithTop ℕ∞) y).source :=
    (mem_extChartPartialDiffeomorph_source _ _ _).2 BoundarylessManifold.isInteriorPoint
  refine ⟨_, hΦ, ?_, fun ε hε ↦ ?_⟩
  · -- The circles of the end at `0` of `g` are those of the output end of `u`, reversed.
    have hU : (extChartPartialDiffeomorph I ((⊤ : ℕ∞) : WithTop ℕ∞) y).source ∈
        𝓝 (g (Complex.equivRealProdCLM Puncture.zero.endCenter)) := by
      rw [hgy]
      exact (PartialDiffeomorph.open_source _).mem_nhds hΦ
    filter_upwards [eventually_forall_mem_of_continuousAt_endCenter
      (by rw [Puncture.endCenter_zero, map_zero]; exact hu.continuousAt) hU] with s hs t
    simpa [g] using hs (-t)
  · simpa only [deriv_const, ContinuousLinearMap.smulRight_zero, sub_zero] using
      eventually_forall_norm_sub_add_norm_fderiv_comp_endChart_inf_le (by exact_mod_cast le_top)
        hu hΦ hε

end TauCeti.Floer
