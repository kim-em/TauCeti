/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.StripAction
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a Floer strip between its asymptotic paths

Let $`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold $`M`, and
let $`i_0 : N_0 \to M` and $`i_1 : N_1 \to M` be maps with $`i_0^* \alpha = d f_0` and
$`i_1^* \alpha = d f_1`, for instance exact Lagrangian maps with primitives $`f_0` and $`f_1`. A
path $`\gamma` from $`L_0 = i_0(N_0)` to $`L_1 = i_1(N_1)` has the action

$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt + f_1(y_1) - f_0(y_0)`

of {name}`TauCeti.lagrangianPathAction`, where $`\gamma(0) = i_0(y_0)` and $`\gamma(1) = i_1(y_1)`.
For a Floer strip $`u : \mathbb{R} \times [0, 1] \to M`, solving
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` with $`u(s, 0) = i_0(c_0(s))` and
$`u(s, 1) = i_1(c_1(s))`, {module}`TauCeti.Geometry.Symplectic.Floer.StripAction` writes the energy
as the difference of the limits of the actions of the paths $`u(s, \cdot)` at the two ends, assuming
these limits exist. The strips counted by the Floer differential converge at their ends to
Hamiltonian chords. This file computes the limits of the actions from that convergence, which gives
the energy identity in terms of the chords themselves.

* *Convergence of the actions.* If the paths $`u(s, \cdot)` converge in $`C^1` to a path $`x`, in
  the sense that the point $`u(s, t)` with the velocity $`\partial_t u(s, t)` tends to $`x(t_0)`
  with the velocity $`x'(t_0)` in the tangent bundle as $`s` tends along a filter and $`t` tends to
  $`t_0` within $`[0, 1]`, and the lifts $`c_0(s)` and $`c_1(s)` of their endpoints converge to
  points $`y_0` and $`y_1`, then the actions $`A_H(u(s, \cdot))` tend to $`A_H(x)` computed with the
  lifts $`y_0` and $`y_1` ({forward}`TauCeti.tendsto_lagrangianPathAction`). The lifts are part of
  the data, as in {name}`TauCeti.lagrangianPathAction`, so that immersed Lagrangians are allowed.
* *The energy identity.* So a Floer strip whose paths converge in $`C^1` to $`x_0` as
  $`s \to -\infty` and to $`x_1` as $`s \to \infty` has energy $`E(u) = A_H(x_0) - A_H(x_1)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub`,
  in the namespace {name}`TauCeti.SmoothTwoForm` as are the results below), and
  $`A_H(x_1) \le A_H(x_0)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_tendsto)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_tendsto`).
  For a continuation strip, whose Hamiltonians $`H(s, \cdot)` are $`H_0` for $`s \le a` and $`H_1`
  for $`s \ge b`, the energy is
  $`A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s H)(s, t, u(s, t))`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral`),
  and $`A_{H_1}(x_1)` is at most $`A_{H_0}(x_0)` minus the same integral
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto`).
  Outside $`[a, b]` the Hamiltonians do not depend on $`s`, so $`\partial_s H` vanishes there. For a
  homotopy monotone in $`s` the integral is nonnegative and $`A_{H_1}(x_1) \le A_{H_0}(x_0)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_monotone)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_monotone`):
  continuation strips along monotone homotopies preserve the action filtration.
* *Strict decrease.* The energy of a Floer strip vanishes exactly when the strip is stationary,
  $`u(s, t) = u(0, t)`. So $`A_H(x_0) \le A_H(x_1)` holds exactly when $`u` is stationary
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_iff)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_iff`),
  and in a Hausdorff manifold a Floer strip whose asymptotic paths differ strictly decreases the
  action: $`A_H(x_1) < A_H(x_0)`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_lt_lagrangianPathAction)}`IsNondegenerate.lagrangianPathAction_lt_lagrangianPathAction`).

These are the counterparts, for strips between exact Lagrangians, of the energy identities and
action estimates of {module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact` and
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Exact` for Floer and continuation
cylinders.

## Main results

* {forward}`TauCeti.tendsto_lagrangianPathAction`: the actions of paths converging in $`C^1`, with
  converging lifts of their endpoints, converge to the action of the limit path.

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral)}`lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto)}`lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto`:
  the energy identity and the action estimate of a continuation strip between its asymptotic paths.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_monotone)}`lagrangianPathAction_le_lagrangianPathAction_of_monotone`:
  continuation strips along monotone homotopies do not increase the action.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub)}`lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_tendsto)}`lagrangianPathAction_le_lagrangianPathAction_of_tendsto`:
  the energy identity and the action estimate of a Floer strip between its asymptotic paths.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_iff)}`lagrangianPathAction_le_lagrangianPathAction_iff`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_lt_lagrangianPathAction)}`lagrangianPathAction_lt_lagrangianPathAction`:
  the action of the asymptotic paths of a Floer strip decreases strictly unless the strip is
  stationary.

## References

* D. Auroux, _A beginner's introduction to Fukaya categories_, arXiv:1301.7056, §1.2 (the energy
  of a strip between two chords is the difference of their actions).
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 8 (action and energy for exact Lagrangian Floer theory).
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology Interval

namespace TauCeti

section Convergence

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {N₀ N₁ : Type*} [TopologicalSpace N₀] [TopologicalSpace N₁]
  {α : RoughForm I M ℝ 1} {f₀ : N₀ → ℝ} {f₁ : N₁ → ℝ} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}
  {c₀ : ℝ → N₀} {c₁ : ℝ → N₁}

/-- *The actions of paths converging in $`C^1`.* Let {lean}`α` be a continuous $`1`-form, {lean}`f₀`
and {lean}`f₁` continuous primitives along the two Lagrangians, {lean}`H` a continuous
time-dependent Hamiltonian and {lean}`u` a map whose paths $`u(s, \cdot)` are eventually $`C^1`
along {lean}`l`. If these paths converge in $`C^1` to a path {lean}`x` as $`s` tends along
{lean}`l`, in the sense that, for every $`t_0 \in [0, 1]`, the point $`u(s, t)` with the velocity
$`\partial_t u(s, t)` tends to $`x(t_0)` with the velocity $`x'(t_0)` in the tangent bundle as $`s`
tends along {lean}`l` and $`t` tends to $`t_0` within $`[0, 1]`, and the lifts $`c_0(s)` and
$`c_1(s)` of the endpoints tend to {lean}`y₀` and {lean}`y₁`, then the actions $`A_H(u(s, \cdot))`
tend to $`A_H(x)`, computed with the lifts {lean}`y₀` and {lean}`y₁`. -/
theorem tendsto_lagrangianPathAction (hα : IsSmoothForm I 0 α) (hf₀ : Continuous f₀)
    (hf₁ : Continuous f₁) (hH : Continuous (uncurry H)) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hu : ∀ᶠ s in l, ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t)) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    {y₀ : N₀} {y₁ : N₁} (hc₀ : Tendsto c₀ l (𝓝 y₀)) (hc₁ : Tendsto c₁ l (𝓝 y₁)) :
    Tendsto (fun s ↦ lagrangianPathAction α f₀ f₁ H (fun t ↦ u (s, t)) (c₀ s) (c₁ s)) l
      (𝓝 (lagrangianPathAction α f₀ f₁ H x y₀ y₁)) := by
  simp only [lagrangianPathAction_def]
  exact ((tendsto_neg_pathIntegral_sub_integral hα hH hu hlim).add
    ((hf₁.tendsto y₁).comp hc₁)).sub ((hf₀.tendsto y₀).comp hc₀)

end Convergence

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {u : ℝ × ℝ → M}
  {i₀ : N₀ → M} {f₀ : N₀ → ℝ} {c₀ : ℝ → N₀} {i₁ : N₁ → M} {f₁ : N₁ → ℝ} {c₁ : ℝ → N₁}
  {x₀ x₁ : ℝ → M} {p₀ q₀ : N₀} {p₁ q₁ : N₁}

omit [FiniteDimensional ℝ E] in
/-- The actions $`A_{H(s, \cdot)}(u(s, \cdot))` of the paths of a $`C^2` map converge to
$`A_{H'}(x)` along a filter {lean}`l` on which $`H(s, \cdot) = H'` eventually, when the paths
converge in $`C^1` to {lean}`x` and the lifts of their endpoints converge. -/
private theorem tendsto_lagrangianPathAction_of_eventually_eq (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    {H' : ℝ → M → ℝ} {c : ℝ} (hc : ∀ t, H (c, t) = H' t) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hH' : ∀ᶠ s in l, ∀ t, H (s, t) = H' t) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩))
    {y₀ : N₀} {y₁ : N₁} (hc₀ : Tendsto c₀ l (𝓝 y₀)) (hc₁ : Tendsto c₁ l (𝓝 y₁)) :
    Tendsto (fun s ↦ lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (s, t)) (fun t ↦ u (s, t)) (c₀ s)
      (c₁ s)) l (𝓝 (lagrangianPathAction α.val f₀ f₁ H' x y₀ y₁)) := by
  -- The limit Hamiltonian `H' = H(c, ·)` is continuous.
  have hcont : Continuous (uncurry H') := by
    have : uncurry H' = fun p : ℝ × M ↦ uncurry H ((c, p.1), p.2) := by
      ext ⟨t, y⟩
      simp [hc]
    rw [this]
    exact hH.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  refine (tendsto_lagrangianPathAction (α.isSmoothForm.of_le (by simp)) hf₀.continuous
    hf₁.continuous hcont
    (.of_forall fun _ ↦ (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff)
    hlim hc₀ hc₁).congr' ?_
  filter_upwards [hH'] with s hs
  simp [hs]

/-- *The energy identity of a continuation strip.* Let $`\omega = d\alpha` be a nondegenerate exact
two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` family of Hamiltonians $`H(s, t, x)`
with $`H(s, \cdot) = H_0` for $`s \le a` and $`H(s, \cdot) = H_1` for $`s \ge b`, and {lean}`u` a
$`C^2` map whose sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)` are $`i_0 \circ c_0` and
$`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and {lean}`c₁`, where $`i_0^* \alpha = d f_0` and
$`i_1^* \alpha = d f_1`. Suppose that {lean}`u` solves the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for almost
complex structures $`J_z` tamed by {lean}`ω`, and that its paths $`u(s, \cdot)` converge in $`C^1`
to {lean}`x₀` as $`s \to -\infty` and to {lean}`x₁` as $`s \to \infty`, with the lifts of their
endpoints converging to {lean}`p₀`, {lean}`p₁` and to {lean}`q₀`, {lean}`q₁`. Then the energy of
{lean}`u` is

$`E(u) = A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s H)(s, t, u(s, t))`,

the actions being computed with these lifts. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hH₀ : ∀ s ≤ a, ∀ t, H (s, t) = H₀ t) (hH₁ : ∀ s ≥ b, ∀ t, H (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ -
        lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) := by
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hH₀ hH₁ u]
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral hα hH hu
    hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer
    (Floer.integrableOn_univ_prod_fderiv hH (hu.of_le one_le_two) hH₀ hH₁)
    (tendsto_lagrangianPathAction_of_eventually_eq hf₀ hf₁ hH hu
      (hH₀ a le_rfl) (eventually_le_atBot a |>.mono hH₀) hlim₀ hp₀ hp₁)
    (tendsto_lagrangianPathAction_of_eventually_eq hf₀ hf₁ hH hu
      (hH₁ b le_rfl) (eventually_ge_atTop b |>.mono hH₁) hlim₁ hq₀ hq₁)

/-- *The action estimate along a continuation strip between its asymptotic paths.* Under the
hypotheses of
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral`, the
action $`A_{H_1}(x_1)` of the asymptotic path at $`s = \infty` is at most the action $`A_{H_0}(x_0)`
of the asymptotic path at $`s = -\infty` minus the integral of $`\partial_s H` along {lean}`u` over
$`[a, b] \times [0, 1]`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hH₀ : ∀ s ≤ a, ∀ t, H (s, t) = H₀ t) (hH₁ : ∀ s ≥ b, ∀ t, H (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤ lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ -
      ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal := by
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hH₀ hH₁ u]
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsub (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  -- On each rectangle `[-n, n] × [0, 1]` the action estimate holds; pass to the limit.
  refine le_of_tendsto_of_tendsto'
    ((tendsto_lagrangianPathAction_of_eventually_eq hf₀ hf₁ hH hu
      (hH₁ b le_rfl) (eventually_ge_atTop b |>.mono hH₁) hlim₁ hq₀ hq₁).comp hn)
    (((tendsto_lagrangianPathAction_of_eventually_eq hf₀ hf₁ hH hu
      (hH₀ a le_rfl) (eventually_le_atBot a |>.mono hH₀) hlim₀ hp₀ hp₁).comp
        (tendsto_neg_atTop_atBot.comp hn)).sub
      (tendsto_setIntegral_Icc_neg_prod measurableSet_Icc
        (Floer.integrableOn_univ_prod_fderiv hH (hu.of_le one_le_two) hH₀ hH₁))) fun n ↦ ?_
  exact hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral hα hH hu hi₀ hf₀ hL₀ hc₀ hi₁
    hf₁ hL₁ hc₁ (neg_le_self n.cast_nonneg) (fun s _ ↦ hu₀ s) (fun s _ ↦ hu₁ s) J
    (fun z hz ↦ hJ z (hsub n hz)) fun z hz ↦ hfloer z (hsub n hz)

/-- *Monotone homotopies do not increase the action of the asymptotic paths.* Under the hypotheses
of {name}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto`, if
every $`s \mapsto H_{(s, t)}(x)` is monotone, then $`A_{H_1}(x_1) \le A_{H_0}(x_0)`. So continuation
strips along monotone homotopies preserve the action filtration. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_monotone
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hmono : ∀ t x, Monotone fun s ↦ H (s, t) x) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hH₀ : ∀ s ≤ a, ∀ t, H (s, t) = H₀ t) (hH₁ : ∀ s ≥ b, ∀ t, H (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ := by
  have h := hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto hα hH hH₀ hH₁
    hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁
  -- Along a monotone homotopy `∂_s H ≥ 0`, so the curvature term is nonpositive.
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hH (hu.of_le one_le_two)
    integrableOn_zero fun z _ ↦ neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- *The energy identity of a Floer strip.* Let $`\omega = d\alpha` be a nondegenerate exact
two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent Hamiltonian, and
{lean}`u` a $`C^2` map whose sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)` are
$`i_0 \circ c_0` and $`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and {lean}`c₁`, where
$`i_0^* \alpha = d f_0` and $`i_1^* \alpha = d f_1`. Suppose that {lean}`u` solves the Floer
equation $`\partial_s u + J_z (\partial_t u - X_{H_t}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for
almost complex structures $`J_z` tamed by {lean}`ω`, and that its paths $`u(s, \cdot)` converge in
$`C^1` to {lean}`x₀` as $`s \to -\infty` and to {lean}`x₁` as $`s \to \infty`, with the lifts of
their endpoints converging to {lean}`p₀`, {lean}`p₁` and to {lean}`q₀`, {lean}`q₁`. Then the energy
of {lean}`u` is the drop of the action, $`E(u) = A_H(x_0) - A_H(x_1)`, the actions being computed
with these lifts. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (lagrangianPathAction α.val f₀ f₁ H x₀ p₀ p₁ -
        lagrangianPathAction α.val f₀ f₁ H x₁ q₀ q₁) :=
  hω.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction hα hH hu hi₀ hf₀ hL₀ hc₀ hi₁
    hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer
    (tendsto_lagrangianPathAction (α.isSmoothForm.of_le (by simp)) hf₀.continuous hf₁.continuous
      hH.continuous (.of_forall fun _ ↦
        (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff) hlim₀ hp₀ hp₁)
    (tendsto_lagrangianPathAction (α.isSmoothForm.of_le (by simp)) hf₀.continuous hf₁.continuous
      hH.continuous (.of_forall fun _ ↦
        (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff) hlim₁ hq₀ hq₁)

/-- *The action decreases along a Floer strip between its asymptotic paths.* Under the
hypotheses of {name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub`, the
action $`A_H(x_1)` of the asymptotic path at $`s = \infty` is at most the action $`A_H(x_0)` of the
asymptotic path at $`s = -\infty`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_of_tendsto
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction α.val f₀ f₁ H x₁ q₀ q₁ ≤ lagrangianPathAction α.val f₀ f₁ H x₀ p₀ p₁ := by
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
    Floer.contMDiff_uncurry_comp_snd hH
  -- The `s`-independent family `(s, t) ↦ H t` has no `s`-derivative.
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using
    hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto hα hH'
      (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁
      hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁

/-- *The action of a Floer strip drops unless the strip is stationary.* Under the hypotheses of
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub`, the action
$`A_H(x_0)` of the asymptotic path at $`s = -\infty` is at most the action $`A_H(x_1)` of the
asymptotic path at $`s = \infty`, and then equal to it, exactly when {lean}`u` is stationary on the
strip: $`u(s, t) = u(0, t)` for every $`s` and every $`t \in [0, 1]`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_iff
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction α.val f₀ f₁ H x₀ p₀ p₁ ≤ lagrangianPathAction α.val f₀ f₁ H x₁ q₀ q₁ ↔
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) = u (0, t) := by
  -- Both sides say that the energy `ENNReal.ofReal (A_H(x₀) - A_H(x₁))` of `u` vanishes.
  rw [← hω.lintegral_floerEnergyDensity_eq_zero_iff hH (hu.of_le one_le_two) hJ hfloer,
    hω.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub hα hH hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁
      hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁,
    ENNReal.ofReal_eq_zero, sub_nonpos]

/-- *A Floer strip between distinct asymptotic paths strictly decreases the action.* Under the
hypotheses of {name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub`, in a
Hausdorff manifold, if the asymptotic paths {lean}`x₀` and {lean}`x₁` differ at some
$`t \in [0, 1]`, then $`A_H(x_1) < A_H(x_0)`. -/
theorem IsNondegenerate.lagrangianPathAction_lt_lagrangianPathAction [T2Space M]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, x₀ t ≠ x₁ t) :
    lagrangianPathAction α.val f₀ f₁ H x₁ q₀ q₁ < lagrangianPathAction α.val f₀ f₁ H x₀ p₀ p₁ := by
  refine lt_of_not_ge fun hle ↦ ?_
  have hstat := (hω.lagrangianPathAction_le_lagrangianPathAction_iff hα hH hu hi₀ hf₀ hL₀ hc₀ hi₁
    hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁).1 hle
  obtain ⟨t, ht, hne⟩ := hne
  -- Along the stationary strip `u(s, t) = u(0, t)`, so both asymptotic paths pass through
  -- `u(0, t)` at time `t`.
  have hpoint {l : Filter ℝ} [l.NeBot] {x : ℝ → M} (hlim : Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) : x t = u (0, t) := by
    have hpath : Tendsto (fun s ↦ (s, t)) l (l ×ˢ 𝓝[Icc 0 1] t) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin ht)
    have hu' : Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t)) :=
      ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim.comp hpath)
    exact tendsto_nhds_unique hu' (tendsto_const_nhds.congr fun s ↦ (hstat s t ht).symm)
  exact hne ((hpoint (hlim₀ t ht)).trans (hpoint (hlim₁ t ht)).symm)

end SmoothTwoForm

end TauCeti
