/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a Floer cylinder in a weakly exact symplectic manifold

Let $`\omega` be a nondegenerate two-form on a Hausdorff boundaryless manifold $`M` modelled on a
finite-dimensional space, weakly exact in the sense that its integral over every sphere vanishes
({name}`TauCeti.IsWeaklyExact`, the area half of symplectic asphericity), and let $`H` be a $`C^1`
time-dependent Hamiltonian. The action of a contractible loop $`\gamma` is

$`A_H(\gamma) = \int v^* \omega - \int_0^1 H(t, \gamma(t)) \, dt`

for any cap $`v` of $`\gamma` ({name}`TauCeti.contractibleLoopAction`). A Floer cylinder is a map
$`u : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, solving
$`\partial_s u + J(\partial_t u - X_{H_t}(u)) = 0` with the convention $`\iota_{X_H} \omega = dH`,
for almost complex structures tamed by $`\omega`. Over a rectangle $`[a, b] \times [0, 1]` its
energy is the drop $`A_H(u(a, \cdot)) - A_H(u(b, \cdot))` of the action
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).
This file passes to the whole cylinder, as
{module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact` does for an exact form.

Suppose that the loops $`u(s, \cdot)` converge in $`C^1` to loops $`x_0` as $`s \to -\infty` and
$`x_1` as $`s \to \infty`, and that $`x_1` has a cap. The loops $`u(s, \cdot)` near $`s = \infty`
are joined to $`x_1` by short cylinders ({name}`TauCeti.exists_isLoopCylinder_of_tendsto`), so they
have caps, and through $`u` every loop $`u(s, \cdot)` has one; the limit $`x_0` of contractible
loops has a cap as well ({name}`TauCeti.exists_isCap_of_tendsto`). The actions of the loops
$`u(s, \cdot)` converge to those of the asymptotic loops
({name}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`), which gives the *energy
identity*

$`E(u) = A_H(x_0) - A_H(x_1)`

({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub`
in {name}`TauCeti.SmoothTwoForm`), an instance of the identity $`E(u) = L_0 - L_1` for any limits
$`L_0` and $`L_1` of the action at the two ends
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`
in {name}`TauCeti.SmoothTwoForm`), and the action of the output orbit is at most that of the input
orbit ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_tendsto`). This
is the monotonicity behind the action filtration of the Floer complex on symplectically aspherical
targets. The same exhaustion gives the energy over a half-strip $`(-\infty, b] \times [0, 1]` or
$`[b, \infty) \times [0, 1]` as the drop of the action between the limit at that end and the loop at
$`b`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction`
in {name}`TauCeti.SmoothTwoForm`), the energy of a Floer cylinder below or above a level of a
breaking sequence.

Without any convergence of the loops, the action along a Floer cylinder of finite energy, one loop
of which has a cap, is antitone in $`s` and bounded, so it has limits at both ends
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop`).

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub`:
  the energy of a Floer cylinder is the difference of the actions of its asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`:
  the energy of a Floer cylinder is the drop between the limits of the action at its two ends.
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`
  is the same identity for the integral of an integrable energy density.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction`:
  the energy over a half-strip is the drop of the action between its end and its boundary loop.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_tendsto)}`IsNondegenerate.contractibleLoopAction_le_of_tendsto`:
  the action of the asymptotic loop at $`s = \infty` is at most that at $`s = -\infty`.
* {forward (full := TauCeti.SmoothTwoForm.forall_exists_isCap_and_tendsto_contractibleLoopAction)}`forall_exists_isCap_and_tendsto_contractibleLoopAction`:
  if the loops of a map converge in $`C^1` at both ends, to a capped loop at $`s = \infty`, then all
  its loops have caps and their actions converge to those of the asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub)}`IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub`:
  the energy over a rectangle $`[a, b] \times [0, 1]` is the drop of the action, as a Lebesgue
  integral.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.antitone_contractibleLoopAction)}`IsNondegenerate.antitone_contractibleLoopAction`:
  the action decreases along a Floer cylinder.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop)}`IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop`:
  along a Floer cylinder of finite energy, one loop of which has a cap, the action has limits at
  both ends.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), §1.4 and Exercise 1.23 (the energy identity for Floer cylinders).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

noncomputable section

open Filter Function Set MeasureTheory
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

omit [I.Boundaryless] [T2Space M] in
/-- *The energy of a Floer cylinder over a rectangle is the drop of the action.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, {lean}`H` a $`C^1`
time-dependent Hamiltonian, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate,
solving the Floer equation $`\partial_s u + J(\partial_t u - X_{H_t}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J(z)` tamed by {lean}`ω`. If the loop
$`u(b, \cdot)` bounds a cap, the Floer energy of {lean}`u` over $`[a, b] \times [0, 1]`, as the
Lebesgue integral of the nonnegative energy density, is $`A_H(u(a, \cdot)) - A_H(u(b, \cdot))`. -/
theorem IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ∫⁻ z in Icc a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (contractibleLoopAction ω.val H (fun t ↦ u (a, t)) -
        contractibleLoopAction ω.val H (fun t ↦ u (b, t))) := by
  rw [← hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper hab hv]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hω.continuous_floerEnergyDensity_zero_left
      (Floer.contMDiff_uncurry_comp_snd hH) (hu.of_le one_le_two)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
      hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz))).symm

omit [I.Boundaryless] [T2Space M] in
/-- *The action decreases along a Floer cylinder.* For a nondegenerate weakly exact two-form, a
$`C^1` Hamiltonian and almost complex structures $`J_t` tamed by {lean}`ω`, the actions of the loops
$`u(s, \cdot)` of a $`C^2` Floer cylinder {lean}`u`, one loop of which has a cap, form an antitone
function of $`s`. -/
theorem IsNondegenerate.antitone_contractibleLoopAction (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    Antitone fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t) := fun _ b hab ↦
  hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu (fun z ↦ hper z.1 z.2) hab
    (exists_isCap_of_exists_isCap hu (fun z ↦ hper z.1 z.2) hcap b).choose_spec
    (fun z ↦ J z.2 (u z)) (fun _ _ ↦ hJt _ _) fun z _ ↦
      isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl z)

/-- Let {lean}`u` be a $`C^2` map, $`1`-periodic in its second coordinate, whose loops converge in
$`C^1` to a $`C^2`, $`1`-periodic loop {lean}`x₀` as $`s \to -\infty` and to a loop {lean}`x₁` with
a cap as $`s \to \infty`. Then every loop of {lean}`u` has a cap, and for a continuous weakly exact
form and a continuous Hamiltonian the actions of the loops of {lean}`u` tend to those of {lean}`x₀`
and {lean}`x₁`. -/
theorem forall_exists_isCap_and_tendsto_contractibleLoopAction (hωe : IsWeaklyExact ω.val)
    (hH : Continuous (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀)
    (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M} (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    (∀ b, ∃ w, IsCap I w fun t ↦ u (b, t)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
        (𝓝 (contractibleLoopAction ω.val H x₀)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H x₁)) := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ) I 2 (fun t ↦ u (s, t)) ∧ Periodic (fun t ↦ u (s, t)) 1 :=
    ⟨hu.comp (contDiff_const.prodMk contDiff_id).contMDiff, fun t ↦ hper (s, t)⟩
  -- The loops near `s = ∞` are joined to `x₁` by cylinders, and through `u` every loop is.
  have hcap (b : ℝ) : ∃ w, IsCap I w fun t ↦ u (b, t) := by
    obtain ⟨y, hv'⟩ := isCap_iff.1 hv
    obtain ⟨w, hw⟩ := exists_isLoopCylinder_of_tendsto hv'.contMDiff_left hv'.periodic_left
      (γ := fun s t ↦ u (s, t)) (.of_forall hloop) hlim₁
    obtain ⟨s, hws⟩ := hw.exists
    exact ⟨_, ((isLoopCylinder_comp_prodMap hu hper b s).trans (hws.trans hv')).isCap⟩
  obtain ⟨v₀, hv₀⟩ := exists_isCap_of_tendsto (γ := fun s t ↦ u (s, t)) hx₀ hx₀p
    (.of_forall hloop) hlim₀ (.of_forall hcap)
  exact ⟨hcap, hωe.tendsto_contractibleLoopAction_of_isCap hω₀ hH hv₀
    (.of_forall hloop) hlim₀, hωe.tendsto_contractibleLoopAction_of_isCap hω₀ hH hv
    (.of_forall hloop) hlim₁⟩

/-- *The action decreases along a Floer cylinder for a weakly exact form.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a Hausdorff boundaryless manifold modelled on a
finite-dimensional space, {lean}`H` a $`C^1` time-dependent Hamiltonian, and {lean}`u` a $`C^2` map,
$`1`-periodic in its second coordinate, solving the Floer equation
$`\partial_s u + J(\partial_t u - X_{H_t}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for almost complex
structures $`J(z)` tamed by {lean}`ω`. Suppose that the loops $`u(s, \cdot)` converge in $`C^1` to a
$`C^2`, $`1`-periodic loop {lean}`x₀` as $`s \to -\infty` and to a loop {lean}`x₁` with a cap as
$`s \to \infty`: for every $`t_0 \in [0, 1]`, the point $`u(s, t)` with the velocity
$`\partial_t u(s, t)` tends to $`x_0(t_0)` with the velocity $`x_0'(t_0)` in the tangent bundle as
$`s \to -\infty` and $`t \to t_0` within $`[0, 1]`, and likewise at $`\infty`. Then the contractible
action of {lean}`x₁` is at most that of {lean}`x₀`. -/
theorem IsNondegenerate.contractibleLoopAction_le_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    contractibleLoopAction ω.val H x₁ ≤ contractibleLoopAction ω.val H x₀ := by
  obtain ⟨hcap, hbot, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction hωe
    hH.continuous hu hper hx₀ hx₀p hv hlim₀ hlim₁
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- On each rectangle `[-n, n] × [0, 1]` the energy is nonnegative and is the drop of the action.
  refine le_of_tendsto_of_tendsto' (htop.comp hn) (hbot.comp (tendsto_neg_atTop_atBot.comp hn))
    fun n ↦ ?_
  exact hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu hper
    (neg_le_self n.cast_nonneg) (hcap n).choose_spec J (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩)
    fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩

omit [I.Boundaryless] [T2Space M] in
/-- *The energy of a Floer cylinder is the drop between the limits of the action.* Let {lean}`ω` be
a nondegenerate weakly exact two-form, {lean}`H` a jointly $`C^1` Hamiltonian, and {lean}`u` a
$`C^2` map of period one in $`t` solving the Floer equation on $`\mathbb{R} \times [0, 1]` for
almost complex structures tamed by {lean}`ω`, one loop of which has a cap. If the actions of the
loops $`u(s, \cdot)` tend to {lean}`L₀` as $`s \to -\infty` and to {lean}`L₁` as $`s \to \infty`,
then the energy of {lean}`u` over the strip $`\mathbb{R} \times [0, 1]` is $`L_0 - L_1`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (L₀ - L₁) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[-n, n] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A n - -A (-n)) := by
    rw [neg_sub_neg]
    exact hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper
      (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap n).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  rw [setLIntegral_univ_prod_eq_ofReal_of_tendsto hE h₀.neg h₁.neg, neg_sub_neg]

omit [I.Boundaryless] [T2Space M] in
/-- *The energy of a Floer cylinder as an integral.* Under the hypotheses of
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`, if
the energy density of {lean}`u` is integrable over the strip $`\mathbb{R} \times [0, 1)`, its
integral there is the drop $`L_0 - L_1` between the limits of the action at the two ends. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁)) :
    ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = L₀ - L₁ := by
  -- The action decreases along `u`, so `L₁ ≤ L₀`.
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : L₁ ≤ L₀ := le_of_tendsto_of_tendsto' (h₁.comp hn)
    (h₀.comp (tendsto_neg_atTop_atBot.comp hn)) fun n ↦
      hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu hper
        (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap _).choose_spec J
        (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  -- The density is nonnegative, so its integral is its lower integral, the same over `Icc`.
  have hnn : 0 ≤ᵐ[volume.restrict (univ ×ˢ Ico 0 1)]
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u :=
    ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ico) fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ z ⟨mem_univ _, Ico_subset_Icc_self hz.2⟩)
        (isComplexLinearMap_perturbedMFDeriv_zero_left_iff.2
          (hfloer z ⟨mem_univ _, Ico_subset_Icc_self hz.2⟩))
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    Measure.volume_eq_prod,
    setLIntegral_congr (Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc),
    ← Measure.volume_eq_prod,
    hω.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe hH hu hper J hJ
      hfloer hcap h₀ h₁, ENNReal.toReal_ofReal (sub_nonneg.2 hL)]

omit [I.Boundaryless] [T2Space M] in
/-- *The energy of a Floer cylinder below a height is the drop from the limit of the action.* Let
{lean}`ω` be a nondegenerate weakly exact two-form, {lean}`H` a jointly $`C^1` Hamiltonian, and
{lean}`u` a $`C^2` map of period one in $`t` solving the Floer equation on
$`(-\infty, b] \times [0, 1]` for almost complex structures tamed by {lean}`ω`, one loop of which
has a cap. If the actions of the loops $`u(s, \cdot)` tend to {lean}`L` as $`s \to -\infty`, then
the energy of {lean}`u` over the half-strip $`(-\infty, b] \times [0, 1]` is
$`L - A_H(u(b, \cdot))`. -/
theorem IsNondegenerate.setLIntegral_floerEnergyDensity_Iic_eq_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Iic b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Iic b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L : ℝ}
    (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L)) :
    ∫⁻ z in Iic b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (L - contractibleLoopAction ω.val H fun t ↦ u (b, t)) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[b - n, b] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc (b - n) b ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A b - -A (b - n)) := by
    rw [neg_sub_neg]
    exact hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper
      (sub_le_self b n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap b).choose_spec J
      (fun z hz ↦ hJ z ⟨hz.1.2, hz.2⟩) fun z hz ↦ hfloer z ⟨hz.1.2, hz.2⟩
  rw [setLIntegral_Iic_prod_eq_ofReal_of_tendsto hE hL.neg, sub_neg_eq_add, neg_add_eq_sub]

omit [I.Boundaryless] [T2Space M] in
/-- *The energy of a Floer cylinder above a height is the drop to the limit of the action.* Let
{lean}`ω` be a nondegenerate weakly exact two-form, {lean}`H` a jointly $`C^1` Hamiltonian, and
{lean}`u` a $`C^2` map of period one in $`t` solving the Floer equation on
$`[b, \infty) \times [0, 1]` for almost complex structures tamed by {lean}`ω`, one loop of which has
a cap. If the actions of the loops $`u(s, \cdot)` tend to {lean}`L` as $`s \to \infty`, then the
energy of {lean}`u` over the half-strip $`[b, \infty) \times [0, 1]` is $`A_H(u(b, \cdot)) - L`. -/
theorem IsNondegenerate.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {b : ℝ}
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Ici b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Ici b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L : ℝ}
    (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L)) :
    ∫⁻ z in Ici b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((contractibleLoopAction ω.val H fun t ↦ u (b, t)) - L) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[b, b + n] × [0, 1]` the energy is the drop of the action.
  have hE (n : ℕ) : ∫⁻ z in Icc b (b + n) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A (b + n) - -A b) := by
    rw [neg_sub_neg]
    exact hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper
      (le_add_of_nonneg_right n.cast_nonneg)
      (exists_isCap_of_exists_isCap hu hper hcap (b + n)).choose_spec J
      (fun z hz ↦ hJ z ⟨hz.1.1, hz.2⟩) fun z hz ↦ hfloer z ⟨hz.1.1, hz.2⟩
  rw [setLIntegral_Ici_prod_eq_ofReal_of_tendsto hE hL.neg, sub_neg_eq_add, neg_add_eq_sub]

/-- *The energy identity of a Floer cylinder for a weakly exact form.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_tendsto`, the energy of
{lean}`u` is the drop of the contractible action
$`A_H(\gamma) = \int v^* \omega - \int_0^1 H(t, \gamma(t)) \, dt` between its asymptotic loops:

$`E(u) = A_H(x_0) - A_H(x_1)`.

The energy is a Lebesgue integral of the nonnegative energy density, so its finiteness is part of
the conclusion, not a hypothesis. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁) := by
  obtain ⟨hcap, hbot, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction hωe
    hH.continuous hu hper hx₀ hx₀p hv hlim₀ hlim₁
  exact hω.lintegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe hH hu hper J
    hJ hfloer ⟨0, hcap 0⟩ hbot htop

omit [I.Boundaryless] [T2Space M] in
/-- *The action along a finite-energy Floer cylinder has limits at both ends.* Let {lean}`ω` be a
nondegenerate weakly exact two-form, {lean}`H` a jointly $`C^1` Hamiltonian, and {lean}`u` a $`C^2`
map of period one in $`t` solving the Floer equation on $`\mathbb{R} \times [0, 1]` for almost
complex structures tamed by {lean}`ω`, with integrable energy density over the strip
$`\mathbb{R} \times [0, 1)`, one loop of which has a cap. Then the actions of the loops
$`u(s, \cdot)` converge as $`s \to -\infty` and as $`s \to \infty`: they are antitone in $`s`, and
their drop over any rectangle is the energy there, at most the total energy. -/
theorem IsNondegenerate.exists_tendsto_contractibleLoopAction_atBot_and_atTop
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) :
    ∃ L₀ L₁, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot (𝓝 L₀) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L₁) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  set ρ : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  -- Over `[a, b] × [0, 1]` the energy is the drop `A a - A b` of the action, which is nonnegative.
  have hdrop {a b : ℝ} (hab : a ≤ b) :=
    hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper hab
      (exists_isCap_of_exists_isCap hu hper hcap b).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  have hanti : Antitone A := fun a b hab ↦
    hω.contractibleLoopAction_le_contractibleLoopAction hωe hH hu hper hab
      (exists_isCap_of_exists_isCap hu hper hcap b).choose_spec J
      (fun z hz ↦ hJ z ⟨mem_univ _, hz.2⟩) fun z hz ↦ hfloer z ⟨mem_univ _, hz.2⟩
  -- The total energy is finite, so the drop of the action is bounded.
  have hsets : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc
  have hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ρ z) ≠ ⊤ :=
    (hint.congr_set_ae hsets.symm).lintegral_lt_top.ne
  set T := (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ρ z)).toReal
  have hle {a b : ℝ} (hab : a ≤ b) : A a - A b ≤ T :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 <| hdrop hab ▸
      lintegral_mono_set (prod_mono (subset_univ _) le_rfl)
  have htot : 0 ≤ T := ENNReal.toReal_nonneg
  refine ⟨_, _, tendsto_atBot_ciSup hanti ⟨A 0 + T, ?_⟩, tendsto_atTop_ciInf hanti ⟨A 0 - T, ?_⟩⟩
  · rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · linarith [hle hs]
    · linarith [hanti hs]
  · rintro _ ⟨s, rfl⟩
    rcases le_total 0 s with hs | hs
    · linarith [hle hs]
    · linarith [hanti hs]

end TauCeti.SmoothTwoForm
