/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Topology.Constructions.SumProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation cylinders in a weakly exact symplectic manifold

Let $`\omega` be a nondegenerate two-form on a Hausdorff boundaryless manifold $`M` modelled on a
finite-dimensional space, weakly exact in the sense that its integral over every sphere vanishes
({name}`TauCeti.IsWeaklyExact`, the area half of symplectic asphericity). The action of a
contractible loop $`\gamma` for a time-dependent Hamiltonian $`H` is

$`A_H(\gamma) = \int v^* \omega - \int_0^1 H(t, \gamma(t)) \, dt`

for any cap $`v` of $`\gamma` ({name}`TauCeti.contractibleLoopAction`). This file proves the energy
identity and the action estimates of continuation cylinders over the whole cylinder in the
contractible sector, as {module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Exact` does
for an exact form.

A homotopy from $`H_0` to $`H_1` is a $`C^1` family $`G_z`, $`z = (s, t)`, with $`G(s, \cdot) = H_0`
for $`s \le a` and $`G(s, \cdot) = H_1` for $`s \ge b`. A continuation cylinder for $`G` is a map
$`u : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, solving
$`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` for almost complex structures tamed by
$`\omega`. If its loops converge in $`C^1` to a loop $`x_0` as $`s \to -\infty` and to a loop $`x_1`
with a cap as $`s \to \infty`, then every loop of $`u` has a cap, and the actions of its loops
converge to those of $`x_0` and $`x_1`
({name}`TauCeti.SmoothTwoForm.forall_exists_isCap_and_tendsto_contractibleLoopAction`). Exhausting
the strip by the rectangles $`[-n, n] \times [0, 1]`, on which the energy identity is
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral)}`IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`
in {name}`TauCeti.SmoothTwoForm`, gives the *energy identity of continuation cylinders*

$`E(u) = A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s G)(s, t, u(s, t))`,

and, since the energy is nonnegative, $`A_{H_1}(x_1) \le A_{H_0}(x_0) - \iint \partial_s G`. So the
continuation map of $`G` raises the action filtration by at most $`\delta`, for any of the following
bounds $`\delta` of $`-\iint \partial_s G`:

* $`\delta = 0` for a homotopy monotone in $`s`;
* $`\delta = \int_a^b c` if $`-\partial_s G(s, t, u(s, t)) \le c(s)`, for instance
  $`c(s) = \max (-\partial_s G)(s, \cdot, \cdot)` on a compact manifold;
* $`\delta = \int_0^1 k` for $`G(s, t) = K(\beta(s), t)`, with $`\beta` monotone from $`0` to $`1`
  and $`-\partial_\vartheta K(\vartheta, t, x) \le k(t)`;
* $`\delta = \int_0^1 h + \varepsilon` for such a path with
  $`\partial_\vartheta K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` and
  $`K(0, \cdot) - K(1, \cdot) \le h`, which holds with $`\varepsilon = 0` for the linear path.

These are the action estimates for the continuation maps of the Floer complex of a symplectically
aspherical manifold in the contractible sector. Over a rectangle they are in
{module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction` and
{module}`TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy`; for an $`s`-independent
Hamiltonian over the whole cylinder they are in
{module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact`.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm`:

* The energy of a continuation cylinder is the drop between the limits of the action at its two
  ends, minus the integral of $`\partial_s G` along it:
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_tendsto_contractibleLoopAction)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_tendsto_contractibleLoopAction`
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.le_sub_integral_of_tendsto_contractibleLoopAction)}`IsNondegenerate.le_sub_integral_of_tendsto_contractibleLoopAction`:
  the limit of the action at $`s = \infty` is at most that at $`s = -\infty` minus the integral of
  $`\partial_s G`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`:
  the energy identity of a continuation cylinder between asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_sub_integral_of_tendsto)}`IsNondegenerate.contractibleLoopAction_le_sub_integral_of_tendsto`:
  the action estimate between the asymptotic loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_monotone_of_tendsto)}`IsNondegenerate.contractibleLoopAction_le_of_monotone_of_tendsto`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_add_integral_of_tendsto)}`IsNondegenerate.contractibleLoopAction_le_add_integral_of_tendsto`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_add_of_reparam_of_tendsto)}`IsNondegenerate.contractibleLoopAction_le_add_of_reparam_of_tendsto`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_add_integral_add_of_reparam_of_tendsto)}`IsNondegenerate.contractibleLoopAction_le_add_integral_add_of_reparam_of_tendsto`:
  the action shift of monotone homotopies, of arbitrary homotopies, of reparametrized paths and of
  paths close to the linear one.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25, stated with the two ends exchanged.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-! ### From the limits of the action -/

omit [I.Boundaryless] [T2Space M] in
/-- *The energy of a continuation cylinder, from the limits of the action.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, $`G_z` a $`C^1` family of
Hamiltonians, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate, solving the Floer
equation $`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for
almost complex structures $`J(z)` tamed by {lean}`ω`, one loop of which has a cap. Suppose that
$`\partial_s G` is integrable along {lean}`u` over the strip and that the actions
$`A_{G(s, \cdot)}(u(s, \cdot))` tend to {lean}`L₀` as $`s \to -\infty` and to {lean}`L₁` as
$`s \to \infty`. Then the energy of {lean}`u` is $`L_0 - L_1` minus the integral of $`\partial_s G`
along {lean}`u`. -/
theorem
IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t))
      atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t))
      atTop (𝓝 L₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal (L₀ - L₁ -
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t)
  have hcont := hω.continuous_floerEnergyDensity_zero_left hG (hu.of_le one_le_two)
  -- On each rectangle `[-n, n] × [0, 1]` the energy identity holds, with nonnegative density.
  have hE (n : ℕ) : ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal (-A n - -A (-n) - ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
        fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
    have hsub : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
      prod_mono (subset_univ _) le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
          hω.floerEnergyDensity_zero_left_nonneg (hJ z (hsub hz)) (hfloer z (hsub hz))),
      hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral hωe hG hu hper
        (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap n).choose_spec]
    congr 1
    simp only [A]
    ring
  rw [setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral measurableSet_Icc hint hE h₀.neg
    h₁.neg]
  congr 1
  ring

omit [I.Boundaryless] [T2Space M] in
/-- *The action estimate along a continuation cylinder, from the limits of the action.* Under the
hypotheses of the energy identity
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_tendsto_contractibleLoopAction`
the limit {lean}`L₁` of the actions $`A_{G(s, \cdot)}(u(s, \cdot))` as $`s \to \infty` is at most
their limit {lean}`L₀` as $`s \to -\infty` minus the integral of $`\partial_s G` along {lean}`u`. -/
theorem IsNondegenerate.le_sub_integral_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t)) {L₀ L₁ : ℝ}
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t))
      atBot (𝓝 L₀))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t))
      atTop (𝓝 L₁)) :
    L₁ ≤ L₀ -
      ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- On each rectangle `[-n, n] × [0, 1]` the action estimate holds; pass to the limit.
  refine le_of_tendsto_of_tendsto' (h₁.comp hn)
    ((h₀.comp (tendsto_neg_atTop_atBot.comp hn)).sub
      (tendsto_setIntegral_Icc_neg_prod measurableSet_Icc hint)) fun n ↦ ?_
  have hsub : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  exact hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe hG hu hper
    (neg_le_self n.cast_nonneg) (exists_isCap_of_exists_isCap hu hper hcap n).choose_spec J
    (fun z hz ↦ hJ z (hsub hz)) fun z hz ↦ hfloer z (hsub hz)

/-! ### Between asymptotic loops -/

/-- Let {lean}`u` be a $`C^2` map, $`1`-periodic in its second coordinate, whose loops converge in
$`C^1` to a $`C^2`, $`1`-periodic loop {lean}`x₀` as $`s \to -\infty` and to a loop {lean}`x₁` with
a cap as $`s \to \infty`, and let {lean}`G` be a continuous family of Hamiltonians with
$`G(s, \cdot) = H_0` for $`s \le a` and $`G(s, \cdot) = H_1` for $`s \ge b`. Then every loop of
{lean}`u` has a cap, and the actions $`A_{G(s, \cdot)}(u(s, \cdot))` tend to $`A_{H_0}(x_0)` as
$`s \to -\infty` and to $`A_{H_1}(x_1)` as $`s \to \infty`. -/
private theorem forall_exists_isCap_and_tendsto_contractibleLoopAction_of_eq
    (hωe : IsWeaklyExact ω.val) (hG : Continuous (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    (∀ s, ∃ w, IsCap I w fun t ↦ u (s, t)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t)) atBot
        (𝓝 (contractibleLoopAction ω.val H₀ x₀)) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val (fun t ↦ G (s, t)) fun t ↦ u (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H₁ x₁)) := by
  obtain ⟨hcap, hbot, -⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction hωe
    (continuous_uncurry_of_eq hG (hG₀ a le_rfl)) hu hper hx₀ hx₀p hv hlim₀ hlim₁
  obtain ⟨-, -, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction hωe
    (continuous_uncurry_of_eq hG (hG₁ b le_rfl)) hu hper hx₀ hx₀p hv hlim₀ hlim₁
  -- Beyond `a` and `b` the action for `G(s, ·)` is the action for the ends.
  exact ⟨hcap, hbot.congr' ((eventually_le_atBot a).mono fun s hs ↦ by simp only [hG₀ s hs]),
    htop.congr' ((eventually_ge_atTop b).mono fun s hs ↦ by simp only [hG₁ s hs])⟩

/-- *The energy identity of a continuation cylinder for a weakly exact form.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a Hausdorff boundaryless manifold modelled on a
finite-dimensional space, and $`G_z`, $`z = (s, t)`, a $`C^1` homotopy from {lean}`H₀` to
{lean}`H₁`, constant outside $`[a, b]`: $`G(s, \cdot) = H_0` for $`s \le a` and $`G(s, \cdot) = H_1`
for $`s \ge b`. Let {lean}`u` be a $`C^2` map, $`1`-periodic in its second coordinate, solving the
Floer equation $`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]`
for almost complex structures $`J(z)` tamed by {lean}`ω`. Suppose that the loops $`u(s, \cdot)`
converge in $`C^1` to a $`C^2`, $`1`-periodic loop {lean}`x₀` as $`s \to -\infty` and to a loop
{lean}`x₁` with a cap as $`s \to \infty`, in the sense of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_of_tendsto`. Then, for the
contractible action $`A_H(\gamma) = \int v^* \omega - \int_0^1 H(t, \gamma(t)) \, dt`,

$`E(u) = A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s G)(s, t, u(s, t))`.
-/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal (contractibleLoopAction ω.val H₀ x₀ - contractibleLoopAction ω.val H₁ x₁ -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
  obtain ⟨hcap, hbot, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction_of_eq hωe
    hG.continuous hG₀ hG₁ hu hper hx₀ hx₀p hv hlim₀ hlim₁
  rw [← setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ u]
  exact hω.lintegral_floerEnergyDensity_eq_sub_sub_integral_of_tendsto_contractibleLoopAction hωe
    hG hu hper J hJ hfloer (integrableOn_univ_prod_fderiv hG (hu.of_le one_le_two) hG₀ hG₁)
    ⟨0, hcap 0⟩ hbot htop

/-- *The action estimate along a continuation cylinder for a weakly exact form.* Under the
hypotheses of
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`, the
action $`A_{H_1}(x_1)` of the asymptotic loop at $`s = \infty` is at most the action $`A_{H_0}(x_0)`
of the asymptotic loop at $`s = -\infty` minus the integral of $`\partial_s G` along {lean}`u`. -/
theorem IsNondegenerate.contractibleLoopAction_le_sub_integral_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    contractibleLoopAction ω.val H₁ x₁ ≤ contractibleLoopAction ω.val H₀ x₀ -
      ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  obtain ⟨hcap, hbot, htop⟩ := forall_exists_isCap_and_tendsto_contractibleLoopAction_of_eq hωe
    hG.continuous hG₀ hG₁ hu hper hx₀ hx₀p hv hlim₀ hlim₁
  rw [← setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ u]
  exact hω.le_sub_integral_of_tendsto_contractibleLoopAction hωe hG hu hper J hJ hfloer
    (integrableOn_univ_prod_fderiv hG (hu.of_le one_le_two) hG₀ hG₁) ⟨0, hcap 0⟩ hbot htop

/-- *Monotone homotopies do not increase the action.* Under the hypotheses of
{name}`IsNondegenerate.contractibleLoopAction_le_sub_integral_of_tendsto`, if every
$`s \mapsto G_{(s, t)}(x)` is monotone, then $`A_{H_1}(x_1) \le A_{H_0}(x_0)`. So continuation maps
along monotone homotopies preserve the action filtration. -/
theorem IsNondegenerate.contractibleLoopAction_le_of_monotone_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    contractibleLoopAction ω.val H₁ x₁ ≤ contractibleLoopAction ω.val H₀ x₀ := by
  have h := hω.contractibleLoopAction_le_sub_integral_of_tendsto hωe hG hG₀ hG₁ hu hper J hJ hfloer
    hx₀ hx₀p hv hlim₀ hlim₁
  have hc := neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG (hu.of_le one_le_two)
    integrableOn_zero fun z _ ↦ neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- *The action shift of an arbitrary homotopy.* Under the hypotheses of
{name}`IsNondegenerate.contractibleLoopAction_le_sub_integral_of_tendsto`, if
$`-\partial_s G(s, t, u(s, t)) \le c(s)` on $`[a, b] \times [0, 1]` for a function {lean}`c`
integrable on $`[a, b]`, then $`A_{H_1}(x_1) \le A_{H_0}(x_0) + \int_a^b c`. On a compact manifold
one may take $`c(s) = \max_{t, x} (-\partial_s G)(s, t, x)`. -/
theorem IsNondegenerate.contractibleLoopAction_le_add_integral_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ}
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    contractibleLoopAction ω.val H₁ x₁ ≤
      contractibleLoopAction ω.val H₀ x₀ + ∫ s in Icc a b, c s := by
  have h := hω.contractibleLoopAction_le_sub_integral_of_tendsto hωe hG hG₀ hG₁ hu hper J hJ hfloer
    hx₀ hx₀p hv hlim₀ hlim₁
  linarith [neg_setIntegral_fderiv_le_setIntegral hG (hu.of_le one_le_two) hc hGc]

/-- *The action shift of a reparametrized path.* Let $`K_w`, $`w = (\vartheta, t)`, be a $`C^1`
family of Hamiltonians and {lean}`β` a monotone $`C^1` reparametrization with $`\beta = 0` on
$`(-\infty, a]` and $`\beta = 1` on $`[b, \infty)`, so that $`G(s, t) = K(\beta(s), t)` is a
homotopy from $`K(0, \cdot)` to $`K(1, \cdot)`. Under the hypotheses of
{name}`IsNondegenerate.contractibleLoopAction_le_sub_integral_of_tendsto` for $`G`, if
$`-\partial_\vartheta K(\beta(s), t, u(s, t)) \le k(t)` on $`[a, b] \times [0, 1]` for a function
{lean}`k` integrable on $`[0, 1]`, then
$`A_{K(1, \cdot)}(x_1) \le A_{K(0, \cdot)}(x_0) + \int_0^1 k`, whatever the profile {lean}`β`. On a
compact manifold one may take
$`k(t) = \max_{\vartheta, x} (-\partial_\vartheta K)(\vartheta, t, x)`. -/
theorem IsNondegenerate.contractibleLoopAction_le_add_of_reparam_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) ≤ k z.2) :
    contractibleLoopAction ω.val (fun t ↦ K (1, t)) x₁ ≤
      contractibleLoopAction ω.val (fun t ↦ K (0, t)) x₀ + ∫ t in Icc 0 1, k t := by
  obtain ⟨hab, hG₀, hG₁⟩ := le_and_reparam_eq (K := K) hβ₀ hβ₁
  have h := hω.contractibleLoopAction_le_sub_integral_of_tendsto hωe
    (contMDiff_uncurry_reparam hβ hK) hG₀ hG₁ hu hper J hJ hfloer hx₀ hx₀p hv hlim₀ hlim₁
  have hc := neg_setIntegral_fderiv_reparam_le hK hβ hβm (hu.of_le one_le_two) hab hk hKk
  rw [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at hc
  linarith

/-- *The action shift of a path close to the linear one.* Under the hypotheses of
{name}`IsNondegenerate.contractibleLoopAction_le_add_of_reparam_of_tendsto`, suppose that
$`\partial_\vartheta K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` at $`(\beta(s), t, u(s, t))` and
that $`K(0, t, u(s, t)) - K(1, t, u(s, t)) \le h(t)`, on $`[a, b] \times [0, 1]`, for a function
{lean}`h` integrable on $`[0, 1]`. Then
$`A_{K(1, \cdot)}(x_1) \le A_{K(0, \cdot)}(x_0) + \int_0^1 h + \varepsilon`. A path {lean}`ε`-close
in $`C^1` to the linear path from $`K(0, \cdot)` to $`K(1, \cdot)` satisfies the first hypothesis,
and the linear path itself with $`\varepsilon = 0`. -/
theorem IsNondegenerate.contractibleLoopAction_le_add_integral_add_of_reparam_of_tendsto
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {x₀ x₁ : ℝ → M} (hx₀ : ContMDiff 𝓘(ℝ) I 2 x₀) (hx₀p : Periodic x₀ 1) {v : ℝ × ℝ → M}
    (hv : IsCap I v x₁)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    {ε : ℝ} (hε : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      K (1, z.2) (u z) - K (0, z.2) (u z) - ε ≤ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1))
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ z ∈ Icc a b ×ˢ Icc 0 1, K (0, z.2) (u z) - K (1, z.2) (u z) ≤ h z.2) :
    contractibleLoopAction ω.val (fun t ↦ K (1, t)) x₁ ≤
      contractibleLoopAction ω.val (fun t ↦ K (0, t)) x₀ + (∫ t in Icc 0 1, h t) + ε := by
  obtain ⟨hab, hG₀, hG₁⟩ := le_and_reparam_eq (K := K) hβ₀ hβ₁
  have h' := hω.contractibleLoopAction_le_sub_integral_of_tendsto hωe
    (contMDiff_uncurry_reparam hβ hK) hG₀ hG₁ hu hper J hJ hfloer hx₀ hx₀p hv hlim₀ hlim₁
  linarith [neg_setIntegral_fderiv_reparam_le_integral_add hK hβ hβm (hβ₀ a le_rfl)
    (hβ₁ b le_rfl) (hu.of_le one_le_two) hab hε hhi hh]

end TauCeti.SmoothTwoForm
