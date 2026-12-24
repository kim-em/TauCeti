/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a Floer cylinder in an exact symplectic manifold

Let $`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold $`M`,
such as the symplectic form of a Liouville domain, of its completion or of a cotangent bundle, and
let $`H : \mathbb{R} \to M \to \mathbb{R}` be a $`C^1` time-dependent Hamiltonian. The action of an
arbitrary loop $`\gamma` is

$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt`,

with no cap and no reference loop, so it is defined on every component of the free loop space. A
Floer cylinder is a map $`u : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in $`t`, solving
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` with the convention $`\iota_{X_H} \omega = dH`,
for almost complex structures tamed by $`\omega`. Over a rectangle $`[a, b] \times [0, 1]` its
energy is the drop $`A_H(u(a, \cdot)) - A_H(u(b, \cdot))` of the action
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`).
This file passes to the whole cylinder.

* For a continuation cylinder, solving $`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` for a
  $`C^1` family $`G_z`, $`z = (s, t)`, the perturbation $`K = G_z dt` has curvature $`\partial_s G`.
  If $`\partial_s G` is integrable along $`u` over the strip and the actions
  $`A_{G(s, \cdot)}(u(s, \cdot))` tend to $`A_1` as $`s \to -\infty` and to $`A_2` as
  $`s \to \infty`, the energy of $`u` over the strip $`\mathbb{R} \times [0, 1]` is $`A_1 - A_2`
  minus the integral of $`\partial_s G` along $`u`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq`),
  and $`A_2` is at most $`A_1` minus that integral
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.le_sub_of_tendsto_of_mextDeriv_eq)}`SmoothTwoForm.IsNondegenerate.le_sub_of_tendsto_of_mextDeriv_eq`).
* For a Floer cylinder, with $`G_z = H_t`, the curvature vanishes. If the actions of the loops
  $`u(s, \cdot)` tend to $`A_1` as $`s \to -\infty` and to $`A_2` as $`s \to \infty`, the energy of
  $`u` over the strip $`\mathbb{R} \times [0, 1]` is $`A_1 - A_2`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq)}`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq`).
  The energy is a Lebesgue integral of the nonnegative energy density, so its finiteness is part of
  the conclusion, not a hypothesis. Moreover $`A_2 \le A_1`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.le_of_tendsto_of_mextDeriv_eq)}`SmoothTwoForm.IsNondegenerate.le_of_tendsto_of_mextDeriv_eq`).
* If the loops $`u(s, \cdot)` converge in $`C^1` to loops $`x_0` as $`s \to -\infty` and $`x_1` as
  $`s \to \infty`, in the sense that their points and $`t`-velocities converge in the tangent bundle
  jointly in $`(s, t)`, then these limits are the actions of $`x_0` and $`x_1`
  ({forward}`TauCeti.tendsto_neg_pathIntegral_sub_integral`). This is the *energy identity*
  $`E(u) = A_H(x_0) - A_H(x_1)` of a Floer cylinder from $`x_0` to $`x_1`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`),
  and the action of the output orbit is at most that of the input orbit
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_of_mextDeriv_eq`),
  the monotonicity behind the action filtration of the Floer complex.

For a weakly exact form the cap area replaces $`-\int_{\gamma} \alpha`, and its convergence along
loops converging to a loop that is not constant needs a cylinder joining nearby loops; that case is
not treated here.

## Main results

* {forward}`TauCeti.tendsto_neg_pathIntegral_sub_integral`: the actions of loops converging in
  $`C^1` converge to the action of the limit loop.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq`:
  the energy of a continuation cylinder is the difference of the limits of the actions of its loops,
  minus the integral of the curvature.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.le_sub_of_tendsto_of_mextDeriv_eq)}`SmoothTwoForm.IsNondegenerate.le_sub_of_tendsto_of_mextDeriv_eq`:
  the limit of the actions of the loops of a continuation cylinder at $`s = \infty` is at most that
  at $`s = -\infty` minus the integral of the curvature.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq)}`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq`:
  the energy of a Floer cylinder is the difference of the limits of the actions of its loops.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.le_of_tendsto_of_mextDeriv_eq)}`SmoothTwoForm.IsNondegenerate.le_of_tendsto_of_mextDeriv_eq`:
  the limit of the actions of the loops of a Floer cylinder at $`s = \infty` is at most that at
  $`s = -\infty`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`:
  the energy of a Floer cylinder is the difference of the actions of its asymptotic loops.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_of_mextDeriv_eq`:
  the action of the asymptotic loop at $`s = \infty` is at most that at $`s = -\infty`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), §1.4 (the energy identity for Floer cylinders).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 and Proposition 3.22.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology Interval

namespace TauCeti

section Convergence

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {α : RoughForm I M ℝ 1} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- *The actions of loops converging in $`C^1`.* Let {lean}`α` be a continuous $`1`-form, {lean}`H`
a continuous time-dependent Hamiltonian and {lean}`u` a map whose loops $`u(s, \cdot)` are
eventually $`C^1` along {lean}`l`. If these loops converge in $`C^1` to a loop {lean}`x` as $`s`
tends along {lean}`l`, in the sense that, for every $`t_0 \in [0, 1]`, the point $`u(s, t)` with the
velocity $`\partial_t u(s, t)` tends to $`x(t_0)` with the velocity $`x'(t_0)` in the tangent bundle
as $`s` tends along {lean}`l` and $`t` tends to $`t_0` within $`[0, 1]`, then the actions
$`-\int_{u(s, \cdot)} \alpha - \int_0^1 H(t, u(s, t))\, dt` tend to
$`-\int_x \alpha - \int_0^1 H(t, x(t))\, dt`. -/
theorem tendsto_neg_pathIntegral_sub_integral (hα : IsSmoothForm I 0 α)
    (hH : Continuous (uncurry H)) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hu : ∀ᶠ s in l, ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t)) {x : ℝ → M}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun s ↦ -pathIntegral α (fun t ↦ u (s, t)) 0 1 - ∫ t in 0..1, H t (u (s, t))) l
      (𝓝 (-pathIntegral α x 0 1 - ∫ t in 0..1, H t (x t))) := by
  rw [← uIcc_of_le zero_le_one] at hlim
  -- The line integrals converge with the velocities.
  have hpath := hα.tendsto_pathIntegral (γ := fun s t ↦ u (s, t)) hu hlim
  -- The Hamiltonian terms converge with the points.
  have hham : Tendsto (fun s ↦ ∫ t in 0..1, H t (u (s, t))) l (𝓝 (∫ t in 0..1, H t (x t))) :=
    tendsto_intervalIntegral_comp_of_tendsto_prod (γ := fun s t ↦ u (s, t)) hH
      (hu.mono fun _ hs ↦ hs.continuous.continuousOn) fun t ht ↦
        ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim t ht)
  exact hpath.neg.sub hham

end Convergence

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- The action estimate over a rectangle: along a continuation cylinder, the action of the loop at
$`s = b` for $`G(b, \cdot)` is at most that of the loop at $`s = a` for $`G(a, \cdot)` minus the
integral of $`\partial_s G`, since the energy is nonnegative. -/
private theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_sub_integral_Icc
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    -pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, G (b, t) (u (b, t)) ≤
      (-pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, G (a, t) (u (a, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have h := hω.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq hα hG hu hper hab
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- *The energy of a continuation cylinder for an exact form, from the limits of the actions.* Let
$`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold, $`G_z` a
$`C^1` family of Hamiltonians, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate,
solving the Floer equation $`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on
$`\mathbb{R} \times [0, 1]` for almost complex structures $`J(z)` tamed by {lean}`ω`. Suppose that
$`\partial_s G` is integrable along {lean}`u` over the strip and that the actions
$`A_{G(s, \cdot)}(u(s, \cdot)) = -\int_{u(s, \cdot)} \alpha - \int_0^1 G(s, t, u(s, t))\, dt` tend
to {lean}`A₁` as $`s \to -\infty` and to {lean}`A₂` as $`s \to \infty`. Then the energy of {lean}`u`
is $`A_1 - A_2` minus the integral of $`\partial_s G` along {lean}`u`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G u z) =
      ENNReal.ofReal (A₁ - A₂ -
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal) := by
  set A : ℝ → ℝ := fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
    ∫ t in 0..1, G (s, t) (u (s, t))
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
      hω.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq hα hG hu hper
        (neg_le_self n.cast_nonneg)]
    congr 1
    simp only [A]
    ring
  rw [setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral measurableSet_Icc hint hE hbot.neg
    htop.neg]
  congr 1
  ring

/-- *The action estimate along a continuation cylinder for an exact form, from the limits of the
actions.* Under the hypotheses of
{name}`IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq`, if
the actions $`A_{G(s, \cdot)}(u(s, \cdot))` tend to {lean}`A₁` as $`s \to -\infty` and to {lean}`A₂`
as $`s \to \infty`, then {lean}`A₂` is at most {lean}`A₁` minus the integral of $`\partial_s G`
along {lean}`u`. -/
theorem IsNondegenerate.le_sub_of_tendsto_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, G (s, t) (u (s, t))) atTop (𝓝 A₂)) :
    A₂ ≤ A₁ -
      ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- On each rectangle `[-n, n] × [0, 1]` the action estimate holds; pass to the limit.
  refine le_of_tendsto_of_tendsto' (htop.comp hn)
    ((hbot.comp (tendsto_neg_atTop_atBot.comp hn)).sub
      (tendsto_setIntegral_Icc_neg_prod measurableSet_Icc hint)) fun n ↦ ?_
  have hsub : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  simpa using hω.neg_pathIntegral_sub_integral_le_sub_integral_Icc hα hG hu hper
    (neg_le_self n.cast_nonneg) J (fun z hz ↦ hJ z (hsub hz)) fun z hz ↦ hfloer z (hsub hz)

/-- *The energy of a Floer cylinder for an exact form, from the limits of the actions.* Let
$`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold, {lean}`H` a
$`C^1` time-dependent Hamiltonian, and {lean}`u` a $`C^2` map, $`1`-periodic in its second
coordinate, solving the Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on
$`\mathbb{R} \times [0, 1]` for almost complex structures $`J(z)` tamed by {lean}`ω`. If the actions
$`A_H(u(s, \cdot)) = -\int_{u(s, \cdot)} \alpha - \int_0^1 H(t, u(s, t))\, dt` tend to {lean}`A₁` as
$`s \to -\infty` and to {lean}`A₂` as $`s \to \infty`, then the energy of {lean}`u` is $`A_1 - A_2`.
-/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A₁ - A₂) := by
  -- The curvature of the `s`-independent family `(s, t) ↦ H t` vanishes.
  have h := hω.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_comp_snd hH) hu hper J hJ hfloer
    (by simp [fderiv_cylindrical_apply_stdComplexLineReal]) hbot htop
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using h

/-- *The energy identity of a Floer cylinder for an exact form.* Let $`\omega = d\alpha` be a
nondegenerate exact two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent
Hamiltonian, and {lean}`u` a $`C^2` map, $`1`-periodic in its second coordinate, solving the Floer
equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for
almost complex structures $`J(z)` tamed by {lean}`ω`. Suppose that the loops $`u(s, \cdot)` converge
in $`C^1` to loops {lean}`x₀` as $`s \to -\infty` and {lean}`x₁` as $`s \to \infty`: for every
$`t_0 \in [0, 1]`, the point $`u(s, t)` with the velocity $`\partial_t u(s, t)` tends to $`x_0(t_0)`
with the velocity $`x_0'(t_0)` in the tangent bundle as $`s \to -\infty` and $`t \to t_0` within
$`[0, 1]`, and likewise at $`\infty`. Then the energy of {lean}`u` is the drop of the action
$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt`:

$`E(u) = A_H(x_0) - A_H(x_1)`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((-pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H t (x₀ t)) -
        (-pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H t (x₁ t))) := by
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq hα hH hu hper J hJ hfloer
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₁)

/-- *The action decreases along a Floer cylinder for an exact form, from the limits of the actions.*
Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq`,
if the actions $`A_H(u(s, \cdot)) = -\int_{u(s, \cdot)} \alpha - \int_0^1 H(t, u(s, t))\, dt` tend
to {lean}`A₁` as $`s \to -\infty` and to {lean}`A₂` as $`s \to \infty`, then $`A_2 \le A_1`. -/
theorem IsNondegenerate.le_of_tendsto_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ -pathIntegral α.val (fun t ↦ u (s, t)) 0 1 -
      ∫ t in 0..1, H t (u (s, t))) atTop (𝓝 A₂)) :
    A₂ ≤ A₁ := by
  -- The curvature of the `s`-independent family `(s, t) ↦ H t` vanishes.
  have h := hω.le_sub_of_tendsto_of_mextDeriv_eq hα (Floer.contMDiff_uncurry_comp_snd hH) hu hper J
    hJ hfloer (by simp [fderiv_cylindrical_apply_stdComplexLineReal]) hbot
    htop
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using h

/-- *The action decreases along a Floer cylinder for an exact form.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`,
the action $`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt` of the asymptotic
loop {lean}`x₁` at $`s = \infty` is at most that of the asymptotic loop {lean}`x₀` at
$`s = -\infty`. -/
theorem IsNondegenerate.neg_pathIntegral_sub_integral_le_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {x₀ x₁ : ℝ → M}
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩)) :
    -pathIntegral α.val x₁ 0 1 - ∫ t in 0..1, H t (x₁ t) ≤
      -pathIntegral α.val x₀ 0 1 - ∫ t in 0..1, H t (x₀ t) := by
  have hloop (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff
  exact hω.le_of_tendsto_of_mextDeriv_eq hα hH hu hper J hJ hfloer
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₀)
    (tendsto_neg_pathIntegral_sub_integral (α.isSmoothForm.of_le (by simp)) hH.continuous
      (.of_forall hloop) hlim₁)

end SmoothTwoForm

end TauCeti
