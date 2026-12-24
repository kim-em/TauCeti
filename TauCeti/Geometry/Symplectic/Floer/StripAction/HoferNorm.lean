/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.StripAction.Asymptotic
public import TauCeti.Geometry.Symplectic.Hamiltonian.HoferNorm
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy bounds for continuation strips between exact Lagrangians

Let $`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold $`M`, and
let $`i_0 : N_0 \to M` and $`i_1 : N_1 \to M` be maps with $`i_0^* \alpha = d f_0` and
$`i_1^* \alpha = d f_1`, for instance exact Lagrangian maps with primitives $`f_0` and $`f_1`. A
continuation strip from $`H_0` to $`H_1` solves the Floer equation
$`\partial_s u + J (\partial_t u - X_{G_z}(u)) = 0` with boundary on $`L_0 = i_0(N_0)` and
$`L_1 = i_1(N_1)` for the linear homotopy $`G = H_0 + \beta(s) (H_1 - H_0)`
({name}`TauCeti.Floer.linearHomotopy`), whose profile $`\beta` increases from $`0` for $`s \le a` to
$`1` for $`s \ge b`. Its energy is

$`E(u) = A_{H_0}(x_0) - A_{H_1}(x_1) - \iint_{[a, b] \times [0, 1]} (\partial_s G)(s, t, u(s, t))`

in terms of the actions {name}`TauCeti.lagrangianPathAction` of its asymptotic chords, by
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral`
in the namespace {name}`TauCeti.SmoothTwoForm`, as are the results below. The curvature term
$`\partial_s G = \beta'(s) (H_1 - H_0)` has no sign in general. This file bounds it.

* *Bounded curvature.* If $`H_0 - H_1 \le B(t)` along $`u`, the curvature term is at most
  $`\int_0^1 B`, since $`\beta` increases by $`1` in total. So the action increases by at most
  $`\int_0^1 B` from the chord at $`-\infty` to the chord at $`+\infty`,
  $`A_{H_1}(x_1) \le A_{H_0}(x_0) + \int_0^1 B`, and the energy is at most
  $`A_{H_0}(x_0) - A_{H_1}(x_1) + \int_0^1 B`. Over a rectangle $`[a, b] \times [0, 1]` the same
  argument gives the action shift $`(\beta(b) - \beta(a)) \int_0^1 B` between the paths at $`s = a`
  and at $`s = b`.
* *The Hofer norm.* On a compact manifold the best uniform choice is
  $`B(t) = \max_x (H_0 - H_1)(t, x)`, so the action increases by at most the positive part
  $`E^+(H_0 - H_1) = \int_0^1 \max_x (H_0 - H_1)(t, x) \, dt` of the Hofer norm
  ({name}`TauCeti.hoferPlus`), and the energy is at most
  $`A_{H_0}(x_0) - A_{H_1}(x_1) + E^+(H_0 - H_1)`. When $`H_0 - H_1` is nonpositive somewhere at
  each time, $`E^+(H_0 - H_1)` is at most the Hofer norm $`\|H_0 - H_1\|`
  ({name}`TauCeti.hoferNorm`).

The energy bound depends only on the two chords and on the Hamiltonians, not on the strip: all
continuation strips between two given chords have uniformly bounded energy, which is the input of
the compactness of their moduli spaces. The bounds with $`B` do not need $`M` to be compact: it
suffices that $`H_0 - H_1 \le B` along the strip, as holds for instance with a constant $`B` when
$`H_0` and $`H_1` are constant outside a compact set, as on a Liouville completion.

These are the counterparts, for strips between exact Lagrangians, of the action shift of
continuation cylinders in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.HoferNorm` and of seamed strips in
{module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction`.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_linearHomotopy)}`lagrangianPathAction_le_lagrangianPathAction_add_of_linearHomotopy`:
  the action shift of a continuation strip over a rectangle.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy)}`lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy)}`lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy`:
  the action shift and the energy bound of a continuation strip between its asymptotic chords.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus)}`lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferNorm)}`lagrangianPathAction_le_lagrangianPathAction_add_hoferNorm`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus)}`lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus`:
  the same bounds in terms of the Hofer norm, on a compact manifold.

## References

* D. Auroux, _A beginner's introduction to Fukaya categories_, arXiv:1301.7056, §1.2 (continuation
  maps between exact Lagrangian Floer complexes and the energy of continuation strips).
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 8 (action and energy for exact Lagrangian Floer theory).
* M. Schwarz, _On the action spectrum for closed symplectically aspherical manifolds_, Pacific J.
  Math. 193 (2000), 419–461, on the Hofer-norm estimate for the action filtration.
-/

public section

open Set MeasureTheory Function Filter
open scoped Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E]
  {E₀ H₀' N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀']
  {I₀ : ModelWithCorners ℝ E₀ H₀'} [TopologicalSpace N₀] [ChartedSpace H₀' N₀]
  {E₁ H₁' N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁']
  {I₁ : ModelWithCorners ℝ E₁ H₁'} [TopologicalSpace N₁] [ChartedSpace H₁' N₁]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {u : ℝ × ℝ → M}
  {i₀ : N₀ → M} {f₀ : N₀ → ℝ} {c₀ : ℝ → N₀} {i₁ : N₁ → M} {f₁ : N₁ → ℝ} {c₁ : ℝ → N₁}
  {x₀ x₁ : ℝ → M} {p₀ q₀ : N₀} {p₁ q₁ : N₁} {H₀ H₁ : ℝ → M → ℝ} {β : ℝ → ℝ} {a b : ℝ}

/-- *The action shift of a continuation strip over a rectangle.* Let $`\omega = d\alpha` be a
nondegenerate exact two-form on a finite-dimensional manifold, {lean}`H₀` and {lean}`H₁` two $`C^1`
time-dependent Hamiltonians, {lean}`β` a monotone $`C^1` profile and
$`G = H_0 + \beta(s) (H_1 - H_0)` the linear homotopy. Let {lean}`u` be a $`C^2` map whose sides
$`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)` are $`i_0 \circ c_0` and $`i_1 \circ c_1` on $`[a, b]`
for $`C^1` curves {lean}`c₀` and {lean}`c₁`, where $`i_0^* \alpha = d f_0` and
$`i_1^* \alpha = d f_1`, solving the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on $`[a, b] \times [0, 1]` for almost complex
structures $`J_z` tamed by {lean}`ω`. If $`H_0 - H_1 \le B` along {lean}`u` on
$`[a, b] \times [0, 1]`, for a function {lean}`B` integrable on $`[0, 1]`, then the action of the
path at $`s = b` for $`G(b, \cdot)` is at most the action of the path at $`s = a` for $`G(a, \cdot)`
plus $`(\beta(b) - \beta(a)) \int_0^1 B`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    lagrangianPathAction α.val f₀ f₁ (fun t ↦ Floer.linearHomotopy β H₀ H₁ (b, t))
        (fun t ↦ u (b, t)) (c₀ b) (c₁ b) ≤
      lagrangianPathAction α.val f₀ f₁ (fun t ↦ Floer.linearHomotopy β H₀ H₁ (a, t))
          (fun t ↦ u (a, t)) (c₀ a) (c₁ a) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral hα
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hab hu₀
    hu₁ J hJ hfloer
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- *The action shift of a continuation strip between its asymptotic chords.* Let
$`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold, {lean}`H₀`
and {lean}`H₁` two $`C^1` time-dependent Hamiltonians and $`G = H_0 + \beta(s) (H_1 - H_0)` the
linear homotopy for a monotone $`C^1` profile {lean}`β` with $`\beta = 0` on $`s \le a` and
$`\beta = 1` on $`s \ge b`. Let {lean}`u` be a $`C^2` map whose sides $`s \mapsto u(s, 0)` and
$`s \mapsto u(s, 1)` are $`i_0 \circ c_0` and $`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and
{lean}`c₁`, where $`i_0^* \alpha = d f_0` and $`i_1^* \alpha = d f_1`, solving the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for almost
complex structures $`J_z` tamed by {lean}`ω`, whose paths $`u(s, \cdot)` converge in $`C^1` to
{lean}`x₀` as $`s \to -\infty` and to {lean}`x₁` as $`s \to \infty`, with the lifts of their
endpoints converging to {lean}`p₀`, {lean}`p₁` and to {lean}`q₀`, {lean}`q₁`. If $`H_0 - H_1 \le B`
along {lean}`u` on $`[a, b] \times [0, 1]`, for a function {lean}`B` integrable on $`[0, 1]`, then
$`A_{H_1}(x_1) \le A_{H_0}(x_0) + \int_0^1 B`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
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
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ + ∫ t in Icc 0 1, B t := by
  have h := hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral_of_tendsto hα
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁)
    (fun s hs ↦ Floer.linearHomotopy_eq_left_of_eq_zero (hβ₀ s hs))
    (fun s hs ↦ Floer.linearHomotopy_eq_right_of_eq_one (hβ₁ s hs)) hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁
    hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le_integral hH₀ hH₁ hβ hβm hβ₀ hβ₁
    hu.continuous hB hHB]

/-- *The energy bound of a continuation strip between its asymptotic chords.* Under the hypotheses
of
{name}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy`,
the energy of {lean}`u` is at most $`A_{H_0}(x_0) - A_{H_1}(x_1) + \int_0^1 B`. The bound depends on
{lean}`u` only through its asymptotic chords and the bound {lean}`B`. -/
theorem
    IsNondegenerate.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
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
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (Floer.linearHomotopy β H₀ H₁) u z) ≤
      ENNReal.ofReal (lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ -
        lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ + ∫ t in Icc 0 1, B t) := by
  rw [hω.lintegral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral hα
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁)
    (fun s hs ↦ Floer.linearHomotopy_eq_left_of_eq_zero (hβ₀ s hs))
    (fun s hs ↦ Floer.linearHomotopy_eq_right_of_eq_one (hβ₁ s hs)) hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁
    hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁]
  have hcurv := Floer.neg_setIntegral_fderiv_linearHomotopy_le_integral hH₀ hH₁ hβ hβm hβ₀ hβ₁
    hu.continuous hB hHB
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The Hofer norm on a compact manifold -/

section Compact

variable [CompactSpace M]

/-- *The action shift of a continuation strip is at most $`E^+(H_0 - H_1)`.* Under the hypotheses of
{name}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy`
without the bound $`B`, on a compact manifold, $`A_{H_1}(x_1) \le A_{H_0}(x_0) + E^+(H_0 - H_1)`,
where $`E^+(H_0 - H_1) = \int_0^1 \max_x (H_0 - H_1)(t, x) \, dt` ({name}`TauCeti.hoferPlus`). In
particular continuation strips along $`H_0 \le H_1` do not increase the action. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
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
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ + hoferPlus (H₀ - H₁) := by
  -- On a compact manifold `t ↦ max_x (H₀ - H₁)(t, x)` is continuous and bounds `H₀ - H₁`.
  have hc : Continuous (uncurry (H₀ - H₁)) := hH₀.continuous.sub hH₁.continuous
  rw [hoferPlus_def]
  exact hω.lagrangianPathAction_le_lagrangianPathAction_add_of_tendsto_linearHomotopy hα hH₀ hH₁ hβ
    hβm hβ₀ hβ₁ hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁
    hc.iSup_apply_of_compactSpace.integrableOn_Icc
    fun z _ ↦ (hc.uncurry_left z.2).le_ciSup_of_compactSpace (u z)

/-- *The action shift of a continuation strip is at most the Hofer norm.* Under the hypotheses of
{name}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus`, if moreover at
every time $`t \in [0, 1]` there is a point $`x` with $`H_0(t, x) \le H_1(t, x)`, for instance
because {lean}`H₀` and {lean}`H₁` agree at some point, then
$`A_{H_1}(x_1) \le A_{H_0}(x_0) + \|H_0 - H_1\|` for the Hofer norm {name}`TauCeti.hoferNorm`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferNorm
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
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
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁))
    (hsign : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, H₀ t x ≤ H₁ t x) :
    lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ ≤
      lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ + hoferNorm (H₀ - H₁) := by
  have hle := hoferPlus_le_hoferNorm (H := H₀ - H₁) fun t ht ↦
    (hsign t ht).imp fun _ hx ↦ sub_nonpos.2 hx
  linarith [hω.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus hα hH₀ hH₁ hβ hβm hβ₀ hβ₁
    hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁ hq₀ hq₁]

/-- *The energy bound of a continuation strip in terms of the Hofer norm.* Under the hypotheses of
{name}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_add_hoferPlus`, the energy of
{lean}`u` is at most $`A_{H_0}(x_0) - A_{H_1}(x_1) + E^+(H_0 - H_1)`. So all continuation strips
from {lean}`x₀` to {lean}`x₁` have uniformly bounded energy. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_hoferPlus
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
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
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    (hlim₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₀ t, Manifold.curveVelocity I x₀ t⟩))
    (hlim₁ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun τ ↦ u (z.1, τ)) z.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨x₁ t, Manifold.curveVelocity I x₁ t⟩))
    (hp₀ : Tendsto c₀ atBot (𝓝 p₀)) (hp₁ : Tendsto c₁ atBot (𝓝 p₁))
    (hq₀ : Tendsto c₀ atTop (𝓝 q₀)) (hq₁ : Tendsto c₁ atTop (𝓝 q₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (Floer.linearHomotopy β H₀ H₁) u z) ≤
      ENNReal.ofReal (lagrangianPathAction α.val f₀ f₁ H₀ x₀ p₀ p₁ -
        lagrangianPathAction α.val f₀ f₁ H₁ x₁ q₀ q₁ + hoferPlus (H₀ - H₁)) := by
  -- On a compact manifold `t ↦ max_x (H₀ - H₁)(t, x)` is continuous and bounds `H₀ - H₁`.
  have hc : Continuous (uncurry (H₀ - H₁)) := hH₀.continuous.sub hH₁.continuous
  rw [hoferPlus_def]
  exact hω.lintegral_floerEnergyDensity_le_lagrangianPathAction_sub_add_of_linearHomotopy hα hH₀
    hH₁ hβ hβm hβ₀ hβ₁ hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer hlim₀ hlim₁ hp₀ hp₁
    hq₀ hq₁ hc.iSup_apply_of_compactSpace.integrableOn_Icc
    fun z _ ↦ (hc.uncurry_left z.2).le_ciSup_of_compactSpace (u z)

end Compact

end SmoothTwoForm

end TauCeti
