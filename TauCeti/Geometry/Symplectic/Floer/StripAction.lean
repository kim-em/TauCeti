/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of Floer strips between exact Lagrangians and the action of their paths

Let $`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold $`M`,
such as the symplectic form of a Liouville domain or of its completion, and let $`i_0 : N_0 \to M`
and $`i_1 : N_1 \to M` be maps with $`i_0^* \alpha = d f_0` and $`i_1^* \alpha = d f_1`, for
instance exact Lagrangian maps with primitives $`f_0` and $`f_1`. A path $`\gamma : [0, 1] \to M`
from $`L_0 = i_0(N_0)` to $`L_1 = i_1(N_1)`, with $`\gamma(0) = i_0(y_0)` and
$`\gamma(1) = i_1(y_1)`, has the *action*

$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt + f_1(y_1) - f_0(y_0)`

for a time-dependent Hamiltonian $`H` ({forward}`TauCeti.lagrangianPathAction`). The points $`y_0`
and $`y_1` over the endpoints are part of the data, so that immersed Lagrangians are allowed.
Classically, the critical points of this functional are the Hamiltonian chords from $`L_0` to
$`L_1`, the generators of the Floer complex of the pair. In the convention of
{name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Exact")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap`,
where $`\omega = -d\theta` and $`i^* \theta = dh`, take $`\alpha = -\theta` and $`f = -h`.

A Floer strip is a map $`u : \mathbb{R} \times [0, 1] \to M` with $`u(s, 0) \in L_0` and
$`u(s, 1) \in L_1`, solving $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` with the convention
$`\iota_{X_H} \omega = dH`. Its paths $`\gamma_s = u(s, \cdot)` run from $`L_0` to $`L_1`. The
manifold energy identity ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity`)
writes the energy of $`u` over a rectangle $`[a, b] \times [0, 1]` as the symplectic area plus
Hamiltonian boundary terms. By Stokes' formula the area is the integral of $`\alpha` around the
boundary of the rectangle. Along the two horizontal sides $`u` stays in a Lagrangian on which
$`\alpha` is exact, so these sides contribute only the values of $`f_0` and $`f_1` at the corners
({name}`TauCeti.pathIntegral_comp_eq_sub_of_mpullback_eq`). Together:

* for an $`s`-dependent family of Hamiltonians $`H(s, t, x)`, the energy over
  $`[a, b] \times [0, 1]` is
  $`A_{H(a, \cdot)}(\gamma_a) - A_{H(b, \cdot)}(\gamma_b) - \int (\partial_s H)(s, t, u(s, t))`, the
  energy identity of a continuation strip;
* for an $`s`-independent Hamiltonian the energy is $`A_H(\gamma_a) - A_H(\gamma_b)`, so the action
  decreases along Floer strips, and the energy of a Floer strip on all of
  $`\mathbb{R} \times [0, 1]` is the difference of the limits of the actions at its two ends.

*Moving Lagrangian boundary.* The boundary Lagrangians may also move with $`s`, as along a
Lagrangian isotopy: $`u(s, 0) \in i_0 s (N_0)` and $`u(s, 1) \in i_1 s (N_1)` for families of maps
with $`(i_0(s))^* \alpha = d (f_0(s))` and $`(i_1(s))^* \alpha = d (f_1(s))`. The action of
$`\gamma_s` is then taken with the primitives $`f_0 s` and $`f_1 s`, and the horizontal sides
contribute, besides the change of these moving primitives, the integrals of the moving-primitive
terms
$`\operatorname{movingPrimitiveTerm}(\alpha, i, f, s, y) = \alpha(\partial_s i(s, y)) - \partial_s f(s, y)`
along them ({name}`TauCeti.pathIntegral_eq_sub_add_integral_movingPrimitiveTerm`). The energy over
$`[a, b] \times [0, 1]` becomes

$`A_{H(a, \cdot)}(\gamma_a) - A_{H(b, \cdot)}(\gamma_b) - \int (\partial_s H)(s, t, u(s, t)) + \int_a^b K_0 - \int_a^b K_1`,

where $`K_0` and $`K_1` are the moving-primitive terms along the two sides. For fixed Lagrangians
$`K_0 = K_1 = 0` ({name}`TauCeti.movingPrimitiveTerm_const`), and the theorems for fixed boundary
conditions are derived from those for moving ones.

The map $`u` is assumed $`C^2` on all of $`\mathbb{R} \times \mathbb{R}`, as in the integration by
parts behind Stokes' formula; only its values on the strip enter the statements. The boundary
conditions are required only along the rectangle in question, through $`C^1` lifts $`c_0` and $`c_1`
of the boundary paths to $`N_0` and $`N_1`. These are the manifold versions of the statements of
{module -checked}`TauCeti.Geometry.Symplectic.Cotangent.HamiltonianAction` for two exact graphs in a
linear cotangent space.

## Main declarations

* {forward}`TauCeti.lagrangianPathAction`: the action of a path between two exact Lagrangians.

In the namespace {name}`TauCeti.SmoothTwoForm`:

* The energy identity over a rectangle, the action estimate and the energy of a whole strip for a
  continuation strip with moving Lagrangian boundary, in this order
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add)}`IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_add)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_add`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral_add)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral_add`
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral)}`IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral`:
  the energy identity of a continuation strip over a rectangle.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub)}`IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub`:
  the energy identity of a Floer strip over a rectangle.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction)}`IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction`:
  the action estimates along continuation strips and Floer strips.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction)}`IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction`:
  the energy of a whole continuation strip and of a whole Floer strip.

## References

* D. Auroux, _A beginner's introduction to Fukaya categories_, arXiv:1301.7056, §1.2 (the action
  of chords between exact Lagrangians and the energy of strips).
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 8 (action and energy for exact Lagrangian Floer theory).
* M. Abouzaid and P. Seidel, _An open string analogue of Viterbo functoriality_, Geom. Topol. 14
  (2010), Section 7 (energy of strips with Lagrangian boundary in Liouville domains).
-/

public noncomputable section

open Set MeasureTheory Function Filter
open scoped Manifold Interval Topology

namespace TauCeti

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] {N₀ N₁ : Type*}

/-! ### The action of a path between exact Lagrangians -/

/-- The *action* of a path {lean}`γ` from $`L_0` to $`L_1`, for a primitive {lean}`α` of the
symplectic form, primitives {lean}`f₀` and {lean}`f₁` of {lean}`α` along the two Lagrangians, a
time-dependent Hamiltonian {lean}`H` and points {lean}`y₀` and {lean}`y₁` of the Lagrangians over
the endpoints {lean}`γ 0` and {lean}`γ 1`:

$`A_H(\gamma) = -\int_\gamma \alpha - \int_0^1 H(t, \gamma(t))\, dt + f_1(y_1) - f_0(y_0)`.

With this sign the action decreases along solutions of the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` for $`\omega = d\alpha` and
$`\iota_{X_H} \omega = dH`. -/
def lagrangianPathAction (α : RoughForm I M ℝ 1) (f₀ : N₀ → ℝ) (f₁ : N₁ → ℝ) (H : ℝ → M → ℝ)
    (γ : ℝ → M) (y₀ : N₀) (y₁ : N₁) : ℝ :=
  -pathIntegral α γ 0 1 - (∫ t in 0..1, H t (γ t)) + f₁ y₁ - f₀ y₀

theorem lagrangianPathAction_def (α : RoughForm I M ℝ 1) (f₀ : N₀ → ℝ) (f₁ : N₁ → ℝ)
    (H : ℝ → M → ℝ) (γ : ℝ → M) (y₀ : N₀) (y₁ : N₁) :
    lagrangianPathAction α f₀ f₁ H γ y₀ y₁ =
      -pathIntegral α γ 0 1 - (∫ t in 0..1, H t (γ t)) + f₁ y₁ - f₀ y₀ :=
  (rfl)

/-- Without Hamiltonian, the action of a path is minus the line integral of {lean}`α` plus the
difference of the primitives at its endpoints. -/
@[simp]
theorem lagrangianPathAction_zero (α : RoughForm I M ℝ 1) (f₀ : N₀ → ℝ) (f₁ : N₁ → ℝ)
    (γ : ℝ → M) (y₀ : N₀) (y₁ : N₁) :
    lagrangianPathAction α f₀ f₁ (fun _ _ ↦ 0) γ y₀ y₁ = -pathIntegral α γ 0 1 + f₁ y₁ - f₀ y₀ := by
  simp [lagrangianPathAction_def]

/-- The action of a constant path, at a point $`x = i_0(y_0) = i_1(y_1)` of $`L_0 \cap L_1`, is
$`f_1(y_1) - f_0(y_0)` minus the time average of the Hamiltonian at {lean}`x`. -/
@[simp]
theorem lagrangianPathAction_const (α : RoughForm I M ℝ 1) (f₀ : N₀ → ℝ) (f₁ : N₁ → ℝ)
    (H : ℝ → M → ℝ) (x : M) (y₀ : N₀) (y₁ : N₁) :
    lagrangianPathAction α f₀ f₁ H (fun _ ↦ x) y₀ y₁ = f₁ y₁ - f₀ y₀ - ∫ t in 0..1, H t x := by
  simp only [lagrangianPathAction_def, pathIntegral_const_curve]
  ring

end TauCeti

/-! ### The energy of strips with exact Lagrangian boundary -/

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {u : ℝ × ℝ → M}
  {i₀ : N₀ → M} {f₀ : N₀ → ℝ} {c₀ : ℝ → N₀} {i₁ : N₁ → M} {f₁ : N₁ → ℝ} {c₁ : ℝ → N₁}

omit [FiniteDimensional ℝ E] in
/-- Along a horizontal side of a rectangle on which {lean}`u` stays in a moving family of maps with
exact pullbacks of {lean}`α`, the line integral of {lean}`α` is the change of the moving primitive
plus the integral of the moving-primitive term. -/
private theorem pathIntegral_side_eq_sub_add {i : ℝ → N₀ → M} {f : ℝ → N₀ → ℝ} {t : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hi : MDifferentiable (𝓘(ℝ, ℝ).prod I₀) I (uncurry i))
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I₀) 𝓘(ℝ) 1 (uncurry f))
    (hL : ∀ s, mpullback I₀ I (i s) α.val = mextDeriv (RoughForm.ofFunction I₀ (f s)))
    (hc : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) {a b : ℝ} (hab : a ≤ b)
    (hside : ∀ s ∈ Icc a b, u (s, t) = i s (c₀ s)) :
    pathIntegral α.val (fun s ↦ u (s, t)) a b =
      f b (c₀ b) - f a (c₀ a) + ∫ s in a..b, movingPrimitiveTerm α.val i f s (c₀ s) := by
  have hEq : EqOn (fun s ↦ u (s, t)) (fun s ↦ i s (c₀ s)) (uIoo a b) := fun s hs ↦
    hside s (Ioo_subset_Icc_self (by rwa [uIoo_of_le hab] at hs))
  rw [pathIntegral_congr_of_eqOn_uIoo hEq]
  refine pathIntegral_eq_sub_add_integral_movingPrimitiveTerm hi hf hL hc ?_
  -- The side is a `C¹` curve, along which the smooth form `α` is integrable.
  rw [← intervalIntegrable_apply_curveVelocity_congr_of_eqOn_uIoo hEq]
  exact (α.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity
    (hu.comp (contDiff_id.prodMk contDiff_const).contMDiff) a b

/-- *The energy identity of a continuation strip with moving Lagrangian boundary.* Let
$`\omega = d\alpha` be a nondegenerate exact two-form on a finite-dimensional manifold, {lean}`H` a
$`C^1` family of Hamiltonians $`H(s, t, x)`, and {lean}`u` a $`C^2` map. Let $`i_0 s : N_0 \to M`
and $`i_1 s : N_1 \to M` be families of maps, differentiable jointly in $`(s, y)`, with
$`(i_0(s))^* \alpha = d (f_0(s))` and $`(i_1(s))^* \alpha = d (f_1(s))` for jointly $`C^1`
primitives {lean}`f₀` and {lean}`f₁`, such as Lagrangian isotopies through exact Lagrangians.
Suppose that the sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)`, for $`s \in [a, b]`, are
$`s \mapsto i_0(s)(c_0(s))` and $`s \mapsto i_1(s)(c_1(s))` for $`C^1` curves {lean}`c₀` and
{lean}`c₁`. For the perturbation $`K = H_{(s, t)} dt`, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` is the action of the path at $`s = a` for $`H(a, \cdot)` and the primitives
{lean}`f₀ a`, {lean}`f₁ a`, minus the action of the path at $`s = b` for $`H(b, \cdot)` and the
primitives {lean}`f₀ b`, {lean}`f₁ b`, minus the integral of $`\partial_s H` along {lean}`u`, plus
the integrals along the two sides of the moving-primitive terms
$`\operatorname{movingPrimitiveTerm}(\alpha, i, f, s, y) = \alpha(\partial_s i(s, y)) - \partial_s f(s, y)`,
counted positively along $`L_0` and negatively along $`L_1`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    {i₀ : ℝ → N₀ → M} {f₀ : ℝ → N₀ → ℝ} {i₁ : ℝ → N₁ → M} {f₁ : ℝ → N₁ → ℝ}
    (hi₀ : MDifferentiable (𝓘(ℝ, ℝ).prod I₀) I (uncurry i₀))
    (hf₀ : ContMDiff (𝓘(ℝ, ℝ).prod I₀) 𝓘(ℝ) 1 (uncurry f₀))
    (hL₀ : ∀ s, mpullback I₀ I (i₀ s) α.val = mextDeriv (RoughForm.ofFunction I₀ (f₀ s)))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀)
    (hi₁ : MDifferentiable (𝓘(ℝ, ℝ).prod I₁) I (uncurry i₁))
    (hf₁ : ContMDiff (𝓘(ℝ, ℝ).prod I₁) 𝓘(ℝ) 1 (uncurry f₁))
    (hL₁ : ∀ s, mpullback I₁ I (i₁ s) α.val = mextDeriv (RoughForm.ofFunction I₁ (f₁ s)))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ s (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ s (c₁ s)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      lagrangianPathAction α.val (f₀ a) (f₁ a) (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) (c₀ a)
          (c₁ a) -
        lagrangianPathAction α.val (f₀ b) (f₁ b) (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) (c₀ b)
          (c₁ b) -
        (∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) +
        ((∫ s in a..b, movingPrimitiveTerm α.val i₀ f₀ s (c₀ s)) -
          ∫ s in a..b, movingPrimitiveTerm α.val i₁ f₁ s (c₁ s)) := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := Icc_prod_Icc _ _ _ _
  have hab' : ((a, 0) : ℝ × ℝ) ≤ (b, 1) := Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩
  have hu₁' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le one_le_two
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- The manifold energy identity: area, plus the vertical Hamiltonian terms, minus `∂_s H`.
  have h := hω.integral_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := H) isOpen_univ
    hu₁'.contMDiffOn contMDiffOn_const hH.contMDiffOn hab' (subset_univ _)
    ((hω.continuous_floerEnergyDensity_zero_left hH hu₁').continuousOn.integrableOn_compact
      isCompact_Icc)
    ((continuous_hamiltonianCurvature_zero_left_comp hH hu₁').continuousOn.integrableOn_compact
      isCompact_Icc)
  simp only [hamiltonianCurvature_zero_left, intervalIntegral.integral_zero, sub_zero] at h
  -- By Stokes' formula the area is the integral of `α` around the rectangle. Along the two
  -- horizontal sides, in the moving Lagrangians, it is the change of the moving primitives plus
  -- the integrals of the moving-primitive terms.
  rw [hR, h, ← hR]
  have harea : ∫ z in Icc a b ×ˢ Icc 0 1, SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) =
      (pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - pathIntegral α.val (fun t ↦ u (a, t)) 0 1) -
        ((f₁ b (c₁ b) - f₁ a (c₁ a) + ∫ s in a..b, movingPrimitiveTerm α.val i₁ f₁ s (c₁ s)) -
          (f₀ b (c₀ b) - f₀ a (c₀ a) + ∫ s in a..b, movingPrimitiveTerm α.val i₀ f₀ s (c₀ s))) := by
    have hS := hω₀.setIntegral_eq_rectangleIntegral hu₁' hab'
    rw [← hα, rectangleIntegral_mextDeriv (α.isSmoothForm.of_le (by simp)) hu,
      pathIntegral_side_eq_sub_add hu₁' hi₀ hf₀ hL₀ hc₀ hab hu₀,
      pathIntegral_side_eq_sub_add (c₀ := c₁) hu₁' hi₁ hf₁ hL₁ hc₁ hab hu₁, hα] at hS
    rw [hR, ← hS]
    simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]
  rw [harea, lagrangianPathAction_def, lagrangianPathAction_def]
  ring

/-- *The energy identity of a continuation strip.* Let $`\omega = d\alpha` be a nondegenerate exact
two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` family of Hamiltonians $`H(s, t, x)`,
and {lean}`u` a $`C^2` map whose sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)`, for
$`s \in [a, b]`, are $`i_0 \circ c_0` and $`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and
{lean}`c₁`, where $`i_0^* \alpha = d f_0` and $`i_1^* \alpha = d f_1`. For the perturbation
$`K = H_{(s, t)} dt`, the Floer energy of {lean}`u` over $`[a, b] \times [0, 1]` is the action of
the path at $`s = a` for $`H(a, \cdot)`, minus the action of the path at $`s = b` for
$`H(b, \cdot)`, minus the integral of $`\partial_s H` along {lean}`u`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ (c₁ s)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) (c₀ a) (c₁ a) -
        lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) (c₀ b) (c₁ b) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal := by
  -- Fixed Lagrangians are constant families, which have no moving-primitive terms.
  simpa using hω.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add hα hH hu
    (i₀ := fun _ ↦ i₀) (f₀ := fun _ ↦ f₀) (i₁ := fun _ ↦ i₁) (f₁ := fun _ ↦ f₁)
    (hi₀.comp mdifferentiable_snd) (hf₀.comp contMDiff_snd) (fun _ ↦ hL₀) hc₀
    (hi₁.comp mdifferentiable_snd) (hf₁.comp contMDiff_snd) (fun _ ↦ hL₁) hc₁ hab hu₀ hu₁

/-- *The energy identity of a Floer strip.* Let $`\omega = d\alpha` be a nondegenerate exact
two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent Hamiltonian, and
{lean}`u` a $`C^2` map whose sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)`, for
$`s \in [a, b]`, are $`i_0 \circ c_0` and $`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and
{lean}`c₁`, where $`i_0^* \alpha = d f_0` and $`i_1^* \alpha = d f_1`. For the perturbation
$`K = H_t dt`, the Floer energy of {lean}`u` over $`[a, b] \times [0, 1]` is
$`A_H(\gamma_a) - A_H(\gamma_b)`, for the paths $`\gamma_s = u(s, \cdot)` and their action
{name}`TauCeti.lagrangianPathAction`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ (c₁ s)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      lagrangianPathAction α.val f₀ f₁ H (fun t ↦ u (a, t)) (c₀ a) (c₁ a) -
        lagrangianPathAction α.val f₀ f₁ H (fun t ↦ u (b, t)) (c₀ b) (c₁ b) := by
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- A Hamiltonian independent of `s` has no `s`-derivative.
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using
    hω.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral hα hH' hu hi₀ hf₀ hL₀
      hc₀ hi₁ hf₁ hL₁ hc₁ hab hu₀ hu₁

/-- *The action estimate along a continuation strip with moving Lagrangian boundary.* Under the
hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add`, if
{lean}`u` solves the Floer equation $`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J_z` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the path at $`s = b` is at most the action of the path at $`s = a`, minus the
integral of $`\partial_s H` along {lean}`u`, plus the integrals of the moving-primitive terms along
$`L_0` minus those along $`L_1`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral_add
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    {i₀ : ℝ → N₀ → M} {f₀ : ℝ → N₀ → ℝ} {i₁ : ℝ → N₁ → M} {f₁ : ℝ → N₁ → ℝ}
    (hi₀ : MDifferentiable (𝓘(ℝ, ℝ).prod I₀) I (uncurry i₀))
    (hf₀ : ContMDiff (𝓘(ℝ, ℝ).prod I₀) 𝓘(ℝ) 1 (uncurry f₀))
    (hL₀ : ∀ s, mpullback I₀ I (i₀ s) α.val = mextDeriv (RoughForm.ofFunction I₀ (f₀ s)))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀)
    (hi₁ : MDifferentiable (𝓘(ℝ, ℝ).prod I₁) I (uncurry i₁))
    (hf₁ : ContMDiff (𝓘(ℝ, ℝ).prod I₁) 𝓘(ℝ) 1 (uncurry f₁))
    (hL₁ : ∀ s, mpullback I₁ I (i₁ s) α.val = mextDeriv (RoughForm.ofFunction I₁ (f₁ s)))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ s (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ s (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z) (u z)) = 0) :
    lagrangianPathAction α.val (f₀ b) (f₁ b) (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) (c₀ b)
        (c₁ b) ≤
      lagrangianPathAction α.val (f₀ a) (f₁ a) (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) (c₀ a)
          (c₁ a) -
        (∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) +
        ((∫ s in a..b, movingPrimitiveTerm α.val i₀ f₀ s (c₀ s)) -
          ∫ s in a..b, movingPrimitiveTerm α.val i₁ f₁ s (c₁ s)) := by
  have h := hω.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add hα hH hu
    hi₀ hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hab hu₀ hu₁
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- *The action estimate along a continuation strip.* Under the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral`, if
{lean}`u` solves the Floer equation $`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` on
$`[a, b] \times [0, 1]` for almost complex structures $`J_z` on $`T_{u z} M` tamed by {lean}`ω`,
then the action of the path at $`s = b` for $`H(b, \cdot)` is at most the action of the path at
$`s = a` for $`H(a, \cdot)` minus the integral of $`\partial_s H` along {lean}`u`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction_sub_integral
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z) (u z)) = 0) :
    lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) (c₀ b) (c₁ b) ≤
      lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) (c₀ a) (c₁ a) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal := by
  -- Fixed Lagrangians are constant families, which have no moving-primitive terms.
  simpa using hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral_add hα hH hu
    (i₀ := fun _ ↦ i₀) (f₀ := fun _ ↦ f₀) (i₁ := fun _ ↦ i₁) (f₁ := fun _ ↦ f₁)
    (hi₀.comp mdifferentiable_snd) (hf₀.comp contMDiff_snd) (fun _ ↦ hL₀) hc₀
    (hi₁.comp mdifferentiable_snd) (hf₁.comp contMDiff_snd) (fun _ ↦ hL₁) hc₁ hab hu₀ hu₁ J hJ
    hfloer

/-- *The action decreases along Floer strips.* Under the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_eq_lagrangianPathAction_sub`, if {lean}`u` solves
the Floer equation $`\partial_s u + J_z (\partial_t u - X_{H_t}(u)) = 0` on $`[a, b] \times [0, 1]`
for almost complex structures $`J_z` on $`T_{u z} M` tamed by {lean}`ω`, then the action of the path
at $`s = b` is at most that of the path at $`s = a`. -/
theorem IsNondegenerate.lagrangianPathAction_le_lagrangianPathAction
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hi₀ : MDifferentiable I₀ I i₀) (hf₀ : ContMDiff I₀ 𝓘(ℝ) 1 f₀)
    (hL₀ : mpullback I₀ I i₀ α.val = mextDeriv (RoughForm.ofFunction I₀ f₀))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀) (hi₁ : MDifferentiable I₁ I i₁)
    (hf₁ : ContMDiff I₁ 𝓘(ℝ) 1 f₁)
    (hL₁ : mpullback I₁ I i₁ α.val = mextDeriv (RoughForm.ofFunction I₁ f₁))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) {a b : ℝ} (hab : a ≤ b)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) = i₀ (c₀ s)) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) = i₁ (c₁ s))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    lagrangianPathAction α.val f₀ f₁ H (fun t ↦ u (b, t)) (c₀ b) (c₁ b) ≤
      lagrangianPathAction α.val f₀ f₁ H (fun t ↦ u (a, t)) (c₀ a) (c₁ a) := by
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- A Hamiltonian independent of `s` has no `s`-derivative.
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using
    hω.lagrangianPathAction_le_lagrangianPathAction_sub_integral hα hH' hu hi₀ hf₀ hL₀ hc₀ hi₁ hf₁
      hL₁ hc₁ hab hu₀ hu₁ J hJ hfloer

/-- *The energy of a continuation strip with moving Lagrangian boundary.* Let $`\omega = d\alpha` be
a nondegenerate exact two-form on a finite-dimensional manifold, {lean}`H` a $`C^1` family of
Hamiltonians $`H(s, t, x)`, and {lean}`u` a $`C^2` map. Let $`i_0 s : N_0 \to M` and
$`i_1 s : N_1 \to M` be families of maps, differentiable jointly in $`(s, y)`, with
$`(i_0(s))^* \alpha = d (f_0(s))` and $`(i_1(s))^* \alpha = d (f_1(s))` for jointly $`C^1`
primitives {lean}`f₀` and {lean}`f₁`, and suppose that the sides of {lean}`u` are
$`s \mapsto u(s, 0) = i_0(s)(c_0(s))` and $`s \mapsto u(s, 1) = i_1(s)(c_1(s))` for $`C^1` curves
{lean}`c₀` and {lean}`c₁`. Suppose that {lean}`u` solves the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for almost
complex structures $`J_z` tamed by {lean}`ω`, that $`\partial_s H` is integrable along {lean}`u`,
that the moving-primitive terms {name}`TauCeti.movingPrimitiveTerm` are integrable along the two
sides, and that the actions $`A_{H(s, \cdot)}(u(s, \cdot))`, for the primitives $`f_0 s` and
$`f_1 s`, tend to {lean}`A₁` as $`s \to -\infty` and to {lean}`A₂` as $`s \to \infty`. Then the
energy of {lean}`u` is $`A_1 - A_2`, minus the integral of $`\partial_s H` along {lean}`u`, plus the
integral of the moving-primitive term along $`L_0` minus that along $`L_1`.
-/
theorem
    IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral_add
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    {i₀ : ℝ → N₀ → M} {f₀ : ℝ → N₀ → ℝ} {i₁ : ℝ → N₁ → M} {f₁ : ℝ → N₁ → ℝ}
    (hi₀ : MDifferentiable (𝓘(ℝ, ℝ).prod I₀) I (uncurry i₀))
    (hf₀ : ContMDiff (𝓘(ℝ, ℝ).prod I₀) 𝓘(ℝ) 1 (uncurry f₀))
    (hL₀ : ∀ s, mpullback I₀ I (i₀ s) α.val = mextDeriv (RoughForm.ofFunction I₀ (f₀ s)))
    (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I₀ 1 c₀)
    (hi₁ : MDifferentiable (𝓘(ℝ, ℝ).prod I₁) I (uncurry i₁))
    (hf₁ : ContMDiff (𝓘(ℝ, ℝ).prod I₁) 𝓘(ℝ) 1 (uncurry f₁))
    (hL₁ : ∀ s, mpullback I₁ I (i₁ s) α.val = mextDeriv (RoughForm.ofFunction I₁ (f₁ s)))
    (hc₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 c₁) (hu₀ : ∀ s, u (s, 0) = i₀ s (c₀ s))
    (hu₁ : ∀ s, u (s, 1) = i₁ s (c₁ s)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hK₀ : Integrable fun s ↦ movingPrimitiveTerm α.val i₀ f₀ s (c₀ s))
    (hK₁ : Integrable fun s ↦ movingPrimitiveTerm α.val i₁ f₁ s (c₁ s))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ lagrangianPathAction α.val (f₀ s) (f₁ s) (fun t ↦ H (s, t))
      (fun t ↦ u (s, t)) (c₀ s) (c₁ s)) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ lagrangianPathAction α.val (f₀ s) (f₁ s) (fun t ↦ H (s, t))
      (fun t ↦ u (s, t)) (c₀ s) (c₁ s)) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (A₁ - A₂ -
        (∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) +
        ((∫ s, movingPrimitiveTerm α.val i₀ f₀ s (c₀ s)) -
          ∫ s, movingPrimitiveTerm α.val i₁ f₁ s (c₁ s))) := by
  set g : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal
  set K₀ : ℝ → ℝ := fun s ↦ movingPrimitiveTerm α.val i₀ f₀ s (c₀ s)
  set K₁ : ℝ → ℝ := fun s ↦ movingPrimitiveTerm α.val i₁ f₁ s (c₁ s)
  set A : ℝ → ℝ := fun s ↦ lagrangianPathAction α.val (f₀ s) (f₁ s) (fun t ↦ H (s, t))
    (fun t ↦ u (s, t)) (c₀ s) (c₁ s)
  set G : ℕ → ℝ := fun n ↦ (∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1, g z) -
    ((∫ s in -(n : ℝ)..n, K₀ s) - ∫ s in -(n : ℝ)..n, K₁ s)
  have hRsub (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hcont := hω.continuous_floerEnergyDensity_zero_left hH (hu.of_le one_le_two)
  -- On each rectangle `[-n, n] × [0, 1]` the energy identity holds, with nonnegative density.
  have hE (n : ℕ) : ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (-A n - -A (-n) - G n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
          fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z (hRsub n hz))
            (hfloer z (hRsub n hz))),
      hω.integral_floerEnergyDensity_eq_lagrangianPathAction_sub_sub_integral_add hα hH hu hi₀
        hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ (neg_le_self n.cast_nonneg) (fun s _ ↦ hu₀ s)
        fun s _ ↦ hu₁ s]
    congr 1
    simp only [G, A, K₀, K₁, g]
    ring
  -- The corrections on the rectangles converge to their integrals over the strip.
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ ↦ ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1, g z) atTop
      (𝓝 (∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, g z)) :=
    tendsto_setIntegral_Icc_neg_prod measurableSet_Icc hint
  have hG : Tendsto G atTop (𝓝 ((∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, g z) -
      ((∫ s, K₀ s) - ∫ s, K₁ s))) :=
    hg.sub ((intervalIntegral_tendsto_integral hK₀ (tendsto_neg_atTop_atBot.comp hn) hn).sub
      (intervalIntegral_tendsto_integral hK₁ (tendsto_neg_atTop_atBot.comp hn) hn))
  -- With `F = -A`, the identity on rectangles reads `F(n) - F(-n) - G(n)`.
  rw [setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub hE hbot.neg htop.neg hG]
  congr 1
  ring

/-- *The energy of a continuation strip.* Let $`\omega = d\alpha` be a nondegenerate exact two-form
on a finite-dimensional manifold, {lean}`H` a $`C^1` family of Hamiltonians $`H(s, t, x)`, and
{lean}`u` a $`C^2` map whose sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)` are
$`i_0 \circ c_0` and $`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and {lean}`c₁`, where
$`i_0^* \alpha = d f_0` and $`i_1^* \alpha = d f_1`. Suppose that {lean}`u` solves the Floer
equation $`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for
almost complex structures $`J_z` tamed by {lean}`ω`, that $`\partial_s H` is integrable along
{lean}`u`, and that the actions $`A_{H(s, \cdot)}(u(s, \cdot))` tend to {lean}`A₁` as
$`s \to -\infty` and to {lean}`A₂` as $`s \to \infty`. Then the energy of {lean}`u` is $`A_1 - A_2`
minus the integral of $`\partial_s H` along {lean}`u`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) {H : ℝ × ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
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
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (s, t))
      (fun t ↦ u (s, t)) (c₀ s) (c₁ s)) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ lagrangianPathAction α.val f₀ f₁ (fun t ↦ H (s, t))
      (fun t ↦ u (s, t)) (c₀ s) (c₁ s)) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (A₁ - A₂ -
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) := by
  -- Fixed Lagrangians are constant families, which have no moving-primitive terms.
  simpa using
    hω.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral_add hα hH hu
      (i₀ := fun _ ↦ i₀) (f₀ := fun _ ↦ f₀) (i₁ := fun _ ↦ i₁) (f₁ := fun _ ↦ f₁)
      (hi₀.comp mdifferentiable_snd) (hf₀.comp contMDiff_snd) (fun _ ↦ hL₀) hc₀
      (hi₁.comp mdifferentiable_snd) (hf₁.comp contMDiff_snd) (fun _ ↦ hL₁) hc₁ hu₀ hu₁ J hJ
      hfloer hint (by simp) (by simp) hbot htop

/-- *The energy of a Floer strip.* Let $`\omega = d\alpha` be a nondegenerate exact two-form on a
finite-dimensional manifold, {lean}`H` a $`C^1` time-dependent Hamiltonian, and {lean}`u` a $`C^2`
map whose sides $`s \mapsto u(s, 0)` and $`s \mapsto u(s, 1)` are $`i_0 \circ c_0` and
$`i_1 \circ c_1` for $`C^1` curves {lean}`c₀` and {lean}`c₁`, where $`i_0^* \alpha = d f_0` and
$`i_1^* \alpha = d f_1`. Suppose that {lean}`u` solves the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{H_t}(u)) = 0` on $`\mathbb{R} \times [0, 1]` for almost
complex structures $`J_z` tamed by {lean}`ω`. If the actions $`A_H(u(s, \cdot))` tend to {lean}`A₁`
as $`s \to -\infty` and to {lean}`A₂` as $`s \to \infty`, then the energy of {lean}`u` is
$`A_1 - A_2`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction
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
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ lagrangianPathAction α.val f₀ f₁ H (fun t ↦ u (s, t)) (c₀ s) (c₁ s))
      atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ lagrangianPathAction α.val f₀ f₁ H (fun t ↦ u (s, t)) (c₀ s) (c₁ s))
      atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A₁ - A₂) := by
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun (w : ℝ × ℝ) ↦ H w.2) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- A Hamiltonian independent of `s` has no `s`-derivative.
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using
    hω.lintegral_floerEnergyDensity_eq_of_tendsto_lagrangianPathAction_sub_integral hα hH' hu hi₀
      hf₀ hL₀ hc₀ hi₁ hf₁ hL₁ hc₁ hu₀ hu₁ J hJ hfloer
      (by simp [fderiv_cylindrical_apply_stdComplexLineReal]) hbot htop

end TauCeti.SmoothTwoForm
