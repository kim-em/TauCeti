/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation cylinders in a manifold and the capped action

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as the
symplectic form of a closed symplectic manifold, and let $`H_0`,
$`H_1 : \mathbb{R} \to M \to \mathbb{R}` be $`C^1` time-dependent Hamiltonians. A continuation
cylinder from $`H_0` to $`H_1` solves the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_{(s, t)}}(u)) = 0` for the linear homotopy
$`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))` ({name}`TauCeti.Floer.linearHomotopy`) with a
monotone $`C^1` profile $`\beta`, for instance the continuation homotopy
({name}`TauCeti.Floer.continuationHomotopy`), whose profile increases from $`0` on $`s \le 0` to
$`1` on $`s \ge 1`. Its curvature is $`R_K = \partial_s H = \beta'(s) (H_1 - H_0)(t)`
({name}`TauCeti.SmoothTwoForm.hamiltonianCurvature_zero_left` and
{name}`TauCeti.Floer.fderiv_linearHomotopy_stdComplexLineReal`).

The energy identity for a family of Hamiltonians on a manifold target
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`)
measures the Floer energy of $`u` over $`[a, b] \times [0, 1]`, corrected by the integrated
curvature, against the capped action
$`A_H(\gamma, v) = \int v^* \omega - \int_0^1 H(t, \gamma(t)) \, dt`
({name}`TauCeti.cylinderAction`). Write $`\gamma_a = u(a, \cdot)` and $`\gamma_b = u(b, \cdot)`, let
$`v` be a map with $`v(0, \cdot) = \gamma_b`, and let $`w \# v` be the map with
$`(w \# v)(0, \cdot) = \gamma_a` obtained by gluing $`u|_{[a, b]}` to $`v`. When $`u` is a cylinder
of loops and $`v` is a cap of $`\gamma_b`, $`w \# v` is a cap of $`\gamma_a` and both actions below
are capped actions. If $`H_0 - H_1 \le B` along $`u`, then

$`E(u) \le A_{H(a, \cdot)}(\gamma_a, w \# v) - A_{H(b, \cdot)}(\gamma_b, v) + (\beta(b) - \beta(a)) \int_0^1 B`

({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_linearHomotopy_le`).
Since the energy of a solution with almost complex structures tamed by $`\omega` is nonnegative, the
capped action increases by at most $`(\beta(b) - \beta(a)) \int_0^1 B` from the end $`s = a` to the
end $`s = b`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_linearHomotopy`).
For the continuation homotopy with $`a \le 0` and $`1 \le b`, the end Hamiltonians are $`H_0` and
$`H_1` and, if $`H_0 - H_1 \le h` on the whole target,

$`A_{H_1}(\gamma_b, v) \le A_{H_0}(\gamma_a, w \# v) + \int_0^1 h`

({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy)}`SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy`).
Taking $`h(t) = \sup_x (H_0 - H_1)(t, x)`, this is the shift $`\int_0^1 \sup (H_0 - H_1) \, dt` of
the action filtration of capped generators under continuation, with the caps carried along the
cylinder. No weak exactness or closedness of $`\omega` is used, so the statements apply to the
closed monotone targets of capped Floer theory, such as $`\mathbb{C}P^n`. The corresponding
statements for a symplectic vector space target, without caps, are in
{module}`TauCeti.Geometry.Symplectic.Floer.Continuation`, and those for the contractible action of a
weakly exact form are in {module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction`.

On $`s \ge 1` and on $`s \le 0` a continuation cylinder solves the Floer equations of $`H_1` and of
$`H_0` ({forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_continuationHomotopy_of_one_le` and
{forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_continuationHomotopy_of_nonpos`), which is how
its ends are compared with Floer cylinders. The existence, compactness and counting of continuation
cylinders are not treated here.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_linearHomotopy_le`:
  the energy bound of a linear homotopy in terms of capped actions.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_linearHomotopy`:
  the capped action shift along a solution.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_continuationHomotopy_le`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy)}`SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy`:
  the same for continuation cylinders from $`H_0` to $`H_1`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in _The Floer memorial volume_,
  Progr. Math. 133 (1995), 483–524, on continuation maps of capped Floer complexes.
-/

public section

open Function MeasureTheory Set Real
open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H₀ H₁ : ℝ → M → ℝ} {u v : ℝ × ℝ → M}
  {a b : ℝ}

/-- On $`s \ge 1` a continuation cylinder solves the Floer equation of $`H_1(t) dt` and $`J(1, t)`.
-/
theorem isComplexLinearMap_continuationHomotopy_of_one_le (ω : SmoothTwoForm I M)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) {z : ℝ × ℝ} (hz : 1 ≤ z.1)
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, z.2) (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u z).toLinearMap := by
  rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H₁ w.2) u rfl
    (funext (continuationHomotopy_of_one_le hz)), show J z = J (1, z.2) from hJ₁ z.1 z.2 hz] at hfl

/-- On $`s \le 0` a continuation cylinder solves the Floer equation of $`H_0(t) dt` and $`J(0, t)`.
-/
theorem isComplexLinearMap_continuationHomotopy_of_nonpos (ω : SmoothTwoForm I M)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t)) {z : ℝ × ℝ} (hz : z.1 ≤ 0)
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, z.2) (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) u z).toLinearMap := by
  rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H₀ w.2) u rfl
    (funext (continuationHomotopy_of_nonpos hz)), show J z = J (0, z.2) from hJ₀ z.1 z.2 hz] at hfl

variable [FiniteDimensional ℝ E]

/-- *The energy bound of a linear homotopy, with caps.* Let {lean}`ω` be a nondegenerate two-form on
a finite-dimensional manifold, {lean}`H₀` and {lean}`H₁` $`C^1` time-dependent Hamiltonians,
{lean}`β` a monotone $`C^1` profile, {lean}`u` a $`C^1` map and {lean}`v` a $`C^1` map with
$`v (0, \cdot) = u (b, \cdot)`. If $`H_0 - H_1 \le B` along {lean}`u` on $`[a, b] \times [0, 1]` for
a function {lean}`B` integrable on $`[0, 1]`, then for the linear homotopy
$`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))` the Floer energy of {lean}`u` over the rectangle
is at most
$`A_{H(a, \cdot)}(\gamma_a, w \# v) - A_{H(b, \cdot)}(\gamma_b, v) + (\beta(b) - \beta(a)) \int_0^1 B`,
where $`\gamma_a = u(a, \cdot)`, $`\gamma_b = u(b, \cdot)`, $`A` is the capped action
{name}`TauCeti.cylinderAction`, and $`w \# v` glues {lean}`u`, rescaled from $`[a, b]` to $`[0, 1]`,
to {lean}`v`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_linearHomotopy_le (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t)) {B : ℝ → ℝ}
    (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (linearHomotopy β H₀ H₁) u z ≤
      cylinderAction ω.val (fun t ↦ linearHomotopy β H₀ H₁ (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        cylinderAction ω.val (fun t ↦ linearHomotopy β H₀ H₁ (b, t)) v +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral
    (contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hab hv hv₀]
  linarith [neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- *The capped action shift of a linear homotopy.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_linearHomotopy_le`, if
{lean}`u` solves the Floer equation $`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` for the
linear homotopy on $`[a, b] \times [0, 1]`, with almost complex structures $`J(z)` on $`T_{u z} M`
tamed by {lean}`ω`, then the action of $`\gamma_b = u(b, \cdot)` for $`H(b, \cdot)` measured against
{lean}`v` is at most the action of $`\gamma_a = u(a, \cdot)` for $`H(a, \cdot)` measured against the
glued map $`w \# v`, plus $`(\beta(b) - \beta(a)) \int_0^1 B`. When {lean}`v` is a cap of
$`\gamma_b`, both actions are capped actions. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    cylinderAction ω.val (fun t ↦ linearHomotopy β H₀ H₁ (b, t)) v ≤
      cylinderAction ω.val (fun t ↦ linearHomotopy β H₀ H₁ (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.integral_floerEnergyDensity_linearHomotopy_le hH₀ hH₁ hβ hβm hu hab hv hv₀ hB hHB
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := linearHomotopy β H₀ H₁) (hJ z hz)
      (hfloer z hz)
  linarith

/-- *The energy bound of a continuation cylinder, with caps.* Let {lean}`ω` be a nondegenerate
two-form on a finite-dimensional manifold, {lean}`H₀` and {lean}`H₁` $`C^1` time-dependent
Hamiltonians with $`H_0 - H_1 \le h` on $`[0, 1]`, uniformly on the target, {lean}`u` a $`C^1` map,
and {lean}`v` a $`C^1` map with $`v (0, \cdot) = u (b, \cdot)`, where $`a \le 0` and $`1 \le b`. For
the continuation homotopy from {lean}`H₀` to {lean}`H₁`, the Floer energy of {lean}`u` over
$`[a, b] \times [0, 1]` is at most $`A_{H_0}(\gamma_a, w \# v) - A_{H_1}(\gamma_b, v) + \int_0^1 h`,
for the capped action {name}`TauCeti.cylinderAction`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_continuationHomotopy_le
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t) (hhi : IntegrableOn h (Icc 0 1)) :
    ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z ≤
      cylinderAction ω.val H₀ (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        cylinderAction ω.val H₁ v + ∫ t in Icc 0 1, h t := by
  have hE := hω.integral_floerEnergyDensity_linearHomotopy_le hH₀ hH₁
    (smoothTransition.contDiff (n := 1)) smoothTransition.monotone hu
    (ha.trans (zero_le_one.trans hb)) hv hv₀ hhi fun z hz ↦ hh z.2 hz.2 (u z)
  rwa [← continuationHomotopy_eq_linearHomotopy, continuationHomotopy_eq_left_of_nonpos ha,
    continuationHomotopy_eq_right_of_one_le hb, smoothTransition.zero_of_nonpos ha,
    smoothTransition.one_of_one_le hb, sub_zero, one_mul] at hE

/-- *The capped action shift of a continuation cylinder.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_continuationHomotopy_le`,
if {lean}`u` solves the Floer equation $`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` for the
continuation homotopy on $`[a, b] \times [0, 1]`, with almost complex structures $`J(z)` on
$`T_{u z} M` tamed by {lean}`ω`, then
$`A_{H_1}(\gamma_b, v) \le A_{H_0}(\gamma_a, w \# v) + \int_0^1 h`: the capped action at the
{lean}`H₁` end exceeds the capped action at the {lean}`H₀` end, with the cap carried along the
cylinder, by at most $`\int_0^1 h`. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    cylinderAction ω.val H₁ v ≤
      cylinderAction ω.val H₀ (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        ∫ t in Icc 0 1, h t := by
  have hE := hω.integral_floerEnergyDensity_continuationHomotopy_le hH₀ hH₁ hu ha hb hv hv₀ hh hhi
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := continuationHomotopy H₀ H₁)
      (hJ z hz) (hfloer z hz)
  linarith

end SmoothTwoForm

end TauCeti
