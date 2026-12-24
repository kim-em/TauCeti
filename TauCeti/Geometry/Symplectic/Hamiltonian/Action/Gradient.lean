/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.FirstVariation
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
public import TauCeti.Geometry.Symplectic.TameMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak gradient of the action for tame almost complex structures

Let $`\sigma` be a nondegenerate two-form on a manifold $`M`, $`H : \mathbb{R} \to M \to \mathbb{R}`
a time-dependent Hamiltonian and $`w : \mathbb{R} \times \mathbb{R} \to M` a variation through
loops, $`1`-periodic in $`t`, with loops $`\gamma_s = w (s, \cdot)`. The first variation formula
expresses the derivative of the action of $`\gamma_s`, for the contractible action
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction`) and for the action
relative to a reference loop
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction`), as

$`\frac{d}{ds} A_H(\gamma_s) = \int_0^1 \sigma(\partial_t w - X_{H_t}(w), \partial_s w) \, dt`.

This is the weak differential of the action in the direction $`\xi = \partial_s w`. To read it as a
gradient one needs a metric along the loop. A loop $`J_t` of almost complex structures on
$`T_{\gamma(t)} M` tamed by $`\sigma` determines the positive symmetric metric $`g_t = g_s / 2`,
$`g_s(v, w) = \sigma(v, J_t w) + \sigma(w, J_t v)`
({name}`TauCeti.SymplecticForm.symmetrizedBilinForm`), and the gradient operator $`A_t` of the tame
pair, $`g_t(A_t u, v) = \sigma(u, v)` ({name}`TauCeti.SymplecticForm.Tames.gradientOperator`). The
first variation then becomes

$`\frac{d}{ds} A_H(\gamma_s) = \int_0^1 g_t(\partial_s w, A_t (\partial_t w - X_{H_t}(w))) \, dt`,

so $`A_t (\gamma' - X_{H_t}(\gamma))` is the weak $`L^2` gradient of the action at $`\gamma` for the
metric $`g_t`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_tames`,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction_of_tames`).

When $`J_t` is compatible with $`\sigma`, $`A_t = J_t`
({name}`TauCeti.SymplecticForm.Compatible.gradientOperator_eq`) and
$`g_t = \sigma(\cdot, J_t \cdot)`, so the first variation formula becomes the pairing of
$`J_t (\partial_t w - X_{H_t}(w))` with $`\partial_s w` for the metric $`\sigma(\cdot, J_t \cdot)`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_compatible`).
This pairing formula is what is proved; its interpretation is not formalized here. For a smooth
$`1`-periodic family $`J_t` of compatible almost complex structures on $`M`, it identifies the
familiar $`J_t (\gamma' - X_{H_t}(\gamma))` as the $`L^2` gradient of the action at a smooth loop
$`\gamma` for the metric $`\int_0^1 \sigma(\cdot, J_t \cdot) \, dt`, and the Floer equation
$`\partial_s u + J_t (\partial_t u - X_{H_t}(u)) = 0` as its negative gradient flow. For a merely
tame $`J_t` the gradient operator differs from $`J_t` exactly where compatibility fails
({name}`TauCeti.SymplecticForm.Tames.gradientOperator_eq_iff`), and tame structures need not be
compatible ({name}`TauCeti.SymplecticForm.exists_tames_not_compatible`). The Floer equation for such
a $`J_t` then need not be the gradient flow of the action for $`g_t`, although its solutions still
decrease the action.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_symmetrizedBilinForm_gradientOperator`:
  the pointwise identity $`\sigma(a, \xi) = g_s(\xi, A a) / 2`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_tames`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction_of_tames`:
  the first variation formula as the $`L^2` pairing of $`\partial_s w` with the gradient
  $`A_t (\partial_t w - X_{H_t}(w))`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_compatible`:
  for compatible $`J_t`, the pairing of $`J_t (\partial_t w - X_{H_t}(w))` with $`\partial_s w` for
  the metric $`\sigma(\cdot, J_t \cdot)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 2.5 (the metric
  of a tame almost complex structure) and Section 12.1 (Floer trajectories as gradient lines).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the gradient of the symplectic action).
-/

public section

noncomputable section

open Function Set
open scoped Manifold Interval ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}

/-- *The two-form through the gradient operator.* For a nondegenerate two-form {lean}`σ` and an
almost complex structure {lean}`J` on $`T_x M` tamed by {lean}`σ`, with symmetric metric $`g_s` and
gradient operator $`A`, $`\sigma(a, \xi) = g_s(\xi, A a) / 2`. -/
theorem SmoothTwoForm.IsNondegenerate.apply_eq_symmetrizedBilinForm_gradientOperator
    (h : σ.IsNondegenerate) {x : M} {J : AlmostComplexStructure (TangentSpace I x)}
    (hJ : (h.symplecticFormAt x).Tames J) (a ξ : TangentSpace I x) :
    σ.val x ![a, ξ] =
      (h.symplecticFormAt x).symmetrizedBilinForm J ξ (hJ.gradientOperator a) / 2 := by
  rw [hJ.symmetrizedBilinForm_gradientOperator_right, h.symplecticFormAt_apply,
    SmoothBundleForm.eval₂_apply]
  ring

variable {H : ℝ → M → ℝ} {w : ℝ × ℝ → M}

/-- *The weak gradient of the contractible action for tame almost complex structures.* Let {lean}`σ`
be a nondegenerate weakly exact two-form, {lean}`H` a jointly $`C^1` time-dependent Hamiltonian and
{lean}`w` a $`C^2` variation through loops, $`1`-periodic in $`t`, whose loop $`w (s_0, \cdot)` has
a cap. Let $`J_t` be almost complex structures on $`T_{w(s_0, t)} M` tamed by {lean}`σ`, with
symmetric metrics $`g_s` and gradient operators $`A_t`. Then the action of the loops $`w (s, \cdot)`
has derivative $`\int_0^1 g_s(\partial_s w, A_t (\partial_t w - X_{H_t}(w))) / 2 \, dt` at
{lean}`s₀`, with all terms taken at $`(s_0, t)`. -/
theorem SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_tames
    (h : σ.IsNondegenerate) (hw : IsWeaklyExact σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 w)
    (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) {s₀ : ℝ}
    (hcap : ∃ u, IsCap I u fun t ↦ w (s₀, t))
    {J : (t : ℝ) → AlmostComplexStructure (TangentSpace I (w (s₀, t)))}
    (hJ : ∀ t, (h.symplecticFormAt (w (s₀, t))).Tames (J t)) :
    HasDerivAt (fun s ↦ contractibleLoopAction σ.val H fun t ↦ w (s, t))
      (∫ t in 0..1, (h.symplecticFormAt (w (s₀, t))).symmetrizedBilinForm (J t)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0))
        ((hJ t).gradientOperator (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) -
          σ.hamiltonianVectorField (H t) (w (s₀, t)))) / 2) s₀ :=
  (h.hasDerivAt_contractibleLoopAction hw hH hwc hper hcap).congr_deriv <|
    intervalIntegral.integral_congr fun t _ ↦
      h.apply_eq_symmetrizedBilinForm_gradientOperator (hJ t) _ _

/-- *The gradient of the contractible action for compatible almost complex structures.* Under the
hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_tames`, if every
$`J_t` is compatible with {lean}`σ`, the action of the loops $`w (s, \cdot)` has derivative
$`\int_0^1 g_{J_t}(J_t (\partial_t w - X_{H_t}(w)), \partial_s w) \, dt` at {lean}`s₀` for the
metric $`g_{J_t} = \sigma(\cdot, J_t \cdot)`, with all terms taken at $`(s_0, t)`. This is a
weak-gradient pairing formula along the single loop $`w (s_0, \cdot)`: reading
$`J_t (\gamma' - X_{H_t}(\gamma))` as the $`L^2` gradient of the action needs in addition a smooth
$`1`-periodic family $`J_t` defined on {lean}`M`, which is not assumed here. -/
theorem SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction_of_compatible
    (h : σ.IsNondegenerate) (hw : IsWeaklyExact σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 w)
    (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) {s₀ : ℝ}
    (hcap : ∃ u, IsCap I u fun t ↦ w (s₀, t))
    {J : (t : ℝ) → AlmostComplexStructure (TangentSpace I (w (s₀, t)))}
    (hJ : ∀ t, (h.symplecticFormAt (w (s₀, t))).Compatible (J t)) :
    HasDerivAt (fun s ↦ contractibleLoopAction σ.val H fun t ↦ w (s, t))
      (∫ t in 0..1, (h.symplecticFormAt (w (s₀, t))).associatedBilinForm (J t)
        (J t (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) -
          σ.hamiltonianVectorField (H t) (w (s₀, t))))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0))) s₀ := by
  refine (h.hasDerivAt_contractibleLoopAction_of_tames hw hH hwc hper hcap
    fun t ↦ (hJ t).tames).congr_deriv (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [(hJ t).gradientOperator_eq, (hJ t).symmetrizedBilinForm_apply,
    SymplecticForm.associatedBilinForm_apply, (hJ t).associatedBilinForm_apply_swap]
  ring

/-- *The weak gradient of the action relative to a reference loop for tame almost complex
structures.* Let {lean}`σ` be a nondegenerate two-form vanishing on tori, {lean}`H` a jointly $`C^1`
time-dependent Hamiltonian and {lean}`w` a smooth variation through loops, $`1`-periodic in $`t`,
whose loop $`w (s_0, \cdot)` is joined to the reference loop {lean}`γ₀` by a smooth cylinder. Let
$`J_t` be almost complex structures on $`T_{w(s_0, t)} M` tamed by {lean}`σ`, with symmetric metrics
$`g_s` and gradient operators $`A_t`. Then the action of the loops $`w (s, \cdot)` relative to
{lean}`γ₀` has derivative $`\int_0^1 g_s(\partial_s w, A_t (\partial_t w - X_{H_t}(w))) / 2 \, dt`
at {lean}`s₀`, with all terms taken at $`(s_0, t)`. -/
theorem SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction_of_tames
    {γ₀ : ℝ → M} (h : σ.IsNondegenerate) (hT : VanishesOnTori σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w)
    (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) {s₀ : ℝ}
    (hcyl : ∃ u, IsSmoothCylinder I (fun t ↦ w (s₀, t)) γ₀ u)
    {J : (t : ℝ) → AlmostComplexStructure (TangentSpace I (w (s₀, t)))}
    (hJ : ∀ t, (h.symplecticFormAt (w (s₀, t))).Tames (J t)) :
    HasDerivAt (fun s ↦ σ.referenceAction H γ₀ fun t ↦ w (s, t))
      (∫ t in 0..1, (h.symplecticFormAt (w (s₀, t))).symmetrizedBilinForm (J t)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0))
        ((hJ t).gradientOperator (mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) -
          σ.hamiltonianVectorField (H t) (w (s₀, t)))) / 2) s₀ :=
  (h.hasDerivAt_referenceAction hT hH hwc hper hcyl).congr_deriv <|
    intervalIntegral.integral_congr fun t _ ↦
      h.apply_eq_symmetrizedBilinForm_gradientOperator (hJ t) _ _

end TauCeti
