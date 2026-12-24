/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Seamed
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of the action relative to a reference loop and its critical loops

Let $`\sigma` be a nondegenerate two-form on a manifold $`M` which vanishes on tori
({name}`TauCeti.VanishesOnTori`, the area half of symplectic atoroidality),
$`H : \mathbb{R} \to M \to \mathbb{R}` a time-dependent Hamiltonian and $`\gamma_0` a reference
loop. The action of a loop $`\gamma` relative to $`\gamma_0`,

$`\mathcal{A}_H(\gamma) = \int \Gamma^* \sigma - \int_0^1 H(t, \gamma(t))\, dt`

for a smooth cylinder $`\Gamma` from $`\gamma` to $`\gamma_0`
({name}`TauCeti.SmoothTwoForm.referenceAction`), does not depend on the cylinder. Choosing one
reference loop in each free homotopy class, it is the action functional on the whole free loop
space, not only on contractible loops. This file computes its derivative along a smooth *variation
through loops*, a smooth map $`w : \mathbb{R} \times \mathbb{R} \to M`, $`1`-periodic in its second
coordinate $`t`, with loops $`\gamma_s = w (s, \cdot)`.

If the loop $`\gamma_{s_0}` is joined to $`\gamma_0` by a smooth cylinder $`\Gamma`, so is every
loop $`\gamma_s`: run through the variation from $`\gamma_s` to $`\gamma_{s_0}`, then through
$`\Gamma`. The area term of $`\mathcal{A}_H(\gamma_s)` is therefore that of $`\gamma_{s_0}` plus the
area swept out by the variation between $`s` and $`s_0`, and this gives the *first variation
formula*

$`\frac{d}{ds} \mathcal{A}_H(\gamma_s) = \int_0^1 \sigma(\partial_t w - X_{H_t}(w), \partial_s w)\, dt`

({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction`), for Hamiltonian
vector fields $`\iota_{X_{H_t}} \sigma = dH_t`. It has the same form as for the action of
contractible loops
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation")}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_contractibleLoopAction`),
and it is the case $`f = \operatorname{id}` of the first variation formula of the action of
$`f`-seamed paths ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_seamedReferenceAction`),
through {name}`TauCeti.SmoothTwoForm.seamedReferenceAction_id`; so is the criticality of the
$`1`-periodic orbits.

A loop $`\gamma` is a *critical point of the action* relative to $`\gamma_0`
({forward}`TauCeti.SmoothTwoForm.IsReferenceActionCritical`) when it is a smooth loop joined to
$`\gamma_0` by a smooth cylinder and the derivative at $`s = 0` of $`\mathcal{A}_H(\gamma_s)`
vanishes for every smooth variation through loops starting at $`\gamma`. The $`1`-periodic orbits of
$`X_H` are critical, and conversely, for a Hamiltonian which is $`1`-periodic in time on a manifold
without boundary modelled on a finite-dimensional space, every critical loop is a $`1`-periodic
orbit, by the chart-variation argument of
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.LoopVariation`. So the critical loops are exactly
the smooth $`1`-periodic orbits of $`X_H` joined to $`\gamma_0` by a smooth cylinder
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isReferenceActionCritical_iff`). These are the
generators, in the free homotopy class of $`\gamma_0`, of the Floer complex of an atoroidal
manifold.

## Main definitions

* {forward_lean (ns := TauCeti)}`SmoothTwoForm.IsReferenceActionCritical σ H γ₀ γ`: $`\gamma` is
  a critical point of the action relative to $`\gamma_0`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction`: the first variation
  formula.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isReferenceActionCritical_iff`: the critical
  points of the action relative to $`\gamma_0` are the $`1`-periodic orbits joined to $`\gamma_0` by
  a smooth cylinder.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the action functional on loops in a fixed free homotopy class).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2.
-/

public section

noncomputable section

open Function Set
open scoped Manifold Interval ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ} {γ₀ γ : ℝ → M} {w : ℝ × ℝ → M}

/-! ### The first variation formula -/

variable [FiniteDimensional ℝ E]

/-- *The first variation of the action relative to a reference loop.* Let {lean}`σ` be a
nondegenerate two-form vanishing on tori, {lean}`H` a jointly $`C^1` time-dependent Hamiltonian and
{lean}`w` a smooth variation through loops, $`1`-periodic in $`t`, whose loop $`w (s_0, \cdot)` is
joined to the reference loop {lean}`γ₀` by a smooth cylinder. Then the action of the loops
$`w (s, \cdot)` relative to {lean}`γ₀` has derivative
$`\int_0^1 \sigma(\partial_t w - X_{H_t}(w), \partial_s w)\, dt` at {lean}`s₀`, with all terms taken
at $`(s_0, t)`. -/
theorem SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction (h : σ.IsNondegenerate)
    (hT : VanishesOnTori σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z)
    {s₀ : ℝ} (hcyl : ∃ u, IsSmoothCylinder I (fun t ↦ w (s₀, t)) γ₀ u) :
    HasDerivAt (fun s ↦ σ.referenceAction H γ₀ fun t ↦ w (s, t))
      (∫ t in 0..1, σ.val (w (s₀, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (s₀, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)]) s₀ := by
  simp only [← seamedReferenceAction_id]
  exact h.hasDerivAt_seamedReferenceAction ((vanishesOnSeamedTori_id_iff _).mpr hT) hH hwc
    (fun s ↦ by simpa using hper (s, 0)) (by simpa only [isSmoothSeamedCylinder_id_iff] using hcyl)

/-! ### Critical loops of the action -/

variable (σ H γ₀ γ) in
/-- A loop {lean}`γ` is a *critical point of the action relative to the reference loop* {lean}`γ₀`
when it is a $`1`-periodic smooth loop joined to {lean}`γ₀` by a smooth cylinder and, for every
smooth variation $`w` through loops starting at {lean}`γ`, the action $`\mathcal{A}_H(w (s, \cdot))`
relative to {lean}`γ₀` has derivative $`0` at $`s = 0`. -/
structure SmoothTwoForm.IsReferenceActionCritical : Prop where
  /-- A critical loop is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ
  /-- A critical loop is $`1`-periodic. -/
  apply_add_one : ∀ t, γ (t + 1) = γ t
  /-- A critical loop is joined to the reference loop by a smooth cylinder. -/
  exists_isSmoothCylinder : ∃ u, IsSmoothCylinder I γ γ₀ u
  /-- The action is stationary along every variation through loops. -/
  hasDerivAt : ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w →
    (∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) → (∀ t, w (0, t) = γ t) →
    HasDerivAt (fun s ↦ σ.referenceAction H γ₀ fun t ↦ w (s, t)) 0 0

/-- Along a smooth variation through loops of a loop {lean}`γ` joined to {lean}`γ₀` by a smooth
cylinder, the action of the loops relative to {lean}`γ₀` has at $`s = 0` the derivative given by the
first variation formula. -/
private theorem SmoothTwoForm.IsNondegenerate.hasDerivAt_referenceAction_zero
    (h : σ.IsNondegenerate) (hT : VanishesOnTori σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hcyl : ∃ u, IsSmoothCylinder I γ γ₀ u)
    (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hper : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z)
    (h0 : ∀ t, w (0, t) = γ t) :
    HasDerivAt (fun s ↦ σ.referenceAction H γ₀ fun t ↦ w (s, t))
      (∫ t in 0..1, σ.val (w (0, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (0, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)]) 0 :=
  h.hasDerivAt_referenceAction hT hH hwc hper (funext h0 ▸ hcyl)

/-- *The $`1`-periodic orbits are critical points of the action.* For a nondegenerate two-form
vanishing on tori and a jointly $`C^1` Hamiltonian, a smooth loop joined to {lean}`γ₀` by a smooth
cylinder which is a $`1`-periodic orbit of $`X_H` is a critical point of the action relative to
{lean}`γ₀`. -/
theorem SmoothTwoForm.IsNondegenerate.isReferenceActionCritical (h : σ.IsNondegenerate)
    (hT : VanishesOnTori σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hcyl : ∃ u, IsSmoothCylinder I γ γ₀ u)
    (horbit : γ ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1) :
    σ.IsReferenceActionCritical H γ₀ γ where
  contMDiff := hγ
  apply_add_one := (mem_periodicSolutions.mp horbit).2
  exists_isSmoothCylinder := hcyl
  hasDerivAt w hwc hper h0 := by
    simp only [← seamedReferenceAction_id]
    exact (h.isSeamedReferenceActionCritical ((vanishesOnSeamedTori_id_iff _).mpr hT) hH hγ
      (by simpa only [isSmoothSeamedCylinder_id_iff] using hcyl)
      fun t _ ↦ (mem_periodicSolutions.mp horbit).1 t).hasDerivAt hwc
      (fun s ↦ by simpa using hper (s, 0)) h0

/-- *Critical points of the action are $`1`-periodic orbits.* Let {lean}`σ` be a nondegenerate
two-form vanishing on tori on a manifold without boundary modelled on a finite-dimensional space,
and {lean}`H` a jointly $`C^1` Hamiltonian, $`1`-periodic in time. Then a critical point of the
action relative to a reference loop is a $`1`-periodic orbit of $`X_H`. -/
theorem SmoothTwoForm.IsReferenceActionCritical.mem_periodicSolutions [I.Boundaryless]
    (hc : σ.IsReferenceActionCritical H γ₀ γ) (h : σ.IsNondegenerate) (hT : VanishesOnTori σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hP : ∀ t, H (t + 1) = H t) :
    γ ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1 :=
  h.mem_periodicSolutions_of_forall_integral_eq_zero hH hP (n := ⊤) le_top hc.contMDiff
    hc.apply_add_one fun _ hwc hper h0 ↦
      (h.hasDerivAt_referenceAction_zero hT hH hc.exists_isSmoothCylinder hwc hper h0).unique
        (hc.hasDerivAt hwc hper h0)

/-- *The critical points of the action relative to a reference loop are the $`1`-periodic orbits.*
Let {lean}`σ` be a nondegenerate two-form vanishing on tori on a manifold without boundary modelled
on a finite-dimensional space, and {lean}`H` a jointly $`C^1` Hamiltonian, $`1`-periodic in time. A
smooth loop joined to the reference loop {lean}`γ₀` by a smooth cylinder is a critical point of the
action relative to {lean}`γ₀` exactly when it is a $`1`-periodic orbit of $`X_H`. -/
theorem SmoothTwoForm.IsNondegenerate.isReferenceActionCritical_iff [I.Boundaryless]
    (h : σ.IsNondegenerate) (hT : VanishesOnTori σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hP : ∀ t, H (t + 1) = H t)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hcyl : ∃ u, IsSmoothCylinder I γ γ₀ u) :
    σ.IsReferenceActionCritical H γ₀ γ ↔
      γ ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1 :=
  ⟨fun hc ↦ hc.mem_periodicSolutions h hT hH hP, h.isReferenceActionCritical hT hH hγ hcyl⟩

end TauCeti
