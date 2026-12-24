/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension by zero of weak derivatives

Extending a weakly differentiable function by zero across $`\partial\Omega` destroys weak
differentiability in general: the jump along the boundary contributes a singular term that no
locally integrable function represents. If the value and derivative vanish almost everywhere off a
closed set $`K` with $`V \cap K \subseteq \Omega`, they extend by zero from $`\Omega` to $`V`. This
permits the support to meet the boundary of $`V`, avoiding only the artificial boundary introduced
by localization.

The compact-support case follows by taking $`V = \top`: when $`K` is compact and contained in
$`\Omega`, the extension is weakly differentiable on the whole space. No regularity of
$`\partial\Omega` is assumed.

## The argument

Each test function $`\varphi` on $`V` is localized near its compact support intersected with $`K`. A
smooth cutoff $`\chi` equal to $`1` on a neighbourhood of this intersection and compactly supported
inside $`\Omega` ({name}`IsCompact.exists_contDiff_cutoff`) turns $`\chi \varphi` into a test
function on $`\Omega`. The cutoff leaves both test pairings unchanged where the value and derivative
can be nonzero. The compact-support statements
{forward}`TauCeti.HasWeakLineDerivOn.indicator_of_isCompact` and
{forward}`TauCeti.HasWeakFDerivOn.indicator_of_isCompact` are corollaries of
{forward}`TauCeti.HasWeakLineDerivOn.indicator_of_isClosed` and
{forward}`TauCeti.HasWeakFDerivOn.indicator_of_isClosed`.

## Main declarations

* {forward}`TauCeti.HasWeakLineDerivOn.indicator_of_isClosed`: relative directional zero extension.
* {forward}`TauCeti.HasWeakFDerivOn.indicator_of_isClosed`: its Fréchet form.
* {forward}`TauCeti.HasWeakLineDerivOn.indicator_of_isCompact`: whole-space compact-support
  extension.
* {forward}`TauCeti.HasWeakFDerivOn.indicator_of_isCompact`: its Fréchet form.

## References

L. C. Evans, _Partial Differential Equations_, §5.3.3, and H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Lemma 9.5. The relative argument imposes
the support condition only inside the target domain.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {Ω V : Opens E} {u u' : E → F} {v : E} {K : Set E}

omit [FiniteDimensional ℝ E] in
/-- Replacing a test function {lean}`φ` on {lean}`V` by its localization $`\psi = \chi \varphi`
leaves the pairing of {lean}`φ`'s directional derivative with the extension by zero unchanged, where
{lean}`χ` is $`1` near {lean}`tsupport φ ∩ K` and {lean}`ψ` is a test function on {lean}`Ω`. -/
private theorem indicator_lineDeriv_smul_ae_eq (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u x = 0) {φ : 𝓓(V, ℝ)} {ψ : 𝓓(Ω, ℝ)} {χ : E → ℝ}
    (hψ : (ψ : E → ℝ) = χ * (φ : E → ℝ))
    (hone : ∀ x ∈ tsupport (φ : E → ℝ) ∩ K, χ =ᶠ[nhds x] fun _ => (1 : ℝ)) :
    (fun x => lineDeriv ℝ (φ : E → ℝ) x v • (Ω : Set E).indicator u x) =ᵐ[μ]
      fun x => lineDeriv ℝ (ψ : E → ℝ) x v • u x := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu] with x hx
  by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
  · by_cases hxK : x ∈ K
    · have hxΩ := hKV ⟨φ.tsupport_subset hxφ, hxK⟩
      have heq : (ψ : E → ℝ) =ᶠ[nhds x] (φ : E → ℝ) := by
        filter_upwards [hone x ⟨hxφ, hxK⟩] with y hy
        simp [hψ, hy]
      rw [indicator_of_mem hxΩ, heq.lineDeriv_eq]
    · by_cases hxΩ : x ∈ (Ω : Set E)
      · simp [indicator_of_mem hxΩ, hx hxΩ hxK]
      · rw [indicator_of_notMem hxΩ]
        have hxψ : x ∉ tsupport (ψ : E → ℝ) := fun hxψ =>
          hxΩ (ψ.tsupport_subset hxψ)
        simp [lineDeriv_of_notMem_tsupport hxψ v]
  · have hxψ : x ∉ tsupport (ψ : E → ℝ) := fun hxψ =>
      hxφ (tsupport_mul_subset_right (by rw [hψ, Pi.mul_def] at hxψ; exact hxψ))
    simp [lineDeriv_of_notMem_tsupport hxφ v,
      lineDeriv_of_notMem_tsupport hxψ v]

omit [FiniteDimensional ℝ E] in
/-- Replacing a test function {lean}`φ` on {lean}`V` by its localization $`\psi = \chi \varphi`
leaves the pairing of {lean}`φ` with the extension by zero unchanged, where {lean}`χ` is $`1` near
{lean}`tsupport φ ∩ K` and supported in {lean}`Ω`, and {lean}`ψ` is a test function on {lean}`Ω`. -/
private theorem indicator_smul_ae_eq (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu' : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u' x = 0) {φ : 𝓓(V, ℝ)} {ψ : 𝓓(Ω, ℝ)} {χ : E → ℝ}
    (hψ : (ψ : E → ℝ) = χ * (φ : E → ℝ))
    (hone : ∀ x ∈ tsupport (φ : E → ℝ) ∩ K, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hχΩ : tsupport χ ⊆ Ω) :
    (fun x => (φ : E → ℝ) x • (Ω : Set E).indicator u' x) =ᵐ[μ]
      fun x => (ψ : E → ℝ) x • u' x := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu'] with x hx
  by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
  · by_cases hxK : x ∈ K
    · simp [hψ, (hone x ⟨hxφ, hxK⟩).eq_of_nhds,
        indicator_of_mem (hKV ⟨φ.tsupport_subset hxφ, hxK⟩)]
    · by_cases hxΩ : x ∈ (Ω : Set E)
      · simp [hψ, indicator_of_mem hxΩ, hx hxΩ hxK]
      · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hxχ => hxΩ (hχΩ hxχ))
        simp [hψ, indicator_of_notMem hxΩ, hχzero]
  · simp [hψ, image_eq_zero_of_notMem_tsupport hxφ]

/-- Weak directional derivatives extend by zero to {lean}`V` if the value and derivative vanish
almost everywhere off a closed {lean}`K` whose intersection with {lean}`V` lies in {lean}`Ω`. No
boundary condition on the part of $`\partial\Omega` outside {lean}`V` is required. -/
theorem HasWeakLineDerivOn.indicator_of_isClosed (h : HasWeakLineDerivOn μ Ω u u' v)
    (hK : IsClosed K) (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u x = 0)
    (hu' : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u' x = 0) :
    HasWeakLineDerivOn μ V ((Ω : Set E).indicator u) ((Ω : Set E).indicator u') v := by
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨h.completeSpace,
    h.locallyIntegrableOn.indicator_of_isClosed Ω.isOpen.measurableSet.nullMeasurableSet
      V.isOpen.isLocallyClosed hK hKV hu,
    h.locallyIntegrableOn_deriv.indicator_of_isClosed
      Ω.isOpen.measurableSet.nullMeasurableSet V.isOpen.isLocallyClosed hK hKV hu', ?_⟩
  intro φ
  -- Only the compact part of the test support that meets `K` needs a cutoff.
  have hC : IsCompact (tsupport (φ : E → ℝ) ∩ K) := φ.hasCompactSupport.inter_right hK
  obtain ⟨χ, hχ, -, hχone, -, hχΩ⟩ := hC.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen
    (fun x hx => hKV ⟨φ.tsupport_subset hx.1, hx.2⟩)
  let ψ : 𝓓(Ω, ℝ) := ⟨χ * (φ : E → ℝ), hχ.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_left.trans hχΩ⟩
  have hψ : (ψ : E → ℝ) = χ * (φ : E → ℝ) := TestFunction.coe_mk
  have hone (x : E) (hx : x ∈ tsupport (φ : E → ℝ) ∩ K) :
      χ =ᶠ[nhds x] fun _ => (1 : ℝ) := hχone x hx
  -- The cutoff leaves both test pairings unchanged where the jet can be nonzero.
  have hleft := indicator_lineDeriv_smul_ae_eq (v := v) hKV hu hψ hone
  have hright := indicator_smul_ae_eq hKV hu' hψ hone hχΩ
  rw [integral_congr_ae hleft, integral_congr_ae hright]
  exact h.integral_lineDeriv_smul_eq_neg_integral_smul ψ

/-- Weak Fréchet derivatives extend by zero from {lean}`Ω` to {lean}`V` when the value and
derivative vanish almost everywhere off a closed {lean}`K` with $`V \cap K \subseteq \Omega`. -/
theorem HasWeakFDerivOn.indicator_of_isClosed {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) (hK : IsClosed K) (hKV : (V : Set E) ∩ K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u x = 0)
    (hU : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → U x = 0) :
    HasWeakFDerivOn μ V ((Ω : Set E).indicator u) ((Ω : Set E).indicator U) := by
  refine hasWeakFDerivOn_iff.2 fun v => ?_
  have hUv : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → U x v = 0 := by
    filter_upwards [hU] with x hx hxK
    simp [hx hxK]
  refine ((h.hasWeakLineDerivOn v).indicator_of_isClosed hK hKV hu hUv).congr_ae_deriv
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

variable {mu : Measure E} {Omega : Opens E}

/-- *Extension by zero of a compactly supported weak directional derivative.* If {lean}`u'` is a
weak derivative of {lean}`u` in the direction {lean}`v` on $`\Omega`, and both vanish almost
everywhere on $`\Omega` outside a compact $`K \subseteq \Omega`, then the zero-extension of
{lean}`u'` is a weak derivative of the zero-extension of {lean}`u` on the whole space.

No regularity of $`\partial\Omega` is used: the cutoff isolating {lean}`K` from $`\partial\Omega` is
what makes the extension weakly differentiable, and it exists for every open $`\Omega`. -/
theorem HasWeakLineDerivOn.indicator_of_isCompact (h : HasWeakLineDerivOn mu Omega u u' v)
    (hK : IsCompact K) (hKO : K ⊆ Omega)
    (hu : ∀ᵐ x ∂mu.restrict Omega, x ∉ K → u x = 0)
    (hu' : ∀ᵐ x ∂mu.restrict Omega, x ∉ K → u' x = 0) :
    HasWeakLineDerivOn mu ⊤ ((Omega : Set E).indicator u) ((Omega : Set E).indicator u') v := by
  exact h.indicator_of_isClosed hK.isClosed (fun _ hx => hKO hx.2) hu hu'

/-- *Extension by zero of a compactly supported weak Fréchet derivative.* The Fréchet form of
{name}`TauCeti.HasWeakLineDerivOn.indicator_of_isCompact`: a weakly differentiable function whose
jet vanishes almost everywhere outside a compact subset of $`\Omega` extends by zero to a weakly
differentiable function on the whole space. -/
theorem HasWeakFDerivOn.indicator_of_isCompact {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn mu Omega u U) (hK : IsCompact K) (hKO : K ⊆ Omega)
    (hu : ∀ᵐ x ∂mu.restrict Omega, x ∉ K → u x = 0)
    (hU : ∀ᵐ x ∂mu.restrict Omega, x ∉ K → U x = 0) :
    HasWeakFDerivOn mu ⊤ ((Omega : Set E).indicator u) ((Omega : Set E).indicator U) := by
  exact h.indicator_of_isClosed hK.isClosed (fun _ hx => hKO hx.2) hu hU

end TauCeti
