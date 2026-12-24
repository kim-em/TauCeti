/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.LinearSurjection
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of first-order local Sobolev classes by submersions

Let $`E_0` and $`E` be finite-dimensional real normed spaces with additive Haar measures,
$`\Omega \subseteq E` and $`\Omega_0 \subseteq E_0` open, and $`\theta : E_0 \to E` a $`C^1` map on
$`\Omega_0` with surjective derivative at every point of $`\Omega_0` and
$`\theta(\Omega_0) \subseteq \Omega`. Precomposition with $`\theta` maps
$`W^{1,p}_{\mathrm{loc}}(\Omega; F)` into $`W^{1,p}_{\mathrm{loc}}(\Omega_0; F)`
({forward}`TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective_fderiv`). A submersion need not be
injective or proper, and $`E_0` and $`E` may have different dimensions. The corresponding statement
for local $`L^p` classes is
{name (scope := "TauCeti.MeasureTheory.Function.MemLpLoc.Submersion")}`TauCeti.MemLpLoc.comp_contDiffOn_of_surjective_fderiv`.
The weak derivative is given by the chain rule: if $`u` has weak derivative $`Du` on $`\Omega`, then
$`u \circ \theta` has weak derivative $`x \mapsto Du(\theta(x)) \circ D\theta(x)` on $`\Omega_0`
({forward}`TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`). For the projection
$`\theta(x, t) = x` this is {name}`TauCeti.HasWeakFDerivOn.comp_fst`: the weak derivative at
$`(x, t)` sends $`(h, s)` to $`Du(x)(h)`, and the derivative in the added variable is zero.

The proof first treats linear maps. For the projection {name}`Prod.fst` from
$`E_1 \times E_2` to $`E_1`, the local $`L^p` condition is {name}`TauCeti.MemLpLoc.comp_fst`
and the weak derivative is supplied by {name}`TauCeti.HasWeakFDerivOn.comp_fst`
({forward}`TauCeti.MemW1pLoc.comp_fst`). A surjective
linear map $`A` is the first coordinate of the linear equivalence
{name}`ContinuousLinearMap.linearCoord` ({forward}`TauCeti.MemW1pLoc.comp_surjective`). Near each
point a submersion is $`A \circ \Psi` for $`A = D\theta(x_0)` and a $`C^1` map $`\Psi` with
invertible derivative ({name}`ContDiffOn.exists_straightening_of_surjective_fderiv`), so
$`u \circ \theta = (u \circ A) \circ \Psi` is a change of variables
({name}`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`). Membership is local
({name}`TauCeti.memW1pLoc_iff_locally`).

## Main results

* {forward}`TauCeti.MemW1pLoc.comp_fst`: pullback along the first projection.
* {forward}`TauCeti.MemW1pLoc.comp_surjective`: pullback along a surjective linear map.
* {forward}`TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective_fderiv`: pullback along a $`C^1`
  submersion.
* {forward}`TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`: the weak chain rule along
  a $`C^1` submersion.
-/

public section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

section Linear

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : E₁ → F}

/-- *Pullback along the first projection.* If {lean}`u` belongs to $`W^{1,p}_{\mathrm{loc}}(V; F)`,
then $`(x_1, x_2) \mapsto u x_1` belongs to $`W^{1,p}_{\mathrm{loc}}(V \times E_2; F)`. -/
theorem MemW1pLoc.comp_fst {μ₁ : Measure E₁} [μ₁.IsAddHaarMeasure] {μ₂ : Measure E₂}
    [μ₂.IsAddHaarMeasure] {V : Opens E₁} (hu : MemW1pLoc p V u μ₁) :
    MemW1pLoc p (Opens.comap (ContinuousMap.fst : C(E₁ × E₂, E₁)) V) (fun x ↦ u x.1)
      (μ₁.prod μ₂) := by
  obtain ⟨Du, hDu, hDup⟩ := hu.exists_hasWeakFDerivOn
  have hV : (Opens.comap (ContinuousMap.fst : C(E₁ × E₂, E₁)) V : Set (E₁ × E₂)) =
      Prod.fst ⁻¹' (V : Set E₁) := Opens.coe_comap _ _
  refine memW1pLoc_iff.2 ⟨hV ▸ hu.memLpLoc.comp_fst, _, hDu.comp_fst, ?_⟩
  rw [hV]
  exact (hDup.comp_fst (ν := μ₂)).clm_comp
    ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ F).flip (ContinuousLinearMap.fst ℝ E₁ E₂))

/-- *Pullback along a surjective linear map.* If {lean}`u` belongs to
$`W^{1,p}_{\mathrm{loc}}(\Omega; F)` and $`A : E_2 \to E_1` is a surjective linear map, then
$`u \circ A` belongs to $`W^{1,p}_{\mathrm{loc}}(A^{-1} \Omega; F)`.
-/
theorem MemW1pLoc.comp_surjective {μ : Measure E₁} [μ.IsAddHaarMeasure] {ν : Measure E₂}
    [ν.IsAddHaarMeasure] {Ω : Opens E₁} (hu : MemW1pLoc p Ω u μ) {A : E₂ →L[ℝ] E₁}
    (hA : Function.Surjective A) :
    MemW1pLoc p (Opens.comap (ContinuousMap.ofClass A) Ω) (u ∘ A) ν := by
  have hp := hu.comp_fst (μ₂ := (Measure.addHaar : Measure (A : E₂ →ₗ[ℝ] E₁).ker))
  have h := hp.comp_continuousLinearEquiv (μ := ν) (A.linearCoord hA)
    (U := Opens.comap (ContinuousMap.ofClass A) Ω) fun x hx ↦ by simpa using hx
  convert h using 1
  ext x
  simp

end Linear

/-! ### Submersions -/

section Submersion

variable {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {μ₀ : Measure E₀} [μ₀.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : E → F}

/-- *Pullback by a $`C^1` submersion.* If {lean}`u` belongs to $`W^{1,p}_{\mathrm{loc}}(\Omega; F)`
and {lean}`θ` is $`C^1` on an open set {lean}`Ω₀`, with surjective derivative at every point of
{lean}`Ω₀`, and maps {lean}`Ω₀` into {lean}`Ω`, then $`u \circ \theta` belongs to
$`W^{1,p}_{\mathrm{loc}}(\Omega_0; F)`. The map {lean}`θ` need not be injective or proper, and the
dimensions of source and target may differ. -/
theorem MemW1pLoc.comp_contDiffOn_of_surjective_fderiv {Ω : Opens E} {Ω₀ : Opens E₀} {θ : E₀ → E}
    (hu : MemW1pLoc p Ω u μ) (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    MemW1pLoc p Ω₀ (fun x ↦ u (θ x)) μ₀ := by
  have : CompleteSpace F := hu.completeSpace
  refine memW1pLoc_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hΩ₁o, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ :=
    hθ.exists_straightening_of_surjective_fderiv Ω₀.isOpen hx₀ (hsurj x₀ hx₀)
  refine ⟨⟨Ω₁, hΩ₁o⟩, hx₀₁, hΩ₁, ?_⟩
  have hv := (hu.comp_surjective (ν := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo
    (Ω' := ⟨Ω₁, hΩ₁o⟩) hΨ hdet fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  simpa only [Function.comp_apply, hAΨ] using hv

/-- *The weak chain rule along a $`C^1` submersion.* If {lean}`u` has weak derivative {lean}`Du` on
an open set {lean}`Ω`, and {lean}`θ` is $`C^1` on an open set {lean}`Ω₀`, with surjective derivative
at every point of {lean}`Ω₀`, and maps {lean}`Ω₀` into {lean}`Ω`, then $`u \circ \theta` has weak
derivative $`x \mapsto Du(\theta(x)) \circ D\theta(x)` (a composition of continuous linear maps) on
{lean}`Ω₀`. -/
theorem HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv {Ω : Opens E} {Ω₀ : Opens E₀}
    {θ : E₀ → E} {Du : E → E →L[ℝ] F} (hu : HasWeakFDerivOn μ Ω u Du)
    (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    HasWeakFDerivOn μ₀ Ω₀ (fun x ↦ u (θ x)) fun x ↦ (Du (θ x)).comp (fderiv ℝ θ x) := by
  have : CompleteSpace F := hu.completeSpace
  refine hasWeakFDerivOn_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hΩ₁o, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ :=
    hθ.exists_straightening_of_surjective_fderiv Ω₀.isOpen hx₀ (hsurj x₀ hx₀)
  refine ⟨⟨Ω₁, hΩ₁o⟩, hx₀₁, ?_⟩
  have hv := (hu.comp_surjective (μ := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo
    (U := ⟨Ω₁, hΩ₁o⟩) hΨ hdet fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  have hfun : (fun x ↦ (u ∘ fderiv ℝ θ x₀) (Ψ x)) = fun x ↦ u (θ x) :=
    funext fun x ↦ by rw [Function.comp_apply, hAΨ]
  rw [hfun] at hv
  refine hv.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem hΩ₁o.measurableSet] with x hx
  have hd : fderiv ℝ θ x = (fderiv ℝ θ x₀).comp (fderiv ℝ Ψ x) := by
    have hθΨ : θ = fderiv ℝ θ x₀ ∘ Ψ := funext fun x ↦ (hAΨ x).symm
    conv_lhs => rw [hθΨ]
    exact (fderiv ℝ θ x₀).fderiv_comp_left
      ((hΨ.differentiableOn one_ne_zero x hx).differentiableAt (hΩ₁o.mem_nhds hx))
  simp only [hAΨ, hd, ContinuousLinearMap.comp_assoc]

end Submersion

end TauCeti
