/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of inner products moved by a measure-preserving map

Moving two functions $`v` and $`w` by a measure-preserving measurable embedding $`g` and their
values by a linear isometry $`R` preserves the integral of their pointwise inner product: the
integral of $`\langle (R \circ v \circ g)(z), (R \circ w \circ g)(z) \rangle` against $`\mu` is that
of $`\langle v(z), w(z) \rangle` against $`\nu`
({forward}`MeasureTheory.MeasurePreserving.integral_inner_comp_comp`). No integrability is needed,
since the change of variables {name}`MeasureTheory.MeasurePreserving.integral_comp` holds for every
integrand. Functions given by almost-everywhere representatives, such as $`L^2` classes, are handled
by {name}`MeasureTheory.integral_congr_ae` at the call site.

Set integrals over preimages are computed by
{forward}`MeasureTheory.MeasurePreserving.setIntegral_preimage`: the integral of $`f \circ g` over
{forward_lean}`g ⁻¹' t` is that of $`f` over $`t`, for any measure-preserving $`g`, not necessarily
an embedding.

For a measure-preserving measurable equivalence $`e`, {name}`Function.invFun` applied to $`e` is
{name}`MeasurableEquiv.symm` of $`e`, so precomposing with it preserves integrability and integrals
({forward}`MeasureTheory.MeasurePreserving.integrable_comp_invFun`,
{forward}`MeasureTheory.MeasurePreserving.integral_comp_invFun`). This is the form
$`\omega \circ (\varphi t)^{-1}` in which a density is transported by the time maps $`\varphi t` of
a flow.
-/

public section

open scoped InnerProductSpace

namespace MeasureTheory

variable {α β 𝕜 E F G : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- *Change of variables for an inner-product pairing.* Moving both functions by a
measure-preserving measurable embedding {lean}`g` and their values by a linear isometry {lean}`R`
preserves the integral of their pointwise inner product. -/
theorem MeasurePreserving.integral_inner_comp_comp {g : α → β} (hg : MeasurePreserving g μ ν)
    (hge : MeasurableEmbedding g) (R : E →ₗᵢ[𝕜] F) (v w : β → E) :
    ∫ z, ⟪(R ∘ v ∘ g) z, (R ∘ w ∘ g) z⟫_𝕜 ∂μ = ∫ z, ⟪v z, w z⟫_𝕜 ∂ν := by
  simp only [Function.comp_apply, LinearIsometry.inner_map_map]
  exact hg.integral_comp hge fun z ↦ ⟪v z, w z⟫_𝕜

/-- The integral of $`f \circ g` over the preimage {lean}`g ⁻¹' t` is the integral of {lean}`f` over
{lean}`t`. Unlike Mathlib's {name}`MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, the
map need not be a measurable embedding, but {lean}`f` must be almost everywhere strongly measurable
on {lean}`t`. -/
theorem MeasurePreserving.setIntegral_preimage [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : α → β} (hg : MeasurePreserving g μ ν) {t : Set β} (ht : MeasurableSet t) {f : β → G}
    (hf : AEStronglyMeasurable f (ν.restrict t)) :
    ∫ x in g ⁻¹' t, f (g x) ∂μ = ∫ y in t, f y ∂ν := by
  have hgt := hg.restrict_preimage ht
  rw [← hgt.map_eq] at hf ⊢
  exact (integral_map hgt.measurable.aemeasurable hf).symm

/-- Precomposing with {lean}`Function.invFun e` of a measure-preserving measurable equivalence
{lean}`e`, that is with {lean}`e.symm`, preserves integrals. -/
theorem MeasurePreserving.integral_comp_invFun [NormedAddCommGroup G]
    [NormedSpace ℝ G] [Nonempty α] {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (f : α → G) :
    ∫ y, f (Function.invFun e y) ∂ν = ∫ x, f x ∂μ := by
  rw [Function.invFun_eq_of_injective_of_rightInverse e.injective e.apply_symm_apply]
  exact (he.symm e).integral_comp e.symm.measurableEmbedding f

/-- Precomposing with {lean}`Function.invFun e` of a measure-preserving measurable equivalence
{lean}`e`, that is with {lean}`e.symm`, preserves integrability. -/
theorem MeasurePreserving.integrable_comp_invFun [NormedAddCommGroup G]
    [Nonempty α] {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) {f : α → G} (hf : Integrable f μ) :
    Integrable (fun y ↦ f (Function.invFun e y)) ν := by
  rw [Function.invFun_eq_of_injective_of_rightInverse e.injective e.apply_symm_apply]
  exact ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hf

end MeasureTheory
