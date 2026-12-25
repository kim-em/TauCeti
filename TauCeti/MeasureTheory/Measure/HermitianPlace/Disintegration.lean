/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Disintegration.Sum
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew-adjoint indices and fiber-convolution symmetry at a place

At a place $`A` ({name}`TauCeti.HermitianPlace`), the additive homomorphism
{forward}`TauCeti.HermitianPlace.quadricIndex` sends $`r : A` to the skew-adjoint element
$`\tau(\delta, r) - \operatorname{star}(\tau(\delta, r))`. On self-adjoint elements it multiplies by
$`\delta`, so it is a left inverse to the skew-to-self-adjoint map
$`\beta \mapsto \delta^{-1} \beta`. Composing a disintegration integral identity along an
$`A`-valued map with {forward (full := TauCeti.HermitianPlace.quadricIndex)}`quadricIndex` recasts
it in skew-adjoint coordinates ({forward}`TauCeti.HermitianPlace.lintegral_quadricIndex`), and
combining two such identities yields fiber-convolution symmetry
({forward}`TauCeti.HermitianPlace.lintegral_lintegral_quadricIndex_comm`).

## Main definitions and results

* {forward}`TauCeti.HermitianPlace.quadricIndex`: the additive homomorphism
  $`A \to_{+} \operatorname{skewAdjoint}(A)`
  given by $`r \mapsto \tau \delta r - \operatorname{star}(\tau \delta r)`, with
  {forward (full := TauCeti.HermitianPlace.coe_quadricIndex)}`coe_quadricIndex`,
  {forward (full := TauCeti.HermitianPlace.coe_quadricIndex_of_isSelfAdjoint)}`coe_quadricIndex_of_isSelfAdjoint`,
  and {forward (full := TauCeti.HermitianPlace.quadricIndex_δ_inv_mul)}`quadricIndex_δ_inv_mul`.
* {forward}`TauCeti.HermitianPlace.lintegral_quadricIndex`: recasting a disintegration integral
  formula along an $`A`-valued map into skew-adjoint coordinates.
* {forward}`TauCeti.HermitianPlace.lintegral_lintegral_quadricIndex_comm`: fiber-convolution
  symmetry for s-finite kernels disintegrating measures along $`A`-valued maps at a place.

## Provenance

Adapted from the source's quadric index definition,
the source's disintegration lemma recasting integrals in quadric-index coordinates, and
the source's disintegration commutation lemma for iterated integrals in
[grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean][QuadricBlocks] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache
2.0, Copyright 2026 Anthropic, PBC).

[QuadricBlocks]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

/-! ### Skew-adjoint index of a hermitian value -/

/-- The additive homomorphism $`r \mapsto \tau \delta r - \operatorname{star}(\tau \delta r)` from
{lean}`A` into {lean}`skewAdjoint A` at a place {lean}`P`. When $`r` is self-adjoint, its underlying
element is $`\delta \cdot r` ({forward}`TauCeti.HermitianPlace.coe_quadricIndex_of_isSelfAdjoint`).
-/
def quadricIndex : A →+ skewAdjoint A :=
  let f := AddMonoidHom.mulLeft (P.τ * P.δ)
  (f - (starAddEquiv : A ≃+ A).toAddMonoidHom.comp f).codRestrict (skewAdjoint A) fun r ↦ by
    rw [skewAdjoint.mem_iff]
    simp [star_sub, neg_sub]

/-- Unfolding the underlying value of {name}`TauCeti.HermitianPlace.quadricIndex`. -/
theorem coe_quadricIndex (r : A) :
    (P.quadricIndex r : A) = P.τ * P.δ * r - star (P.τ * P.δ * r) :=
  (rfl)

/-- For a self-adjoint {lean}`r`, the underlying element of {lean}`P.quadricIndex r` is
$`\delta \cdot r`. -/
theorem coe_quadricIndex_of_isSelfAdjoint {r : A} (hr : IsSelfAdjoint r) :
    (P.quadricIndex r : A) = P.δ * r := by
  rw [coe_quadricIndex, star_mul, star_mul, P.star_δ, hr.star_eq]
  linear_combination (P.δ : A) * r * P.τ_add_star

/-- {lean}`P.quadricIndex` is a left inverse to $`\beta \mapsto \delta^{-1} \cdot \beta` on
skew-adjoint elements. -/
@[simp]
theorem quadricIndex_δ_inv_mul (β : skewAdjoint A) :
    P.quadricIndex (↑P.δ⁻¹ * (β : A)) = β := by
  ext
  have h : IsSelfAdjoint (↑P.δ⁻¹ * (β : A)) :=
    isSelfAdjoint_smul_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr P.star_δ_inv) β.property
  rw [P.coe_quadricIndex_of_isSelfAdjoint h, Units.mul_inv_cancel_left]

/-- {name}`TauCeti.HermitianPlace.quadricIndex` is continuous. -/
@[fun_prop]
theorem continuous_quadricIndex [ContinuousStar A] : Continuous P.quadricIndex := by
  rw [continuous_induced_rng]
  have h :
      ((↑) : skewAdjoint A → A) ∘ P.quadricIndex = fun r ↦ P.τ * P.δ * r - star (P.τ * P.δ * r) :=
    funext P.coe_quadricIndex
  rw [h]
  fun_prop

/-- {name}`TauCeti.HermitianPlace.quadricIndex` is measurable. -/
@[fun_prop]
theorem measurable_quadricIndex [ContinuousStar A] [BorelSpace A] : Measurable P.quadricIndex :=
  P.continuous_quadricIndex.measurable

/-! ### Disintegration in skew-adjoint coordinates and symmetry -/

/-- Rewriting a disintegration integral formula along an {lean}`A`-valued map $`q : X \to A` into
skew-adjoint coordinates via {name}`TauCeti.HermitianPlace.quadricIndex`. -/
theorem lintegral_quadricIndex [ContinuousStar A] [BorelSpace A] {X : Type*} [MeasurableSpace X]
    {q : X → A} {μ : Measure X} {l : skewAdjoint A → Measure X}
    (hl : ∀ f : A × X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (q x, x) ∂μ = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν)
    {G : skewAdjoint A × X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (P.quadricIndex (q x), x) ∂μ = ∫⁻ β, ∫⁻ x, G (β, x) ∂l β ∂P.ν := by
  simpa only [P.quadricIndex_δ_inv_mul] using
    hl (fun p ↦ G (P.quadricIndex p.1, p.2))
      (hG.comp (P.measurable_quadricIndex.prodMap measurable_id))

/-- *Fiber-convolution symmetry at a place*: if s-finite kernels {lean}`l` and {lean}`l'` satisfy
the disintegration integral formulas for {lean}`μ` along $`q : X \to A` and {lean}`μ'` along
$`q' : Y \to A`, then for every skew-adjoint {lean}`β` and every measurable
$`f : X \times Y \to \mathbb{R}\ge0\infty`, integrating $`f(y, z)` against
$`l'(\beta - \operatorname{quadricIndex}_P(q(y)))` and then {lean}`μ` equals integrating $`f(y, z)`
against $`l(\beta - \operatorname{quadricIndex}_P(q'(z)))` and then {lean}`μ'`. -/
theorem lintegral_lintegral_quadricIndex_comm [ContinuousStar A] [BorelSpace A]
    [P.ν.IsNegInvariant] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {q : X → A} {q' : Y → A} {μ : Measure X} {μ' : Measure Y}
    {l : Kernel (skewAdjoint A) X} {l' : Kernel (skewAdjoint A) Y}
    [IsSFiniteKernel l] [IsSFiniteKernel l']
    (hl : ∀ f : A × X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (q x, x) ∂μ = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν)
    (hl' : ∀ f : A × Y → ℝ≥0∞, Measurable f →
      ∫⁻ y, f (q' y, y) ∂μ' = ∫⁻ β, ∫⁻ y, f (↑P.δ⁻¹ * β, y) ∂l' β ∂P.ν)
    (β : skewAdjoint A) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ z, f (y, z) ∂l' (β - P.quadricIndex (q y)) ∂μ =
      ∫⁻ z, ∫⁻ y, f (y, z) ∂l (β - P.quadricIndex (q' z)) ∂μ' :=
  TauCeti.lintegral_lintegral_sub_comm (fun _ hF ↦ P.lintegral_quadricIndex hl hF)
    (fun _ hF ↦ P.lintegral_quadricIndex hl' hF) β hf

end TauCeti.HermitianPlace
