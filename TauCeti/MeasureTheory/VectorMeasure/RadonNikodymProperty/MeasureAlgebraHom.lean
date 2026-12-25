/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.MeasureAlgebraHom
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator
import TauCeti.MeasureTheory.Function.Lp.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Representable operators and the Radon–Nikodým property along measure algebra isomorphisms

Let $`\theta` represent a measure-preserving homomorphism of measure algebras from $`\mu` on $`S` to
$`\nu` on $`T` ({name}`TauCeti.IsMeasureAlgebraHom`), and let $`\Theta : L^1(\mu) \to L^1(\nu)` be
the induced linear isometry of scalar $`L^1` spaces
({name}`TauCeti.IsMeasureAlgebraHom.transportL1`), sending $`𝟙_s` to $`𝟙_{\theta s}`. This file
carries representing densities of operators on $`L^1` across $`\Theta`, and deduces that the
Radon–Nikodým property only depends on the measure algebra.

For densities $`g \in L^\infty(\mu; X)` and $`g' \in L^\infty(\nu; X)`, the operator
$`T_{g'} \circ \Theta` is the operator $`T_g` exactly when $`\int_{\theta s} g' = \int_s g` for
every measurable set $`s` of finite measure
({forward}`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_comp_transportL1_eq_iff`): both
sides are continuous linear maps on $`L^1(\mu)`, and on the indicator $`𝟙_s` they take the two set
integrals as values. For a finite measure $`\mu`, the transport of $`g` to $`L^\infty(\nu; X)`
({name}`TauCeti.IsMeasureAlgebraHom.transportLinfty`) preserves set integrals in this way, so it
represents $`T_g \circ \Theta^{-1}` when $`\Theta` is onto
({forward}`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_transportLinfty_transportL1`).

Consequently, if $`\mu` is finite and $`\theta` is onto up to null sets, every bounded operator on
$`L^1(\nu)` is representable as soon as every bounded operator on $`L^1(\mu)` is: an operator $`A`
on $`L^1(\nu)` is represented by the transport of a density representing $`A \circ \Theta`
({forward}`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_surjective`). Through the operator
criterion for σ-finite measures ({name}`TauCeti.representableOperatorMap_surjective_iff`), a Banach
space then has the Radon–Nikodým property with respect to $`\mu` if and only if it has it with
respect to $`\nu` ({forward}`TauCeti.IsMeasureAlgebraHom.hasRNPWith_iff`). An isomorphism of measure
algebras need not come from a map of points; for instance a separable atomless probability measure
algebra is isomorphic to that of Lebesgue measure on the unit interval.

## Main results

* {forward}`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_comp_transportL1_eq_iff`: the
  set-integral criterion for $`T_{g'} \circ \Theta = T_g`.
* {forward}`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_transportLinfty_transportL1`:
  $`T_{\theta g} (\Theta \varphi) = T_g \varphi` for the transported density $`\theta g` on a finite
  measure space.
* {forward}`TauCeti.IsMeasureAlgebraHom.representableOperatorMap_surjective`: representability of
  all bounded operators on $`L^1` passes along an isomorphism of measure algebras.
* {forward}`TauCeti.IsMeasureAlgebraHom.hasRNPWith_iff`: the Radon–Nikodým property with respect to
  measures with isomorphic measure algebras.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Definition 1.3.15, Theorem 1.3.16 and the proof of Theorem 1.3.26.
* D. H. Fremlin, _Measure Theory_, Volume 3, Torres Fremlin, 2002, §365 ($`L^1` of a measure
  algebra).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

namespace IsMeasureAlgebraHom

variable {S T X : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S} {ν : Measure T}
  {θ : Set S → Set T} [NormedAddCommGroup X] [NormedSpace ℝ X]

section RepresentableOperator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [CompleteSpace 𝕜]
  [NormedSpace 𝕜 X] [SMulCommClass ℝ 𝕜 X] [CompleteSpace X] (hθ : IsMeasureAlgebraHom θ μ ν)
include hθ

/-- *Representing densities across a homomorphism of measure algebras.* For
$`g \in L^\infty(\mu; X)` and $`g' \in L^\infty(\nu; X)`, the operator represented by {lean}`g'`,
composed with the transport $`L^1(\mu) \to L^1(\nu)`, is the operator represented by {lean}`g` if
and only if $`\int_{\theta s} g' = \int_s g` for every measurable set $`s` of finite measure. -/
theorem representableOperatorMap_comp_transportL1_eq_iff {g : Lp X ∞ μ} {g' : Lp X ∞ ν} :
    (representableOperatorMap 𝕜 g').comp
        (hθ.transportL1 𝕜 : Lp 𝕜 1 μ →ₗᵢ[𝕜] Lp 𝕜 1 ν).toContinuousLinearMap =
      representableOperatorMap 𝕜 g ↔
      ∀ s, MeasurableSet s → μ s ≠ ∞ → ∫ t in θ s, g' t ∂ν = ∫ a in s, g a ∂μ := by
  refine ⟨fun h s hs hμs ↦ ?_,
    fun h ↦ ContinuousLinearMap.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs c ↦ ?_⟩
  · simpa using congr($h (indicatorConstLp 1 hs hμs (1 : 𝕜)))
  · simp [h s hs hμs]

/-- On a finite measure space, the transport $`\theta g \in L^\infty(\nu; X)` of a density
$`g \in L^\infty(\mu; X)` represents the operator represented by {lean}`g`, read through the
transport of $`L^1`: $`T_{\theta g} (\Theta \varphi) = T_g \varphi`. -/
@[simp]
theorem representableOperatorMap_transportLinfty_transportL1 [IsFiniteMeasure μ] (g : Lp X ∞ μ)
    (φ : Lp 𝕜 1 μ) :
    representableOperatorMap 𝕜 (hθ.transportLinfty 𝕜 g) (hθ.transportL1 𝕜 φ) =
      representableOperatorMap 𝕜 g φ :=
  DFunLike.congr_fun (hθ.representableOperatorMap_comp_transportL1_eq_iff.2
    fun _ hs hμs ↦ hθ.setIntegral_transportLinfty hs hμs g) φ

/-- *Representable operators along an isomorphism of measure algebras.* Let {lean}`μ` be finite, and
let every measurable set of finite {lean}`ν`-measure agree up to a null set with an image
$`\theta s`. If every bounded operator on scalar $`L^1(\mu)` is represented by a density in
$`L^\infty(\mu; X)`, then every bounded operator on scalar $`L^1(\nu)` is represented by a density
in $`L^\infty(\nu; X)`. -/
theorem representableOperatorMap_surjective [IsFiniteMeasure μ]
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t)
    (h : Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ))) :
    Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := ν)) := by
  intro A
  obtain ⟨g, hg⟩ := h (A.comp (hθ.transportL1 𝕜).toContinuousLinearMap)
  refine ⟨hθ.transportLinfty 𝕜 g, ContinuousLinearMap.ext fun ψ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := hθ.transportL1_surjective (𝕜 := 𝕜) hsurj ψ
  rw [representableOperatorMap_transportLinfty_transportL1, hg]
  simp

end RepresentableOperator

variable (hθ : IsMeasureAlgebraHom θ μ ν)
include hθ

/-- *The Radon–Nikodým property along an isomorphism of measure algebras.* Let {lean}`μ` be finite
and {lean}`ν` σ-finite, and let every measurable set of finite {lean}`ν`-measure agree up to a null
set with an image $`\theta s`. Then {lean}`X` has the Radon–Nikodým property with respect to
{lean}`μ` if and only if it has it with respect to {lean}`ν`. -/
theorem hasRNPWith_iff [IsFiniteMeasure μ] [SigmaFinite ν]
    (hsurj : ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t) :
    HasRNPWith X μ ↔ HasRNPWith X ν := by
  have hνμ := hθ.measure_univ_le hsurj
  have : IsFiniteMeasure ν := ⟨hνμ.trans_lt (measure_lt_top μ univ)⟩
  obtain ⟨η, hη, hηθ, -⟩ := hθ.exists_inverse hsurj
  have hηsurj (s : Set S) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
      ∃ t, MeasurableSet t ∧ ν t ≠ ∞ ∧ η t =ᵐ[μ] s :=
    ⟨θ s, hθ.measurableSet hs hμs, hθ.measure_ne_top hs hμs, hηθ s hs hμs⟩
  by_cases hX : CompleteSpace X
  · rw [← representableOperatorMap_surjective_iff ℝ, ← representableOperatorMap_surjective_iff ℝ]
    exact ⟨hθ.representableOperatorMap_surjective hsurj,
      hη.representableOperatorMap_surjective hηsurj⟩
  -- In an incomplete space the property holds only for the zero measure, and `μ` and `ν` have
  -- the same total mass.
  have hμν := hη.measure_univ_le hηsurj
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hμ : μ = 0 := by_contra fun hμ ↦ hX (h.completeSpace hμ .rfl)
    have hν : ν = 0 :=
      Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (hνμ.trans (by simp [hμ])))
    rw [hν]
    exact hasRNPWith_zero
  · have hν : ν = 0 := by_contra fun hν ↦ hX (h.completeSpace hν .rfl)
    have hμ : μ = 0 :=
      Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (hμν.trans (by simp [hν])))
    rw [hμ]
    exact hasRNPWith_zero

end IsMeasureAlgebraHom

end TauCeti
