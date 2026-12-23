/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Extension
public import TauCeti.Analysis.Distribution.Rectifiable.Mass
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# The mass measure and Borel restrictions of the current of an oriented set

Let $`V` be a finite-dimensional real inner product space, $`\Omega` an open subset,
$`\theta : V \to \mathbb{R}` a multiplicity locally integrable on $`\Omega` for
$`\mu\mathrm{HE}[k]`, and $`\tau : V \to \operatorname{Fin}(k) \to V` measurable orientation frames,
orthonormal wherever $`\theta` does not vanish, with frame current $`T` equal to
{name}`Distribution.frameCurrent` applied to $`\theta` and $`\tau`.

The *mass measure* of $`T` is $`|\theta| \, \mu\mathrm{HE}[k]` on $`\Omega`
({forward}`Distribution.massMeasure_frameCurrent`): as a measure on $`\Omega`, $`\|T\|` is the
pullback ({name}`MeasureTheory.Measure.comap`) along the inclusion $`\Omega \to V` of the measure
with density $`|\theta|` ({name}`MeasureTheory.Measure.withDensity`) with respect to
$`\mu\mathrm{HE}[k]`. This measure is locally finite since $`\theta` is locally integrable
({name}`MeasureTheory.LocallyIntegrableOn.isLocallyFiniteMeasure_comap_withDensity`), hence outer
regular, and it has the value $`\int_{U \cap \Omega} |\theta| \, d\mu\mathrm{HE}[k]` on
$`\Omega \cap U` for every open $`U`, which is the local mass of $`T` on $`U`
({name}`Distribution.localMass_frameCurrent`); the mass measure is the only outer regular measure
with these values ({name}`Distribution.eq_massMeasure_of_preimage_coe`).

The *Borel restriction* of $`T` to a Borel set $`A` is the frame current of the multiplicity
$`1_A \theta` ({forward}`Distribution.massRestrict_frameCurrent`); in Simon's notation,
$`\tau(M, \theta, \xi) \llcorner A = \tau(M \cap A, \theta, \xi)`. The current $`R` of $`1_A \theta`
has mass measure $`\|T\| \llcorner A`, the current $`R'` of $`1_{A^c} \theta` has mass measure
$`\|T\| \llcorner A^c`, and $`T = R + R'`; such a splitting identifies $`R` as $`T \llcorner A`
({name}`Distribution.massRestrict_eq_of_massMeasure_eq`).

## Main declarations

* {forward}`Distribution.massMeasure_frameCurrent`: $`\|T\| = |\theta| \, \mu\mathrm{HE}[k]` on
  $`\Omega`, and {forward}`Distribution.massMeasure_frameCurrent_indicator`: the current of
  $`1_A \theta` has mass measure $`\|T\| \llcorner A`.
* {forward}`Distribution.massRestrict_frameCurrent`: the Borel restriction of $`T` to $`A` is the
  frame current of $`1_A \theta`.

## References

* L. Simon, _Introduction to Geometric Measure Theory_, Chapter 6, §3 (integer multiplicity
  rectifiable currents $`\tau(M, \theta, \xi)` and their mass).
-/

public section

noncomputable section

open Set TopologicalSpace TestFunction MeasureTheory exteriorPower
open scoped Distributions ENNReal RealInnerProductSpace Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {n : ℕ∞} {k : ℕ} {θ : V → ℝ}
  {τ : V → Fin k → V}

/-- *The mass measure of a frame current* is $`|\theta| \, \mu\mathrm{HE}[k]` on {lean}`Ω`, for a
multiplicity {lean}`θ` locally integrable on {lean}`Ω` and measurable frames {lean}`τ`, orthonormal
where {lean}`θ` does not vanish. -/
theorem massMeasure_frameCurrent (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    massMeasure (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      (μHE[k].withDensity fun x ↦ ‖θ x‖ₑ).comap ((↑) : Ω → V) := by
  have hemb : MeasurableEmbedding ((↑) : Ω → V) := .subtypeVal Ω.isOpen.measurableSet
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have := hθ.isLocallyFiniteMeasure_comap_withDensity Ω.isOpen.measurableSet
  refine (eq_massMeasure_of_preimage_coe (hasLocallyFiniteMass_frameCurrent hθ hτo) _
    fun U hU ↦ ?_).symm
  rw [hemb.comap_preimage, withDensity_apply _ (hU.measurableSet.inter hemb.measurableSet_range),
    localMass_frameCurrent hθ hτ hτo hU, Subtype.range_val_subtype, SetLike.setOfPred_mem_eq]

/-- The mass measure of an integer-multiplicity frame current has density the natural
absolute multiplicity, pulled back to the open domain. -/
theorem massMeasure_frameCurrent_intCast {θ : V → ℤ} {τ : V → Fin k → V}
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    massMeasure (frameCurrent (fun x ↦ (θ x : ℝ)) τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      (μHE[k].withDensity fun x ↦ ((θ x).natAbs : ℝ≥0∞)).comap ((↑) : Ω → V) := by
  rw [massMeasure_frameCurrent hθ hτ (fun x hx ↦ hτo x (by exact_mod_cast hx))]
  simp only [Real.eNorm_eq_ofReal_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    ENNReal.ofReal_natCast]

/-- The mass of a frame current is concentrated on its nonzero multiplicity. -/
theorem ae_ne_zero_massMeasure_frameCurrent (hθm : Measurable θ)
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    ∀ᵐ x : Ω ∂massMeasure
      (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ), θ x ≠ 0 := by
  rw [massMeasure_frameCurrent hθ hτ hτo, ae_iff]
  simp only [not_ne_iff]
  -- Express the subtype zero set as an ambient preimage to apply the comap inequality.
  change ((μHE[k].withDensity _).comap ((↑) : Ω → V)) ((↑) ⁻¹' {x | θ x = 0}) = 0
  refine le_antisymm ((Measure.comap_preimage_le measurable_subtypeVal _ _).trans_eq ?_) bot_le
  apply (withDensity_apply_eq_zero hθm.eNorm).2
  have hd : {x : V | ‖θ x‖ₑ ≠ 0} ∩ {x | θ x = 0} = ∅ := by
    ext x
    simp
  rw [hd, measure_empty]

/-- The mass of an integer-multiplicity frame current is concentrated on its nonzero
multiplicity. -/
theorem ae_ne_zero_massMeasure_frameCurrent_intCast {θ : V → ℤ}
    (hθm : Measurable θ) (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    ∀ᵐ x : Ω ∂massMeasure
      (frameCurrent (fun x ↦ (θ x : ℝ)) τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ),
      θ x ≠ 0 := by
  simpa only [Int.cast_ne_zero] using
    ae_ne_zero_massMeasure_frameCurrent (θ := fun x ↦ (θ x : ℝ))
      (measurable_from_top.comp hθm) hθ hτ (fun x hx ↦ hτo x (by exact_mod_cast hx))

/-- The ambient position map sends frame-current mass absolutely continuously to Hausdorff
measure. -/
theorem quasiMeasurePreserving_massMeasure_frameCurrent
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    QuasiMeasurePreserving ((↑) : Ω → V)
      (massMeasure (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) μHE[k] := by
  refine ⟨measurable_subtypeVal.aemeasurable, ?_⟩
  rw [massMeasure_frameCurrent hθ hτ hτo]
  have hmap : ((μHE[k].withDensity fun x ↦ ‖θ x‖ₑ).comap ((↑) : Ω → V)).map
      ((↑) : Ω → V) = (μHE[k].withDensity fun x ↦ ‖θ x‖ₑ).restrict Ω :=
    map_comap_subtypeVal Ω.isOpen.measurableSet _
  rw [hmap]
  exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)

/-- The representing frame is orthonormal almost everywhere for the mass of its current. -/
theorem ae_orthonormal_massMeasure_frameCurrent (hθm : Measurable θ)
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) :
    ∀ᵐ x : Ω ∂massMeasure
      (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ), Orthonormal ℝ (τ x) :=
  (ae_ne_zero_massMeasure_frameCurrent hθm hθ hτ hτo).mono fun x hx ↦ hτo x hx

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem orthonormal_of_indicator_ne_zero (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x))
    (A : Set V) (x : V) (hx : A.indicator θ x ≠ 0) : Orthonormal ℝ (τ x) := by
  by_cases hxA : x ∈ A
  · exact hτo x (by simpa [hxA] using hx)
  · simp [hxA] at hx

/-- The mass measure of the frame current of $`1_A \theta` is the mass measure of the frame current
of {lean}`θ` restricted to {lean}`A`. -/
theorem massMeasure_frameCurrent_indicator (hθ : LocallyIntegrableOn θ Ω μHE[k])
    (hτ : Measurable τ) (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) {A : Set V}
    (hA : MeasurableSet A) :
    massMeasure (frameCurrent (A.indicator θ) τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      (massMeasure (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)).restrict
        ((↑) ⁻¹' A) := by
  rw [massMeasure_frameCurrent
      ((hθ.mono_set inter_subset_left).indicator_of_closure hA.nullMeasurableSet) hτ
      (orthonormal_of_indicator_ne_zero hτo A),
    massMeasure_frameCurrent hθ hτ hτo]
  simp_rw [eNorm_indicator_eq_indicator_eNorm]
  rw [withDensity_indicator hA, ← restrict_withDensity hA]
  exact (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).comap_restrict _ _

/-- *Borel restriction of a frame current.* For a multiplicity {lean}`θ` locally integrable on
{lean}`Ω`, measurable frames {lean}`τ`, orthonormal where {lean}`θ` does not vanish, and a
measurable set {lean}`A`, the restriction $`T \llcorner A` of the frame current $`T` of
$`(\theta, \tau)` is the frame current of $`(1_A \theta, \tau)`. -/
theorem massRestrict_frameCurrent (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) {A : Set V} (hA : MeasurableSet A) :
    massRestrict (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
        (hA.preimage measurable_subtypeVal) =
      frameCurrent (A.indicator θ) τ := by
  have hθA := (hθ.mono_set inter_subset_left).indicator_of_closure hA.nullMeasurableSet
  have hθAc := (hθ.mono_set inter_subset_left).indicator_of_closure hA.compl.nullMeasurableSet
  exact massRestrict_eq_of_massMeasure_eq
    (hasLocallyFiniteMass_frameCurrent hθA (orthonormal_of_indicator_ne_zero hτo A))
    (hasLocallyFiniteMass_frameCurrent hθAc (orthonormal_of_indicator_ne_zero hτo Aᶜ))
    (frameCurrent_eq_add_of_ae hθ hτ hτo hθA hτ (orthonormal_of_indicator_ne_zero hτo A) hθAc hτ
      (orthonormal_of_indicator_ne_zero hτo Aᶜ) (ae_of_all _ fun x _ ω ↦ by
        by_cases hx : x ∈ A <;> simp [hx]))
    _ (massMeasure_frameCurrent_indicator hθ hτ hτo hA)
    (massMeasure_frameCurrent_indicator hθ hτ hτo hA.compl)

end Distribution
