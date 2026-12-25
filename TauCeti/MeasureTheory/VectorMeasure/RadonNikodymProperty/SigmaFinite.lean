/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Radon–Nikodým property with respect to arbitrary measures

A real normed space $`X` has the intrinsic Radon–Nikodým property exactly when it has the property
{forward_lean}`TauCeti.HasRNPWith X μ` with respect to every σ-finite measure $`\mu` (Hytönen, van
Neerven, Veraar and Weis, Theorem 1.3.26). For a measure $`\mu` that is not σ-finite, the relative
property also requires a condition on $`\mu` alone, the carrying condition below, and this file
isolates that condition.

The densities of vector measures are integrable, and an integrable function vanishes almost
everywhere off a measurable set on which $`\mu` is σ-finite. So if $`X` is nonzero and has the
property with respect to $`\mu`, every finite measure $`\nu \ll \mu` is _carried by a σ-finite set_
of $`\mu`: there is a measurable set $`s` with $`\mu|_s` σ-finite and $`\nu s^c = 0`
({forward}`TauCeti.HasRNPWith.exists_sigmaFinite_restrict`); apply the property to the vector
measure $`A \mapsto \nu(A) \cdot x` for some $`x \ne 0`. Conversely, a vector measure whose
variation is carried by such a set $`s` has a density as soon as it has one with respect to
$`\mu|_s` ({name}`TauCeti.HasRNPWith.exists_density_of_restrict`). Hence, for nonzero $`X`, the
property with respect to $`\mu` is the conjunction of the scalar property, which is exactly the
carrying condition ({forward}`TauCeti.hasRNPWith_rclike_iff`), and the property with respect to
every σ-finite restriction of $`\mu`
({forward}`TauCeti.hasRNPWith_iff_real_and_forall_sigmaFinite_restrict`).

For an s-finite measure the carrying condition applied to the equivalent finite measure
{name}`MeasureTheory.Measure.toFinite` of $`\mu` forces σ-finiteness: a nonzero space has the
Radon–Nikodým property with respect to an s-finite measure only if the measure is σ-finite
({forward}`TauCeti.HasRNPWith.sigmaFinite`). For instance no nonzero space, not even $`\mathbb{R}`,
has it with respect to the s-finite measure $`\infty \cdot \delta_a`
({forward}`TauCeti.not_hasRNPWith_top_smul_dirac`), although the scalars have the intrinsic property
({name}`TauCeti.hasRNP_rclike`). Thus the intrinsic property does not give the property with respect
to arbitrary positive measures.

## Main results

* {forward}`TauCeti.HasRNPWith.exists_sigmaFinite_restrict`: for nonzero $`X`, every finite measure
  $`\nu \ll \mu` is carried by a measurable set on which $`\mu` is σ-finite.
* {forward}`TauCeti.HasRNPWith.of_forall_sigmaFinite_restrict`: conversely, if every finite
  $`\nu \ll \mu` is so carried, the property with respect to every σ-finite restriction of $`\mu`
  gives the property with respect to $`\mu`.
* {forward}`TauCeti.hasRNPWith_iff_real_and_forall_sigmaFinite_restrict`: for nonzero $`X`, the
  property with respect to $`\mu` is the real property with respect to $`\mu` together with the
  property with respect to every σ-finite restriction of $`\mu`.
* {forward}`TauCeti.hasRNPWith_rclike_iff`: the real and complex scalars have the property with
  respect to $`\mu` exactly when every finite measure $`\nu \ll \mu` is carried by a σ-finite set of
  $`\mu`.
* {forward}`TauCeti.HasRNPWith.sigmaFinite` and
  {forward}`TauCeti.hasRNPWith_rclike_iff_sigmaFinite`: for s-finite $`\mu`, the property of a
  nonzero space forces σ-finiteness, and for the scalars it is σ-finiteness.
* {forward}`TauCeti.not_hasRNPWith_top_smul_dirac`: no nonzero space has the property with respect
  to $`\infty \cdot \delta_a`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Definition 1.3.9 and Theorem 1.3.26.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure S}

/-- If a nonzero real normed space has the Radon–Nikodým property with respect to {lean}`μ`, then
every finite measure $`\nu \ll \mu` is carried by a measurable set on which {lean}`μ` is σ-finite.
-/
theorem HasRNPWith.exists_sigmaFinite_restrict [Nontrivial X] (h : HasRNPWith X μ)
    (ν : Measure S) [IsFiniteMeasure ν] (hνμ : ν ≪ μ) :
    ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ ν sᶜ = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  -- The vector measure `A ↦ ν(A) • x` has finite variation, absolutely continuous with respect
  -- to `μ`, so it has an integrable density `f`.
  set m := VectorMeasure.mapRangeL (ContinuousLinearMap.toSpanSingleton ℝ x) ν.toSignedMeasure
  have : IsFiniteMeasure m.variation := isFiniteMeasure_of_le _ <| by
    simpa only [Measure.variation_toSignedMeasure] using
      VectorMeasure.variation_mapRangeL_le (ContinuousLinearMap.toSpanSingleton ℝ x)
        ν.toSignedMeasure
  have hac : m.variation ≪ μ := by
    refine (VectorMeasure.variation_mapRangeL_absolutelyContinuous _ _).trans ?_
    rwa [Measure.variation_toSignedMeasure]
  obtain ⟨f, hf, hmf⟩ := h.exists_density m hac
  -- The density vanishes almost everywhere off a set on which `μ` is σ-finite, so `ν` vanishes
  -- there too.
  have hfin := hf.aefinStronglyMeasurable
  have hc := hfin.measurableSet.compl
  refine ⟨hfin.sigmaFiniteSet, hfin.measurableSet, hfin.sigmaFinite_restrict, ?_⟩
  have h0 : m hfin.sigmaFiniteSetᶜ = 0 := by
    rw [hmf, withDensityᵥ_apply hf hc, integral_congr_ae hfin.ae_eq_zero_compl]
    exact integral_zero _ _
  simpa [m, Measure.toSignedMeasure_apply_measurable hc, hx, measureReal_eq_zero_iff] using h0

/-- If every finite measure $`\nu \ll \mu` is carried by a measurable set on which {lean}`μ` is
σ-finite, then the Radon–Nikodým property with respect to every σ-finite restriction of {lean}`μ`
gives the property with respect to {lean}`μ`. -/
theorem HasRNPWith.of_forall_sigmaFinite_restrict
    (hcarr : ∀ ν : Measure S, IsFiniteMeasure ν → ν ≪ μ →
      ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ ν sᶜ = 0)
    (h : ∀ s, MeasurableSet s → SigmaFinite (μ.restrict s) → HasRNPWith X (μ.restrict s)) :
    HasRNPWith X μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  obtain ⟨s, hs, hσ, hms⟩ := hcarr m.variation inferInstance hac
  -- The variation is carried by `s`, so it is absolutely continuous with respect to `μ.restrict s`.
  refine (h s hs hσ).exists_density_of_restrict hs m ?_
  rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hms)]
  exact hac.restrict s

/-- *The Radon–Nikodým property with respect to an arbitrary measure.* A nonzero real normed space
has the Radon–Nikodým property with respect to {lean}`μ` exactly when $`\mathbb{R}` has it, a
condition on {lean}`μ` alone, and the space has it with respect to every σ-finite restriction of
{lean}`μ`. -/
theorem hasRNPWith_iff_real_and_forall_sigmaFinite_restrict [Nontrivial X] :
    HasRNPWith X μ ↔ HasRNPWith ℝ μ ∧
      ∀ s, MeasurableSet s → SigmaFinite (μ.restrict s) → HasRNPWith X (μ.restrict s) :=
  ⟨fun h => ⟨.of_forall_sigmaFinite_restrict (fun ν _ hνμ => h.exists_sigmaFinite_restrict ν hνμ)
      fun _ _ _ => hasRNPWith_rclike ℝ _, fun _ hs _ => h.restrict hs⟩,
    fun h => HasRNPWith.of_forall_sigmaFinite_restrict
      (fun ν _ hνμ => h.1.exists_sigmaFinite_restrict ν hνμ) h.2⟩

/-- A nonzero real normed space has the Radon–Nikodým property with respect to an s-finite measure
only if the measure is σ-finite. -/
theorem HasRNPWith.sigmaFinite [Nontrivial X] [SFinite μ] (h : HasRNPWith X μ) :
    SigmaFinite μ := by
  obtain ⟨s, -, hσ, hs⟩ :=
    h.exists_sigmaFinite_restrict μ.toFinite (toFinite_absolutelyContinuous μ)
  rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (absolutelyContinuous_toFinite μ hs))]
    at hσ

/-- No nonzero real normed space has the Radon–Nikodým property with respect to the s-finite measure
$`\infty \cdot \delta_a`, which gives infinite mass to every measurable set containing {lean}`a`.
For $`X = \mathbb{R}` this happens although $`\mathbb{R}` has the Radon–Nikodým property
({name}`TauCeti.hasRNP_rclike`). -/
theorem not_hasRNPWith_top_smul_dirac [Nontrivial X] (a : S) :
    ¬HasRNPWith X ((∞ : ℝ≥0∞) • Measure.dirac a) := by
  intro h
  have := h.sigmaFinite
  set ρ := (∞ : ℝ≥0∞) • Measure.dirac a
  -- The spanning set containing `a` would have finite measure, but its measure is `∞`.
  have hn := measure_spanningSets_lt_top ρ (spanningSetsIndex ρ a)
  simp [ρ, Measure.dirac_apply' a (measurableSet_spanningSets ρ _), mem_spanningSetsIndex ρ a] at hn

section RCLike

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The real and complex scalars have the Radon–Nikodým property with respect to {lean}`μ` exactly
when every finite measure $`\nu \ll \mu` is carried by a measurable set on which {lean}`μ` is
σ-finite. -/
theorem hasRNPWith_rclike_iff :
    HasRNPWith 𝕜 μ ↔ ∀ ν : Measure S, IsFiniteMeasure ν → ν ≪ μ →
      ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ ν sᶜ = 0 :=
  ⟨fun h ν _ hνμ => h.exists_sigmaFinite_restrict ν hνμ, fun hcarr =>
    HasRNPWith.of_forall_sigmaFinite_restrict hcarr fun _ _ _ => hasRNPWith_rclike 𝕜 _⟩

/-- The real and complex scalars have the Radon–Nikodým property with respect to an s-finite
measure exactly when the measure is σ-finite. -/
theorem hasRNPWith_rclike_iff_sigmaFinite [SFinite μ] :
    HasRNPWith 𝕜 μ ↔ SigmaFinite μ :=
  ⟨fun h => h.sigmaFinite, fun _ => hasRNPWith_rclike 𝕜 μ⟩

end RCLike

end TauCeti
