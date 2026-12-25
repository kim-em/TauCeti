/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit cutoffs and quotient measures

Let a countable group $`H` act on a measure space $`(X, \mu)`, with $`\mu` invariant, and let
$`\pi : X \to H \backslash X` be the quotient map onto the orbit space
{name}`MulAction.orbitRel.Quotient` of $`H` and $`X`. An integral over $`H \backslash X` can be
taken on $`X` against $`\beta \mu` for an orbit cutoff $`\beta`
({name}`MeasureTheory.IsOrbitCutoff`, counting measure on $`H`), or on $`H \backslash X` against
Mathlib's quotient measure: a measure $`\nu` with $`\nu(U) = \mu(\pi^{-1}(U) \cap s)` for every
measurable $`U` and every fundamental domain $`s`
({name}`MeasureTheory.QuotientMeasureEqMeasurePreimage` for $`\mu` and $`\nu`). This file shows
that the two agree when $`H` has a fundamental domain $`s` for $`\mu`: then $`\pi` carries
$`\beta \mu` to $`\nu`. Hence, for $`F` on $`H \backslash X`, the function $`F \circ \pi` has,
for the cutoff measure, the same lower integral as $`F` for $`\nu` when $`F` is a.e.-measurable
for $`\nu`, and the same integrability and Bochner integral when $`F` is a.e.-strongly
measurable for $`\nu`; and $`H \backslash X` has the same volume for both measures. That every
measurable invariant function on $`X` is of the form $`F \circ \pi` for a measurable $`F` is
{name (scope := "TauCeti.MeasureTheory.Group.Action")}`MeasureTheory.exists_measurable_quotient_mk_eq`.

For a discrete subgroup $`\Gamma` of a second countable locally compact Hausdorff group $`G` with
its Borel σ-algebra, acting by left multiplication, and a left invariant measure $`\mu` on $`G`,
$`\pi` carries the cutoff measure of $`\Gamma` for $`\mu` to the quotient measure on
$`\Gamma \backslash G`; the other statements apply to $`\Gamma` through
{name}`Subgroup.hasFundamentalDomain_mul_left`. This is the orbit space of the left action,
$`\Gamma \backslash G`, not Mathlib's coset space $`G / \Gamma`, which is the orbit space of the
right action of the opposite subgroup $`\Gamma^{\mathrm{op}}`.

## Main results

* {forward}`MeasureTheory.IsOrbitCutoff.measurePreserving_quotient_mk`: for an orbit cutoff $`\beta`
  and a fundamental domain, $`\pi` carries $`\beta \mu` to the quotient measure.
* {forward}`MeasureTheory.measurePreserving_quotient_mk_cutoffMeasure`: the same for the measure
  {name}`MeasureTheory.Measure.cutoffMeasure` of counting measure on $`H` and $`\mu`, weighted by
  the chosen cutoff.
* {forward}`MeasureTheory.lintegral_cutoffMeasure_quotient_mk`,
  {forward}`MeasureTheory.integrable_cutoffMeasure_quotient_mk_iff`,
  {forward}`MeasureTheory.integral_cutoffMeasure_quotient_mk`: integrals of $`F \circ \pi` over
  $`H \backslash X` are integrals of $`F` against the quotient measure.
* {forward}`MeasureTheory.cutoffMeasure_preimage_quotient_mk`,
  {forward}`MeasureTheory.cutoffMeasure_univ_eq`: the volumes agree.
* {forward}`Subgroup.measurePreserving_quotient_mk_cutoffMeasure`: for a discrete subgroup acting by
  left multiplication, $`\pi` carries the cutoff measure of $`\Gamma` for $`\mu` to the quotient
  measure.

## References

* N. Bourbaki, _Intégration_, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSpace X]
  [Countable H] [MeasurableSingletonClass H] [MeasurableConstSMul H X] {μ : Measure X}
  [SMulInvariantMeasure H X μ] (ν : Measure (orbitRel.Quotient H X))
  [QuotientMeasureEqMeasurePreimage μ ν]

/-- *Cutoffs compute the quotient measure.* For an orbit cutoff {lean}`β` of a countable group
{lean}`H` with counting measure, an {lean}`H`-invariant measure {lean}`μ` and a fundamental domain
{lean}`s` of {lean}`H` for {lean}`μ`, the quotient map $`\pi : X \to H \backslash X` carries
$`\beta \mu` to the quotient measure {lean}`ν`. -/
theorem IsOrbitCutoff.measurePreserving_quotient_mk {β : X → ℝ≥0∞}
    (hβ : IsOrbitCutoff (count : Measure H) β) {s : Set X} (hs : IsFundamentalDomain H s μ) :
    MeasurePreserving (Quotient.mk (orbitRel H X)) (μ.withDensity β) ν := by
  -- Test against `f ≥ 0`: `f ∘ π` is invariant, so its integral against `β μ` is that over `s`.
  have hπ : Measurable (Quotient.mk (orbitRel H X)) := measurable_quotient_mk''
  refine ⟨hπ, ?_⟩
  rw [hs.projection_respects_measure ν]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_inv (h : H) (x : X) : f (Quotient.mk _ (h • x)) = f (Quotient.mk _ x) :=
    congrArg f (Quotient.sound (mem_orbit x h))
  rw [lintegral_map hf hπ, lintegral_map hf hπ]
  exact hβ.lintegral_withDensity_eq_setLIntegral hs (hf.comp hπ) h_inv

variable [HasOrbitCutoff (count : Measure H) X] [HasFundamentalDomain H X μ]

/-- *The cutoff measure computes the quotient measure.* For a countable group {lean}`H` whose action
has an orbit cutoff for counting measure and a fundamental domain for an {lean}`H`-invariant measure
{lean}`μ`, the quotient map $`\pi : X \to H \backslash X` carries
{lean}`(count : Measure H).cutoffMeasure μ` to the quotient measure {lean}`ν`. -/
theorem measurePreserving_quotient_mk_cutoffMeasure :
    MeasurePreserving (Quotient.mk (orbitRel H X)) ((count : Measure H).cutoffMeasure μ) ν := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := H) (α := X) (ν := μ)
  rw [cutoffMeasure_def]
  exact (isOrbitCutoff_orbitCutoff _).measurePreserving_quotient_mk ν hs

/-- The lower integral over $`H \backslash X` by cutoffs of $`F \circ \pi` is the integral of
{lean}`F` against the quotient measure, for every a.e.-measurable
{lean}`(F : orbitRel.Quotient H X → ℝ≥0∞)`. -/
theorem lintegral_cutoffMeasure_quotient_mk {F : orbitRel.Quotient H X → ℝ≥0∞}
    (hF : AEMeasurable F ν) :
    ∫⁻ x, F (Quotient.mk _ x) ∂(count : Measure H).cutoffMeasure μ = ∫⁻ y, F y ∂ν := by
  have hπ := measurePreserving_quotient_mk_cutoffMeasure (μ := μ) ν
  rw [← hπ.map_eq] at hF ⊢
  exact (lintegral_map' hF hπ.measurable.aemeasurable).symm

/-- $`F \circ \pi` is integrable over $`H \backslash X` by cutoffs exactly when {lean}`F` is
integrable for the quotient measure, for every a.e.-strongly measurable {lean}`F`. -/
theorem integrable_cutoffMeasure_quotient_mk_iff {E : Type*} [NormedAddCommGroup E]
    {F : orbitRel.Quotient H X → E} (hF : AEStronglyMeasurable F ν) :
    Integrable (fun x ↦ F (Quotient.mk _ x)) ((count : Measure H).cutoffMeasure μ) ↔
      Integrable F ν :=
  (measurePreserving_quotient_mk_cutoffMeasure ν).integrable_comp hF

/-- The integral over $`H \backslash X` by cutoffs of $`F \circ \pi` is the integral of {lean}`F`
against the quotient measure, for every a.e.-strongly measurable {lean}`F`. -/
theorem integral_cutoffMeasure_quotient_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : orbitRel.Quotient H X → E} (hF : AEStronglyMeasurable F ν) :
    ∫ x, F (Quotient.mk _ x) ∂(count : Measure H).cutoffMeasure μ = ∫ y, F y ∂ν := by
  have hπ := measurePreserving_quotient_mk_cutoffMeasure (μ := μ) ν
  rw [← hπ.map_eq] at hF ⊢
  exact (integral_map hπ.measurable.aemeasurable hF).symm

/-- The preimage in {lean}`X` of a measurable set $`U \subseteq H \backslash X` has the same measure
for the cutoff measure as {lean}`U` for the quotient measure. -/
theorem cutoffMeasure_preimage_quotient_mk {U : Set (orbitRel.Quotient H X)}
    (hU : MeasurableSet U) :
    (count : Measure H).cutoffMeasure μ (Quotient.mk _ ⁻¹' U) = ν U :=
  (measurePreserving_quotient_mk_cutoffMeasure ν).measure_preimage hU.nullMeasurableSet

/-- The volume of $`H \backslash X` computed by cutoffs is the total mass of the quotient measure.
-/
theorem cutoffMeasure_univ_eq : (count : Measure H).cutoffMeasure μ univ = ν univ :=
  cutoffMeasure_preimage_quotient_mk ν MeasurableSet.univ

end MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] {μ : Measure G} [μ.IsMulLeftInvariant]

/-- *The cutoff measure of a discrete subgroup computes the quotient measure.* For a discrete
subgroup {lean}`Γ` of a second countable locally compact Hausdorff group {lean}`G` with its Borel
σ-algebra ({lean}`BorelSpace G`), acting by left multiplication, and a left invariant measure
{lean}`μ`, the quotient map $`\pi : G \to \Gamma \backslash G` carries {lean}`Γ.cutoffMeasure μ` to
the quotient measure {lean}`ν`. -/
theorem measurePreserving_quotient_mk_cutoffMeasure (ν : Measure (orbitRel.Quotient Γ G))
    [QuotientMeasureEqMeasurePreimage μ ν] :
    MeasurePreserving (Quotient.mk (orbitRel Γ G)) (Γ.cutoffMeasure μ) ν := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  exact MeasureTheory.measurePreserving_quotient_mk_cutoffMeasure ν

end Subgroup
