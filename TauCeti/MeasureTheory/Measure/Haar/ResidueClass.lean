/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.RingTheory.Subring.ResidueClass
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.RingTheory.Subring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar volume of residue classes over a subring

For a subring $`R` of a locally compact ring $`A` and a unit $`g`, the product Haar measure of the
class $`\operatorname{residueClass}_R(g, x_0) = x_0 + g R^{\iota}` is
$`\Delta(g)^{|\iota|} \mu(R)^{|\iota|}`, where $`\Delta` is Mathlib's distributive Haar character.
In particular, when $`\mu(R) = 1`, its volume is $`\Delta(g)^{|\iota|}`.

For a compact open subring $`R` of a locally compact commutative ring and a unit $`w` of the ring
lying in $`R`, the same scaling counts cosets: the ideal $`w R` of $`R` has index $`\Delta(w)^{-1}`
({forward}`Subring.cardQuot_span_singleton_eq_inv_distribHaarChar`), since its cosets in $`R` all
have the measure $`\Delta(w) \mu(R)` of $`w R` and partition $`R`
({forward}`Subring.cardQuot_mul_measure_image_ideal`). This is how an index of an ideal enters
bounds by ideal zeta sums.

## References

The normalized finite-place volume formula is the source's residue-class volume lemma in
[grh/src/Lib/SiegelWeil/OneVector/ResidueClasses.lean][ResidueClasses] of
[grh-lean](https://github.com/lsernau/grh-lean), commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic
PBC). The index of the ideal $`w R` is the source's ideal index lemma in
[grh/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean][FinitePlaceDensity] of the same commit;
here it is proved from the coset decomposition of $`R` under a Haar measure.

[ResidueClasses]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/ResidueClasses.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FinitePlaceDensity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean
-/

public section

open MeasureTheory
open scoped Pointwise ENNReal

namespace Subring

variable {A ι : Type*} [Ring A] (R : Subring A)

section Measure

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [MeasurableSpace A] [BorelSpace A] [Fintype ι]
  (μ : Measure A) [SigmaFinite μ] [μ.IsAddHaarMeasure] [μ.Regular]

/-- The volume of a class for the product Haar measure, without normalizing {lean}`μ R`. -/
theorem measure_residueClass (g : Aˣ) (x₀ : ι → A) :
    Measure.pi (fun _ : ι ↦ μ) (R.residueClass g x₀) =
      (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι * μ R ^ Fintype.card ι := by
  rw [R.residueClass_eq_pi, Measure.pi_pi]
  have hcoord (i : ι) : μ ((fun y : A ↦ x₀ i + g * y) '' (R : Set A)) =
      (distribHaarChar A g : ℝ≥0∞) * μ R := by
    have himage : (fun y : A ↦ x₀ i + g * y) '' (R : Set A) =
        (x₀ i + ·) '' (g • (R : Set A)) := by
      rw [← Set.image_smul, Set.image_image]
      simp [Units.smul_def]
    rw [himage, Set.image_add_left, measure_preimage_add, distribHaarChar_mul]
  simp_rw [hcoord]
  simp [mul_pow]

/-- For a Haar measure giving the subring volume one, a class has volume $`\Delta(g)^{|\iota|}`. -/
theorem measure_residueClass_of_measure_eq_one (hμ : μ R = 1) (g : Aˣ) (x₀ : ι → A) :
    Measure.pi (fun _ : ι ↦ μ) (R.residueClass g x₀) =
      (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι := by
  simp [R.measure_residueClass μ, hμ]

end Measure

end Subring

namespace Subring

section Index

variable {A : Type*} [CommRing A] (R : Subring A)

/-- *The measure of a finite-index ideal of a subring.* Let {lean}`R` be a measurable subring of a
commutative ring {lean}`A`. Any measurable ideal {lean}`I` of {lean}`R` with finite index
({lean}`I.cardQuot ≠ 0`) satisfies
{lean}`(I.cardQuot : ℝ≥0∞) * μ (Subtype.val '' (I : Set R)) = μ R` for every additively
left-invariant measure {lean}`μ` on {lean}`A`: the cosets of {lean}`I` in {lean}`R` all have the
measure of {lean}`I` and partition {lean}`R`. -/
theorem cardQuot_mul_measure_image_ideal [MeasurableSpace A] [MeasurableAdd A]
    (hR : MeasurableSet (R : Set A)) (μ : Measure A) [μ.IsAddLeftInvariant] {I : Ideal R}
    (hI_meas : MeasurableSet (I : Set R)) (hI : I.cardQuot ≠ 0) :
    (I.cardQuot : ℝ≥0∞) * μ (Subtype.val '' (I : Set R)) = μ R := by
  let O : AddSubgroup A := R.toAddSubgroup
  let H : AddSubgroup A := I.toAddSubgroup.map O.subtype
  have hHO : H ≤ O := (AddSubgroup.map_le_range _ _).trans_eq O.range_subtype
  have hsub : H.addSubgroupOf O = I.toAddSubgroup :=
    AddSubgroup.comap_map_eq_self_of_injective O.subtype_injective I.toAddSubgroup
  have hrel : H.relIndex O = I.cardQuot := by
    rw [AddSubgroup.relIndex, hsub, ← I.cardQuot_eq_index]
  have : H.IsFiniteRelIndex O := ⟨hrel.symm ▸ hI⟩
  have hH_meas : MeasurableSet (H : Set A) :=
    (MeasurableEmbedding.subtypeVal hR).measurableSet_image.mpr hI_meas
  have h := AddSubgroup.relIndex_mul_measure_of_le hHO hR hH_meas μ
  rwa [hrel] at h

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]

/-- *The index of a principal ideal is the inverse modulus of its generator.* Let {lean}`R` be a
compact open subring of a locally compact commutative ring {lean}`A`, and let {lean}`w` be a unit of
{lean}`A` lying in {lean}`R`. The ideal of {lean}`R` generated by {lean}`w` has index
$`\Delta(w)^{-1}`, where $`\Delta = \operatorname{distribHaarChar}(A)` is the factor by which
{lean}`w` scales additive Haar measure. -/
theorem cardQuot_span_singleton_eq_inv_distribHaarChar (hR : IsCompact (R : Set A))
    (hRo : IsOpen (R : Set A)) {w : Aˣ} (hw : (w : A) ∈ R) :
    ((Ideal.span {⟨w, hw⟩} : Ideal R).cardQuot : ℝ≥0∞) = (distribHaarChar A w : ℝ≥0∞)⁻¹ := by
  -- The image `w R` of the ideal is open in the compact group `R`, so it has finite index, and
  -- its cosets in `R` have the measure `Δ(w) μ(R)` of `w R`.
  borelize A
  let μ : Measure A := Measure.addHaar
  set I : Ideal R := Ideal.span {⟨w, hw⟩}
  have hI_eq : Subtype.val '' (I : Set R) = w • (R : Set A) :=
    R.image_span_singleton_eq_smul ⟨w, hw⟩
  have hI_open : IsOpen (I : Set R) := by
    rw [← Set.preimage_image_eq (I : Set R) Subtype.val_injective, hI_eq]
    exact (hRo.smul w).preimage continuous_subtypeVal
  have : CompactSpace R := isCompact_iff_compactSpace.mp hR
  have hI : I.cardQuot ≠ 0 := by
    have := AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup hI_open
    rw [I.cardQuot_eq_index]
    exact AddSubgroup.index_ne_zero_of_finite
  have h := R.cardQuot_mul_measure_image_ideal hRo.measurableSet μ hI_open.measurableSet hI
  have hμ0 : μ R ≠ 0 := hRo.measure_ne_zero μ ⟨0, R.zero_mem⟩
  rw [hI_eq, ← distribHaarChar_mul, ← mul_assoc] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left
    ((ENNReal.mul_eq_right hμ0 hR.measure_lt_top.ne).1 h)

end Index

end Subring
