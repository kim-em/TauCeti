/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Dynamics.Ergodic.InducedMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Ergodicity of induced maps

For an ergodic map $`T` of a finite measure space, not necessarily invertible, and a measurable set
$`A`, the induced map {forward_lean}`TauCeti.inducedMap T A` is ergodic for the restriction
$`\mu|_A` ({forward}`TauCeti.ergodic_inducedMap`) and for the normalized restriction
$`(\mu(A))^{-1} \cdot \mu|_A` ({forward}`TauCeti.ergodic_inducedMap_smul`).

Every visit of an orbit to $`A` is a visit of the induced orbit: if $`T^n x \in A` then
{forward_lean (ns := TauCeti)}`T^[n] x = (inducedMap T A)^[k] x` for some $`k`
({name}`TauCeti.exists_iterate_inducedMap_eq`, in {module}`TauCeti.Dynamics.Ergodic.InducedMap`). So
for a set $`s` with {forward_lean (ns := TauCeti)}`inducedMap T A ⁻¹' s = s`, a point of
$`A \setminus s` never visits $`s \cap A`, while every point of $`s \cap A` lies in the forward
saturation {forward_lean}`⋃ n, T^[n] ⁻¹' (s ∩ A)`. That saturation satisfies
$`T^{-1} C \subseteq C`, so by ergodicity of $`T` it is null or conull, and accordingly $`s \cap A`
or $`A \setminus s` is null.

## Main results

* {forward}`TauCeti.iterate_notMem_inter_of_preimage_inducedMap_eq`: for
  {forward_lean (ns := TauCeti)}`inducedMap T A ⁻¹' s = s`, the orbit of a point outside $`s` never
  visits $`s \cap A`.
* {forward}`TauCeti.ergodic_inducedMap`, {forward}`TauCeti.ergodic_inducedMap_smul`.

## References

* O. Sarig, _Lecture Notes on Ergodic Theory_ (author notes dated 3 April 2023), Theorem 1.7,
  p. 28.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X}

/-- If {lean}`inducedMap T A ⁻¹' s = s` and $`x \notin s`, then the orbit of {lean}`x` never visits
$`s \cap A`. -/
theorem iterate_notMem_inter_of_preimage_inducedMap_eq {s : Set X}
    (hs : inducedMap T A ⁻¹' s = s) {x : X} (hx : x ∉ s) (n : ℕ) : T^[n] x ∉ s ∩ A := by
  have hc : MapsTo (inducedMap T A) sᶜ sᶜ := fun y hy h ↦ hy (hs ▸ mem_preimage.2 h)
  rintro ⟨hns, hnA⟩
  obtain ⟨k, hk⟩ := exists_iterate_inducedMap_eq hnA
  exact hc.iterate k hx (hk ▸ hns)

variable [MeasurableSpace X] {μ : Measure X}

/-- *Ergodicity of the induced map.* For an ergodic map {lean}`T` of a finite measure space and a
measurable set {lean}`A`, the induced map is ergodic for {lean}`μ.restrict A`. -/
theorem ergodic_inducedMap [IsFiniteMeasure μ] (hT : Ergodic T μ) (hA : MeasurableSet A) :
    Ergodic (inducedMap T A) (μ.restrict A) := by
  refine Ergodic.of_preimage_eq (measurePreserving_inducedMap hT.toMeasurePreserving hA)
    fun s hs hinv ↦ ?_
  set C : Set X := ⋃ n, T^[n] ⁻¹' (s ∩ A)
  have hC : MeasurableSet C := MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n (hs.inter hA)
  have hsub : T ⁻¹' C ⊆ C := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n + 1, by rwa [mem_preimage, Function.iterate_succ_apply]⟩
  rw [eventuallyEmptyOrUniv_iff, ae_restrict_iff' hA, ae_restrict_iff' hA]
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hC.nullMeasurableSet
    (LE.le.eventuallySubset hsub) with h | h
  · right
    have h0 : μ (s ∩ A) = 0 :=
      measure_mono_null (fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩) (by rw [measure_congr h, measure_empty])
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxA hxs
    exact hx ⟨hxs, hxA⟩
  · left
    filter_upwards [ae_iff.2 (ae_eq_univ.1 h)] with x hx _
    by_contra hxs
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact iterate_notMem_inter_of_preimage_inducedMap_eq hinv hxs n hn

/-- *Ergodicity of the induced map* for the normalized restriction {lean}`(μ A)⁻¹ • μ.restrict A`.
-/
theorem ergodic_inducedMap_smul [IsFiniteMeasure μ] (hT : Ergodic T μ) (hA : MeasurableSet A) :
    Ergodic (inducedMap T A) ((μ A)⁻¹ • μ.restrict A) :=
  (ergodic_inducedMap hT hA).smul_measure _

end TauCeti
