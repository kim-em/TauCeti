/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.TensorProduct.Pair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MorphismSpectral
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational preimages on adic spectra of completed tensor products

Let $`(B, B^+)` and $`(C, C^+)` be Huber pairs over $`A`,
$`(D, D^+) = (B, B^+) \mathbin{\widehat{\otimes}_A} (C, C^+)` their completed tensor product, and
$`p_B`, $`p_C` the maps on $`\operatorname{Spa}` induced by
{forward_lean (ns := TauCeti.Huber.Pair.completedTensor)}`inl` and
{forward_lean (ns := TauCeti.Huber.Pair.completedTensor)}`inr`. For rational subsets
$`R(T/s) \subseteq \operatorname{Spa}(B, B^+)` and $`R(T'/s') \subseteq \operatorname{Spa}(C, C^+)`,
this file computes the preimages $`p_B^{-1}(R(T/s))`, $`p_C^{-1}(R(T'/s'))`, and their intersection
$`p_B^{-1}(R(T/s)) \cap p_C^{-1}(R(T'/s'))` as rational subsets of $`\operatorname{Spa}(D, D^+)` and
shows membership in {name (full := TauCeti.ValuationSpectrum.spaRationalFamily)}`spaRationalFamily`.

## Main results

* {forward}`TauCeti.Huber.Pair.completedTensor.inl_spaComap_preimage_rationalSubset`,
  {forward}`TauCeti.Huber.Pair.completedTensor.inr_spaComap_preimage_rationalSubset`: preimages of
  rational subsets under $`p_B`, the map on $`\operatorname{Spa}` induced by
  {forward}`TauCeti.Huber.Pair.completedTensor.inl` and $`p_C`, the map on $`\operatorname{Spa}`
  induced by {forward}`TauCeti.Huber.Pair.completedTensor.inr`.
* {forward}`TauCeti.Huber.Pair.completedTensor.inl_preimage_inter_inr_preimage_rationalSubset` and
  {forward}`TauCeti.Huber.Pair.completedTensor.inl_preimage_inter_inr_preimage_mem_spaRationalFamily`:
  rational intersection formula and membership in
  {name (full := TauCeti.ValuationSpectrum.spaRationalFamily)}`spaRationalFamily` on
  $`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}_A} (C, C^+))`.
* {forward}`TauCeti.Huber.Pair.completedTensor.inl_spaComap_preimage_mem_spaRationalFamily`,
  {forward}`TauCeti.Huber.Pair.completedTensor.inr_spaComap_preimage_mem_spaRationalFamily`:
  preimages of {name (full := TauCeti.ValuationSpectrum.spaRationalFamily)}`spaRationalFamily`
  members stay in {name (full := TauCeti.ValuationSpectrum.spaRationalFamily)}`spaRationalFamily`.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217 (1994),
  §1, Lemma 1.5(ii) and §3, Proposition 3.7.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §7.5, Lemma 7.46(3).
-/

public section

namespace TauCeti.Huber.Pair

open CompletedTensor ValuationSpectrum
open scoped Pointwise

section Preimage

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsHuberRing B] [IsHuberRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)] (UB : Pair B) (UC : Pair C)

open Classical in
/-- Preimage of a rational subset $`R(T/s) \subseteq \operatorname{Spa}(B, B^+)` under the left
projection from $`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}_A} (C, C^+))`. -/
theorem completedTensor.inl_spaComap_preimage_rationalSubset (T : Finset B) (s : B) :
    (completedTensor.inl A UB UC).spaComap ⁻¹' (Subtype.val ⁻¹' rationalSubset UB.plus T s) =
      Subtype.val ⁻¹' rationalSubset (UB.completedTensor A UC).plus
        (T.image (CompletedTensor.inl A B C)) (CompletedTensor.inl A B C s) := by
  simpa only [completedTensor.toRingHom_inl] using
    (completedTensor.inl A UB UC).spaComap_preimage_rationalSubset T s

open Classical in
/-- Preimage of a rational subset $`R(T'/s') \subseteq \operatorname{Spa}(C, C^+)` under the right
projection from $`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}_A} (C, C^+))`. -/
theorem completedTensor.inr_spaComap_preimage_rationalSubset (T' : Finset C) (s' : C) :
    (completedTensor.inr A UB UC).spaComap ⁻¹' (Subtype.val ⁻¹' rationalSubset UC.plus T' s') =
      Subtype.val ⁻¹' rationalSubset (UB.completedTensor A UC).plus
        (T'.image (CompletedTensor.inr A B C)) (CompletedTensor.inr A B C s') := by
  simpa only [completedTensor.toRingHom_inr] using
    (completedTensor.inr A UB UC).spaComap_preimage_rationalSubset T' s'

open Classical in
/-- Intersection of the preimages of $`R(T/s) \subseteq \operatorname{Spa}(B, B^+)` and
$`R(T'/s') \subseteq \operatorname{Spa}(C, C^+)` inside
$`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}_A} (C, C^+))`. -/
theorem completedTensor.inl_preimage_inter_inr_preimage_rationalSubset
    (T : Finset B) (s : B) (T' : Finset C) (s' : C) :
    (completedTensor.inl A UB UC).spaComap ⁻¹' (Subtype.val ⁻¹' rationalSubset UB.plus T s) ∩
        (completedTensor.inr A UB UC).spaComap ⁻¹'
          (Subtype.val ⁻¹' rationalSubset UC.plus T' s') =
      Subtype.val ⁻¹' rationalSubset (UB.completedTensor A UC).plus
        (insert (CompletedTensor.inl A B C s) (T.image (CompletedTensor.inl A B C)) *
          insert (CompletedTensor.inr A B C s') (T'.image (CompletedTensor.inr A B C)))
        (CompletedTensor.inl A B C s * CompletedTensor.inr A B C s') := by
  rw [completedTensor.inl_spaComap_preimage_rationalSubset,
    completedTensor.inr_spaComap_preimage_rationalSubset, ← Set.preimage_inter,
    rationalSubset_inter]

/-- Preimage of a member of {lean}`spaRationalFamily UB.plus` along
{lean}`(completedTensor.inl A UB UC).spaComap` belongs to {name}`spaRationalFamily` of the completed
tensor pair (Wedhorn, Lemma 7.46(3)). -/
theorem completedTensor.inl_spaComap_preimage_mem_spaRationalFamily
    {U : Set (spa UB.plus)} (hU : U ∈ spaRationalFamily UB.plus) :
    (completedTensor.inl A UB UC).spaComap ⁻¹' U ∈
      spaRationalFamily (UB.completedTensor A UC).plus :=
  (completedTensor.inl A UB UC).spaComap_preimage_mem_spaRationalFamily
    (fun _ hJ ↦ by
      simpa only [completedTensor.toRingHom_inl] using
        (CompletedTensor.isAdicHom_inl A B C).isOpen_map hJ) hU

/-- Preimage of a member of {lean}`spaRationalFamily UC.plus` along
{lean}`(completedTensor.inr A UB UC).spaComap` belongs to {name}`spaRationalFamily` of the completed
tensor pair (Wedhorn, Lemma 7.46(3)). -/
theorem completedTensor.inr_spaComap_preimage_mem_spaRationalFamily
    {V : Set (spa UC.plus)} (hV : V ∈ spaRationalFamily UC.plus) :
    (completedTensor.inr A UB UC).spaComap ⁻¹' V ∈
      spaRationalFamily (UB.completedTensor A UC).plus :=
  (completedTensor.inr A UB UC).spaComap_preimage_mem_spaRationalFamily
    (fun _ hJ ↦ by
      simpa only [completedTensor.toRingHom_inr] using
        (CompletedTensor.isAdicHom_inr A B C).isOpen_map hJ) hV

/-- Intersection of the preimages of two rational subsets with open numerator ideals belongs to
{name}`spaRationalFamily` of the completed tensor pair. -/
theorem completedTensor.inl_preimage_inter_inr_preimage_mem_spaRationalFamily
    {T : Finset B} (s : B) {T' : Finset C} (s' : C)
    (hT : IsOpen (Ideal.span (T : Set B) : Set B))
    (hT' : IsOpen (Ideal.span (T' : Set C) : Set C)) :
    (completedTensor.inl A UB UC).spaComap ⁻¹' (Subtype.val ⁻¹' rationalSubset UB.plus T s) ∩
        (completedTensor.inr A UB UC).spaComap ⁻¹'
          (Subtype.val ⁻¹' rationalSubset UC.plus T' s') ∈
      spaRationalFamily (UB.completedTensor A UC).plus :=
  inter_mem_spaRationalFamily
    (completedTensor.inl_spaComap_preimage_mem_spaRationalFamily UB UC
      (mem_spaRationalFamily_iff.mpr ⟨T, s, hT, rfl⟩))
    (completedTensor.inr_spaComap_preimage_mem_spaRationalFamily UB UC
      (mem_spaRationalFamily_iff.mpr ⟨T', s', hT', rfl⟩))

end Preimage

end TauCeti.Huber.Pair
