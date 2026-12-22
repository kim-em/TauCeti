/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The adic spectrum of a rational localisation covers the rational subset

For a rational subset $`R(T/s)` of $`\operatorname{Spa}(A, A^+)`, this file shows that the
continuous map

$$`\operatorname{Spa}(A_s, A_s^+) \to \operatorname{Spa}(A, A^+)`

induced by the structure map $`A \to A_s` has image exactly $`R(T/s)`, where $`A_s` carries
Wedhorn's localisation topology $`A(T/s)` and $`A_s^+` is the integral closure of
$`A^+[t_1/s, \ldots, t_n/s]` in it — the plus ring that
{name}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_integralClosure_adjoin_plus` makes a
ring of integral elements of $`A_s`.

The content is the inclusion $`\supseteq`: a point of $`R(T/s)` inverts $`s` and makes each $`t/s`
sub-unit, so its canonical valuation extends to $`A_s`, and
{module}`TauCeti.RingTheory.Huber.LocalizationTopology.Valuation` shows the extension is continuous
and sub-unit on $`A_s^+`. The inclusion $`\subseteq` is
{name (full := TauCeti.ValuationSpectrum.comap_mem_rationalSubset)}`comap_mem_rationalSubset`
applied to the structure map.

## Main results

* {forward}`TauCeti.ValuationSpectrum.exists_mem_spa_comap_algebraMap_eq`: *every point of $`R(T/s)`
  is the pullback of a point of $`\operatorname{Spa}(A_s, A_s^+)`.*
* {forward}`TauCeti.ValuationSpectrum.image_comap_algebraMap_spa_subset_rationalSubset`: pullback
  sends every point of $`\operatorname{Spa}(A_s, A_s^+)` into $`R(T/s)`.
* {forward}`TauCeti.ValuationSpectrum.image_comap_algebraMap_spa_eq_rationalSubset`: the image of
  $`\operatorname{Spa}(A_s, A_s^+)` in $`\operatorname{Spa}(A, A^+)` *is* $`R(T/s)`.

## Scope: the uncompleted localisation

Every statement below is about $`A_s` carrying
{name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology`, not the completed
localisation $`A\langle T/s\rangle`.

## The hypothesis $`P` has
{name (full := TauCeti.Huber.PairOfDefinition.ringOfDefinition)}`ringOfDefinition` $`\le A^+`

Both results fix a pair of definition $`P = (A_0, I)` of $`A` with $`A_0 \subseteq A^+`. The choice
of pair of definition is free —
{name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` takes it as an argument —
and such a $`P` always exists, because a ring of integral elements is open and
{name (scope := "TauCeti.RingTheory.Huber.RingOfDefinition")}`TauCeti.Huber.PairOfDefinition.exists_pairOfDefinition_ringOfDefinition_le`
produces a ring of definition inside any open subring. The module docstring of
{module}`TauCeti.RingTheory.Huber.LocalizationTopology.Valuation` explains why the hypothesis cannot
be dropped: without it the extension need not be $`\le 1` on $`A_0[T/s]`, and the neighbourhoods of
zero in $`A_s` are modules over that ring.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Definition 7.29 for
  rational subsets, Proposition and Definition 5.51 for the localisation topology, and §8.1 for the
  coordinate ring of a rational subset.

## Provenance

Assembled from this repository's {module}`TauCeti.RingTheory.Huber.LocalizationTopology.Basic` API
and the valuation-extension results of
{module}`TauCeti.RingTheory.Huber.LocalizationTopology.Valuation`; nothing is ported. As in
{module}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Basic`, AINTLIB was *not* consulted —
no checkout of it was available in the authoring environment.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- *At a point of a rational subset the denominator is off the support*, read on the canonical
valuation rather than on the valuative relation. This is the third conjunct of
{name}`mem_rationalSubset_iff` in the form the extension results consume,
{name}`Valuation.extendToLocalization` being stated for valuations. -/
theorem valuation_ne_zero_of_mem_rationalSubset {Aplus : Subring A} {T : Finset A} {s : A}
    {v : Spv A} (hv : v ∈ rationalSubset Aplus T s) : v.valuation s ≠ 0 := by
  have h := ((mem_rationalSubset_iff Aplus T s v).mp hv).2.2
  rwa [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at h

variable [IsTopologicalRing A]

/-- The canonical valuation of a point in $`R(T/s)` extends continuously to the algebraic
localisation with {name}`locTopology`, provided the ring of definition lies in {lean}`Aplus`. -/
theorem isContinuous_extendToLocalization_of_mem_rationalSubset (P : PairOfDefinition A)
    (Aplus : Subring A) (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {v : Spv A} (hv : v ∈ rationalSubset Aplus T s) :
    letI := locTopology P T s S hden
    (v.valuation.extendToLocalization
      (Valuation.powers_le_supp_primeCompl (valuation_ne_zero_of_mem_rationalSubset hv))
      S).IsContinuous := by
  let _ := locTopology P T s S hden
  have hspa := rationalSubset_subset_spa Aplus T s hv
  have hA₀ : ∀ a ∈ P.ringOfDefinition, v.valuation a ≤ 1 := fun a ha ↦ by
    rw [← map_one v.valuation, valuation_le_iff]
    exact ((mem_spa_iff Aplus v).mp hspa).2 a (hP ha)
  have hT : ∀ t ∈ T, v.valuation t ≤ v.valuation s := fun t ht ↦
    (valuation_le_iff v t s).mpr (((mem_rationalSubset_iff Aplus T s v).mp hv).2.1 t ht)
  exact isContinuous_extendToLocalization S P T s hden
    ((isContinuous_def v).mp ((mem_spa_iff Aplus v).mp hspa).1)
    (valuation_ne_zero_of_mem_rationalSubset hv) hA₀ hT

/-- *Every point of $`R(T/s)` is the pullback of a point of the adic spectrum of the rational
localisation.* The canonical valuation of the point is continuous, dominates every numerator by the
denominator, and is $`\le 1` on $`A^+`; extending it along $`A \to A_s` therefore gives a continuous
valuation on $`A_s` that is $`\le 1` on the integral closure of $`A^+[T/s]`, and restricting it back
along the structure map returns the point.

Here $`A_s` carries {name}`locTopology`, not the topology of the completion. -/
theorem exists_mem_spa_comap_algebraMap_eq (P : PairOfDefinition A) (Aplus : Subring A)
    (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {v : Spv A} (hv : v ∈ rationalSubset Aplus T s) :
    letI := locTopology P T s S hden
    ∃ w ∈ spa (integralClosure ↥(Algebra.adjoin Aplus
        (Set.range fun t : T ↦ (divBy (t : A) s : S))) S).toSubring,
      comap (algebraMap A S) w = v := by
  let _ := locTopology P T s S hden
  have hs : v.valuation s ≠ 0 := valuation_ne_zero_of_mem_rationalSubset hv
  have hspa := rationalSubset_subset_spa Aplus T s hv
  have hplus : ∀ a ∈ Aplus, v.valuation a ≤ 1 := fun a ha ↦ by
    rw [← map_one v.valuation, valuation_le_iff]
    exact ((mem_spa_iff Aplus v).mp hspa).2 a ha
  have hT : ∀ t ∈ T, v.valuation t ≤ v.valuation s := fun t ht ↦
    (valuation_le_iff v t s).mpr (((mem_rationalSubset_iff Aplus T s v).mp hv).2.1 t ht)
  refine ⟨ofValuation
    (v.valuation.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S), ?_, ?_⟩
  · rw [mem_spa_iff]
    refine ⟨(isContinuous_ofValuation_iff _).mpr ?_, fun x hx ↦ ?_⟩
    · exact isContinuous_extendToLocalization_of_mem_rationalSubset P Aplus hP T s S hden hv
    · rw [vle_ofValuation, map_one]
      exact extendToLocalization_le_one_of_mem_integralClosure_adjoin_plus S T s Aplus hs
        hplus hT hx
  · rw [comap_ofValuation]
    refine Eq.trans (congrArg ofValuation (Valuation.ext fun a ↦ ?_)) (ofValuation_valuation v)
    exact Valuation.extendToLocalization_apply_map_apply _
      (Valuation.powers_le_supp_primeCompl hs) S a

/-- Pullback from the adic spectrum of the rational localisation lands in $`R(T/s)`. The structure
map inverts {lean}`s` and sends each $`t/s` into the plus ring of the localisation. -/
theorem image_comap_algebraMap_spa_subset_rationalSubset (P : PairOfDefinition A)
    (Aplus : Subring A) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locTopology P T s S hden
    comap (algebraMap A S) '' spa (integralClosure ↥(Algebra.adjoin Aplus
        (Set.range fun t : T ↦ (divBy (t : A) s : S))) S).toSubring ⊆
      rationalSubset Aplus T s := by
  let _ := locTopology P T s S hden
  rintro _ ⟨w, hw, rfl⟩
  exact comap_mem_rationalSubset (continuous_algebraMap_locTopology P T s S hden)
    (algebraMap_mem_integralClosure_adjoin_plus Aplus T s S) T s
    (IsLocalization.Away.mul_invSelf s)
    (fun t ht ↦ by
      rw [algebraMap_mul_invSelf]
      exact Subalgebra.algebraMap_mem (integralClosure _ S)
        (⟨_, Algebra.subset_adjoin ⟨⟨t, ht⟩, rfl⟩⟩ :
          ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))))) hw

/-- *The image of the adic spectrum of the rational localisation is exactly $`R(T/s)`.* The
inclusion $`\subseteq` is {name}`image_comap_algebraMap_spa_subset_rationalSubset`; the inclusion
$`\supseteq` is {name}`exists_mem_spa_comap_algebraMap_eq`. -/
theorem image_comap_algebraMap_spa_eq_rationalSubset (P : PairOfDefinition A) (Aplus : Subring A)
    (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locTopology P T s S hden
    comap (algebraMap A S) '' spa (integralClosure ↥(Algebra.adjoin Aplus
        (Set.range fun t : T ↦ (divBy (t : A) s : S))) S).toSubring =
      rationalSubset Aplus T s := by
  let _ := locTopology P T s S hden
  refine Set.Subset.antisymm
    (image_comap_algebraMap_spa_subset_rationalSubset P Aplus T s S hden) fun v hv ↦ ?_
  obtain ⟨w, hw, rfl⟩ := exists_mem_spa_comap_algebraMap_eq P Aplus hP T s S hden hv
  exact ⟨w, hw, rfl⟩

end TauCeti.ValuationSpectrum

end
