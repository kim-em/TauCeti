/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of most Frobenii and properness of the localized Frobenius filter

Let $`F` be a number field and $`G_F`, the absolute Galois group {name}`Field.absoluteGaloisGroup`
of $`F`, with the Krull topology. For any set of finite places of Dirichlet density one, the set of
arithmetic Frobenius lifts is dense in $`G_F` ({name}`TauCeti.GaloisRep.dense_frobeniusSet`).
Applying this to the intersection of the degree-one places
({name}`TauCeti.hasDirichletDensity_compl_higherDegreePrimes`) with the complement of any finite
exceptional set shows that every nonempty open subset of $`G_F` contains the geometric Frobenius of
a Frobenius datum ({forward}`IsOpen.exists_frobeniusDatum_mem`).

Specializing the abstract density implication {name}`Filter.Eventually.dense_of_mostFrobeniiOf` from
{module}`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic` to
$`\operatorname{mostFrobenii}(F)` yields {forward}`Filter.Eventually.dense_of_mostFrobenii` and
properness ({forward_lean (ns := Filter.Eventually)}`NeBot`) of the localized filter
$`\operatorname{mostFrobeniiAt}(F, g)` ({forward}`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`).

## Main results

* {forward}`IsOpen.exists_frobeniusDatum_mem`: every nonempty open subset of $`G_F` contains the
  geometric Frobenius of a {name (full := TauCeti.GaloisRep.FrobeniusDatum)}`FrobeniusDatum` for
  $`F` avoiding any finite set of places.
* {forward}`Filter.Eventually.dense_of_mostFrobenii`: a property holding for most Frobenius data
  holds on a dense subset of $`G_F`.
* {forward}`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`,
  {forward}`TauCeti.GaloisRep.instNeBotMostFrobenii`: the filters
  $`\operatorname{mostFrobeniiAt}(F, g)` and $`\operatorname{mostFrobenii}(F)` are proper
  ({forward_lean (ns := Filter.Eventually)}`NeBot`).

## References

* N. Chebotarev, *Die Bestimmung der Dichtigkeit einer Menge von Primzahlen, welche zu einer
  gegebenen Substitutionsklasse gehören*, Math. Ann. 95 (1926), 191–228.
* J. Neukirch, _Algebraic Number Theory_ (1999), Chapter VII, §13.

## Provenance

Adapted from the source's Chebotarev lemma (counterpart of
{forward}`IsOpen.exists_frobeniusDatum_mem`), the source's lemma on density from most Frobenius data
(counterpart of {forward}`Filter.Eventually.dense_of_mostFrobenii`), and the
$`\operatorname{NeBot}(\operatorname{mostFrobeniiAt}(E, g))` instance in
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/GaloisRep/Main/Defs.lean (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Filter Topology NumberField IsDedekindDomain
open scoped Pointwise

variable {F : Type*} [Field F] [NumberField F]

/-- *Chebotarev existence of Frobenius data in open sets.* Let $`O \subseteq G_F` be a nonempty open
set and {lean}`P` a property holding for all but finitely many finite places of {lean}`F`. Then
there is a Frobenius datum $`x` of type {lean}`TauCeti.GaloisRep.FrobeniusDatum F` with {lean}`P`
holding at the place {name}`TauCeti.GaloisRep.FrobeniusDatum.place` of $`x` and the Frobenius
{name}`TauCeti.GaloisRep.FrobeniusDatum.frob` of $`x` lying in $`O`. -/
theorem IsOpen.exists_frobeniusDatum_mem {O : Set (Field.absoluteGaloisGroup F)}
    (hO : IsOpen O) (hO_ne : O.Nonempty) {P : HeightOneSpectrum (𝓞 F) → Prop}
    (hP : ∀ᶠ w in cofinite, P w) :
    ∃ x : TauCeti.GaloisRep.FrobeniusDatum F, P x.place ∧ x.frob ∈ O := by
  have hP_dens : NumberField.Set.HasDirichletDensity {w | P w} 1 :=
    NumberField.Set.hasDirichletDensity_one_of_finite_compl (Filter.mem_cofinite.mp hP)
  have h_dens : NumberField.Set.HasDirichletDensity
      ((TauCeti.higherDegreePrimes F)ᶜ ∩ {w | P w}) 1 :=
    TauCeti.hasDirichletDensity_compl_higherDegreePrimes.inter_of_hasDirichletDensity_one hP_dens
  obtain ⟨σ, hσ_inv, hσ_frob⟩ :=
    (TauCeti.GaloisRep.dense_frobeniusSet h_dens).inter_open_nonempty O⁻¹ hO.inv hO_ne.inv
  obtain ⟨w, ⟨hw_deg, hwP⟩, Q, hQ_max, hQ_under, hσ⟩ :=
    TauCeti.GaloisRep.mem_frobeniusSet.mp hσ_frob
  have hprime : (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact TauCeti.compl_higherDegreePrimes.subset hw_deg
  exact ⟨⟨w, hprime, Q, hQ_max, hQ_under, σ⁻¹, by simpa using hσ⟩, hwP, Set.mem_inv.mp hσ_inv⟩

/-- If a property holds for the Frobenius element of most Frobenius data over {lean}`F`, then it
holds on a dense subset of {lean}`Field.absoluteGaloisGroup F`. -/
theorem Filter.Eventually.dense_of_mostFrobenii {p : Field.absoluteGaloisGroup F → Prop}
    (h : ∀ᶠ x : TauCeti.GaloisRep.FrobeniusDatum F in TauCeti.GaloisRep.mostFrobenii F,
      p x.frob) :
    Dense {s : Field.absoluteGaloisGroup F | p s} := by
  rw [TauCeti.GaloisRep.mostFrobenii_def] at h
  exact h.dense_of_mostFrobeniiOf fun hO hO_ne hR ↦ hO.exists_frobeniusDatum_mem hO_ne hR

namespace TauCeti.GaloisRep

/-- The localized filter {lean}`mostFrobeniiAt F g` is proper ({name}`NeBot`) for every
$`g \in G_F`. -/
instance instNeBotMostFrobeniiAt (g : Field.absoluteGaloisGroup F) :
    NeBot (mostFrobeniiAt F g) := by
  rw [mostFrobeniiAt_def]
  refine neBot_inf_comap_iff_map.mpr (inf_neBot_iff.mpr fun s h_most _ ↦ ?_)
  have h_ev : ∀ᶠ x : FrobeniusDatum F in mostFrobenii F, x.frob ∈ s := h_most
  exact h_ev.dense_of_mostFrobenii.inter_nhds_nonempty

/-- The filter {lean}`mostFrobenii F` is proper ({name}`NeBot`). -/
instance instNeBotMostFrobenii : NeBot (mostFrobenii F) :=
  neBot_of_le (mostFrobeniiAt_le_mostFrobenii (1 : Field.absoluteGaloisGroup F))


end TauCeti.GaloisRep
