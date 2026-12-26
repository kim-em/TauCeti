/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Order.KrullDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Krull dimension of a localization

The primes of a localization at $`M` correspond to the primes of the base ring disjoint from $`M`,
with the same heights ({name}`IsLocalization.height_under`). Thus the dimension of the localization
is bounded by $`d` exactly when the heights of these primes are
({forward}`TauCeti.ringKrullDim_localization_le_iff_height_le`).

Localizing a quotient $`A / I` gives the quotient $`S / I S` of the localization, whose primes are
among those of $`A / I` ({forward}`TauCeti.strictMono_comap_quotientMap_algebraMap`), so its
dimension is at most that of $`A / I` ({forward}`TauCeti.ringKrullDim_quotient_map_algebraMap_le`).
If moreover every maximal ideal of $`A` containing $`I` meets $`M`, no prime of $`S / I S` pulls
back to a maximal ideal, so every chain of primes of $`S / I S` pulls back to one that a maximal
ideal lengthens, and the dimension drops by at least one
({forward}`TauCeti.ringKrullDim_quotient_map_algebraMap_add_one_le`). For a finitely generated
$`\mathbb{Z}`-algebra and $`M` the nonzero integers, this says that the generic fibre has smaller
dimension.
-/

public section

namespace TauCeti

/-- A localization of {lean}`A` at {lean}`M` has Krull dimension at most {lean}`d` if and only if
every prime of {lean}`A` disjoint from {lean}`M` has height at most {lean}`d`. -/
theorem ringKrullDim_localization_le_iff_height_le {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (d : WithBot ℕ∞) :
    ringKrullDim S ≤ d ↔
      ∀ p : Ideal A, p.IsPrime → Disjoint (M : Set A) p → (Ideal.height p : WithBot ℕ∞) ≤ d := by
  rw [ringKrullDim_le_iff_height_le]
  refine ⟨fun h p hp hdisj ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [← IsLocalization.height_map_of_disjoint (S := S) M p hdisj]
    exact h (IsLocalization.isPrime_of_isPrime_disjoint M S p hp hdisj)
  · rw [← IsLocalization.height_under M p]
    exact h (p.under A) inferInstance
      ((IsLocalization.isPrime_iff_isPrime_disjoint M S p).mp hp).2

/-- *Pulling back primes along a localized quotient.* For a localization {lean}`S` of {lean}`A` and
an ideal {lean}`I` of {lean}`A`, pulling back primes along $`A / I \to S / I S` is strictly
monotone: it is monotone, and injective because primes of a localization and of a quotient are
determined by their preimages. -/
theorem strictMono_comap_quotientMap_algebraMap {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A) :
    StrictMono (PrimeSpectrum.comap
      (Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map)) := by
  set g := Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map
  -- `g` composed with the quotient map of `A` is the quotient map of `S` composed with `A → S`
  have hg : g.comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk (I.map (algebraMap A S))).comp (algebraMap A S) :=
    Ideal.quotientMap_comp_mk Ideal.le_comap_map
  refine Monotone.strictMono_of_injective (fun P Q h ↦ Ideal.comap_mono h) fun P Q h ↦ ?_
  have h' := congrArg (PrimeSpectrum.comap (Ideal.Quotient.mk I)) h
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hg,
    PrimeSpectrum.comap_comp_apply, PrimeSpectrum.comap_comp_apply] at h'
  exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    (PrimeSpectrum.localization_comap_injective S M h')

/-- *Localizing a quotient does not raise its dimension.* For a localization {lean}`S` of {lean}`A`
and an ideal {lean}`I` of {lean}`A`, the Krull dimension of $`S / I S` is at most that of $`A / I`:
the primes of $`S / I S` pull back injectively, and monotonically, to primes of $`A / I`. -/
theorem ringKrullDim_quotient_map_algebraMap_le {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A) :
    ringKrullDim (S ⧸ I.map (algebraMap A S)) ≤ ringKrullDim (A ⧸ I) :=
  Order.krullDim_le_of_strictMono _ (strictMono_comap_quotientMap_algebraMap M I)

/-- *Localizing a quotient away from its maximal ideals lowers its dimension.* Let {lean}`S` be a
localization of {lean}`A` at {lean}`M` and {lean}`I` an ideal of {lean}`A` such that every maximal
ideal of {lean}`A` containing {lean}`I` meets {lean}`M`. Then $`\dim(S / I(S)) + 1 \le \dim(A / I)`.
-/
theorem ringKrullDim_quotient_map_algebraMap_add_one_le {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A)
    (hM : ∀ P : Ideal A, P.IsMaximal → I ≤ P → ¬Disjoint (M : Set A) P) :
    ringKrullDim (S ⧸ I.map (algebraMap A S)) + 1 ≤ ringKrullDim (A ⧸ I) := by
  refine Order.krullDim_add_one_le_of_strictMono _
    (strictMono_comap_quotientMap_algebraMap M I) fun Q hQ ↦ ?_
  set g := Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map
  rw [PrimeSpectrum.isMax_iff] at hQ
  -- The preimage `P` of `Q` in `A` is maximal and contains `I`, but meets `M` in no element,
  -- since elements of `M` become units in `S`.
  set P := ((PrimeSpectrum.comap g Q).asIdeal).comap (Ideal.Quotient.mk I)
  have hP : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  refine hM P hP (fun x hx ↦ ?_) (Set.disjoint_left.mpr fun m hm hmP ↦ Q.isPrime.ne_top ?_)
  · simp [P, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  · have hmQ : Ideal.Quotient.mk _ (algebraMap A S m) ∈ Q.asIdeal := by
      simpa [P, g, Ideal.quotientMap_mk] using hmP
    exact Ideal.eq_top_of_isUnit_mem _ hmQ
      ((IsLocalization.map_units S (⟨m, hm⟩ : M)).map (Ideal.Quotient.mk _))

end TauCeti
