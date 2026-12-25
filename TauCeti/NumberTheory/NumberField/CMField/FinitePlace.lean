/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.CMField.Inertia
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugate of a finite place of a CM field

Complex conjugation $`x \mapsto \operatorname{conj}(x)` of a CM field $`E` permutes its finite
places: the conjugate $`\operatorname{conj}(w)` of a finite place $`w`
({forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace`) is its image under the isomorphism of
rings of integers induced by $`\operatorname{complexConj}(E)`, and is the unique finite place with
$`|\operatorname{conj}(x)|_{\operatorname{conj}(w)} = |x|_w` for $`x \in E`. Conjugation of finite
places is an involution. The places $`w` with $`\operatorname{conj}(w) \ne w` lie above the places
of the maximal real subfield $`E^+` that split in $`E`; at them, conjugation of the adeles of $`E`
exchanges the completions at $`w` and at $`\operatorname{conj}(w)`.

## Main declarations

* {forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace`: the conjugate of a finite place.
* {forward}`IsDedekindDomain.HeightOneSpectrum.valuation_conjPlace`:
  $`|\operatorname{conj}(x)|_{\operatorname{conj}(w)} = |x|_w`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_eq_smul`: $`\operatorname{conj}(w)` is
  $`\operatorname{complexConj}(E) \cdot w`; so a set of places disjoint from its conjugate set
  contains no conjugate of its places
  ({forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_notMem_of_disjoint`).
* {forward}`IsDedekindDomain.HeightOneSpectrum.valuation_complexConj`:
  $`|\operatorname{conj}(x)|_w = |x|_{\operatorname{conj}(w)}`, and
  {forward}`IsDedekindDomain.HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq`: conjugation
  preserves the valuation of a place fixed by conjugation.
* {forward}`IsDedekindDomain.HeightOneSpectrum.map_asIdeal_of_conjPlace_eq`: the ideal of a place
  fixed by conjugation is stable under conjugation of the integers.
* {forward}`IsDedekindDomain.HeightOneSpectrum.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq`:
  membership in the ideal of a self-conjugate finite place is preserved by complex conjugation.
* {forward}`IsDedekindDomain.HeightOneSpectrum.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm`:
  at a self-conjugate place of prime norm, conjugation acts trivially modulo the place.
* {forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm`: if $`\mathcal{O} E`
  contains $`i` with $`i^2 = -1` and $`\beta` with $`\beta + \operatorname{conj}(\beta) = 1`, every
  finite place of prime norm is split.
* {forward}`TauCeti.NumberField.IsCMField.finite_setOf_sub_ringOfIntegersComplexConj_mem`: for
  $`\operatorname{conj}(y) \ne y`, only finitely many finite places contain
  $`y - \operatorname{conj}(y)`.
* {forward}`TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq`: only finitely many
  finite places of prime norm are fixed by conjugation.
* {forward}`IsDedekindDomain.HeightOneSpectrum.eq_conjPlace_iff`: the conjugate place is the only
  finite place with this property.
* {forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_conjPlace`: conjugation of finite places is
  an involution.
* {forward}`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_pair`,
  {forward}`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_compl_pair`:
  $`\{w, \operatorname{conj}(w)\}` and its complement are stable under
  {forward (full := IsDedekindDomain.HeightOneSpectrum.conjPlace)}`conjPlace`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff`: a place and its
  conjugate lie over the same rational prime; so the places containing a natural number
  ({forward}`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem`) and the union
  $`S \cup \operatorname{conj}(S)` of a set of places with its conjugates
  ({forward}`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_union_image`) are stable under
  {forward (full := IsDedekindDomain.HeightOneSpectrum.conjPlace)}`conjPlace`.
* {forward}`Set.Finite.union_preimage_conjPlace`: if $`S` is finite, then
  $`S \cup \operatorname{conjPlace}^{-1}(S)` is finite.
* {forward}`IsDedekindDomain.HeightOneSpectrum.asIdeal_conjPlace`: the prime ideal of
  $`\operatorname{conj}(w)` is $`\operatorname{complexConj}(E)` applied to the prime ideal of $`w`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.absNorm_asIdeal_conjPlace`: a finite place and its
  conjugate have the same absolute norm.
* {forward}`IsDedekindDomain.HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace`: a finite place
  and its conjugate have residue fields of the same cardinality.
* {forward}`IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield`:
  for any CM field $`K`, every prime of $`\mathcal{O} K` above $`u \cap \mathcal{O} K^+` is $`u` or
  $`\operatorname{conj}(u)`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.under_conjPlace`,
  {forward}`IsDedekindDomain.HeightOneSpectrum.under_eq_under_iff_eq_or_eq_conjPlace`: the finite
  places of $`E` above the place of $`E^+` below $`w` are $`w` and $`\operatorname{conj}(w)`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_finrank_eq_two`: when
  $`[K : \mathbb{Q}] = 2`, every prime of $`\mathcal{O} K` above $`u \cap \mathbb{Z}` is $`u` or
  $`\operatorname{conj}(u)`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.liesOver_conjPlace_of_liesOver`: complex conjugation
  of finite places commutes with {name}`Ideal.LiesOver` in extensions $`K \subseteq E` of CM fields,
  with {forward_lean (ns := IsDedekindDomain.HeightOneSpectrum)}`under`
  ({forward}`IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_conjPlace_under`) and with
  {forward_lean (ns := IsDedekindDomain.HeightOneSpectrum)}`primesAbove`
  ({forward}`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_primesAbove`).
* {forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_liesOver`: a finite place of $`E`
  lying over a split finite place of a CM subfield $`K` is split.
* {forward}`IsDedekindDomain.HeightOneSpectrum.setOf_liesOver_pair_eq_pair`: when $`u` is the unique
  finite place of $`E` lying over $`w`, the places lying over $`w` or
  {forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace` of $`w` are
  $`\{u, \operatorname{conj}(u)\}`.

## Provenance

{forward}`IsDedekindDomain.HeightOneSpectrum.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq`,
{forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm` (from
the source's lemma that places of prime norm are split) and
{forward}`TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq` (from
[New.finite_prime_q_star_eq][FrobeniusOrbits-132]) are adapted from
[grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean][FrobeniusOrbits]
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC).

{forward}`IsDedekindDomain.HeightOneSpectrum.liesOver_conjPlace_of_liesOver` and
{forward}`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_liesOver` are adapted and generalized
from the source's lemma that a place lying over a split place is split in
[src/Lib/GaloisRep/Main/QuadraticStep.lean][QuadraticStep]
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(commit [647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grhlean-647eeed], Apache 2.0,
Copyright 2026 Anthropic, PBC).

{forward}`IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_conjPlace_under` (from the source's
lemma on the place below a conjugate place in [grh/src/Lib/Adelic/Adeles/Basic.lean][Basic]) and,
from [src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean][CommutingHeckeFamilies],
{forward}`IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_primesAbove` (the source's lemma on
conjugates of places above a place) and
{forward}`IsDedekindDomain.HeightOneSpectrum.setOf_liesOver_pair_eq_pair` (the source's local
retraction lemma for split places) are adapted from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC).

[FrobeniusOrbits]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FrobeniusOrbits-132]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean#L132
[grhlean-647eeed]: https://github.com/lsernau/grh-lean/tree/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
[QuadraticStep]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/QuadraticStep.lean
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/Basic.lean
[CommutingHeckeFamilies]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The *conjugate* $`\operatorname{conj}(w)` of a finite place {lean}`w` of a CM field: its image
under complex conjugation, the unique finite place with
$`|\operatorname{conj}(x)|_{\operatorname{conj}(w)} = |x|_w` for $`x \in E`
({forward}`valuation_conjPlace`, {forward}`eq_conjPlace_iff`). -/
noncomputable def conjPlace (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) :=
  equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv) w

/-- Transporting finite places along complex conjugation is {name}`conjPlace`. -/
theorem coe_equivOfRingEquiv_complexConj :
    ⇑(equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv)) =
      (conjPlace : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 E)) :=
  (rfl)

/-- A place and its conjugate lie over the same rational prime: a natural number lies in the ideal
of $`\operatorname{conj}(w)` exactly when it lies in that of {lean}`w`. -/
theorem natCast_mem_asIdeal_conjPlace_iff (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    (n : 𝓞 E) ∈ w.conjPlace.asIdeal ↔ (n : 𝓞 E) ∈ w.asIdeal :=
  natCast_mem_asIdeal_equivOfRingEquiv_iff _ w n

/-- The conjugate place carries the valuation of {lean}`w` along conjugation:
$`|\operatorname{conj}(x)|_{\operatorname{conj}(w)} = |x|_w`. -/
@[simp]
theorem valuation_conjPlace (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    w.conjPlace.valuation E (complexConj E x) = w.valuation E x :=
  RingEquiv.valuation_equivOfRingEquiv _ w x

/-- Conjugation carries integer valuations to the conjugate place:
$`v_{\operatorname{conj}(w)}(\operatorname{conj}(x)) = v_w(x)`. -/
@[simp]
theorem intValuation_conjPlace (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    w.conjPlace.intValuation (ringOfIntegersComplexConj E x) = w.intValuation x := by
  simpa only [← coe_ringOfIntegersComplexConj, valuation_of_algebraMap] using
    valuation_conjPlace w (x : E)

/-- Conjugation preserves integer valuations of natural numbers:
$`v_{\operatorname{conj}(w)}(M) = v_w(M)`. -/
@[simp]
theorem intValuation_conjPlace_natCast (w : HeightOneSpectrum (𝓞 E)) (M : ℕ) :
    w.conjPlace.intValuation (M : 𝓞 E) = w.intValuation (M : 𝓞 E) := by
  simpa using intValuation_conjPlace w (M : 𝓞 E)

/-- *The conjugate place is characterised by its valuation*: {lean}`w'` is the conjugate of
{lean}`w` exactly when $`|\operatorname{conj}(x)|_{w'} = |x|_w` for all $`x \in E`. -/
theorem eq_conjPlace_iff {w w' : HeightOneSpectrum (𝓞 E)} :
    w' = w.conjPlace ↔ ∀ x : E, w'.valuation E (complexConj E x) = w.valuation E x :=
  RingEquiv.eq_equivOfRingEquiv_iff _

/-- Conjugation of finite places is an involution. -/
@[simp]
theorem conjPlace_conjPlace (w : HeightOneSpectrum (𝓞 E)) : w.conjPlace.conjPlace = w :=
  (eq_conjPlace_iff.2 fun x ↦ by
    rw [← valuation_conjPlace w (complexConj E x), complexConj_apply_apply]).symm

/-- The conjugate of a split finite place is also split. -/
theorem conjPlace_conjPlace_ne {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) :
    w.conjPlace.conjPlace ≠ w.conjPlace := by
  rw [conjPlace_conjPlace]
  exact hw.symm

/-- The pair $`\{w, \operatorname{conj}(w)\}` is stable under {name}`conjPlace`. -/
@[simp]
theorem preimage_conjPlace_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [Function.Involutive.eq_iff conjPlace_conjPlace,
    (Function.Involutive.injective conjPlace_conjPlace).eq_iff, or_comm]

/-- The complement of $`\{w, \operatorname{conj}(w)\}` is stable under {name}`conjPlace`. -/
theorem preimage_conjPlace_compl_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ =
      ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
  rw [Set.preimage_compl, preimage_conjPlace_pair]

/-- The union $`S \cup \operatorname{conj}(S)` of a set of finite places with its conjugates is
stable under {name}`conjPlace`. -/
theorem preimage_conjPlace_union_image (S : Set (HeightOneSpectrum (𝓞 E))) :
    conjPlace ⁻¹' (S ∪ conjPlace '' S) = S ∪ conjPlace '' S := by
  have hinv : Function.Involutive (conjPlace : HeightOneSpectrum (𝓞 E) → _) := conjPlace_conjPlace
  rw [Set.preimage_union, hinv.injective.preimage_image, hinv.image_eq_preimage_symm,
    Set.union_comm]

/-- The finite places containing a natural number {lean}`n`, such as the places above a rational
prime, are stable under {name}`conjPlace`. -/
theorem preimage_conjPlace_setOf_natCast_mem (n : ℕ) :
    conjPlace ⁻¹' {w : HeightOneSpectrum (𝓞 E) | (n : 𝓞 E) ∈ w.asIdeal} =
      {w | (n : 𝓞 E) ∈ w.asIdeal} :=
  Set.ext fun w ↦ natCast_mem_asIdeal_conjPlace_iff w n

/-- If {lean}`S` is a finite set of finite places of a CM field, then {lean}`S ∪ conjPlace ⁻¹' S` is
finite. -/
theorem _root_.Set.Finite.union_preimage_conjPlace {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : S.Finite) : (S ∪ conjPlace ⁻¹' S).Finite :=
  hS.union (hS.preimage (Function.Involutive.injective conjPlace_conjPlace).injOn)

/-- The prime ideal of $`\operatorname{conj}(w)` is {lean}`complexConj E • w.asIdeal`. -/
@[simp]
theorem asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    w.conjPlace.asIdeal = complexConj E • w.asIdeal := by
  rw [conjPlace, asIdeal_equivOfRingEquiv, ← map_ringOfIntegersComplexConj_eq_smul]
  refine congrArg (fun f : 𝓞 E →+* 𝓞 E ↦ w.asIdeal.map f)
    (RingHom.ext fun x ↦ RingOfIntegers.ext ?_)
  simp

/-- The conjugate of a finite place is its image under the action of {lean}`complexConj E`. -/
theorem conjPlace_eq_smul (w : HeightOneSpectrum (𝓞 E)) : w.conjPlace = complexConj E • w :=
  HeightOneSpectrum.ext (by rw [asIdeal_conjPlace, asIdeal_smul])

/-- If a set {lean}`Q` of finite places is disjoint from its image under {lean}`complexConj E`, the
conjugate of a place of {lean}`Q` is not in {lean}`Q`. -/
theorem conjPlace_notMem_of_disjoint {Q : Set (HeightOneSpectrum (𝓞 E))}
    (hQ : Disjoint Q (complexConj E • Q)) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ Q) :
    w.conjPlace ∉ Q := fun h ↦
  Set.disjoint_left.mp hQ h (by rw [conjPlace_eq_smul]; exact Set.smul_mem_smul_set hw)

/-- The conjugate of a finite place has the same absolute norm as the place itself. -/
theorem absNorm_asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm w.conjPlace.asIdeal = Ideal.absNorm w.asIdeal := by
  rw [asIdeal_conjPlace, Ideal.absNorm_smul]

/-- The residue fields at a finite place and at its conjugate have the same cardinality. -/
theorem natCard_quotient_asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) = Nat.card (𝓞 E ⧸ w.asIdeal) := by
  rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard, absNorm_asIdeal_conjPlace]

/-- $`|\operatorname{conj}(x)|_w = |x|_{\operatorname{conj}(w)}`: the valuation at {lean}`w` of a
conjugate is the valuation at the conjugate place. -/
theorem valuation_complexConj (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    w.valuation E ((complexConj E).toRingEquiv x) = w.conjPlace.valuation E x := by
  rw [AlgEquiv.coe_toRingEquiv, ← valuation_conjPlace w (complexConj E x),
    complexConj_apply_apply]

/-- An integer belongs to the conjugate prime ideal exactly when its conjugate belongs to
the original prime ideal. -/
theorem mem_asIdeal_conjPlace_iff (w : HeightOneSpectrum (𝓞 E)) (z : 𝓞 E) :
    z ∈ w.conjPlace.asIdeal ↔ ringOfIntegersComplexConj E z ∈ w.asIdeal := by
  rw [← w.conjPlace.valuation_lt_one_iff_mem (K := E),
    ← w.valuation_lt_one_iff_mem (K := E)]
  simp only [← RingOfIntegers.coe_eq_algebraMap, coe_ringOfIntegersComplexConj]
  rw [← w.valuation_complexConj (z : E), AlgEquiv.coe_toRingEquiv]

/-- At a place with $`\operatorname{conj}(w) = w`, complex conjugation preserves the {lean}`w`-adic
valuation. -/
theorem valuation_complexConj_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)}
    (h : w.conjPlace = w) (x : E) :
    w.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x := by
  rw [valuation_complexConj, h]

/-- The ideal of a finite place fixed by conjugation is stable under conjugation of the
integers. -/
theorem map_asIdeal_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace = w) :
    w.asIdeal.map (ringOfIntegersComplexConj E) = w.asIdeal := by
  rw [map_ringOfIntegersComplexConj_eq_smul, ← asIdeal_conjPlace, h]

/-- At a finite place fixed by conjugation, an integer lies in {lean}`w.asIdeal` if and only if its
complex conjugate does. -/
@[simp]
theorem ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq (w : HeightOneSpectrum (𝓞 E))
    (hw : w.conjPlace = w) (x : 𝓞 E) :
    ringOfIntegersComplexConj E x ∈ w.asIdeal ↔ x ∈ w.asIdeal := by
  simpa only [hw] using (w.mem_asIdeal_conjPlace_iff x).symm

/-- At a self-conjugate finite place of prime norm, complex conjugation acts trivially modulo the
place: every residue class is the class of an integer, which conjugation fixes. -/
theorem sub_ringOfIntegersComplexConj_mem_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E))
    (hprime : (Ideal.absNorm w.asIdeal).Prime) (hw : w.conjPlace = w) (y : 𝓞 E) :
    y - ringOfIntegersComplexConj E y ∈ w.asIdeal := by
  obtain ⟨n, hn⟩ :=
    Ideal.exists_sub_intCast_mul_mem_of_prime_absNorm hprime w.isPrime.one_notMem y
  have hmem : y - (n : 𝓞 E) ∈ w.asIdeal := by simpa using hn
  have hconj_mem : ringOfIntegersComplexConj E (y - (n : 𝓞 E)) ∈ w.asIdeal :=
    (w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw _).mpr hmem
  have hdiff : y - ringOfIntegersComplexConj E y =
      (y - (n : 𝓞 E)) - ringOfIntegersComplexConj E (y - (n : 𝓞 E)) := by
    rw [map_sub, map_intCast]
    ring
  rw [hdiff]
  exact w.asIdeal.sub_mem hmem hconj_mem

/-- If {lean}`𝓞 E` contains a square root {lean}`i` of $`-1` and an integer {lean}`β` with
$`\beta + \operatorname{conj}(\beta) = 1`, then every finite place of prime norm is split
({lean}`w.conjPlace ≠ w`): otherwise conjugation acts trivially modulo {lean}`w`, so {lean}`w`
contains $`-i(i - \operatorname{conj}(i)) = 2` and then
$`2 \beta - (\beta - \operatorname{conj}(\beta)) = 1`. -/
theorem conjPlace_ne_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E)) {i β : 𝓞 E}
    (hi_sq : i ^ 2 = -1) (hβ : β + ringOfIntegersComplexConj E β = 1)
    (hprime : (Ideal.absNorm w.asIdeal).Prime) : w.conjPlace ≠ w := by
  intro hw
  have hsub := w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw
  have h2 : (2 : 𝓞 E) ∈ w.asIdeal := by
    convert w.asIdeal.mul_mem_left (-i) (hsub i) using 1
    rw [ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hi_sq]
    linear_combination 2 * hi_sq
  have hone : (1 : 𝓞 E) = 2 * β - (β - ringOfIntegersComplexConj E β) := by
    linear_combination -hβ
  exact w.isPrime.one_notMem (hone ▸ w.asIdeal.sub_mem (w.asIdeal.mul_mem_right β h2) (hsub β))

/-- *Primes above $`u \cap \mathcal{O} K^+` in a CM field.* For any CM field {lean}`K` and finite
place {lean}`u` of {lean}`K`, every prime ideal {lean}`Q` of {lean}`𝓞 K` lying over
{lean}`u.asIdeal.under (𝓞 (maximalRealSubfield K))` is {lean}`u.asIdeal` or
{lean}`u.conjPlace.asIdeal`. -/
theorem eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (u : HeightOneSpectrum (𝓞 K)) {Q : Ideal (𝓞 K)} [Q.IsPrime]
    [Q.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K)))] :
    Q = u.asIdeal ∨ Q = u.conjPlace.asIdeal := by
  have : u.asIdeal.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K))) := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (u.asIdeal.under (𝓞 (maximalRealSubfield K))) u.asIdeal Q (K ≃ₐ[maximalRealSubfield K] K)
  rcases eq_one_or_eq_complexConj σ with rfl | rfl
  · exact Or.inl (by simpa using hσ.symm)
  · exact Or.inr (by rw [asIdeal_conjPlace, hσ])

/-- A finite place of a CM field and its conjugate lie over the same place of the maximal real
subfield. -/
@[simp]
theorem under_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    (conjPlace w).under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) :=
  HeightOneSpectrum.ext (by simp [asIdeal_conjPlace])

/-- *The places above a place of $`E^+`.* Two finite places {lean}`u`, {lean}`w` of a CM field
{lean}`E` lie over the same place of the maximal real subfield $`E^+` exactly when $`u = w` or
$`u = \operatorname{conj}(w)`. -/
theorem under_eq_under_iff_eq_or_eq_conjPlace {u w : HeightOneSpectrum (𝓞 E)} :
    u.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) ↔
      u = w ∨ u = conjPlace w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : u.asIdeal.LiesOver (w.asIdeal.under (𝓞 (maximalRealSubfield E))) :=
      ⟨by simpa using (congrArg asIdeal h).symm⟩
    exact (eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield w).imp
      HeightOneSpectrum.ext HeightOneSpectrum.ext
  · rintro (rfl | rfl)
    exacts [rfl, under_conjPlace w]

/-- *Primes above $`u \cap \mathbb{Z}` in an imaginary quadratic field.* If {lean}`K` is a CM field
with $`[K : \mathbb{Q}] = 2`, every prime ideal {lean}`Q` of {lean}`𝓞 K` lying over
$`u \cap \mathbb{Z}` is {lean}`u.asIdeal` or {lean}`u.conjPlace.asIdeal`. -/
theorem eq_or_eq_conjPlace_of_finrank_eq_two
    {K : Type*} [Field K] [NumberField K] [IsCMField K] (hK : Module.finrank ℚ K = 2)
    (u : HeightOneSpectrum (𝓞 K)) {Q : Ideal (𝓞 K)} [Q.IsPrime]
    [Q.LiesOver (u.asIdeal.under ℤ)] :
    Q = u.asIdeal ∨ Q = u.conjPlace.asIdeal := by
  have hsurj : Function.Surjective (algebraMap ℤ (𝓞 (maximalRealSubfield K))) :=
    (RingOfIntegers.bijective_algebraMap_int_of_finrank_eq_one
      (finrank_maximalRealSubfield_eq_one_of_finrank_eq_two hK)).surjective
  have : Q.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K))) := by
    rw [Ideal.liesOver_iff]
    have hunder : (u.asIdeal.under (𝓞 (maximalRealSubfield K))).under ℤ =
        (Q.under (𝓞 (maximalRealSubfield K))).under ℤ := by
      rw [Ideal.under_under, Ideal.under_under, ← Ideal.over_def Q (u.asIdeal.under ℤ)]
    exact Ideal.comap_injective_of_surjective _ hsurj hunder
  exact eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield u

section Extension

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [Algebra K E]

/-- *Complex conjugation of finite places respects {name}`Ideal.LiesOver`.* For CM fields
$`K \subseteq E`, if {lean}`v` lies over {lean}`u`, then $`\operatorname{conj}(v)` lies over
$`\operatorname{conj}(u)`.
-/
instance liesOver_conjPlace_of_liesOver {v : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal] :
    v.conjPlace.asIdeal.LiesOver u.conjPlace.asIdeal := by
  rw [Ideal.liesOver_iff, asIdeal_conjPlace v, asIdeal_conjPlace u, under_complexConj_smul,
    ← Ideal.over_def v.asIdeal u.asIdeal]

/-- For CM fields $`K \subseteq E`, the place of {lean}`K` below the conjugate of a finite place
{lean}`v` of {lean}`E` is the conjugate of the place below {lean}`v`. -/
theorem under_conjPlace_eq_conjPlace_under (v : HeightOneSpectrum (𝓞 E)) :
    v.conjPlace.under (𝓞 K) = (v.under (𝓞 K)).conjPlace :=
  HeightOneSpectrum.ext
    (Ideal.over_def v.conjPlace.asIdeal (v.under (𝓞 K)).conjPlace.asIdeal).symm

/-- The conjugates of the places above {lean}`S` are the places above the conjugates of {lean}`S`.
-/
@[simp]
theorem preimage_conjPlace_primesAbove (S : Set (HeightOneSpectrum (𝓞 K))) :
    conjPlace ⁻¹' primesAbove (𝓞 K) (𝓞 E) S = primesAbove (𝓞 K) (𝓞 E) (conjPlace ⁻¹' S) :=
  Set.ext fun _ ↦ by simp [under_conjPlace_eq_conjPlace_under]

/-- *Splitting lifts from a CM subfield.* For CM fields $`K \subseteq E`, any finite place {lean}`v`
of {lean}`E` lying over a split finite place {lean}`u` of {lean}`K`
($`\operatorname{conj}(u) \ne u`) is itself split ($`\operatorname{conj}(v) \ne v`). -/
theorem conjPlace_ne_of_liesOver {v : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal]
    (hu : u.conjPlace ≠ u) : v.conjPlace ≠ v := by
  intro h
  exact hu (HeightOneSpectrum.ext <| by
    rw [Ideal.over_def v.conjPlace.asIdeal u.conjPlace.asIdeal, h,
      ← Ideal.over_def v.asIdeal u.asIdeal])

/-- If {lean}`u` is the unique finite place of {lean}`E` lying over {lean}`w`, then the finite
places of {lean}`E` lying over {lean}`w` or {lean}`w.conjPlace` are precisely
$`\{u, \operatorname{conj}(u)\}`. -/
theorem setOf_liesOver_pair_eq_pair {w : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 E)}
    (h_unique : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal.LiesOver w.asIdeal ↔ v = u) :
    {v : HeightOneSpectrum (𝓞 E) |
      v.asIdeal.LiesOver w.asIdeal ∨ v.asIdeal.LiesOver w.conjPlace.asIdeal} =
      {u, u.conjPlace} := by
  have hu_over : u.asIdeal.LiesOver w.asIdeal := (h_unique u).mpr rfl
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hv | hv)
    · exact Or.inl ((h_unique v).mp hv)
    · have hvc : v.conjPlace.asIdeal.LiesOver w.asIdeal := by
        simpa only [conjPlace_conjPlace] using
          (liesOver_conjPlace_of_liesOver (K := K) (E := E) (v := v) (u := w.conjPlace))
      have heq : v.conjPlace = u := (h_unique v.conjPlace).mp hvc
      exact Or.inr (by rw [← heq, conjPlace_conjPlace])
  · rintro (rfl | rfl)
    · exact Or.inl hu_over
    · exact Or.inr (liesOver_conjPlace_of_liesOver (K := K) (E := E) (v := u) (u := w))

end Extension

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.NumberField.IsCMField

open IsDedekindDomain

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- For an integer {lean}`y` of a CM field with $`\operatorname{conj}(y) \ne y`, only finitely many
finite places contain $`y - \operatorname{conj}(y)`. -/
theorem finite_setOf_sub_ringOfIntegersComplexConj_mem {y : 𝓞 E}
    (hy : ringOfIntegersComplexConj E y ≠ y) :
    {w : HeightOneSpectrum (𝓞 E) | y - ringOfIntegersComplexConj E y ∈ w.asIdeal}.Finite :=
  finite_setOf_mem_asIdeal (sub_ne_zero.2 hy.symm)

variable (E) in
/-- In any CM number field {lean}`E`, only finitely many finite places of prime norm are fixed by
complex conjugation. -/
theorem finite_prime_absNorm_and_conjPlace_eq :
    {w : HeightOneSpectrum (𝓞 E) | (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace = w}.Finite := by
  obtain ⟨y, hy⟩ := exists_ringOfIntegersComplexConj_ne (K := E)
  exact (finite_setOf_sub_ringOfIntegersComplexConj_mem hy).subset fun w ⟨hprime, hw⟩ ↦
    w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw y

end TauCeti.NumberField.IsCMField
