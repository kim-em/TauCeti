/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FromU1
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator
import scripts.DocRoles

set_option doc.verso true

/-!
# Auxiliary sets and auxiliary prime data

Let $`E` be a CM field, $`G_E = \operatorname{Gal}(E^{\mathrm{alg}}/E)`, and write
$`\operatorname{conj}(v)` for the conjugate of a finite place $`v` of $`E`. Selmer groups of
anticyclotomic twists can be bounded by allowing ramification at auxiliary primes of prime norm,
each carrying an anticyclotomic character that is ramified only at it and its conjugate. This file
defines the two notions of this bookkeeping.

* An _auxiliary set_ for a set $`S` of finite places is a finite set $`I` of places of prime norm
  with $`v \notin S`, $`\operatorname{conj}(v) \notin S` and $`\operatorname{conj}(v) \notin I` for
  $`v \in I` ({forward}`TauCeti.GaloisRep.IsAuxiliarySet` applied to $`S` and $`I`).
* _Auxiliary prime data_ at a prime $`P`, for an integer $`q` and a set $`T` of places, are a place
  $`Q` of $`E^{\mathrm{alg}}` above $`P`, a Frobenius element $`\varphi` and a tame generator
  $`\gamma` at $`Q`, and a character $`\chi : G_E \to \mathbb{Z}/q` (written multiplicatively). They
  satisfy $`N(P) \equiv 1 (\operatorname{mod}(q))`, $`P \notin T`, $`\operatorname{conj}(P) \ne P`,
  $`\chi(\gamma) = 1`, and $`\chi` comes from $`U(1)` for $`T` and $`\{P\}`
  ({forward}`TauCeti.GaloisRep.IsAuxPrimeData` applied to $`T`, $`P`, $`q`, $`Q`, $`\varphi`,
  $`\gamma` and $`\chi`).

A place of $`E^{\mathrm{alg}}` above $`P` is a prime ideal $`Q` of the integral closure of
$`\mathcal{O} E` in $`E^{\mathrm{alg}}` lying over $`P`; its Frobenius elements and inertia group
are {name}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` and {name}`TauCeti.GaloisRep.inertiaGroup`.
A tame generator at $`Q` is {name}`ValuationSubring.IsTameGeneratorAt` at the valuation subring
{name}`Ideal.valuationSubringAtPrime` of $`Q` in $`\operatorname{AlgebraicClosure}(E)` above $`P`.

## Main definitions

* {forward}`TauCeti.GaloisRep.IsAuxiliarySet` applied to $`S` and $`I`: $`I` is an auxiliary set for
  $`S`; {forward}`TauCeti.GaloisRep.isAuxiliarySet_iff` unfolds it.
* {forward}`TauCeti.GaloisRep.IsAuxPrimeData` applied to $`T`, $`P`, $`q`, $`Q`, $`\varphi`,
  $`\gamma` and $`\chi`: $`(Q, \varphi, \gamma, \chi)` are auxiliary prime data at $`P` for $`q`
  relative to $`T`.

## Main results

* {forward}`TauCeti.GaloisRep.IsAuxiliarySet.subset`,
  {forward}`TauCeti.GaloisRep.IsAuxiliarySet.anti_left`: an auxiliary set stays auxiliary when it
  shrinks or when $`S` shrinks.
* {forward}`TauCeti.GaloisRep.IsAuxiliarySet.insert`: adding a split place $`v` of prime norm, with
  $`v` and $`\operatorname{conj}(v)` outside $`S` and $`\operatorname{conj}(v)` outside the set,
  keeps a set auxiliary.
* {forward}`TauCeti.GaloisRep.IsAuxiliarySet.conjPlace_ne`: the places of an auxiliary set are
  split.
* {forward}`TauCeti.GaloisRep.IsAuxiliarySet.disjoint_image_conjPlace`: an auxiliary set is disjoint
  from its conjugate.
* {forward}`TauCeti.GaloisRep.IsAuxPrimeData.anti`: auxiliary prime data relative to $`T` are
  auxiliary prime data relative to every subset of $`T`.
* {forward}`TauCeti.GaloisRep.IsAuxPrimeData.mem_inertiaGroup`: the tame generator lies in the
  inertia group at $`Q`.

## Implementation notes

$`\gamma` is any tame generator at $`Q`, not a chosen one, so the definitions do not depend on a
choice. That $`Q` is prime is an instance argument, as {name}`Ideal.valuationSubringAtPrime` of $`Q`
needs it; $`Q` is then maximal, since it lies over the maximal ideal $`P` in an integral extension.

The character takes values in {forward_lean}`Multiplicative (ZMod q)`, the commutative monoid in
which {name}`TauCeti.GaloisRep.IsFromU1` is stated; $`\chi(\gamma) = 1 \in \mathbb{Z}/q` reads
$`\chi(\gamma) =` {name}`Multiplicative.ofAdd` applied to $`1`.

If $`\operatorname{conj}(P) \in T`, a character that comes from $`U(1)` for $`T` and $`\{P\}` is
unramified at $`P`, so $`\chi(\gamma) = 0` and auxiliary prime data exist only for $`q = 1`. They
are meant for sets $`T` with $`P, \operatorname{conj}(P) \notin T`.

## Provenance

The notions follow the source's auxiliary-set predicate, the source's auxiliary prime data structure
and the source's predicate for auxiliary prime data at a prime in
[grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean][AuxiliaryPrimes], of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). *Adapted, not copied*: places of $`E^{\mathrm{alg}}` are prime ideals of the integral closure
of $`\mathcal{O} E`, the Frobenius condition is Tau Ceti's
{name (full := TauCeti.GaloisRep.IsArithFrobAtIntegralPrime)}`IsArithFrobAtIntegralPrime`, and the
chosen tame generator is replaced by the predicate {name}`ValuationSubring.IsTameGeneratorAt`.

[AuxiliaryPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-! ### Auxiliary sets -/

/-- *Auxiliary sets.* A finite set {lean}`I` of finite places of {lean}`E` is _auxiliary_ for
{lean}`S` if every $`v \in I` has prime norm, $`v \notin S`, $`\operatorname{conj}(v) \notin S` and
$`\operatorname{conj}(v) \notin I`. -/
def IsAuxiliarySet (S : Set (HeightOneSpectrum (𝓞 E))) (I : Finset (HeightOneSpectrum (𝓞 E))) :
    Prop :=
  ∀ v ∈ I, v ∉ S ∧ (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime ∧ v.conjPlace ∉ I ∧ v.conjPlace ∉ S

/-- The defining property of an auxiliary set, as a rewrite rule. -/
theorem isAuxiliarySet_iff {S : Set (HeightOneSpectrum (𝓞 E))}
    {I : Finset (HeightOneSpectrum (𝓞 E))} : IsAuxiliarySet S I ↔
    ∀ v ∈ I, v ∉ S ∧ (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime ∧ v.conjPlace ∉ I ∧ v.conjPlace ∉ S :=
  Iff.rfl

namespace IsAuxiliarySet

variable {S S' : Set (HeightOneSpectrum (𝓞 E))} {I I' : Finset (HeightOneSpectrum (𝓞 E))}
  {v : HeightOneSpectrum (𝓞 E)}

/-- A subset of an auxiliary set is auxiliary. -/
theorem subset (h : IsAuxiliarySet S I) (hI : I' ⊆ I) : IsAuxiliarySet S I' := fun v hv ↦
  have ⟨h₁, h₂, h₃, h₄⟩ := h v (hI hv)
  ⟨h₁, h₂, fun h' ↦ h₃ (hI h'), h₄⟩

/-- An auxiliary set for {lean}`S` is auxiliary for every subset of {lean}`S`. -/
theorem anti_left (h : IsAuxiliarySet S I) (hS : S' ⊆ S) : IsAuxiliarySet S' I := fun v hv ↦
  have ⟨h₁, h₂, h₃, h₄⟩ := h v hv
  ⟨fun h' ↦ h₁ (hS h'), h₂, h₃, fun h' ↦ h₄ (hS h')⟩

/-- A place of an auxiliary set is not in {lean}`S`. -/
theorem notMem_left (h : IsAuxiliarySet S I) (hv : v ∈ I) : v ∉ S :=
  (h v hv).1

/-- A place of an auxiliary set has prime norm. -/
theorem prime_card (h : IsAuxiliarySet S I) (hv : v ∈ I) :
    (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime :=
  (h v hv).2.1

/-- The conjugate of a place of an auxiliary set is not in the set. -/
theorem conjPlace_notMem_self (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ∉ I :=
  (h v hv).2.2.1

/-- The conjugate of a place of an auxiliary set is not in {lean}`S`. -/
theorem conjPlace_notMem_left (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ∉ S :=
  (h v hv).2.2.2

/-- The places of an auxiliary set are split: different from their conjugates. -/
theorem conjPlace_ne (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ≠ v :=
  fun h' ↦ h.conjPlace_notMem_self hv (by rwa [h'])

/-- An auxiliary set is disjoint from its conjugate. -/
theorem disjoint_image_conjPlace [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (h : IsAuxiliarySet S I) :
    Disjoint I (I.image HeightOneSpectrum.conjPlace) := by
  refine Finset.disjoint_left.2 fun v hv hv' ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
  exact h.conjPlace_notMem_self hw hv

/-- *Adding a place to an auxiliary set.* $`\operatorname{insert}(v, I)` is auxiliary for {lean}`S`
if {lean}`I` is, {lean}`v` has prime norm, {lean}`v` and $`\operatorname{conj}(v)` are not in
{lean}`S`, {lean}`v` is split, and $`\operatorname{conj}(v) \notin I`. -/
theorem insert [DecidableEq (HeightOneSpectrum (𝓞 E))] (h : IsAuxiliarySet S I) (hvS : v ∉ S)
    (hprime : (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime) (hcS : v.conjPlace ∉ S)
    (hcv : v.conjPlace ≠ v) (hcI : v.conjPlace ∉ I) :
    IsAuxiliarySet S (insert v I) := by
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact ⟨hvS, hprime, by simp [hcv, hcI], hcS⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h w hw
    have hwv : w.conjPlace ≠ v := by
      rintro rfl
      exact hcI (by rwa [w.conjPlace_conjPlace])
    exact ⟨h₁, h₂, by simp [hwv, h₃], h₄⟩

/-- The empty set is auxiliary for every {lean}`S`. -/
@[simp]
theorem empty (S : Set (HeightOneSpectrum (𝓞 E))) : IsAuxiliarySet S ∅ := by
  simp [IsAuxiliarySet]

end IsAuxiliarySet

/-! ### Auxiliary prime data -/

/-- *Auxiliary prime data.* For a set {lean}`T` of finite places of {lean}`E`, a finite place
{lean}`P` and $`q : \mathbb{N}`, the place {lean}`Q` of $`E^{\mathrm{alg}}`, the elements {lean}`φ`,
$`\gamma \in G_E` and the character $`\chi : G_E \to \mathbb{Z}/q` are _auxiliary prime data at
{lean}`P` for {lean}`q` relative to {lean}`T`_ if {lean}`χ` comes from $`U(1)` for {lean}`T` and
$`\{P\}`, $`N(P) \equiv 1 (\operatorname{mod}(q))`, {lean}`Q` is a prime ideal over {lean}`P`,
{lean}`φ` is an arithmetic Frobenius element at {lean}`Q`, {lean}`γ` is a tame generator at
{lean}`Q` with $`\chi(\gamma) = 1 \in \mathbb{Z}/q`, $`P \notin T`, and
$`\operatorname{conj}(P) \ne P`. -/
structure IsAuxPrimeData (T : Set (HeightOneSpectrum (𝓞 E))) (P : HeightOneSpectrum (𝓞 E))
    (q : ℕ) (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime]
    (φ γ : Field.absoluteGaloisGroup E)
    (χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)) : Prop
    extends IsFromU1 T {P} χ where
  /-- The norm of {lean}`P` is $`\equiv 1 (\operatorname{mod}(q))`. -/
  card_modEq : Nat.card (𝓞 E ⧸ P.asIdeal) ≡ 1 [MOD q]
  /-- {lean}`Q` lies over {lean}`P`. -/
  liesOver : Q.LiesOver P.asIdeal
  /-- {lean}`φ` is an arithmetic Frobenius element at {lean}`Q`. -/
  isArithFrob : IsArithFrobAtIntegralPrime φ Q
  /-- {lean}`γ` is a tame generator at {lean}`Q`. -/
  isTameGenerator :
    (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ
  /-- $`\chi(\gamma) = 1 \in \mathbb{Z}/q`. -/
  apply_tameGenerator : χ γ = Multiplicative.ofAdd 1
  /-- $`P \notin T`. -/
  notMem : P ∉ T
  /-- {lean}`P` is split: $`\operatorname{conj}(P) \ne P`. -/
  conjPlace_ne : P.conjPlace ≠ P

namespace IsAuxPrimeData

variable {T T' : Set (HeightOneSpectrum (𝓞 E))} {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
  {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
  {φ γ : Field.absoluteGaloisGroup E}
  {χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)}

/-- Auxiliary prime data relative to {lean}`T` are auxiliary prime data relative to every
$`T' \subseteq T`. -/
theorem anti (h : IsAuxPrimeData T P q Q φ γ χ) (hT : T' ⊆ T) :
    IsAuxPrimeData T' P q Q φ γ χ where
  toIsFromU1 := h.toIsFromU1.anti_left hT
  card_modEq := h.card_modEq
  liesOver := h.liesOver
  isArithFrob := h.isArithFrob
  isTameGenerator := h.isTameGenerator
  apply_tameGenerator := h.apply_tameGenerator
  notMem := fun h' ↦ h.notMem (hT h')
  conjPlace_ne := h.conjPlace_ne

/-- The tame generator of auxiliary prime data lies in the inertia group at {lean}`Q`. -/
theorem mem_inertiaGroup (h : IsAuxPrimeData T P q Q φ γ χ) : γ ∈ inertiaGroup E Q :=
  (inertiaGroup_eq_map_inertiaSubgroup Q).symm ▸ h.isTameGenerator.mem_inertia

end IsAuxPrimeData

end TauCeti.GaloisRep
