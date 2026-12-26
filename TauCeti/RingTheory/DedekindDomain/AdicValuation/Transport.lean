/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.Topology.Algebra.Valued.WithVal
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic valuations and completions transport along an isomorphism of Dedekind domains

An isomorphism $`e : R \simeq_{+*} R'` of Dedekind domains induces a ring isomorphism
$`\sigma : K \simeq_{+*} K'` of their fraction fields, namely
{name}`IsFractionRing.ringEquivOfRingEquiv` applied to $`e`, and carries a height one prime $`v`
of $`R` to the height one prime of $`R'` whose underlying ideal is the image of that of $`v` under
{name}`Ideal.map` $`e`. This file proves that $`\sigma` intertwines the two adic valuations: for a
height one prime $`w` of $`R'` whose underlying ideal
({name}`IsDedekindDomain.HeightOneSpectrum.asIdeal`) is {name}`Ideal.map` $`e` of that of $`v`,

$$`\operatorname{valuation}_w(\sigma(f)) = \operatorname{valuation}_v(f)`

for every $`f : K`. Equivalently, $`\operatorname{ord}` at $`w` of $`\sigma f` is
$`\operatorname{ord}` at $`v` of $`f`, which is the algebraic content of the Galois descent
$`\operatorname{div}(\sigma f) = \sigma_*(\operatorname{div}(f))` for divisors on a curve.

A field isomorphism $`\sigma : K \simeq_{+*} K'` with this property is an isometry for the two adic
valuations, so it extends by continuity to an isomorphism of adic completions
$`K_v \simeq_{+*} K'_w`, namely {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr`
applied to $`v`, $`w`, $`\sigma` and the hypothesis hσ. For a Galois extension of global fields this
is how an automorphism permuting the places above a given place acts on their completions.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.intValuation_ringEquiv` and
  {forward}`IsDedekindDomain.HeightOneSpectrum.valuation_ringEquivOfRingEquiv`: the integer-valued
  and the fraction-field adic valuations transport.
* {forward}`IsDedekindDomain.HeightOneSpectrum.valuation_equivOfRingEquiv` and
  {forward}`IsDedekindDomain.HeightOneSpectrum.eq_equivOfRingEquiv_iff`: the transport $`e(v)` of
  $`v` carries the $`v`-adic valuation along $`\sigma`, and is the only height one prime of $`R'`
  doing so.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr`: the induced isomorphism of adic
  completions, with
  {forward (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr_algebraMap)}`adicCompletionCongr_algebraMap`
  (it extends $`\sigma`),
  {forward (full := IsDedekindDomain.HeightOneSpectrum.continuous_adicCompletionCongr)}`continuous_adicCompletionCongr`,
  its universal property
  {forward (full := IsDedekindDomain.HeightOneSpectrum.eq_adicCompletionCongr_of_continuous)}`eq_adicCompletionCongr_of_continuous`,
  its identity, composition, and inverse laws,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.valued_adicCompletionCongr)}`valued_adicCompletionCongr`
  (it preserves the valuations) and
  {forward (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr_mem_adicCompletionIntegers_iff)}`adicCompletionCongr_mem_adicCompletionIntegers_iff`
  (so it carries the local integers onto the local integers).

The ideal-level input this rests on — that {name}`Ideal.map` $`e` preserves divisibility and
factorisation multiplicities, and that Mathlib's
{name (full := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv)}`equivOfRingEquiv` is
{name}`Ideal.map` $`e` on underlying ideals — is not valuation theory and lives in
{module}`TauCeti.RingTheory.DedekindDomain.Ideal.Basic`.

## Implementation notes

The hypothesis on the two primes is stated as the equation of ideals
$`w.\operatorname{asIdeal} = \operatorname{Ideal.map}(e, v.\operatorname{asIdeal})`
rather than as $`w = \operatorname{equivOfRingEquiv}(e, v)`, so that a call site holding some
independently constructed $`w` — a place of a curve, say — does not first have to identify it with
the transport.
{name (full := IsDedekindDomain.HeightOneSpectrum.asIdeal_equivOfRingEquiv)}`asIdeal_equivOfRingEquiv`
discharges the hypothesis whenever $`w` _is_ that transport, so nothing is lost in the other
direction.

{forward}`IsDedekindDomain.HeightOneSpectrum.valuation_ringEquivOfRingEquiv_algebraMap` is
private: it is the {name}`algebraMap` special case used to reduce the general statement to a
quotient of two elements of $`R`, and the reusable restriction result is
{forward (full := IsDedekindDomain.HeightOneSpectrum.intValuation_ringEquiv)}`intValuation_ringEquiv`.

## Provenance

Adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) (Apache-2.0), commit
[513e83879e2f][AINTLIB-513e838],
[projects/HasseWeil/HasseWeil/WeilPairing/DivisorGalois.lean][DivisorGalois]: the proofs of the
source's integer-valuation transport lemma, its algebra-map special case and its fraction-field
valuation transport lemma are that file's, with the vocabulary adapted to this repository's
interfaces. The ideal-level lemmas adapted from the same source are attributed in
{module}`TauCeti.RingTheory.DedekindDomain.Ideal.Basic`. The completion section is not from that
source; it follows the pattern of
{name (scope := "TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension")}`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`
in {module -checked}`TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension`.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, II.3 (the Galois action on divisors).

[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[DivisorGalois]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/DivisorGalois.lean
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

section DedekindDomain

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']

/-- *The integer adic valuation transports along a ring isomorphism.* If the height one prime
{lean}`w` of {lean}`R'` is the image of the height one prime {lean}`v` of {lean}`R` under {lean}`e`,
then the {lean}`w`-adic valuation of {lean}`e r` is the {lean}`v`-adic valuation of {lean}`r`. -/
theorem intValuation_ringEquiv (e : R ≃+* R') {v : HeightOneSpectrum R} {w : HeightOneSpectrum R'}
    (hvw : w.asIdeal = Ideal.map e v.asIdeal) (r : R) :
    w.intValuation (e r) = v.intValuation r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have her : e r ≠ 0 := by simp [hr]
    have hspan : Ideal.span {e r} = Ideal.map e (Ideal.span {r}) := by
      rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe]
    rw [w.intValuation_if_neg her, v.intValuation_if_neg hr, hvw, hspan,
      Ideal.count_factors_map_of_ringEquiv e]

variable {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- The fraction-field adic valuation transports on the image of {lean}`R`, which is the building
block for {forward}`valuation_ringEquivOfRingEquiv`. -/
private theorem valuation_ringEquivOfRingEquiv_algebraMap (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} (hvw : w.asIdeal = Ideal.map e v.asIdeal) (r : R) :
    w.valuation K' (IsFractionRing.ringEquivOfRingEquiv e (algebraMap R K r)) =
      v.valuation K (algebraMap R K r) := by
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap e r, valuation_of_algebraMap,
    valuation_of_algebraMap]
  exact intValuation_ringEquiv e hvw r

/-- *The adic valuation of the fraction field transports along a ring isomorphism.* With $`\sigma` =
{lean}`(IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K')` the induced isomorphism of fraction
fields, and {lean}`w` the image of {lean}`v` under {lean}`e`, the {lean}`w`-adic valuation of
$`\sigma f` is the {lean}`v`-adic valuation of {lean}`f`. This is the algebraic engine of divisor
Galois descent. -/
theorem valuation_ringEquivOfRingEquiv (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} (hvw : w.asIdeal = Ideal.map e v.asIdeal) (f : K) :
    w.valuation K' (IsFractionRing.ringEquivOfRingEquiv e f) = v.valuation K f := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  rw [map_div₀, Valuation.map_div, Valuation.map_div,
    valuation_ringEquivOfRingEquiv_algebraMap e hvw a,
    valuation_ringEquivOfRingEquiv_algebraMap e hvw b]

/-- *The image of a height one prime.* The transport $`e(v) = \operatorname{equivOfRingEquiv}(e, v)`
of a height one prime {lean}`v` of {lean}`R` carries the {lean}`v`-adic valuation along the induced
isomorphism $`\sigma` = {lean}`(IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K')` of fraction
fields: $`|\sigma f|_{e v} = |f|_v`. -/
theorem valuation_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) (f : K) :
    (equivOfRingEquiv e v).valuation K' (IsFractionRing.ringEquivOfRingEquiv e f) =
      v.valuation K f :=
  valuation_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv e v) f

/-- *The image of a height one prime is characterised by its valuation*: a height one prime
{lean}`w` of {lean}`R'` satisfies $`|\sigma f|_w = |f|_v` for all $`f : K`, where $`\sigma` =
{lean}`(IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K')`, exactly when it is the transport
{lean}`equivOfRingEquiv e v` of {lean}`v`. -/
theorem eq_equivOfRingEquiv_iff (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} :
    w = equivOfRingEquiv e v ↔
      ∀ f : K, w.valuation K' (IsFractionRing.ringEquivOfRingEquiv e f) = v.valuation K f := by
  refine ⟨fun h ↦ h ▸ valuation_equivOfRingEquiv e v, fun hw ↦ ?_⟩
  refine valuation_injective K' (Valuation.ext fun y ↦ ?_)
  obtain ⟨f, rfl⟩ := (IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K').surjective y
  rw [hw, valuation_equivOfRingEquiv]

end DedekindDomain

section Completion

open WithZero WithZeroTopology

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K'] (v : HeightOneSpectrum R) (w : HeightOneSpectrum R')

/-- The isomorphism of adic completions $`K_v \simeq_{+*} K'_w` extending a field isomorphism
{lean}`σ : K ≃+* K'` that carries the {lean}`v`-adic valuation to the {lean}`w`-adic valuation: the
transport {name}`Valuation.Completion.congr` read through {name}`adicCompletion.equiv`. -/
noncomputable def adicCompletionCongr (σ : K ≃+* K')
    (hσ : ∀ x, w.valuation K' (σ x) = v.valuation K x) :
    v.adicCompletion K ≃+* w.adicCompletion K' :=
  (adicCompletion.equiv K v).trans <|
    (Valuation.Completion.congr σ hσ).trans
      (adicCompletion.equiv K' w).symm

variable {v w} {σ : K ≃+* K'} (hσ : ∀ x, w.valuation K' (σ x) = v.valuation K x)

/-- On the underlying uniform-space completions, {name}`adicCompletionCongr` is
{name}`Valuation.Completion.congr`. -/
@[simp]
theorem toCompletion_adicCompletionCongr (x : v.adicCompletion K) :
    (adicCompletionCongr v w σ hσ x).toCompletion =
      Valuation.Completion.congr σ hσ x.toCompletion := by
  rw [adicCompletionCongr, RingEquiv.trans_apply, RingEquiv.trans_apply,
    adicCompletion.equiv_apply, ← adicCompletion.equiv_apply, RingEquiv.apply_symm_apply]

/-- {name}`adicCompletionCongr` extends {lean}`σ`. -/
@[simp]
theorem adicCompletionCongr_algebraMap (x : K) :
    adicCompletionCongr v w σ hσ (algebraMap K (v.adicCompletion K) x) =
      algebraMap K' (w.adicCompletion K') (σ x) := by
  apply adicCompletion.ext
  simp [algebraMap_adicCompletion]

/-- {name}`adicCompletionCongr` is continuous. -/
theorem continuous_adicCompletionCongr : Continuous (adicCompletionCongr v w σ hσ) :=
  (adicCompletion.continuous_ofCompletion K' w).comp
    ((Valuation.Completion.continuous_congr hσ).comp
      (adicCompletion.continuous_toCompletion K v))

/-- {name}`adicCompletionCongr` is the only continuous ring homomorphism from $`K_v` to $`K'_w`
extending {lean}`σ`. -/
theorem eq_adicCompletionCongr_of_continuous {f : v.adicCompletion K →+* w.adicCompletion K'}
    (hf : Continuous f)
    (hfK : ∀ x : K, f (algebraMap K _ x) = algebraMap K' (w.adicCompletion K') (σ x)) :
    f = (adicCompletionCongr v w σ hσ).toRingHom :=
  DFunLike.coe_injective <| (v.denseRange_algebraMap K).equalizer hf
    (continuous_adicCompletionCongr hσ) (funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, hfK x, RingEquiv.coe_toRingHom,
        adicCompletionCongr_algebraMap])

/-- {name}`adicCompletionCongr` for the identity is the identity. -/
@[simp]
theorem adicCompletionCongr_one :
    adicCompletionCongr v v (1 : K ≃+* K) (fun _ ↦ rfl) =
      RingEquiv.refl (v.adicCompletion K) := by
  apply RingEquiv.toRingHom_injective
  exact (eq_adicCompletionCongr_of_continuous (fun _ ↦ rfl) continuous_id fun _ ↦ rfl).symm

/-- Transporting completions along two field isomorphisms is transport along their composite. -/
@[simp]
theorem adicCompletionCongr_trans {R'' K'' : Type*} [CommRing R''] [IsDedekindDomain R'']
    [Field K''] [Algebra R'' K''] [IsFractionRing R'' K''] (u : HeightOneSpectrum R'')
    (τ : K' ≃+* K'') (hτ : ∀ y, u.valuation K'' (τ y) = w.valuation K' y) :
    (adicCompletionCongr v w σ hσ).trans (adicCompletionCongr w u τ hτ) =
      adicCompletionCongr v u (σ.trans τ) (fun x ↦ by
        rw [RingEquiv.trans_apply, hτ, hσ]) := by
  ext x
  rw [RingEquiv.trans_apply, toCompletion_adicCompletionCongr, toCompletion_adicCompletionCongr,
    toCompletion_adicCompletionCongr, ← RingEquiv.trans_apply, Valuation.Completion.congr_trans]

/-- The inverse of {name}`adicCompletionCongr` is the completion of the inverse isomorphism. -/
@[simp]
theorem adicCompletionCongr_symm :
    (adicCompletionCongr v w σ hσ).symm =
      adicCompletionCongr w v σ.symm (fun y ↦ by simpa using (hσ (σ.symm y)).symm) := by
  ext x
  rw [toCompletion_adicCompletionCongr, ← Valuation.Completion.congr_symm hσ,
    RingEquiv.eq_symm_apply, ← toCompletion_adicCompletionCongr hσ, RingEquiv.apply_symm_apply]

/-- {name}`adicCompletionCongr` preserves the valuations of the completions. -/
@[simp]
theorem valued_adicCompletionCongr (x : v.adicCompletion K) :
    Valued.v (adicCompletionCongr v w σ hσ x) = Valued.v x := by
  rw [← adicCompletion.valued_toCompletion_apply, toCompletion_adicCompletionCongr,
    Valuation.Completion.valued_congr (v.valuation_surjective K),
    adicCompletion.valued_toCompletion_apply]

/-- {name}`adicCompletionCongr` carries the local integers $`\mathcal{O}_v` onto the local integers
$`\mathcal{O}'_w`. -/
@[simp]
theorem adicCompletionCongr_mem_adicCompletionIntegers_iff {x : v.adicCompletion K} :
    adicCompletionCongr v w σ hσ x ∈ w.adicCompletionIntegers K' ↔
      x ∈ v.adicCompletionIntegers K := by
  rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers, valued_adicCompletionCongr]

end Completion

end IsDedekindDomain.HeightOneSpectrum
