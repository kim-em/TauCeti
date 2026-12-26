/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# The {lean}`Multiplicative ℤ`-valued adic valuation of a unit

Mathlib attaches to a height one prime $`v` of a Dedekind domain $`R` a homomorphism
{name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero)}`valuationOfNeZero` of $`v`
from $`K^\times` to {lean}`Multiplicative ℤ`, the $`v`-adic valuation of a unit of the fraction
field read without the adjoined zero, and relates it to
{name}`IsDedekindDomain.HeightOneSpectrum.valuation` of $`v` on $`K`:
{name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq)}`valuationOfNeZero_eq`
coerces it into $`\mathbb{Z}^{m0}`, and
{name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff)}`valuationOfNeZero_eq_iff`
turns that into a rewriting rule, which this file marks {attr}`@[simp]`. This file supplies its
$`m = 1` case, together with two lemmas transporting the valuation along a compatible pair of
embeddings of Dedekind domains and their fraction fields.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_one_iff`: the $`m = 1` case of
  Mathlib's
  {name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff)}`valuationOfNeZero_eq_iff`,
  that a unit has trivial $`v`-adic
  {name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero)}`valuationOfNeZero` exactly
  when its $`v`-adic valuation is $`1`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.exists_valuationOfNeZero_map_eq`: along a pair of
  compatible embeddings $`\psi`, a ring homomorphism from $`B` to $`C`, of Dedekind domains and
  $`\varphi`, a ring homomorphism from $`L` to $`N`, of their fraction fields, the $`w`-adic
  valuation of $`\varphi u` is the valuation of $`u` at the contracted prime raised to a fixed power
  — the ramification index of $`w` over that contraction.
* {forward}`IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map`: consequently
  divisibility of the valuation by $`n` transports along such an embedding. Only the _existence_ of
  the exponent matters for that, which is why the exponent is left existentially quantified above.
* {forward}`IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_ringEquivOfRingEquiv`,
  {forward}`IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_equivOfRingEquiv`: the valuation of
  a unit transports along a ring isomorphism $`e` of Dedekind domains and the induced isomorphism of
  fraction fields.

## Implementation notes

These live in their own module rather than beside their first consumer.
{name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero)}`valuationOfNeZero` is declared
in {module}`Mathlib.RingTheory.DedekindDomain.SelmerGroup`, so any host must import that; but the
_generic_ completion and $`S`-integer APIs that need the two complements must not, in consequence,
also inherit this repository's Selmer-group development. Keeping them here lets
{module -checked}`TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension` use them without
depending on {module -checked}`TauCeti.RingTheory.DedekindDomain.SelmerGroup`, which is downstream
of it.

## Provenance

Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache 2.0, by Michael Stoll) at
commit [66889eada51a][EllipticCurves-66889ea] reaches for a
{name (full := IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff)}`HeightOneSpectrum.valuationOfNeZero_eq_iff`,
which Mathlib now provides.
{forward (full := IsDedekindDomain.HeightOneSpectrum.exists_valuationOfNeZero_map_eq)}`exists_valuationOfNeZero_map_eq`
and
{forward (full := IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map)}`dvd_toAdd_valuationOfNeZero_map`
are adapted from the same source ([EllipticCurves/Mathlib/Basic.lean][Basic]).

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Basic]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/Basic.lean
-/

public section

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

attribute [simp] valuationOfNeZero_eq_iff

/-- A unit has trivial {lean}`v`-adic {name}`valuationOfNeZero` iff its {lean}`v`-adic valuation is
$`1`, the case $`m = 1` of {name}`valuationOfNeZero_eq_iff`. -/
-- Deliberately not `@[simp]`: `valuationOfNeZero_eq_iff` carries the annotation, and with both
-- marked `simpNF` rejects this one — "simp can prove this" — since the general form subsumes it.
theorem valuationOfNeZero_eq_one_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    v.valuationOfNeZero x = 1 ↔ v.valuation K x = 1 := by
  simp only [valuationOfNeZero_eq_iff, WithZero.coe_one]

section Transport

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
  {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]

/-- Along an embedding {lean}`ψ : B →+* C` of Dedekind domains and a compatible embedding
{lean}`φ : L →+* N` of their fraction fields, the {lean}`w`-adic valuation of $`\varphi u` is the
valuation of $`u` at the contracted prime {lean}`comapOfNeBot ψ w hne`, raised to a fixed power
independent of $`u` — namely the ramification index of {lean}`w` over that contraction. -/
theorem exists_valuationOfNeZero_map_eq (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L)) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    ∃ e : ℕ, ∀ u : Lˣ, w.valuationOfNeZero (Units.map (φ : L →* N) u) =
      (comapOfNeBot ψ w hne).valuationOfNeZero u ^ e := by
  -- the tower of algebras that `valuation_liesOver` compares the two valuations along
  let _ : Algebra B C := ψ.toAlgebra
  let _ : Algebra L N := φ.toAlgebra
  let _ : Algebra B N := (φ.comp (algebraMap B L)).toAlgebra
  have hψ : Function.Injective ψ := .of_comp (f := algebraMap C N) <| by
    rw [← RingHom.coe_comp, hcomp]
    exact φ.injective.comp (IsFractionRing.injective B L)
  have : IsScalarTower B L N := .of_algebraMap_eq' rfl
  have : IsScalarTower B C N := .of_algebraMap_eq' hcomp.symm
  have : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have : w.asIdeal.LiesOver (comapOfNeBot ψ w hne).asIdeal := ⟨comapOfNeBot_asIdeal ψ w hne⟩
  refine ⟨w.asIdeal.ramificationIdx B, fun u ↦ ?_⟩
  rw [valuationOfNeZero_eq_iff, WithZero.coe_pow, valuationOfNeZero_eq]
  exact (valuation_liesOver N (comapOfNeBot ψ w hne) w (u : L)).symm

/-- Divisibility of adic valuations transports along compatible embeddings: if the valuation of
{lean}`u` at the contracted prime is divisible by {lean}`n`, so is the {lean}`w`-adic valuation of
{lean}`φ u`.

This is the form in which the semilocal comparison of $`2`-descent uses
{name}`exists_valuationOfNeZero_map_eq`: ramification multiplies the valuation by a fixed factor,
and multiplication preserves divisibility, so parity — the case $`n = 2` — survives in both
directions. -/
theorem dvd_toAdd_valuationOfNeZero_map (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L)) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) {n : ℤ} (u : Lˣ)
    (h : n ∣ Multiplicative.toAdd ((comapOfNeBot ψ w hne).valuationOfNeZero u)) :
    n ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.map (φ : L →* N) u)) := by
  obtain ⟨e, he⟩ := exists_valuationOfNeZero_map_eq φ ψ hcomp w hne
  simpa only [he u, toAdd_pow, nsmul_eq_mul] using h.mul_left _

end Transport

section RingEquivTransport

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- *The nonzero adic valuation transports along a ring isomorphism.* With $`\sigma` defined as
{lean}`IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') e` and {lean}`w` the image of
{lean}`v` under {lean}`e`, the multiplicative {lean}`w`-adic valuation {name}`valuationOfNeZero` of
the unit $`\sigma u` agrees with {lean}`v.valuationOfNeZero u`. -/
theorem valuationOfNeZero_ringEquivOfRingEquiv (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} (hvw : w.asIdeal = Ideal.map e v.asIdeal) (u : Kˣ) :
    w.valuationOfNeZero
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv u) =
      v.valuationOfNeZero u := by
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq, valuationOfNeZero_eq, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe,
    RingEquiv.coe_toMulEquiv]
  exact valuation_ringEquivOfRingEquiv e hvw (u : K)

/-- *The nonzero adic valuation transports to the transported prime {lean}`equivOfRingEquiv e v`.*
-/
theorem valuationOfNeZero_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) (u : Kˣ) :
    (equivOfRingEquiv e v).valuationOfNeZero
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv u) =
      v.valuationOfNeZero u :=
  valuationOfNeZero_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv e v) u

end RingEquivTransport

end IsDedekindDomain.HeightOneSpectrum

end
