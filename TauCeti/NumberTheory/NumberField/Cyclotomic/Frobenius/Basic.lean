/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# The arithmetic Frobenius on roots of unity

Let $`K` be a number field, $`F` an extension field of $`K`, $`\mathfrak{p}` a height-one prime of
$`\mathcal{O} K`, and $`Q` an ideal of $`\mathcal{O} F` lying over $`\mathfrak{p}`. An _arithmetic
Frobenius_ at $`Q` is a $`\sigma` with $`\sigma(x) \equiv x^{\mathfrak{N}\mathfrak{p}} \pmod{Q}` for
every $`x : \mathcal{O} F` (Mathlib's {name}`IsArithFrobAt`). This file records what such a
$`\sigma` does to a root of unity: if $`\zeta` is an $`m`-th root of unity in $`F` and
$`\mathfrak{p}` does not divide $`m`, then

$`\sigma \zeta = \zeta^{\mathfrak{N}}\mathfrak{p}`.

Over $`\mathbb{Q}` this reads $`\zeta_m \mapsto \zeta_m^p`, so the cyclotomic character sends the
Frobenius at $`p` to $`p \bmod m`. The exponent is $`\mathfrak{N}\mathfrak{p}` itself and not
$`\mathfrak{N}\mathfrak{p}^{-1}`: the inverse describes the _geometric_ Frobenius, and using it
would reverse the arithmetic progression a character reads off.

Some hypothesis relating $`m` to $`\mathfrak{p}` is genuinely necessary rather than an artifact of
the proof. In the intended setting $`F = K(\mu_m)`, taking $`\mu_m \subseteq K` collapses $`F` to
$`K`, making every $`\sigma` the identity; the formula would then force
$`\mathfrak{N}\mathfrak{p} \equiv 1 \pmod{m}` for every prime. Here the hypothesis is
$`(m : \mathcal{O} K) \notin \mathfrak{p}` (membership in the ideal of $`\mathfrak{p}`), that is
$`\mathfrak{p} \nmid m`, imposed at the base prime where a caller can check it rather than at $`Q`.

## Main results

* {forward}`AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one`: an arithmetic Frobenius at an
  ideal of $`\mathcal{O} F` over $`\mathfrak{p}` raises an $`m`-th root of unity to the power
  $`\mathfrak{N}\mathfrak{p}`, when $`\mathfrak{p} \nmid m`.
* {forward}`AlgHom.IsArithFrobAt.autToPow_eq_absNorm`: equivalently, the cyclotomic character
  {name}`IsPrimitiveRoot.autToPow` sends such a Frobenius to $`\mathfrak{N}\mathfrak{p} \bmod m`.
* {forward}`TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime`: over
  $`\mathbb{Q}`, an automorphism is an arithmetic Frobenius at a prime above $`p` exactly when
  {name (full := IsCyclotomicExtension.Rat.galEquivZMod)}`galEquivZMod` sends it to $`p \bmod n`.
* {forward}`TauCeti.NumberField.galEquivZMod_arithFrobAt_eq_unitOfCoprime`: the corresponding
  formula for Mathlib's chosen arithmetic Frobenius.

## Implementation notes

The statement takes an element $`\sigma` together with
$`\operatorname{IsArithFrobAt}(\mathcal{O} K, \sigma, Q)` rather than a chosen Frobenius. It
therefore applies to every arithmetic Frobenius at $`Q`, needs no finiteness of the residue ring
$`\mathcal{O} F / Q` (which a chosen Frobenius needs in order to exist), and lets a consumer supply
whichever representative it holds.

$`\zeta` is asked only for $`\zeta^m = 1`, not for $`\operatorname{IsPrimitiveRoot}(\zeta, m)`.
Primitivity plays no part: the underlying
{name (full := AlgHom.IsArithFrobAt.apply_of_pow_eq_one)}`IsArithFrobAt.apply_of_pow_eq_one` is
itself stated for any root of unity, and a caller holding a proof hζ of {name}`IsPrimitiveRoot` for
$`\zeta` and $`m` passes {name}`IsPrimitiveRoot.pow_eq_one` applied to hζ. Nor is an instance
{name}`NeZero` for $`m` assumed — the hypothesis $`\mathfrak{p} \nmid m` already forces $`m \ne 0`,
since every ideal contains $`0`. Being a root of unity is also what makes $`\zeta` an algebraic
integer here ({name}`IsIntegral.of_pow`), so no cyclotomic structure is needed to package it into
$`\mathcal{O} F`.

The statement uses the monoid-action {name}`IsArithFrobAt`, whose head symbol unfolds to
{name}`AlgHom.IsArithFrobAt`; the theorem lives in that namespace so a caller can write
{forward}`AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one` as a dot-notation call on hσ,
matching Mathlib's own
{name (full := AlgHom.IsArithFrobAt.apply_of_pow_eq_one)}`apply_of_pow_eq_one`. Inside that
namespace the bare name {name}`IsArithFrobAt` would resolve to the two-argument {name}`AlgHom` form,
so the hypothesis names the monoid-action abbrev as {name}`_root_.IsArithFrobAt`.

There is likewise no cyclotomic hypothesis on $`F / K`. {name}`IsCyclotomicExtension` for $`\{m\}`,
$`K` and $`F` is the ambient setting in which the result gets used, but the proof never looks at it,
so assuming it would leave an unused hypothesis on the statement. For the same reason $`F` is not
assumed to be a number field: only $`K` has to be one, so that $`\mathfrak{p}` has an absolute norm.
And $`Q`, which in use is a prime above $`\mathfrak{p}`, is only required to lie over it:
{name}`IsArithFrobAt` reads as a congruence modulo $`Q` for any ideal, and nothing below needs $`Q`
to be prime.

## References

Adapted from the source's lemma that a cyclotomic Frobenius acts as a norm power in
[CebotarevDensity/CyclotomicNormResidue.lean][CyclotomicNormResidue] of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d],
where the result is stated over a source-local unramifiedness predicate and a chosen Frobenius. The
mathematics is Sharifi, _Algebraic Number Theory_, Proposition 7.2.1 step (i), p. 142.

[CyclotomicNormResidue]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/CyclotomicNormResidue.lean
[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
-/

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace AlgHom.IsArithFrobAt

open NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- An arithmetic Frobenius raises an {lean}`m`th root of unity to the absolute norm of the
contraction of {lean}`Q` to the base, provided {lean}`m` avoids {lean}`Q`. -/
theorem apply_eq_pow_absNorm_under_of_pow_eq_one {m : ℕ} {ζ : F} (hζ : ζ ^ m = 1)
    (Q : Ideal (𝓞 F)) (hm : (m : 𝓞 F) ∉ Q)
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    σ ζ = ζ ^ Ideal.absNorm (Q.under (𝓞 K)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hm (by simp [h])
  -- A root of unity is an algebraic integer: `ζ ^ m` is `1`, which is integral, and `m > 0`.
  have hζmem : ζ ∈ integralClosure ℤ F :=
    IsIntegral.of_pow hm0 (by rw [hζ]; exact isIntegral_one)
  -- Name the algebraic integer carrying `ζ`, so the rewrites below see an opaque element.
  obtain ⟨z, hval⟩ : ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = ζ :=
    ⟨⟨ζ, hζmem⟩, RingOfIntegers.map_mk ζ hζmem⟩
  have hpow : z ^ m = 1 := RingOfIntegers.ext (by simp only [map_pow, hval, map_one]; exact hζ)
  -- Compute in `𝓞 F` on that integer, then push the identity down to `F`.
  have key := hσ.apply_of_pow_eq_one hpow hm
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at key
  have hact : algebraMap (𝓞 F) F (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) σ z) = σ ζ := by
    rw [MulSemiringAction.toAlgHom_apply, algebraMap_smul_eq_apply, hval]
  -- The two sides of `key` map to the two sides of the goal.
  have hmap := congrArg (algebraMap (𝓞 F) F) key
  rwa [map_pow, hval, hact] at hmap

/-- *An arithmetic Frobenius raises a root of unity to the norm of the prime below it.* Let
{lean}`ζ` be an {lean}`m`-th root of unity in an extension field {lean}`F` of a number field
{lean}`K`, let {lean}`𝔭` be a height-one prime of {lean}`𝓞 K` not dividing {lean}`m`, and let
{lean}`σ` be an arithmetic Frobenius at an ideal {lean}`Q` of {lean}`𝓞 F` lying over {lean}`𝔭`. Then
$`\sigma \zeta = \zeta^{\mathfrak{N}}\mathfrak{p}`.

The exponent is the absolute norm of {lean}`𝔭`, not its inverse: over $`\mathbb{Q}` this is
$`\zeta_m \mapsto \zeta_m^p`. -/
theorem apply_eq_pow_absNorm_of_pow_eq_one {m : ℕ} {ζ : F} (hζ : ζ ^ m = 1)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    σ ζ = ζ ^ Ideal.absNorm 𝔭.asIdeal := by
  have hmQ : (m : 𝓞 F) ∉ Q := fun hmem ↦
    hm ((Ideal.mem_of_liesOver Q 𝔭.asIdeal (m : 𝓞 K)).mpr (by rwa [map_natCast]))
  simpa only [← Q.over_def 𝔭.asIdeal] using hσ.apply_eq_pow_absNorm_under_of_pow_eq_one hζ Q hmQ

/-- Over $`\mathbb{Z}`, arithmetic Frobenius at an ideal lying over $`(p)` sends an {lean}`m`th root
of unity to its {lean}`p`th power when {lean}`p` does not divide {lean}`m`. -/
theorem apply_eq_pow_of_pow_eq_one_of_liesOver_int {E : Type*} [Field E] [CharZero E]
    {m p : ℕ} {ζ : E} (hζ : ζ ^ m = 1) (hm : ¬ p ∣ m)
    (Q : Ideal (𝓞 E)) [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : E ≃ₐ[ℚ] E} (hσ : _root_.IsArithFrobAt ℤ σ Q) : σ ζ = ζ ^ p := by
  have hmQ : (m : 𝓞 E) ∉ Q := (Q.natCast_mem_iff_dvd_of_liesOver).not.mpr hm
  have h := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mpr hσ
  rw [h.apply_eq_pow_absNorm_under_of_pow_eq_one hζ Q hmQ,
    Ideal.absNorm_under_ringOfIntegers_rat, ← Q.over_def (Ideal.span {(p : ℤ)}),
    Ideal.absNorm_span_singleton]
  simp

/-- *The cyclotomic character of an arithmetic Frobenius is the norm.* Let {lean}`ζ` be a primitive
{lean}`m`-th root of unity in an extension field {lean}`F` of a number field {lean}`K`, let
{lean}`𝔭` be a height-one prime of {lean}`𝓞 K` not dividing {lean}`m`, and let {lean}`σ` be an
arithmetic Frobenius at an ideal {lean}`Q` of {lean}`𝓞 F` lying over {lean}`𝔭`. Then the cyclotomic
character {name}`IsPrimitiveRoot.autToPow` sends {lean}`σ` to the residue of
$`\mathfrak{N}\mathfrak{p}` modulo {lean}`m`.

This is {name}`apply_eq_pow_absNorm_of_pow_eq_one` read through the character: over $`\mathbb{Q}` it
says that the Frobenius at $`p` corresponds to $`p \bmod m`, not to its inverse. -/
theorem autToPow_eq_absNorm {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    (hζ.autToPow K σ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  -- Both exponents send `ζ` to `σ ζ`, so they agree modulo the order `m` of `ζ`.
  have h := hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one 𝔭 hm Q
  rw [← hζ.autToPow_spec K σ, (hζ.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq,
    ← hζ.eq_orderOf] at h
  rw [← ZMod.natCast_zmod_val (hζ.autToPow K σ : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

end AlgHom.IsArithFrobAt

namespace TauCeti.NumberField

open Ideal IsCyclotomicExtension
open scoped _root_.NumberField

/-- In a cyclotomic extension, an automorphism is an arithmetic Frobenius exactly when its
cyclotomic exponent is the norm of the prime below. -/
theorem isArithFrobAt_iff_autToPow_eq_absNorm
    {m : ℕ} [NeZero m] {K F : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [IsCyclotomicExtension {m} K F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    (σ : F ≃ₐ[K] F) :
    IsArithFrobAt (𝓞 K) σ Q ↔
      (hζ.autToPow K σ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  have : NumberField F := IsCyclotomicExtension.numberField {m} K F
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  let _ : Finite (𝓞 F ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  let _ : IsGalois K F := IsCyclotomicExtension.isGalois {m} K F
  constructor
  · intro hσ
    exact hσ.autToPow_eq_absNorm hζ 𝔭 hm Q
  · intro hσ
    let τ := arithFrobAt (𝓞 K) (F ≃ₐ[K] F) Q
    have hτ : IsArithFrobAt (𝓞 K) τ Q := IsArithFrobAt.arithFrobAt _ _ _
    have heq : σ = τ := hζ.autToPow_injective K
      (Units.ext (hσ.trans (hτ.autToPow_eq_absNorm hζ 𝔭 hm Q).symm))
    exact heq ▸ hτ

end TauCeti.NumberField

namespace IsArithFrobAt

open Ideal NumberField

/-- For a proper ideal over $`(p)` with {lean}`p` coprime to {lean}`n`, an arithmetic Frobenius acts
on {lean}`n`-th roots of unity by the unit $`p \bmod n`. The roots need not generate the extension.
-/
theorem autToPow_eq_unitOfCoprime {F : Type*} [Field F] [CharZero F] {p : ℕ}
    {Q : Ideal (𝓞 F)} [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : F ≃ₐ[ℚ] F} (hσ : IsArithFrobAt ℤ σ Q) (hQ : Q ≠ ⊤)
    {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) (hn : p.Coprime n) :
    hζ.autToPow ℚ σ = ZMod.unitOfCoprime p hn := by
  have hm : ¬ p ∣ n := by
    intro hdvd
    have hp1 := hn.eq_one_of_dvd hdvd
    have hover := Q.over_def (Ideal.span {(p : ℤ)})
    rw [hp1, Nat.cast_one, Ideal.span_singleton_one] at hover
    exact hQ (Ideal.comap_eq_top_iff.mp hover.symm)
  have hpow := hσ.apply_eq_pow_of_pow_eq_one_of_liesOver_int hζ.pow_eq_one hm Q
  exact Units.ext ((hζ.coe_autToPow_eq_natCast_iff.2 hpow).trans (ZMod.coe_unitOfCoprime p hn).symm)

end IsArithFrobAt

namespace TauCeti.NumberField

open Ideal IsCyclotomicExtension

variable {n : ℕ} [NeZero n] {F : Type*} [Field F] [NumberField F]
  [IsCyclotomicExtension {n} ℚ F]

/-- In a rational cyclotomic extension, the cyclotomic exponent identifies the arithmetic
Frobenius at an unramified prime with the norm of the prime below it. -/
theorem isArithFrobAt_iff_galEquivZMod_eq_absNorm
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hm : (n : 𝓞 ℚ) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    (σ : F ≃ₐ[ℚ] F) :
    IsArithFrobAt (𝓞 ℚ) σ Q ↔
      ((Rat.galEquivZMod n F σ : (ZMod n)ˣ) : ZMod n) =
        Ideal.absNorm 𝔭.asIdeal := by
  rw [isArithFrobAt_iff_autToPow_eq_absNorm (zeta_spec n ℚ F) 𝔭 hm Q σ,
    (zeta_spec n ℚ F).autToPow_eq_unitsMap_galEquivZMod dvd_rfl,
    ZMod.unitsMap_self, MonoidHom.id_apply]

variable {p : ℕ} [Fact p.Prime]

/-- *Cyclotomic Frobenius is the residue class of the rational prime.* In a rational cyclotomic
extension of conductor {lean}`n`, an automorphism is an arithmetic Frobenius at a prime above
{lean}`p`, for {lean}`p` coprime to {lean}`n`, exactly when
{name (full := IsCyclotomicExtension.Rat.galEquivZMod)}`galEquivZMod` sends it to the unit
represented by {lean}`p` modulo {lean}`n`.

This is the rational-prime form of {name}`isArithFrobAt_iff_galEquivZMod_eq_absNorm`. -/
theorem isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime
    (hp : p.Coprime n) (Q : Ideal (𝓞 F)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (σ : F ≃ₐ[ℚ] F) :
    IsArithFrobAt ℤ σ Q ↔
      Rat.galEquivZMod n F σ = ZMod.unitOfCoprime p hp := by
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(p : ℤ)}) (by simpa using (Fact.out : p.Prime).ne_zero) Q
  let _ : Finite (𝓞 F ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {n} ℚ F
  let τ := arithFrobAt ℤ (F ≃ₐ[ℚ] F) Q
  have hτ : IsArithFrobAt ℤ τ Q := IsArithFrobAt.arithFrobAt _ _ _
  have hcoord (g : F ≃ₐ[ℚ] F) : (zeta_spec n ℚ F).autToPow ℚ g = Rat.galEquivZMod n F g := by
    rw [(zeta_spec n ℚ F).autToPow_eq_unitsMap_galEquivZMod dvd_rfl, ZMod.unitsMap_self,
      MonoidHom.id_apply]
  have hval : Rat.galEquivZMod n F τ = ZMod.unitOfCoprime p hp :=
    hcoord τ ▸ hτ.autToPow_eq_unitOfCoprime Ideal.IsPrime.ne_top' (zeta_spec n ℚ F) hp
  refine ⟨fun h ↦ hcoord σ ▸ h.autToPow_eq_unitOfCoprime Ideal.IsPrime.ne_top' (zeta_spec n ℚ F) hp,
    ?_⟩
  intro h
  exact ((Rat.galEquivZMod n F).injective (h.trans hval.symm)).symm ▸ hτ

/-- Mathlib's chosen arithmetic Frobenius at a prime above {lean}`p` in a rational cyclotomic
extension corresponds to the unit $`p \bmod n`. -/
theorem galEquivZMod_arithFrobAt_eq_unitOfCoprime
    [IsGalois ℚ F] (hp : p.Coprime n) (Q : Ideal (𝓞 F)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 F ⧸ Q)] :
    Rat.galEquivZMod n F (arithFrobAt ℤ (F ≃ₐ[ℚ] F) Q) =
      ZMod.unitOfCoprime p hp :=
  (isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hp Q _).mp
    (IsArithFrobAt.arithFrobAt ℤ (F ≃ₐ[ℚ] F) Q)

end TauCeti.NumberField
