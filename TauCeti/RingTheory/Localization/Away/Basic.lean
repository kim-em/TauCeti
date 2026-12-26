/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The fraction $`t/s` in an away localisation

A localisation $`S` of $`A` away from $`s` inverts $`s`, so it contains $`t/s` for every $`t : A`.
Mathlib names the inverse itself — {name}`IsLocalization.Away.invSelf` $`s` is $`1/s` — but not the
general fraction; this file names it and gives the identities that manipulating it needs: scaling
$`1/s` by $`t`, and clearing the denominator on either side. It also records exactly when the image
of an element is a nonzerodivisor in a localisation away from another element, and lifts ring
homomorphisms into possibly non-commutative semirings along an away localisation.

Nothing here is topological or Huber-specific — it is {name}`IsLocalization` algebra over an
arbitrary commutative semiring, for an arbitrary localisation away from $`s` — so it is stated
outside the Huber namespace, alongside {module -checked}`TauCeti.RingTheory.Localization.DenIdeal`.

## Main definitions

* {forward}`TauCeti.Localization.divBy`: the element $`t/s` of a localisation away from $`s`.
* {forward}`IsLocalization.Away.liftNoncomm`: lift a ring homomorphism into a possibly
  non-commutative semiring along an away localisation.

## Main results

* {forward}`Subalgebra.isSMulRegular_natCast_localizationAway`: multiplication by $`p` is injective
  on every $`A`-subalgebra of $`A[1/p]` for $`p : \mathbb{N}`.
* {forward}`TauCeti.Localization.divBy_one`: $`1/s` is Mathlib's
  {name}`IsLocalization.Away.invSelf`.
* {forward}`TauCeti.Localization.invSelf_mul_algebraMap`: scaling $`1/s` by $`t` gives $`t/s`.
* {forward}`TauCeti.Localization.algebraMap_mul_divBy` and
  {forward}`TauCeti.Localization.divBy_mul_algebraMap`: $`s \cdot (t/s) = t` in both orders.
* {forward}`TauCeti.Localization.divBy_zero`, {forward}`TauCeti.Localization.divBy_add` and
  {forward}`TauCeti.Localization.divBy_mul`: $`t/s` is additive and $`A`-linear in the
  numerator.
* {forward}`TauCeti.Localization.divBy_mul_cancel_left` and
  {forward}`TauCeti.Localization.divBy_mul_cancel_right`: $`(s \cdot t)/s = t` and
  $`(t \cdot s)/s = t`.
* {forward}`TauCeti.Localization.divBy_mul_mul_left` and
  {forward}`TauCeti.Localization.divBy_mul_mul_right`: $`(u \cdot t)/(u \cdot s) = t/s` and
  $`(t \cdot u)/(s \cdot u) = t/s`, given that $`S` is a localisation away from the rescaled
  denominator as well.
* {forward}`TauCeti.Localization.divBy_self`: $`s/s = 1`.
* {forward}`TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul`: a fraction $`t/s^n` is
  $`(1/s)^n \cdot t`.
* {forward}`TauCeti.Localization.adjoin_invSelf_eq_top`: $`S` is generated over $`A` by $`1/s`.
* {forward}`TauCeti.Localization.adjoin_divBy_eq_top`: as soon as the numerators $`T` together with
  the denominator $`s` generate the unit ideal, the fractions $`t/s` alone already generate $`S`
  over $`A`.
* {forward}`TauCeti.Localization.divBy_mul_divBy_of_eq_mul`: for $`s = u \cdot r`, the fraction
  $`(a \cdot b)/s` splits as $`(a \cdot r)/s \cdot (b \cdot u)/s`, each half carrying one factor of
  the denominator.
* {forward}`TauCeti.Localization.isUnit_of_comp_algebraMap`: a ring homomorphism out of the
  localisation whose restriction along {name}`algebraMap` from $`A` to $`S` is $`\varphi` makes
  $`\varphi s` a unit.
* {forward}`TauCeti.Localization.map_divBy_eq_mul_inv`: such a homomorphism sends $`t/s` to
  $`\varphi(t) \cdot \varphi(s)^{-1}`.
* {forward}`TauCeti.Localization.awayLift_divBy`: the comparison map to a localisation at a multiple
  $`w = u \cdot r` rescales fractions by the cofactor, sending $`a/u` to $`(a \cdot r)/w`.
* {forward}`RingHom.awayMap_divBy`: the map induced on localisations by a ring homomorphism
  $`f` pushes fractions along $`f`, sending $`a/u` to $`f(a)/f(u)`.
* {forward}`TauCeti.Localization.map_adjoin_divBy_le` and
  {forward}`TauCeti.Localization.map_integralClosure_adjoin_divBy_le`: that map carries $`R[T/s]`,
  and its integral closure in the localisation, into $`R'[T'/f(s)]` and its integral closure, as
  soon as $`f` carries $`R` into $`R'` and $`T` into $`T'`.
* {forward}`IsLocalization.Away.of_dvd_pow_of_dvd_pow`: inverting $`x` also localizes away from $`g`
  when each of $`g` and $`x` divides a power of the other.
* {forward}`IsLocalization.Away.map_symm_algebraMap`: a bijective map of arbitrary
  away-localizations has inverse $`b \mapsto a/t` whenever $`f(a) = f(t) \cdot b`.
* {forward}`IsLocalization.Away.injective_iff_isRegular`: the localization map away from $`x` is
  injective if and only if $`x` is regular.
* {forward}`IsLocalization.Away.eq_mul_invSelf_pow_iff`: clearing $`(1/x)^n`, $`f = g \cdot (1/x)^n`
  exactly when $`f \cdot x^n = g`.
* {forward}`IsLocalization.Away.exists_mk'_pow_eq`: every element of a localization away from $`x`
  is a fraction $`a / x^m`.
* {forward}`IsLocalization.Away.map_eq` and {forward}`IsLocalization.Away.map_mk'`: the map
  $`A_t \to B_{f t}` induced by $`f`, a ring homomorphism from $`A` to $`B`, sends $`[a]` to
  $`[f(a)]` and the fraction $`a / s` to $`f(a) / f(s)`.
* {forward}`IsLocalization.Away.isSMulRegular_algebraMap_iff`: an element becomes a nonzerodivisor
  after inverting $`r` exactly when its annihilator is killed by powers of $`r`.
* {forward}`IsLocalization.Away.liftNoncomm_eq`, {forward}`IsLocalization.Away.liftNoncomm_comp`,
  {forward}`IsLocalization.Away.liftNoncomm_mk'_pow`,
  {forward}`IsLocalization.Away.liftNoncomm_divBy`: the lifted ring homomorphism into a possibly
  non-commutative semiring extends the given map along {name}`algebraMap` and computes on localized
  fractions.
* {forward}`IsLocalization.Away.liftNoncomm_unique`: it is the only ring homomorphism doing so.
* {forward}`RingHom.map_comp_algebraMap_eq_algebraMap_comp_awayMap`: localization maps commute with
  away maps through compatible algebra towers.
* {forward}`Localization.isScalarTower_awayMap`: the algebra structure on $`B_z` over $`A_z` given
  by {name}`Localization.awayMap` is compatible with the maps from $`A`.
* {forward}`IsLocalization.Away.eventually_zpow_mul_isInteger`: for a unit $`\tau` of an away
  localization $`D` of $`B` with $`\operatorname{algebraMap}_{B,D}(t) = \tau`, every element
  $`x : D` lies in the image of $`B` ({name}`IsLocalization.IsInteger` $`B`) after multiplying by
  sufficiently large integer powers $`\tau^j`.
* {forward}`RingHom.surjective_of_surjective_of_isLocalizationAway`: if $`\theta_A` is surjective,
  $`h(p)` is a unit, and $`\theta_B \circ h = \operatorname{algebraMap} \circ \theta_A`, then
  $`\theta_B` maps onto the localization away from $`\theta_A(p)`.

## Provenance

{forward (full := TauCeti.Localization.divBy)}`divBy` and its identities are ported from AINTLIB's
[projects/AdicSpaces/Adic spaces/LocalizationTopology.lean][AINTLIB-LocTop], branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
[d9f2fbbb][AINTLIB-d9f2fbb], where they are stated for the concrete {name}`Localization.Away` $`s`
over a commutative ring inside the Huber development. They are generalised here to an arbitrary
{name}`IsLocalization.Away` over a commutative semiring, linked to Mathlib's
{name}`IsLocalization.Away.invSelf`, and moved out of the Huber namespace because nothing about them
is topological. The topological part of that port is
{module -checked}`TauCeti.RingTheory.Huber.LocalizationTopology.Basic`, which records the same
provenance.

{forward (full := TauCeti.Localization.divBy_mul_divBy_of_eq_mul)}`divBy_mul_divBy_of_eq_mul`,
{forward (full := TauCeti.Localization.awayLift_divBy)}`awayLift_divBy` and
{forward (full := RingHom.awayMap_divBy)}`awayMap_divBy` are *later additions with no AINTLIB
analogue* — checked against
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces) at commit
[37bbdaeb9][AINTLIB-37bbdae], which has neither the splitting identity for a factored denominator
nor any statement about {name}`IsLocalization.Away.lift` on distinguished fractions, and does not
mention {name}`IsLocalization.Away.map` at all. All three are proved here directly from Mathlib's
{name (full := IsLocalization.mk')}`mk'` API.

{forward (full := TauCeti.Localization.adjoin_invSelf_eq_top)}`adjoin_invSelf_eq_top` and
{forward (full := TauCeti.Localization.adjoin_divBy_eq_top)}`adjoin_divBy_eq_top` are *also later
additions with no AINTLIB analogue*, checked against the same commit. What that source has is the
source's Noetherianity lemma for its subring of fractions, which presents the _ring of definition_
$`A_0[t_1/s, \ldots, t_n/s]` as an image of the {name}`MvPolynomial` ring over $`A_0` in variables
indexed by $`T`; that surjectivity is true by construction, since the source's subring of fractions
is defined as the adjoin, and it says nothing about the localisation $`S` itself. Generating the
whole of $`S` over $`A` is a strictly stronger statement and needs the hypothesis on $`T` below,
which the source never states.

{forward (full := TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul)}`mk'_pow_eq_invSelf_pow_mul` is
*also a later addition with no AINTLIB analogue*, proved here directly from Mathlib's
{name (full := IsLocalization.mk')}`mk'` API.

{forward}`IsLocalization.Away.injective_iff_isRegular` is *also a later addition with no AINTLIB
analogue*, proved here directly from Mathlib's {name}`IsLocalization.injective_iff_isRegular`.

{forward}`IsLocalization.Away.eq_mul_invSelf_pow_iff` is *also a later addition with no AINTLIB
analogue*, proved here directly from Mathlib's {name}`IsLocalization.Away.mul_invSelf`.

{forward}`IsLocalization.Away.exists_mk'_pow_eq` is *also a later addition with no AINTLIB
analogue*, proved here directly from Mathlib's {name}`IsLocalization.exists_mk'_eq`.

{forward}`IsLocalization.Away.isSMulRegular_algebraMap_iff`, which says when an element becomes a
nonzerodivisor in the localisation, is *also a later addition with no AINTLIB analogue*, proved
here directly from Mathlib's {name (full := IsLocalization.mk')}`mk'` API.

{forward}`Localization.isScalarTower_awayMap` is *also a later addition with no AINTLIB analogue*,
proved here directly from Mathlib's {name}`IsLocalization.map_eq`.

{forward}`IsLocalization.Away.map_eq` and {forward}`IsLocalization.Away.map_mk'` are *also later
additions with no AINTLIB analogue*: they specialise Mathlib's {name}`IsLocalization.map_eq` and
{name}`IsLocalization.map_mk'` to {name}`IsLocalization.Away.map`.

{forward (full := TauCeti.Localization.map_divBy_eq_mul_inv)}`map_divBy_eq_mul_inv` is a
*generalisation of an AINTLIB statement*, checked against the same commit. There, an auxiliary lemma
of the source in [projects/AdicSpaces/Adic
spaces/WedhornAwayMapSaturation.lean](https://github.com/CBirkbeck/AINTLIB/blob/dev/adic-spaces/projects/AdicSpaces/Adic%20spaces/WedhornAwayMapSaturation.lean)
records the numerator-$`1` case for {name}`IsLocalization.Away.lift` into {name}`Localization.Away`
$`s`; the version here has an arbitrary numerator, an arbitrary localisation away from $`s`, and an
arbitrary homomorphism out of it, asking only that it restrict to $`\varphi` along
{name}`algebraMap`, from which
{forward (full := TauCeti.Localization.isUnit_of_comp_algebraMap)}`isUnit_of_comp_algebraMap`
recovers the unit the inverse is taken at. The proof is written here directly from
{forward (full := TauCeti.Localization.divBy_mul_algebraMap)}`divBy_mul_algebraMap`.

{forward}`RingHom.surjective_of_surjective_of_isLocalizationAway` is adapted and generalized from
the source's surjectivity theorem for $`\theta` on $`B^+` in
[src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings] of
[grh-lean](https://github.com/lsernau/grh-lean) at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC.

## References

* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
  [dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
  [d9f2fbbb][AINTLIB-d9f2fbb], [projects/AdicSpaces/Adic
  spaces/LocalizationTopology.lean](https://github.com/CBirkbeck/AINTLIB/blob/dev/adic-spaces/projects/AdicSpaces/Adic%20spaces/LocalizationTopology.lean)
* [grh-lean](https://github.com/lsernau/grh-lean), commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC, [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings]
  (the source's surjectivity theorem for $`\theta` on $`B^+`)

[AINTLIB-d9f2fbb]: https://github.com/CBirkbeck/AINTLIB/tree/d9f2fbbb7b3eac8615e931af6743b625fec30f14
[AINTLIB-LocTop]: https://github.com/CBirkbeck/AINTLIB/blob/d9f2fbbb7b3eac8615e931af6743b625fec30f14/projects/AdicSpaces/Adic%20spaces/LocalizationTopology.lean
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

/-- Multiplication by {lean}`p` is injective on every subalgebra of $`A[1/p]`. -/
theorem Subalgebra.isSMulRegular_natCast_localizationAway (p : ℕ) {A : Type*} [CommSemiring A]
    (S : Subalgebra A (Localization.Away (p : A))) : IsSMulRegular S (p : S) :=
  Subalgebra.isSMulRegular_of_coe <| IsUnit.isSMulRegular _ <| by
    rw [← Subalgebra.val_apply, map_natCast]
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A)

namespace TauCeti.Localization

variable {A : Type*} [CommSemiring A] {S : Type*} [CommSemiring S] [Algebra A S]
  (t s : A) [IsLocalization.Away s S]

/-- The element $`t/s` in a localisation {lean}`S` of {lean}`A` away from {lean}`s` — numerator
first, the element being inverted second. The name follows Mathlib's
{name (scope := "Mathlib.Algebra.Module.LocalizedModule.Basic")}`LocalizedModule.divBy`, division by
the distinguished element. -/
noncomputable def divBy : S :=
  IsLocalization.mk' S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- $`t/s` is the fraction {name (full := IsLocalization.mk')}`mk'` of {lean}`t` and {lean}`s`. The
body of {name}`divBy` is not exported, so this is how a consumer reaches Mathlib's
{name}`IsLocalization` API for it. -/
theorem divBy_def :
    divBy t s = IsLocalization.mk' S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) :=
  (rfl)

/-- $`1/s` is Mathlib's {name}`IsLocalization.Away.invSelf`, so its simp set applies to
{lean}`(divBy 1 s : S)`.
-/
@[simp]
theorem divBy_one : divBy 1 s = (IsLocalization.Away.invSelf s : S) := (rfl)

/-- *Scaling $`1/s` by {lean}`t` gives $`t/s`.* Stated with {name}`IsLocalization.Away.invSelf`
rather than {lean}`(divBy 1 s : S)` on the left, because {name}`divBy_one` makes
{name (full := Localization.Away.invSelf)}`invSelf` the simp-normal form of $`1/s`; the two together
normalise a product of a unit fraction and a scalar to a single {name}`divBy`. -/
@[simp]
theorem invSelf_mul_algebraMap :
    (IsLocalization.Away.invSelf s : S) * algebraMap A S t = divBy t s := by
  rw [← divBy_one, divBy_def, divBy_def,
    IsLocalization.mk'_eq_mul_mk'_one t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)]
  exact mul_comm _ _

/-- *Clearing the denominator*: $`s \cdot (t/s) = t`. -/
@[simp]
theorem algebraMap_mul_divBy :
    algebraMap A S s * divBy t s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_spec' S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- *Clearing the denominator inside the numerator*: $`(s \cdot t)/s = t`. -/
@[simp]
theorem divBy_mul_cancel_left : divBy (s * t) s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_mul_cancel_left t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- The same on the other side: $`(t \cdot s)/s = t`. -/
@[simp]
theorem divBy_mul_cancel_right : divBy (t * s) s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_mul_cancel_right t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- *Clearing the denominator on the right*: $`(t/s) \cdot s = t`. The mirror of
{name}`algebraMap_mul_divBy`; {lean}`S` is only a {name}`CommSemiring`, {name}`mul_comm` is not
{tactic}`simp`, and Mathlib's {name}`IsLocalization.Away.mul_invSelf` fixes the other order, so
without this the reversed goal is left open. -/
@[simp]
theorem divBy_mul_algebraMap :
    divBy t s * algebraMap A S s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_spec S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- *Scaling numerator and denominator by the same element leaves the fraction alone*:
$`(u \cdot t)/(u \cdot s) = t/s`, whenever {lean}`S` is also a localisation away from $`u \cdot s`.

That extra instance is what the hypothesis really is: for a unit {lean}`u` it comes for free, since
$`u \cdot s` and {lean}`s` are then associated and {name}`IsLocalization.Away.of_associated`
transports the localisation. Rescaling a denominator _alone_ need not preserve the fraction;
rescaling numerator and denominator together always does, which is what a construction indexed by a
presentation needs. -/
@[simp]
theorem divBy_mul_mul_left {u : A} [IsLocalization.Away (u * s) S] :
    (divBy (u * t) (u * s) : S) = divBy t s := by
  rw [divBy_def (u * t) (u * s)]
  refine (IsLocalization.eq_mk'_iff_mul_eq.mpr ?_).symm
  rw [map_mul, ← mul_assoc, mul_right_comm, divBy_mul_algebraMap, ← map_mul, mul_comm t u]

/-- The same on the other side: $`(t \cdot u)/(s \cdot u) = t/s`. -/
@[simp]
theorem divBy_mul_mul_right {u : A} [IsLocalization.Away (s * u) S] :
    (divBy (t * u) (s * u) : S) = divBy t s := by
  rw [divBy_def (t * u) (s * u)]
  refine (IsLocalization.eq_mk'_iff_mul_eq.mpr ?_).symm
  rw [map_mul, ← mul_assoc, divBy_mul_algebraMap, ← map_mul]

/-- The mirror of {name}`invSelf_mul_algebraMap`, for the same reason. -/
@[simp]
theorem algebraMap_mul_invSelf :
    algebraMap A S t * (IsLocalization.Away.invSelf s : S) = divBy t s := by
  rw [mul_comm]; exact invSelf_mul_algebraMap t s

/-! ### The numerator

{forward}`divBy` is additive and $`A`-linear in its numerator. The body is not exported, so without
these a consumer computing with $`t/s` — products of the generators of a localisation subring are
exactly such fractions — has to {tactic}`rw [divBy_def]` down to {name}`IsLocalization.mk'`. Each is
read off {forward}`invSelf_mul_algebraMap`, which turns the fraction into a product with a fixed
left factor. -/

/-- $`0/s = 0`. -/
@[simp]
theorem divBy_zero : (divBy 0 s : S) = 0 := by
  simp only [← invSelf_mul_algebraMap, map_zero, mul_zero]

/-- $`t/s` is additive in the numerator. -/
@[simp]
theorem divBy_add (u : A) : divBy (t + u) s = (divBy t s : S) + divBy u s := by
  simp only [← invSelf_mul_algebraMap, map_add, mul_add]

/-- $`t/s` is {lean}`A`-linear in the numerator. -/
theorem divBy_mul (a : A) :
    divBy (a * t) s = algebraMap A S a * divBy t s := by
  simp only [← invSelf_mul_algebraMap, map_mul]
  ring

/-- $`s/s = 1`. Without this the simp set turns
{lean}`(IsLocalization.Away.invSelf s : S) * algebraMap A S s` into {lean}`(divBy s s : S)` and
stops, where before {name}`invSelf_mul_algebraMap` it could reach $`1` through Mathlib's
{name}`IsLocalization.Away.mul_invSelf`. -/
@[simp]
theorem divBy_self : (divBy s s : S) = 1 := by
  rw [divBy_def]
  exact IsLocalization.mk'_self S (Submonoid.mem_powers s)

/-- *A fraction over a power of {lean}`s` is a power of $`1/s` times the numerator*:
$`t/s^n = (1/s)^n \cdot t`. -/
theorem mk'_pow_eq_invSelf_pow_mul (n : ℕ) :
    IsLocalization.mk' S t (⟨s ^ n, n, rfl⟩ : Submonoid.powers s) =
      (IsLocalization.Away.invSelf s : S) ^ n * algebraMap A S t := by
  rw [IsLocalization.mk'_eq_iff_eq_mul, mul_right_comm, map_pow, ← mul_pow,
    mul_comm (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-! ### A factored denominator

When $`s` factors as $`u \cdot r`, a fraction over $`s` can be split so that each half carries one
factor, and a fraction over $`u` alone can be rewritten over $`s`. These are the identities that let
a presentation be replaced by one with a larger denominator. -/

/-- *Splitting a fraction over a factored denominator.* If $`s = u \cdot r` then $`(a \cdot b)/s`
factors as $`(a \cdot r)/s \cdot (b \cdot u)/s`: each half keeps one factor of the denominator, so
$`a/u` and $`b/r` are recovered as fractions over {lean}`s` itself.

Both sides agree after multiplying by {lean}`s`, which is a unit. This is what turns a product of
denominators into a product of two fractions over the _common_ denominator, so that each can be
recognised separately. -/
theorem divBy_mul_divBy_of_eq_mul {u r : A} (h : s = u * r) (a b : A) :
    divBy (a * b) s = (divBy (a * r) s : S) * divBy (b * u) s := by
  rw [divBy_def, divBy_def, divBy_def, ← IsLocalization.mk'_mul,
    show (a * r) * (b * u) = (a * b) * s by rw [h]; ring]
  exact (IsLocalization.mk'_cancel (S := S) (a * b)
    ⟨s, Submonoid.mem_powers s⟩ ⟨s, Submonoid.mem_powers s⟩).symm

/-! ### Maps out of the localisation

A ring homomorphism out of $`S` is determined by its restriction along {name}`algebraMap` from $`A`
to $`S`, and what it does to a distinguished fraction is forced: $`t/s` goes to the ratio of the
images. Nothing is asked of the target, and nothing of the homomorphism beyond its restriction —
that restriction already makes the image of the denominator a unit — so this covers every map out of
$`S` at once rather than the particular ones {name}`IsLocalization.Away.lift` and
{name}`IsLocalization.Away.map` build below. -/

/-- *A homomorphism out of the localisation makes the denominator a unit.* If {lean}`ψ : S →+* B`
restricts along {lean}`algebraMap A S` to {lean}`φ`, then {lean}`φ s` is a unit: it is the image
under {lean}`ψ` of {lean}`algebraMap A S s`, which {lean}`S` inverts. -/
theorem isUnit_of_comp_algebraMap {B : Type*} [Semiring B] {φ : A →+* B} {ψ : S →+* B}
    (hψ : ∀ a : A, ψ (algebraMap A S a) = φ a) : IsUnit (φ s) :=
  hψ s ▸ (IsLocalization.Away.algebraMap_isUnit (S := S) s).map ψ

/-- *A homomorphism out of the localisation sends $`t/s` to $`\varphi t / \varphi s`.* If
{lean}`ψ : S →+* B` restricts along {lean}`algebraMap A S` to {lean}`φ`, then
$`\psi(t/s) = \varphi(t) \cdot \varphi(s)^{-1}`, the inverse taken at the unit
{name}`isUnit_of_comp_algebraMap` supplies.

Nothing is asked of {lean}`ψ` beyond the factoring hypothesis, so the statement holds for every
homomorphism out of {lean}`S` restricting to {lean}`φ`, and it records the value they are all forced
to take on a distinguished fraction. -/
theorem map_divBy_eq_mul_inv {B : Type*} [Semiring B] {φ : A →+* B} {ψ : S →+* B}
    (hψ : ∀ a : A, ψ (algebraMap A S a) = φ a) :
    ψ (divBy t s : S) = φ t * ↑(isUnit_of_comp_algebraMap s hψ).unit⁻¹ := by
  rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, ← hψ, ← hψ, ← map_mul, divBy_mul_algebraMap]

/-! ### Passing to a localisation at a multiple

A localisation away from $`u` maps to a localisation away from any multiple $`w = u \cdot r`, by
{name}`IsLocalization.Away.lift` at the unit {name}`IsLocalization.Away.isUnit_of_dvd` supplies. The
one thing a consumer needs to know about that map is what it does to fractions, and the answer is
that it rescales numerator and denominator by the cofactor. -/

/-- *The comparison map rescales fractions by the cofactor*: if $`w = u \cdot r` then the map
$`A_u \to A_w` induced by {name}`IsLocalization.Away.lift` sends $`a/u` to $`(a \cdot r)/w`.

Both sides become {lean}`a` after multiplying by {lean}`u`, which is a unit in $`A_w`, so they
agree. This is what lets a fraction over the coarser denominator be recognised as a _distinguished_
fraction of the finer presentation. -/
theorem awayLift_divBy {V W : Type*} [CommSemiring V] [CommSemiring W] [Algebra A V] [Algebra A W]
    (u r w : A) (hw : w = u * r) [IsLocalization.Away u V] [IsLocalization.Away w W]
    (hu : IsUnit (algebraMap A W u)) (a : A) :
    IsLocalization.Away.lift u hu (divBy a u : V) = (divBy (a * r) w : W) := by
  rw [divBy_def, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, ← divBy_mul,
    show u * (a * r) = a * w by rw [hw]; ring, divBy_mul_cancel_right]

/-! ### Changing the base ring

A ring homomorphism $`f \colon A \to B` carries a localisation away from $`u` to one away from
$`f(u)`, by {name}`IsLocalization.Away.map`. As above, the one thing a consumer needs to know
about that map is what it does to fractions, and the answer is that it pushes numerator and
denominator along $`f`. -/

/-- *The induced map pushes a fraction along the homomorphism*: the map $`A_u \to B_{f(u)}` that
{name}`IsLocalization.Away.map` builds from {lean}`f : A →+* B` sends $`a/u` to $`f(a)/f(u)`.

Both sides are the fraction {name}`IsLocalization.mk'` of the images, so nothing is rescaled. This
is the companion of {name}`awayLift_divBy` for a moving base ring: there the base ring is fixed and
the denominator is replaced by a multiple, here the denominator is carried along and the base ring
changes. -/
@[simp]
theorem _root_.RingHom.awayMap_divBy {B : Type*} [CommSemiring B]
    {V W : Type*} [CommSemiring V] [CommSemiring W]
    [Algebra A V] [Algebra B W] (f : A →+* B) (u : A) [IsLocalization.Away u V]
    [IsLocalization.Away (f u) W] (a : A) :
    IsLocalization.Away.map V W f u (divBy a u : V) = (divBy (f a) (f u) : W) :=
  IsLocalization.map_mk' _ _ _

/-! ### The fractions generate

A localisation away from $`s` is generated over $`A` by $`1/s` alone; and as soon as the numerators
together with $`s` generate the unit ideal, already by the fractions $`t/s` themselves. Including
$`s` among the generators is what makes the second statement usable: its own fraction $`s/s` is
$`1`, so the term it contributes after dividing through is a constant, not a further fraction.
Nothing topological enters — this is the algebraic half of the statement that a rational
localisation is a quotient of a polynomial ring, one variable per numerator.

Neither statement is phrased as a surjectivity of {name}`MvPolynomial.aeval`, although that is what
each of them says: Mathlib's {name}`Algebra.adjoin_range_eq_range_aeval` rewrites one into the
other, and stating it here would cost the file an {name}`MvPolynomial` import to say what a consumer
can already say in a line. -/

/-- *A localisation away from {lean}`s` is generated over {lean}`A` by $`1/s`.* Every element is
$`a/s^n`, which is $`a \cdot (1/s)^n`. -/
theorem adjoin_invSelf_eq_top :
    Algebra.adjoin A {(IsLocalization.Away.invSelf s : S)} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨⟨a, m⟩, hx⟩ := IsLocalization.surj (Submonoid.powers s) x
  obtain ⟨n, hn⟩ := m.property
  have hx' : x = algebraMap A S a * (IsLocalization.Away.invSelf s : S) ^ n := by
    rw [← hx, ← hn, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow,
      mul_one]
  rw [hx']
  refine mul_mem (Subalgebra.algebraMap_mem _ a) (pow_mem ?_ n)
  exact Algebra.subset_adjoin rfl

/-- *Numerators generating the unit ideal together with {lean}`s` make their fractions generate the
localisation.* If {lean}`T ∪ {s}` spans {lean}`A` as an ideal then {lean}`S` is already
$`A[t/s : t \in T]` — no separate $`1/s` is needed.

Including {lean}`s` among the generators costs nothing and is what the intended application
supplies: writing $`1 = c \cdot s + \sum c_t \cdot t` and dividing by {lean}`s` exhibits $`1/s` as
$`c + \sum c_t \cdot (t/s)`, after which {name}`adjoin_invSelf_eq_top` finishes. The $`c \cdot s`
term contributes the coefficient $`c`, which lies in {lean}`A` and so is already in the subalgebra;
that is why {lean}`s` may be one of the generators without being one of the numerators. The
hypothesis cannot be dropped: over $`A = \mathbb{Z}` with $`s = p` and $`T = \emptyset` the
fractions generate only $`\mathbb{Z}`, not $`\mathbb{Z}[1/p]`.

The hypothesis is exactly what Wedhorn's rational subsets supply: there $`T \cdot A` is required to
be _open_, and an open ideal of a Tate ring is {lean}`(⊤ : Ideal A)` by
{name (scope := "TauCeti.RingTheory.Huber.OpenIdeal")}`TauCeti.Huber.IsTateRing.eq_top_of_isOpen`.
-/
theorem adjoin_divBy_eq_top {T : Set A} (hT : Ideal.span (insert s T) = ⊤) :
    Algebra.adjoin A (Set.range fun t : T ↦ (divBy (t : A) s : S)) = ⊤ := by
  set E := Algebra.adjoin A (Set.range fun t : T ↦ (divBy (t : A) s : S))
  have key : ∀ a ∈ Ideal.span (insert s T),
      algebraMap A S a * (IsLocalization.Away.invSelf s : S) ∈ E := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
        rcases hy with rfl | hy
        · simp [IsLocalization.Away.mul_invSelf]
        · exact algebraMap_mul_invSelf (S := S) y s ▸ Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) hy
  rw [eq_top_iff, ← adjoin_invSelf_eq_top s (S := S), Algebra.adjoin_le_iff,
    Set.singleton_subset_iff]
  simpa using key 1 ((Ideal.eq_top_iff_one _).mp hT)

/-! ### The trivial denominator

A ring is its own localisation away from $`1`, and there the fraction $`t/1` is $`t`. This is the
degenerate presentation $`(T, 1)`, which the adic structure presheaf uses to present the whole
adic spectrum. -/

/-- *A ring is its own localisation away from $`1`*: $`1` is already a unit and the identity is
bijective. -/
instance isLocalizationAwayOne (R : Type*) [CommSemiring R] : IsLocalization.Away (1 : R) R :=
  IsLocalization.away_of_isUnit_of_bijective _ isUnit_one (Equiv.refl _).bijective

end TauCeti.Localization

namespace TauCeti.Localization

/-! ### Adjoining fractions along a change of base ring

The map $`A_s \to B_{f(s)}` induced by $`f`, a ring homomorphism from $`A` to $`B`, pushes the
subring $`R[T/s]` generated by the fractions over a subring $`R` of $`A`, and its integral closure,
along $`f`. -/

variable {A B : Type*} [CommRing A] [CommRing B] {S S' : Type*} [CommRing S] [CommRing S']
  [Algebra A S] [Algebra B S'] (T : Set A) (s : A) [IsLocalization.Away s S] (f : A →+* B)
  (T' : Set B) [IsLocalization.Away (f s) S'] {R : Subring A} {R' : Subring B}

/-- *The induced map carries $`R[T/s]` into $`R'[T'/f(s)]`* as soon as {lean}`f` carries the
coefficients {lean}`R` into {lean}`R'` and the numerators {lean}`T` into {lean}`T'`: it sends each
generator $`t/s` to $`f(t)/f(s)` ({name}`RingHom.awayMap_divBy`). -/
theorem map_adjoin_divBy_le (hT : ∀ t ∈ T, f t ∈ T') (hR : ∀ a ∈ R, f a ∈ R') :
    (Algebra.adjoin R (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring.map
        (IsLocalization.Away.map S S' f s) ≤
      (Algebra.adjoin R' (Set.range fun t : T' ↦ (divBy (t : B) (f s) : S'))).toSubring := by
  rw [Subring.map_le_iff_le_comap, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩)
  · rw [SetLike.mem_coe, Subring.mem_comap, IsScalarTower.algebraMap_apply R A S,
      Algebra.algebraMap_ofSubsemiring_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    exact Subalgebra.algebraMap_mem _ (⟨_, hR a a.property⟩ : R')
  · rw [SetLike.mem_coe, Subring.mem_comap, RingHom.awayMap_divBy]
    exact Algebra.subset_adjoin ⟨⟨_, hT t t.property⟩, rfl⟩

/-- *The induced map carries the integral closure of $`R[T/s]` into that of $`R'[T'/f(s)]`*, the
integral closures taken in the localisations, under the hypotheses of {name}`map_adjoin_divBy_le`.
-/
theorem map_integralClosure_adjoin_divBy_le (hT : ∀ t ∈ T, f t ∈ T')
    (hR : ∀ a ∈ R, f a ∈ R') :
    (integralClosure ↥(Algebra.adjoin R (Set.range fun t : T ↦ (divBy (t : A) s : S)))
        S).toSubring.map (IsLocalization.Away.map S S' f s) ≤
      (integralClosure ↥(Algebra.adjoin R' (Set.range fun t : T' ↦
        (divBy (t : B) (f s) : S'))) S').toSubring := by
  rintro _ ⟨x, hx, rfl⟩
  have hle := map_adjoin_divBy_le (S := S) (S' := S') T s f T' hT hR
  let φ := (IsLocalization.Away.map S S' f s).restrict
    (Algebra.adjoin R (Set.range fun t : T ↦ (divBy (t : A) s : S)))
    (Algebra.adjoin R' (Set.range fun t : T' ↦ (divBy (t : B) (f s) : S')))
    fun y hy ↦ hle ⟨y, hy, rfl⟩
  exact IsIntegral.map_of_comp_eq φ _ (by ext; rfl) hx

end TauCeti.Localization

namespace IsLocalization.Away

/-- Inverting {lean}`x` is also a localization away from {lean}`g` if each of {lean}`g` and
{lean}`x` divides some power of the other. -/
theorem of_dvd_pow_of_dvd_pow {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {x g : R} {m n : ℕ} [IsLocalization.Away x A] (hxg : g ∣ x ^ m) (hgx : x ∣ g ^ n) :
    IsLocalization.Away g A := by
  have hgA : IsUnit (algebraMap R A g) :=
    (IsLocalization.Away.algebraMap_isUnit_iff (S := A) x).mpr ⟨m, hxg⟩
  let B := Localization.Away g
  have hxB : IsUnit (algebraMap R B x) :=
    (IsLocalization.Away.algebraMap_isUnit_iff (S := B) g).mpr ⟨n, hgx⟩
  -- Inverting `x`, `g`, or both gives the same localization.
  let M := Submonoid.powers x ⊔ Submonoid.powers g
  have hMA : M ≤ (IsUnit.submonoid A).comap (algebraMap R A) :=
    sup_le (Submonoid.powers_le.mpr (IsLocalization.Away.algebraMap_isUnit x))
      (Submonoid.powers_le.mpr hgA)
  have hMB : M ≤ (IsUnit.submonoid B).comap (algebraMap R B) :=
    sup_le (Submonoid.powers_le.mpr hxB)
      (Submonoid.powers_le.mpr (IsLocalization.Away.algebraMap_isUnit g))
  have : IsLocalization M A := IsLocalization.of_le (Submonoid.powers x) M le_sup_left hMA
  have : IsLocalization M B := IsLocalization.of_le (Submonoid.powers g) M le_sup_right hMB
  exact (IsLocalization.isLocalization_iff_of_isLocalization M (Submonoid.powers g) B).mp
    inferInstance

/-- If the induced map on arbitrary away-localizations is bijective, its inverse sends {lean}`b` to
$`a/t` whenever {lean}`f a = f t * b`. This computes the inverse of the actual localized map,
without choosing concrete localization carriers or a section of {lean}`f`. -/
theorem map_symm_algebraMap {R S Rₜ Sₜ : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring Rₜ] [CommSemiring Sₜ]
    [Algebra R Rₜ] [Algebra S Sₜ] (f : R →+* S) (t : R)
    [IsLocalization.Away t Rₜ] [IsLocalization.Away (f t) Sₜ]
    (hf : Function.Bijective (IsLocalization.Away.map Rₜ Sₜ f t))
    {a : R} {b : S} (hab : f a = f t * b) :
    (RingEquiv.ofBijective (IsLocalization.Away.map Rₜ Sₜ f t) hf).symm
      (algebraMap S Sₜ b) = IsLocalization.mk' Rₜ a ⟨t, Submonoid.mem_powers t⟩ := by
  apply (RingEquiv.symm_apply_eq _).mpr
  rw [RingEquiv.ofBijective_apply, IsLocalization.Away.map, IsLocalization.map_mk', hab]
  exact (IsLocalization.mk'_mul_cancel_left b ⟨f t, Submonoid.mem_powers (f t)⟩).symm

/-- The localization map away from {lean}`x` is injective if and only if {lean}`x` is regular. -/
theorem injective_iff_isRegular {A S : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    (x : A) [IsLocalization.Away x S] :
    Function.Injective (algebraMap A S) ↔ IsRegular x := by
  rw [IsLocalization.injective_iff_isRegular (Submonoid.powers x)]
  exact ⟨fun h ↦ h ⟨x, Submonoid.mem_powers x⟩, fun hx ⟨_, k, hk⟩ ↦ hk ▸ hx.pow k⟩

/-- *Clearing $`(1/x)^n`.* In a localization away from {lean}`x`, $`f = g \cdot (1/x)^n` exactly
when $`f \cdot x^n = g`. -/
theorem eq_mul_invSelf_pow_iff {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {x : R} [IsLocalization.Away x S] {f g : S} {n : ℕ} :
    f = g * invSelf x ^ n ↔ f * algebraMap R S x ^ n = g := by
  constructor <;> rintro rfl
  · rw [mul_assoc, ← mul_pow, mul_comm (invSelf x), mul_invSelf, one_pow, mul_one]
  · rw [mul_assoc, ← mul_pow, mul_invSelf, one_pow, mul_one]

/-- Every element of a localization away from {lean}`x` is a fraction $`a / x^m`. -/
theorem exists_mk'_pow_eq {A S : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    (x : A) [IsLocalization.Away x S] (z : S) :
    ∃ (a : A) (m : ℕ), mk' S a (Submonoid.pow x m) = z := by
  obtain ⟨a, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) z
  exact ⟨a, m, rfl⟩

section Map

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) (t : A)
variable (S Q : Type*) [CommSemiring S] [CommSemiring Q] [Algebra A S] [Algebra B Q]
  [IsLocalization.Away t S] [IsLocalization.Away (f t) Q]

/-- The map $`A_t \to B_{f t}` sends $`[a]` to {lean}`[f a]`. -/
@[simp]
theorem map_eq (a : A) : map S Q f t (algebraMap A S a) = algebraMap B Q (f a) :=
  IsLocalization.map_eq _ _

/-- The map $`A_t \to B_{f t}` sends the fraction $`a / s` to $`f(a) / f(s)`. -/
theorem map_mk' (a : A) (s : Submonoid.powers t) :
    map S Q f t (mk' S a s) =
      mk' Q (f a) ⟨f s, Submonoid.map_powers f t ▸ Submonoid.mem_map_of_mem f s.property⟩ :=
  IsLocalization.map_mk' _ _ _

/-- {name}`IsLocalization.Away.map` agrees with {name}`IsLocalization.map` along
{name}`Submonoid.le_comap_map`. -/
theorem map_eq_map (z : S) :
    map S Q f t z = IsLocalization.map Q f ((Submonoid.powers t).le_comap_map (f := f)) z :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers t) (RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, map_eq, IsLocalization.map_eq])) z

end Map

variable {A B : Type*} [CommSemiring A] [CommRing B] [Algebra A B]

/-- The image of {lean}`a` is a nonzerodivisor in the localization away from {lean}`r` if and only
if every element killed by {lean}`a` is killed by a power of {lean}`r`. -/
theorem isSMulRegular_algebraMap_iff {r a : A} [IsLocalization.Away r B] :
    IsSMulRegular B (algebraMap A B a) ↔ ∀ b, a * b = 0 → ∃ n : ℕ, r ^ n * b = 0 := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  refine ⟨fun h b hb ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) B b).mp
      (h _ (by rw [smul_eq_mul, ← map_mul, hb, map_zero]))
    exact ⟨n, hn⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) y
  rw [smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hy
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hy
  obtain ⟨m, hm⟩ := h (r ^ n * c) (by rw [mul_left_comm]; exact hn)
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨r ^ (m + n), m + n, rfl⟩, ?_⟩
  simpa only [pow_add, mul_assoc] using hm

section LiftNoncomm

variable {R S K : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  (x : R) [IsLocalization.Away x S] [Semiring K]

/-- Lift a ring homomorphism {lean}`g : R →+* K` (into a possibly non-commutative semiring
{lean}`K`) along {lean}`IsLocalization.Away x S` when {lean}`g x` is a unit, via
{name}`OreLocalization.universalHom` on {lean}`Submonoid.powers x` transported along
{name}`IsLocalization.algEquiv`. -/
noncomputable def liftNoncomm (g : R →+* K) (hg : IsUnit (g x)) : S →+* K :=
  (OreLocalization.universalHom g
    (IsUnit.liftRight (g.toMonoidHom.domRestrict (Submonoid.powers x))
      fun ⟨_, n, hn⟩ ↦ by subst hn; simpa using hg.pow n)
    (fun _ ↦ rfl)).comp
    (IsLocalization.algEquiv (Submonoid.powers x) S
      (Localization (Submonoid.powers x))).toRingHom

/-- The lifted ring homomorphism {lean}`liftNoncomm (S := S) x g hg` restricts to {lean}`g` along
{lean}`algebraMap R S`. -/
@[simp]
theorem liftNoncomm_eq (g : R →+* K) (hg : IsUnit (g x)) (a : R) :
    liftNoncomm x g hg (algebraMap R S a) = g a := by
  rw [liftNoncomm, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  exact OreLocalization.universalHom_commutes g _ _

/-- Bundled form of {name}`liftNoncomm_eq`: {lean}`(liftNoncomm x g hg).comp (algebraMap R S) = g`.
-/
@[simp]
theorem liftNoncomm_comp (g : R →+* K) (hg : IsUnit (g x)) :
    (liftNoncomm (S := S) x g hg).comp (algebraMap R S) = g :=
  RingHom.ext fun a ↦ liftNoncomm_eq (S := S) x g hg a

/-- Evaluating {lean}`liftNoncomm (S := S) x g hg` on a fraction $`a / x^n` gives
$`g(a) \cdot (g(x)^{-1})^n`. -/
@[simp]
theorem liftNoncomm_mk'_pow (g : R →+* K) (hg : IsUnit (g x)) (a : R) (n : ℕ) :
    liftNoncomm x g hg (IsLocalization.mk' S a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)) =
      g a * (↑hg.unit⁻¹ : K) ^ n := by
  have hmul :
      IsLocalization.mk' S a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x) * algebraMap R S (x ^ n) =
        algebraMap R S a :=
    IsLocalization.mk'_spec S a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)
  have hmap := congr_arg (liftNoncomm x g hg) hmul
  rw [map_mul, liftNoncomm_eq, liftNoncomm_eq, map_pow] at hmap
  rw [← Units.val_pow_eq_pow_val, inv_pow]
  refine (Units.eq_mul_inv_iff_mul_eq (hg.unit ^ n)).2 ?_
  simpa only [Units.val_pow_eq_pow_val, hg.unit_spec] using hmap

/-- Evaluating {lean}`liftNoncomm (S := S) x g hg` on the distinguished fraction $`a / x` gives
$`g(a) \cdot g(x)^{-1}`. -/
@[simp]
theorem liftNoncomm_divBy (g : R →+* K) (hg : IsUnit (g x)) (a : R) :
    liftNoncomm x g hg (TauCeti.Localization.divBy a x : S) = g a * ↑hg.unit⁻¹ := by
  rw [TauCeti.Localization.divBy_def]
  have h1 : (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x) = ⟨x ^ 1, 1, rfl⟩ :=
    Subtype.ext (pow_one x).symm
  rw [h1, liftNoncomm_mk'_pow, pow_one]

/-- Uniqueness of the non-commutative localization lift: any ring homomorphism {lean}`S →+* K`
agreeing with {lean}`g` on {lean}`algebraMap R S` equals {lean}`liftNoncomm (S := S) x g hg`. -/
theorem liftNoncomm_unique (g : R →+* K) (hg : IsUnit (g x)) {j : S →+* K}
    (hj : ∀ a, j (algebraMap R S a) = g a) : liftNoncomm x g hg = j :=
  IsLocalization.ringHom_ext (Submonoid.powers x) <| by
    ext a
    simp [hj]

end LiftNoncomm

end IsLocalization.Away

namespace RingHom

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Localization maps commute with {name}`Localization.awayMap` through compatible algebra towers.
Such towers arise, for example, when {lean}`Submonoid.powers a ≤ M`. -/
theorem map_comp_algebraMap_eq_algebraMap_comp_awayMap (f : R →+* S) (M : Submonoid R) (a : R)
    {Rm Sm : Type*} [CommSemiring Rm] [CommSemiring Sm]
    [Algebra R Rm] [IsLocalization M Rm] [Algebra S Sm] [IsLocalization (M.map f) Sm]
    [Algebra (Localization.Away a) Rm] [IsScalarTower R (Localization.Away a) Rm]
    [Algebra (Localization.Away (f a)) Sm] [IsScalarTower S (Localization.Away (f a)) Sm] :
    (IsLocalization.map (S := Rm) Sm f (Submonoid.le_comap_map M)).comp
        (algebraMap (Localization.Away a) Rm) =
      (algebraMap (Localization.Away (f a)) Sm).comp (Localization.awayMap f a) := by
  apply IsLocalization.ringHom_ext (.powers a)
  ext x
  simp [← IsScalarTower.algebraMap_apply R (Localization.Away a) Rm,
    IsLocalization.Away.map, IsLocalization.map_eq,
    ← IsScalarTower.algebraMap_apply S (Localization.Away (f a)) Sm]

end RingHom

namespace Localization

/-- The algebra structure on $`B_z` over $`A_z` given by {name}`Localization.awayMap` is compatible
with the maps from {lean}`A`. -/
theorem isScalarTower_awayMap {A : Type*} [CommSemiring A] (B : Type*) [CommSemiring B]
    [Algebra A B] (z : A) :
    letI := (Localization.awayMap (algebraMap A B) z).toAlgebra
    IsScalarTower A (Localization.Away z) (Localization.Away (algebraMap A B z)) :=
  letI := (Localization.awayMap (algebraMap A B) z).toAlgebra
  .of_algebraMap_eq fun a ↦ by
    simp only [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply A B _ a

/-- The ring homomorphism from $`R[1/n]` to $`S[1/n]` induced by a ring homomorphism
{lean}`f : R →+* S` for any $`n : \mathbb{N}`. -/
noncomputable def awayNatCastMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) :
    Localization.Away (n : R) →+* Localization.Away (n : S) :=
  IsLocalization.map (M := Submonoid.powers (n : R)) (T := Submonoid.powers (n : S))
    (Localization.Away (n : S)) f (Submonoid.powers_le.mpr (by simp))

@[simp]
theorem awayNatCastMap_algebraMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (x : R) :
    awayNatCastMap n f (algebraMap R (Localization.Away (n : R)) x) =
      algebraMap S (Localization.Away (n : S)) (f x) :=
  IsLocalization.map_eq _ x

@[simp]
theorem awayNatCastMap_invSelf {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) :
    awayNatCastMap n f (IsLocalization.Away.invSelf (S := Localization.Away (n : R)) (n : R)) =
      IsLocalization.Away.invSelf (n : S) := by
  apply (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (n : S)) (n : S)).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  have h : algebraMap S (Localization.Away (n : S)) (n : S) =
      awayNatCastMap n f (algebraMap R (Localization.Away (n : R)) (n : R)) := by
    simp
  rw [h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

theorem awayNatCastMap_mk' {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (x : R) (y : Submonoid.powers (n : R)) :
    awayNatCastMap n f (IsLocalization.mk' (Localization.Away (n : R)) x y) =
      IsLocalization.mk' (Localization.Away (n : S)) (f x)
        (⟨f y, (Submonoid.powers_le.mpr (by simp) :
          Submonoid.powers (n : R) ≤ (Submonoid.powers (n : S)).comap f) y.property⟩ :
          Submonoid.powers (n : S)) :=
  IsLocalization.map_mk' _ x y

@[simp]
theorem awayNatCastMap_id {R : Type*} [CommSemiring R] (n : ℕ) :
    awayNatCastMap n (RingHom.id R) = RingHom.id (Localization.Away (n : R)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (n : R))
  ext x; simp

theorem awayNatCastMap_comp {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (n : ℕ) (g : S →+* T) (f : R →+* S) :
    awayNatCastMap n (g.comp f) = (awayNatCastMap n g).comp (awayNatCastMap n f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (n : R))
  ext x; simp

end Localization

namespace IsLocalization.Away

/-- In a localization {lean}`D` of {lean}`B` away from {lean}`t` with
{lean}`algebraMap B D t = τ : Dˣ`, every element $`x : D` lies in the image of {lean}`B`
({name}`IsLocalization.IsInteger` $`B`) after multiplying by $`\tau^j` for all sufficiently large
$`j : \mathbb{Z}`. -/
theorem eventually_zpow_mul_isInteger {B D : Type*} [CommRing B] [CommRing D] [Algebra B D]
    (t : B) [IsLocalization.Away t D] (τ : Dˣ) (hτ : algebraMap B D t = τ) (x : D) :
    ∀ᶠ j : ℤ in Filter.atTop, IsLocalization.IsInteger B (((τ ^ j : Dˣ) : D) * x) := by
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : B), x * algebraMap B D t ^ n = algebraMap B D a :=
    IsLocalization.Away.surj t x
  filter_upwards [Filter.mem_atTop (n : ℤ)] with j hj
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (n : ℤ) + m = j := Int.le.dest hj
  refine ⟨a * t ^ m, ?_⟩
  simp only [map_mul, map_pow, hτ, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [← ha, hτ]
  ring

end IsLocalization.Away

namespace RingHom

/-- If {lean}`θA : A →+* R₀` is surjective, {lean}`R` is the localization of {lean}`R₀` away from
{lean}`θA p`, {lean}`h p` is a unit in {lean}`B`, and {lean}`θB ∘ h = algebraMap R₀ R ∘ θA`, then
{lean}`θB` is surjective. -/
theorem surjective_of_surjective_of_isLocalizationAway {A B R₀ R : Type*} [CommSemiring A]
    [CommSemiring B] [CommSemiring R₀] [CommSemiring R] [Algebra R₀ R] (θB : B →+* R)
    (h : A →+* B) (θA : A →+* R₀) {p : A} [IsLocalization.Away (θA p) R]
    (hθ : ∀ a : A, θB (h a) = algebraMap R₀ R (θA a)) (hsurj : Function.Surjective θA)
    (hp : IsUnit (h p)) : Function.Surjective θB := by
  intro r
  obtain ⟨⟨r₀, _, n, rfl⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (θA p)) r
  obtain ⟨a, rfl⟩ := hsurj r₀
  refine ⟨h a * ((hp.unit⁻¹ : Bˣ) : B) ^ n,
    ((IsLocalization.Away.algebraMap_isUnit (θA p)).pow n).mul_right_cancel ?_⟩
  have hr' : r * algebraMap R₀ R (θA p) ^ n = algebraMap R₀ R (θA a) := by simpa using hr
  rw [hr', ← hθ p, ← hθ a, ← map_pow, ← map_mul]
  simp [mul_assoc, ← mul_pow, hp.val_inv_mul]

end RingHom
