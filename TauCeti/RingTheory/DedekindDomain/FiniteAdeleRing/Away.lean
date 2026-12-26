/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite ideles and fractional ideals away from a finite set

Let $`R` be a Dedekind domain with fraction field $`K`, and let $`S` be a finite set of height one
primes of $`R`. The finite-idele valuation
{name (full := IsDedekindDomain.FiniteAdeleRing.adicOrd)}`adicOrd` records the multiplicity of every
height one prime in the fractional ideal attached to a finite idele by
{name (full := IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal)}`FiniteAdeleRing.toFractionalIdeal`.
This file restricts that dictionary to the prime-to carrier
{name (full := TauCeti.NumberFieldArithmetic.idealsAway)}`NumberFieldArithmetic.idealsAway`
of $`K` and $`S` used by ray classes: vanishing of the orders on $`S` is exactly membership in
$`\operatorname{idealsAway}(K, S)`, so the finite ideles that are local units at every place of $`S`
map onto $`\operatorname{idealsAway}(K, S)`, with kernel the everywhere-integral units.

This is the fractional counterpart of {name}`TauCeti.toIntegralIdealsAway`, which does the same for
integral finite ideles and the integral prime-to monoid $`\operatorname{integralIdealsAway}(S)`. The
two maps agree after passing from integral to fractional ideals, so adelic constructions can move
between local valuations and the single prime-to ideal carrier, integrally or fractionally, without
introducing a second notion of an ideal prime to $`S`.

## Main definitions

* {forward}`TauCeti.finiteIdelesAway`: the finite ideles whose orders vanish at every place of $`S`.
* {forward}`TauCeti.toIdealsAway`: the homomorphism from these finite ideles to
  $`\operatorname{idealsAway}(K, S)`.

## Main results

* {forward}`TauCeti.toFractionalIdeal_mem_idealsAway_iff`: the fractional ideal of a finite idele is
  prime to $`S` exactly when its orders vanish on $`S`.
* {forward}`TauCeti.toIdealsAway_surjective` and {forward}`TauCeti.ker_toIdealsAway`:
  {forward (full := TauCeti.toIdealsAway)}`toIdealsAway` is surjective, with kernel the
  everywhere-integral units, so $`\operatorname{idealsAway}(K, S)` is the quotient of the finite
  ideles that are local units on $`S` by $`\prod_v \mathcal{O}_v^x`.
* {forward}`TauCeti.toIdealsAway_eq_iff`: two such finite ideles define the same ideal away from
  $`S` exactly when their quotient is an everywhere-integral unit.
* {forward}`TauCeti.integralIdealsAwayHom_toIntegralIdealsAway`: compatibility with the integral map
  {forward (full := TauCeti.toIntegralIdealsAway)}`toIntegralIdealsAway`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A finite idele defines an ideal away from {lean}`S` exactly when its orders vanish on {lean}`S`.
-/
theorem toFractionalIdeal_mem_idealsAway_iff (S : Finset (HeightOneSpectrum R))
    (x : 𝔸ᶠ[R, K]ˣ) :
    toFractionalIdeal x ∈ NumberFieldArithmetic.idealsAway K S ↔ ∀ v ∈ S, adicOrd x v = 0 := by
  simp only [NumberFieldArithmetic.mem_idealsAway_iff, count_coe_toFractionalIdeal]

variable (K) in
/-- The finite ideles whose orders vanish at every place of {lean}`S`, that is, the finite ideles
that are local units at every place of {lean}`S`. -/
def finiteIdelesAway (S : Finset (HeightOneSpectrum R)) : Subgroup 𝔸ᶠ[R, K]ˣ :=
  (NumberFieldArithmetic.idealsAway K S).comap toFractionalIdeal

/-- Membership in {lean}`finiteIdelesAway K S` means vanishing orders at every place of {lean}`S`.
-/
@[simp]
theorem mem_finiteIdelesAway_iff (S : Finset (HeightOneSpectrum R)) (x : 𝔸ᶠ[R, K]ˣ) :
    x ∈ finiteIdelesAway K S ↔ ∀ v ∈ S, adicOrd x v = 0 := by
  rw [finiteIdelesAway, Subgroup.mem_comap, toFractionalIdeal_mem_idealsAway_iff]

variable (K) in
/-- The ideal away from {lean}`S` attached to a finite idele that is a local unit at every place of
{lean}`S`. -/
def toIdealsAway (S : Finset (HeightOneSpectrum R)) :
    finiteIdelesAway K S →* NumberFieldArithmetic.idealsAway K S :=
  (toFractionalIdeal.comp (finiteIdelesAway K S).subtype).codRestrict _ fun x ↦ x.property

/-- {name}`toIdealsAway` is the restriction of the fractional-ideal map of finite ideles. -/
@[simp]
theorem coe_toIdealsAway (S : Finset (HeightOneSpectrum R)) (x : finiteIdelesAway K S) :
    (toIdealsAway K S x : (FractionalIdeal R⁰ K)ˣ) = toFractionalIdeal (x : 𝔸ᶠ[R, K]ˣ) :=
  (rfl)

/-- The kernel of {name}`toIdealsAway` consists of the everywhere-integral units. -/
theorem ker_toIdealsAway (S : Finset (HeightOneSpectrum R)) :
    (toIdealsAway K S).ker = (integralUnits R K).comap (finiteIdelesAway K S).subtype := by
  refine (MonoidHom.ker_codRestrict _ _ _).trans ?_
  rw [← MonoidHom.comap_ker, ker_toFractionalIdeal]

/-- A finite idele that is a local unit on {lean}`S` defines the unit ideal exactly when it is an
everywhere-integral unit. -/
@[simp]
theorem toIdealsAway_eq_one_iff (S : Finset (HeightOneSpectrum R)) (x : finiteIdelesAway K S) :
    toIdealsAway K S x = 1 ↔ (x : 𝔸ᶠ[R, K]ˣ) ∈ integralUnits R K := by
  rw [← MonoidHom.mem_ker, ker_toIdealsAway, Subgroup.mem_comap, Subgroup.subtype_apply]

/-- Two finite ideles that are local units on {lean}`S` define the same ideal away from {lean}`S`
exactly when their quotient is an everywhere-integral unit. -/
@[simp]
theorem toIdealsAway_eq_iff (S : Finset (HeightOneSpectrum R)) (x y : finiteIdelesAway K S) :
    toIdealsAway K S x = toIdealsAway K S y ↔
      (x : 𝔸ᶠ[R, K]ˣ) / (y : 𝔸ᶠ[R, K]ˣ) ∈ integralUnits R K := by
  rw [← Subtype.coe_inj, coe_toIdealsAway, coe_toIdealsAway, ← div_eq_one, ← map_div,
    ← MonoidHom.mem_ker, ker_toFractionalIdeal]

/-- Every fractional ideal away from {lean}`S` is the ideal of a finite idele that is a local unit
at every place of {lean}`S`. -/
theorem toIdealsAway_surjective (S : Finset (HeightOneSpectrum R)) :
    Function.Surjective (toIdealsAway K S) := by
  intro I
  obtain ⟨x, hx⟩ := toFractionalIdeal_surjective (I : (FractionalIdeal R⁰ K)ˣ)
  have hx_mem : x ∈ finiteIdelesAway K S := by
    rw [finiteIdelesAway, Subgroup.mem_comap, hx]
    exact I.property
  exact ⟨⟨x, hx_mem⟩, Subtype.ext hx⟩

/-- Passing from integral to fractional prime-to ideals turns the integral finite-idele map
{name}`toIntegralIdealsAway` into {name}`toIdealsAway`. -/
@[simp]
theorem integralIdealsAwayHom_toIntegralIdealsAway (S : Finset (HeightOneSpectrum R))
    (x : integralFiniteIdelesAway (K := K) S) :
    NumberFieldArithmetic.integralIdealsAwayHom K S (toIntegralIdealsAway S x) =
      toIdealsAway K S ⟨(x.val : 𝔸ᶠ[R, K]ˣ),
        (mem_finiteIdelesAway_iff S _).mpr ((mem_integralFiniteIdelesAway_iff S x.val).mp
            x.property)⟩ := by
  apply Subtype.ext
  apply Units.ext
  simp only [NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_toIntegralIdealsAway,
    coe_toIntegralIdeal, coe_toIdealsAway]

end TauCeti
