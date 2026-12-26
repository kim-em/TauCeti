/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized characters of a discrete valuation ring

Let $`O` be a discrete valuation ring with a uniformizer $`\varpi`. Every nonzero $`x \in O` is
uniquely $`u \varpi^e` with $`u` a unit and $`e = \operatorname{ord} x`, so a character
$`\nu_0 : O^\times \to M` of the units extends uniquely to a multiplicative map $`\nu : O \to M`
with $`\nu \varpi = 1`:

$`\nu(u \varpi^e) = \nu_0(u)`,    $`\nu 0 = 0`

({forward}`IsDiscreteValuationRing.normalizedChar`). This is the normalized convention for the
determinant part of a weight in the theory of automorphic forms: for $`O = \mathcal{O}_v` it is the
determinant character $`\nu(\varpi_v^e u) = \nu_0(u)` of an analytic weight $`(n, \nu_0)`, and the
normalized determinant $`x \mapsto \nu_{\mathrm{alg}}(\varpi_v^{-\operatorname{ord} x} x)` of an
algebraic weight.

An arbitrary character $`\chi` of the multiplicative monoid of $`O` differs from the normalized
character of its restriction to the units by the factor $`\chi(\varpi)^{\operatorname{ord} x}`
({forward}`IsDiscreteValuationRing.map_eq_pow_mul_normalizedChar`). In particular the normalized
characters $`\nu` for $`\varpi` and $`\nu'` for $`v \varpi`, with $`v` a unit, satisfy
$`\nu(x) = \nu_0(v)^{\operatorname{ord} x} \cdot \nu'(x)`
({forward}`IsDiscreteValuationRing.normalizedChar_eq_pow_mul_normalizedChar`).

## Main definitions

* {forward}`IsDiscreteValuationRing.normalizedChar` applied to hϖ and ν₀: the extension of
  $`\nu_0 : O^\times \to M` to $`O` sending the uniformizer $`\varpi` to $`1`.

## Main results

* {forward}`IsDiscreteValuationRing.normalizedChar_unit_mul_pow`: $`\nu(u \varpi^e) = \nu_0(u)`.
* {forward}`IsDiscreteValuationRing.eq_normalizedChar_iff`: the normalized character is the unique
  multiplicative extension of $`\nu_0` with $`\nu \varpi = 1`.
* {forward}`IsDiscreteValuationRing.map_eq_pow_mul_normalizedChar`:
  $`\chi(x) = \chi(\varpi)^{\operatorname{ord} x} \cdot \nu(x)` for the normalized character $`\nu`
  of the restriction of $`\chi` to the units.

## References

* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320 (2007), 59–120, §§9–10.
-/

public section

namespace IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

section MonoidWithZero

variable {M : Type*} [MonoidWithZero M]

open scoped Classical in
/-- The value of {lean}`ν₀` at the unit part of a nonzero $`x = u \varpi^e`, and $`0` at $`0`. -/
private noncomputable def unitPartChar (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) (x : O) : M :=
  if hx : x = 0 then 0 else ν₀ (eq_unit_mul_pow_irreducible hx hϖ).choose_spec.choose

private theorem unitPartChar_unit_mul_pow (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) (u : Oˣ) (e : ℕ) :
    unitPartChar hϖ ν₀ (u * ϖ ^ e) = ν₀ u := by
  have hx : (u : O) * ϖ ^ e ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero e hϖ.ne_zero)
  have h := (eq_unit_mul_pow_irreducible hx hϖ).choose_spec.choose_spec
  simp only [unitPartChar, hx, ↓reduceDIte, unit_mul_pow_congr_unit hϖ _ _ _ _ h.symm]

private theorem unitPartChar_mul (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) (x y : O) :
    unitPartChar hϖ ν₀ (x * y) = unitPartChar hϖ ν₀ x * unitPartChar hϖ ν₀ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [unitPartChar]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [unitPartChar]
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  obtain ⟨e', v, rfl⟩ := eq_unit_mul_pow_irreducible hy hϖ
  rw [show (u : O) * ϖ ^ e * (v * ϖ ^ e') = ↑(u * v) * ϖ ^ (e + e') by push_cast; ring,
    unitPartChar_unit_mul_pow, unitPartChar_unit_mul_pow, unitPartChar_unit_mul_pow, map_mul]

/-- The *normalized character* of a discrete valuation ring with uniformizer {lean}`ϖ`: the
extension of a character {lean}`ν₀ : Oˣ →* M` of the units to the multiplicative map {lean}`O →*₀ M`
with $`\nu(u \varpi^e) = \nu_0(u)` and $`\nu 0 = 0`. It is the unique such extension sending
{lean}`ϖ` to $`1` ({forward}`IsDiscreteValuationRing.eq_normalizedChar_iff`). -/
noncomputable def normalizedChar (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M) : O →*₀ M where
  toFun := unitPartChar hϖ ν₀
  map_zero' := by simp [unitPartChar]
  map_one' := by
    simpa using unitPartChar_unit_mul_pow hϖ ν₀ 1 0
  map_mul' := unitPartChar_mul hϖ ν₀

variable (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* M)

/-- *The defining property of the normalized character*: $`\nu(u \varpi^e) = \nu_0(u)`. -/
theorem normalizedChar_unit_mul_pow (u : Oˣ) (e : ℕ) :
    normalizedChar hϖ ν₀ (u * ϖ ^ e) = ν₀ u :=
  unitPartChar_unit_mul_pow hϖ ν₀ u e

/-- The normalized character extends {lean}`ν₀`. -/
@[simp]
theorem normalizedChar_units (u : Oˣ) : normalizedChar hϖ ν₀ u = ν₀ u := by
  simpa using normalizedChar_unit_mul_pow hϖ ν₀ u 0

/-- The normalized character sends the uniformizer to $`1`. -/
@[simp]
theorem normalizedChar_uniformizer : normalizedChar hϖ ν₀ ϖ = 1 := by
  simpa using normalizedChar_unit_mul_pow hϖ ν₀ 1 1

include hϖ in
/-- A multiplicative map out of a discrete valuation ring is determined by its values on the units
and at a uniformizer. -/
theorem monoidWithZeroHom_ext {f g : O →*₀ M} (hfg : f ϖ = g ϖ) (hu : ∀ u : Oˣ, f u = g u) :
    f = g := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  rw [map_mul, map_mul, map_pow, map_pow, hfg, hu]

/-- *The universal property of the normalized character*: it is the unique multiplicative map
{lean}`O →*₀ M` that extends {lean}`ν₀` and sends the uniformizer {lean}`ϖ` to $`1`. -/
theorem eq_normalizedChar_iff {f : O →*₀ M} :
    f = normalizedChar hϖ ν₀ ↔ f ϖ = 1 ∧ ∀ u : Oˣ, f u = ν₀ u := by
  refine ⟨?_, fun h ↦ monoidWithZeroHom_ext hϖ ?_ fun u ↦ ?_⟩
  · rintro rfl
    exact ⟨normalizedChar_uniformizer hϖ ν₀, normalizedChar_units hϖ ν₀⟩
  · rw [h.1, normalizedChar_uniformizer]
  · rw [h.2, normalizedChar_units]

/-- The normalized character of the trivial character is $`1` away from $`0`. -/
theorem normalizedChar_one_apply {x : O} (hx : x ≠ 0) : normalizedChar hϖ (1 : Oˣ →* M) x = 1 := by
  obtain ⟨e, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  rw [normalizedChar_unit_mul_pow, MonoidHom.one_apply]

end MonoidWithZero

section CommMonoidWithZero

variable {M : Type*} [CommMonoidWithZero M] (hϖ : Irreducible ϖ)

/-- *Comparison with an arbitrary character.* A character {lean}`χ` of the multiplicative monoid of
{lean}`O` is $`\chi(\varpi)^{\operatorname{ord} x}` times the normalized character of its
restriction to the units, at every {lean}`x` of finite valuation $`\operatorname{ord} x = e`, that
is at every $`x \ne 0`. -/
theorem map_eq_pow_mul_normalizedChar (χ : O →* M) {x : O} {e : ℕ} (hx : addVal O x = e) :
    χ x = χ ϖ ^ e * normalizedChar hϖ (χ.comp (Units.coeHom O)) x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨e', u, rfl⟩ := eq_unit_mul_pow_irreducible hx0 hϖ
  obtain rfl : e' = e := by
    rw [addVal_def' u hϖ] at hx
    exact_mod_cast hx
  rw [normalizedChar_unit_mul_pow, map_mul, map_pow, MonoidHom.comp_apply, Units.coeHom_apply,
    mul_comm]

/-- *Change of uniformizer.* The normalized characters of {lean}`ν₀` for the uniformizers {lean}`ϖ`
and $`v \varpi`, with {lean}`v` a unit, differ at {lean}`x` by the factor
$`\nu_0(v)^{\operatorname{ord} x}`. -/
theorem normalizedChar_eq_pow_mul_normalizedChar (ν₀ : Oˣ →* M) (v : Oˣ) {x : O} {e : ℕ}
    (hx : addVal O x = e) :
    normalizedChar hϖ ν₀ x =
      ν₀ v ^ e * normalizedChar ((irreducible_units_mul v).mpr hϖ) ν₀ x := by
  have hν : (normalizedChar hϖ ν₀ : O →* M).comp (Units.coeHom O) = ν₀ :=
    MonoidHom.ext fun u ↦ normalizedChar_units hϖ ν₀ u
  have h := map_eq_pow_mul_normalizedChar ((irreducible_units_mul v).mpr hϖ)
    (normalizedChar hϖ ν₀ : O →* M) hx
  rw [hν] at h
  simpa using h

end CommMonoidWithZero

end IsDiscreteValuationRing
