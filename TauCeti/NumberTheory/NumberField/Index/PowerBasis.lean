/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The power basis of an integral primitive element and its discriminant

An integral primitive element $`\theta` of a number field $`K` generates $`K` over $`\mathbb{Q}`, so
its powers $`1, \theta, \ldots, \theta^{n - 1}` form a $`\mathbb{Q}`-basis of $`K`, where
$`n = [K : \mathbb{Q}]`. This file packages that basis as a {name}`PowerBasis` of $`K` over
$`\mathbb{Q}` and identifies its discriminant with the discriminant of the minimal polynomial of
$`\theta` over $`\mathbb{Z}`, cast to $`\mathbb{Q}`.

## Main definitions

* {forward}`TauCeti.NumberField.IntegralPrimitiveElement.powerBasis`: the power basis
  $`1, \theta, \ldots, \theta^{n - 1}` of $`K` over $`\mathbb{Q}`.

## Main results

* {forward}`TauCeti.NumberField.IntegralPrimitiveElement.discr_powerBasis_eq_minpoly_discr`: the
  discriminant of the power basis of $`\theta` is the polynomial discriminant of
  $`\operatorname{minpoly}(\mathbb{Z}, \theta)`, cast to $`\mathbb{Q}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §2.
-/

public section

open scoped NumberField

namespace TauCeti.NumberField.IntegralPrimitiveElement

variable {K : Type*} [Field K] [NumberField K]

/-- The power basis $`1, \theta, \ldots, \theta^{n - 1}` of {lean}`K` over $`\mathbb{Q}` attached to
an integral primitive element {lean}`θ`, where $`n = [K : \mathbb{Q}]`. -/
noncomputable def powerBasis (θ : IntegralPrimitiveElement K) : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (θ.val : K)) θ.property

/-- The generator of the power basis of {lean}`θ` is {lean}`θ`. -/
@[simp]
theorem powerBasis_gen (θ : IntegralPrimitiveElement K) : θ.powerBasis.gen = (θ.val : K) := by
  rw [powerBasis, PowerBasis.ofAdjoinEqTop_gen]

/-- *The discriminant of the power basis of an integral primitive element* is the polynomial
discriminant of its minimal polynomial over $`\mathbb{Z}`, cast to $`\mathbb{Q}`. -/
theorem discr_powerBasis_eq_minpoly_discr (θ : IntegralPrimitiveElement K) :
    Algebra.discr ℚ θ.powerBasis.basis = algebraMap ℤ ℚ (minpoly ℤ θ.val).discr := by
  rw [Algebra.discr_powerBasis_eq_minpoly_discr, powerBasis_gen,
    _root_.NumberField.RingOfIntegers.minpoly_rat_coe,
    (minpoly.monic θ.val.isIntegral).discr_map]

end TauCeti.NumberField.IntegralPrimitiveElement
