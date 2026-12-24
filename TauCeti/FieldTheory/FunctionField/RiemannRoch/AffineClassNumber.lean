/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideal class group of an affine model of a function field

{module}`TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber` proves that the degree-zero
divisor class group $`\operatorname{Cl}^0(F)` of an algebraic function field with a _finite_
constant field is finite, and {module}`TauCeti.FieldTheory.FunctionField.Divisor.AffineModel`
exhibits the ideal class group of an affine model $`R` of $`F / k` as a quotient of the full divisor
class group,

$`\langle [P] : P \nmid R \rangle \to \operatorname{Cl}(F) \to \operatorname{ClassGroup}(R) \to 0`.

This file joins the two: *the ideal class group of every affine model of an algebraic function
field with a finite constant field is finite.*

The transfer is not immediate, because $`\operatorname{Cl}(F)` itself is infinite — the degree map
$`\deg : \operatorname{Cl}(F) \to \mathbb{Z}` has finite kernel $`\operatorname{Cl}^0(F)` but
nonzero image. What kills the degree is that a model always has a place $`P` at infinity
({name}`TauCeti.Place.exists_algebraMap_notMem_integers`), whose class dies in {name}`ClassGroup` of
$`R`. Correcting a preimage by a multiple of $`[P]` therefore moves its degree into $`[0, \deg P)`
without changing its image, so {name}`ClassGroup` of $`R` is the image of the divisor classes of
degree $`0, \ldots, \deg P - 1`, of which there are finitely many because each degree fibre is empty
or a coset of the finite group $`\operatorname{Cl}^0(F)`.

Only the finiteness of $`\operatorname{Cl}^0(F)` enters, so that is the hypothesis the general
results below take; over a finite constant field {name}`TauCeti.Divisor.finite_ker_degreeClass`
supplies it, which is what {forward}`TauCeti.Divisor.finite_classGroup_of_finite` records.

There is no separability hypothesis and no chosen rational subfield: $`R` is any Dedekind
$`k`-subalgebra of $`F` with fraction field $`F`. Mathlib's
{name (scope := "Mathlib.NumberTheory.ClassNumber.FunctionField")}`FunctionField.RingOfIntegers.instFintypeClassGroup`
is the special case where $`R` is the integral closure of $`\mathbb{F}_q[X]` in $`F`, and it is
proved by a different route (Minkowski-style counting through
{name (scope := "Mathlib.NumberTheory.ClassNumber.Finite")}`ClassGroup.fintypeOfAdmissibleOfFinite`)
under the extra hypothesis that $`F` is separable over $`\mathbb{F}_q(X)`.

{module -checked}`TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc` runs the bridge on the
rational function field and its model $`k[X]`, where it gives $`\operatorname{Cl}^0(k(x)) = 0` and
the class number $`h = 1`.

## Main results

* {forward}`TauCeti.Divisor.finite_classGroup`: *the ideal class group of an affine model of an
  algebraic function field with a finite degree-zero class group is finite*; over a finite constant
  field this is the affine half of Stichtenoth's Proposition 5.1.3.
* {forward}`TauCeti.Divisor.finite_classGroup_of_finite`: that specialization, with the finiteness
  of $`\operatorname{Cl}^0(F)` supplied by {name}`TauCeti.Divisor.finite_ker_degreeClass`.
* {forward}`TauCeti.Divisor.card_classGroup_dvd_classNumber`: when some place infinite on the model
  is rational, the class number of the model divides the class number of $`F / k`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Sections I.4 and V.1.
-/

public section

open IsDedekindDomain

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.WeilDivisor

universe u v w

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]

namespace Divisor

variable (R) in
/-- *The ideal class group of an affine model of an algebraic function field with a finite
degree-zero divisor class group is finite* — over a finite constant field, where
{name}`TauCeti.Divisor.finite_ker_degreeClass` supplies {lean}`hker`, this is the affine half of
Stichtenoth's Proposition 5.1.3. The surjection to the ideal class group factors through the
quotient by the class of any place at infinity; that quotient is finite by
{name}`TauCeti.Divisor.finite_quotient_zmultiples_divisorClass_ofPoint`.

No separability hypothesis and no chosen rational subfield are needed: {lean}`R` is an arbitrary
Dedekind {lean}`k`-subalgebra of {lean}`F` with fraction field {lean}`F`. -/
theorem finite_classGroup (hF : IsFunctionField k F) (hker : Finite (degreeClass hF).ker) :
    Finite (ClassGroup R) := by
  obtain ⟨P, hP⟩ := Place.exists_algebraMap_notMem_integers k F R hF
  have hfin : Finite (Additive (ClassGroup R)) :=
    finite_of_finite_ker_degreeClass_of_surjective_of_map_divisorClass_ofPoint_eq_zero hF hker
      (classGroupHom_surjective (R := R) hF)
      (classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF hP)
  exact Finite.of_equiv _ (Additive.ofMul (α := ClassGroup R)).symm

variable (R) in
/-- *The ideal class group of an affine model of an algebraic function field with a finite
constant field is finite* — the affine half of Stichtenoth's Proposition 5.1.3.  This is
{name}`TauCeti.Divisor.finite_classGroup` with its hypothesis discharged by
{name}`TauCeti.Divisor.finite_ker_degreeClass`. -/
theorem finite_classGroup_of_finite (hF : IsFunctionField k F) [Finite k] :
    Finite (ClassGroup R) :=
  finite_classGroup R hF (finite_ker_degreeClass hF)

variable (R) in
/-- *With a rational place at infinity, the class number of the model divides the class number of
$`F / k`*: the ideal class group of the model is then a quotient of $`\operatorname{Cl}^0(F)`
({name}`TauCeti.Divisor.classGroupHom_comp_subtype_surjective`). The statement carries content when
$`\operatorname{Cl}^0(F)` is finite, for instance over a finite constant field; otherwise
{lean}`classNumber hF` is the junk value $`0` and the divisibility is vacuous. -/
theorem card_classGroup_dvd_classNumber (hF : IsFunctionField k F) {P : Place k F}
    (hP : ∃ r : R, algebraMap R F r ∉ P.integers) (hdeg : P.degree = 1) :
    Nat.card (ClassGroup R) ∣ classNumber hF := by
  rw [Nat.card_congr (Additive.ofMul (α := ClassGroup R)), classNumber_def]
  exact AddSubgroup.card_dvd_of_surjective
    (classGroupHom_comp_subtype_surjective R hF hP hdeg)

end Divisor

end TauCeti
