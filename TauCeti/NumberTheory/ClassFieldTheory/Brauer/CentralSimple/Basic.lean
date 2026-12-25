/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

set_option doc.verso true

/-!
# The cohomological Brauer group is the Brauer group of central simple algebras

Class field theory works with the cohomological Brauer group
$`\operatorname{Br}(F) = H^2(G_F, (F^{s})^{\times})`, on the coefficient object
$`\operatorname{unitsRep}(F)` over {name}`Field.absoluteGaloisGroup` of $`F`. The crossed-product
comparison {name}`TauCeti.brauerExplicitH2Equiv` of $`F` identifies Mathlib's
$`\operatorname{BrauerGroup}(F)` of central simple algebras with the explicit continuous $`H^2` of
the separable-closure model $`\operatorname{AbsoluteGaloisGroup}(F)` with coefficients
$`\operatorname{UnitsCoeff}(F)`. Following it with {name}`TauCeti.ClassFieldTheory.unitsRepH2Equiv`
of $`F`, which changes the model of the Galois group and of the coefficients, gives the additive
isomorphism {forward}`TauCeti.ClassFieldTheory.brauerGroupEquivBr` of $`F` from
$`\operatorname{Additive}(\operatorname{BrauerGroup}(F))` to $`\operatorname{Br}(F)`.

This is the bridge along which the local invariant
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant")}`TauCeti.ClassFieldTheory.invMap`
and the other invariants of class field theory evaluate Brauer classes of central simple algebras,
such as the classes of quaternion algebras.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.brauerGroupEquivBr` of $`F`: the identification an additive
  isomorphism from $`\operatorname{Additive}(\operatorname{BrauerGroup}(F))` to
  $`\operatorname{Br}(F)`.

## References

* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_ (2006), §4.4.
* J.-P. Serre, _Local Fields_, Chapter X, §5.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

universe u

variable (F : Type u) [Field F]

/-- *The Brauer group of central simple algebras is the cohomological Brauer group.* The
crossed-product comparison {lean}`TauCeti.brauerExplicitH2Equiv F` into the explicit model of
$`H^2(G_F, (F^s)^x)`, transported to the carrier {lean}`Br F` of class field theory. Multiplication
of Brauer classes goes to addition of cohomology classes. -/
def brauerGroupEquivBr : Additive (BrauerGroup.{u, u} F) ≃+ Br F :=
  (brauerExplicitH2Equiv F).trans (unitsRepH2Equiv F)

/-- {name}`brauerGroupEquivBr` is the crossed-product comparison followed by the change of model to
{lean}`Br F`. -/
theorem brauerGroupEquivBr_apply (x : Additive (BrauerGroup.{u, u} F)) :
    brauerGroupEquivBr F x = unitsRepH2Equiv F (brauerExplicitH2Equiv F x) :=
  (rfl)

end TauCeti.ClassFieldTheory
