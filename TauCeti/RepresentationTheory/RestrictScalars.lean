/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the scalars of a representation

A representation of a monoid $`G` on a $`k`-module $`V` is also a representation over any semiring
$`R` acting on $`V` compatibly with $`k`, in the sense of {name}`LinearMap.CompatibleSMul` with
arguments $`V`, $`V`, $`R`, $`k`: every $`k`-linear operator is then $`R`-linear.
{forward}`Representation.restrictScalars` packages this observation.

The main instance is $`R = \mathbb{Z}` for an additive group $`V`, through
{name}`LinearMap.CompatibleSMul.intModule`: {forward}`Representation.restrictScalars` at {lean}`ℤ`
applied to ρ reads $`\rho` as a representation on the underlying abelian group. It is the discrete
counterpart of
{name (scope := "TauCeti.RepresentationTheory.Continuous.TopRep.RestrictScalars")}`ContRepresentation.restrictScalarsInt`.
It is what lets a representation that is naturally linear over a larger ring, such as a quotient
$`M / r \cdot M` of a module over the valuation ring of a local field, be compared with integral
representations that carry no such structure, such as the unit group of a local field. Tate
cohomology and the Herbrand quotient of such a comparison are taken in
$`\operatorname{Rep}(\mathbb{Z}, G)`.

## Main definitions

* {forward}`Representation.restrictScalars`: a representation over $`k`, read as a representation
  over a compatible semiring $`R` with the same operators.
* {forward}`Representation.restrictScalars_prod`: restriction of scalars commutes with products of
  representations.
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable (R : Type*) [Semiring R] [Module R V] [LinearMap.CompatibleSMul V V R k]
variable {W : Type*} [AddCommMonoid W] [Module k W] [Module R W]
  [LinearMap.CompatibleSMul W W R k] [LinearMap.CompatibleSMul (V × W) (V × W) R k]

/-- A representation on a {lean}`k`-module, read as a representation over a semiring {lean}`R` whose
action is compatible with that of {lean}`k`: each operator is restricted to an {lean}`R`-linear map.
For $`R = \mathbb{Z}` this reads {lean}`ρ` as a representation on the underlying abelian group. Its
operators are those of {lean}`ρ` ({forward}`Representation.restrictScalars_apply`). -/
def restrictScalars (ρ : Representation k G V) : Representation R G V where
  toFun g := (ρ g).restrictScalars R
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The operators of {lean}`ρ.restrictScalars R` are those of {lean}`ρ`. -/
@[simp]
theorem restrictScalars_apply (ρ : Representation k G V) (g : G) (v : V) :
    ρ.restrictScalars R g v = ρ g v :=
  (rfl)

/-- Restriction of scalars commutes with products of representations: restricting the
product is the product of the restrictions. The product carrier carries the compatibility
hypothesis {lean}`LinearMap.CompatibleSMul (V × W) (V × W) R k` explicitly, since Mathlib has
no product instance for {name}`LinearMap.CompatibleSMul` (only the pi-type instance
{name}`LinearMap.CompatibleSMul.pi`). -/
@[simp]
theorem restrictScalars_prod (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.prod σ).restrictScalars R = (ρ.restrictScalars R).prod (σ.restrictScalars R) := by
  ext g v <;> simp [Representation.restrictScalars_apply]

end Representation
