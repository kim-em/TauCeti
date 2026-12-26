/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations as a Lie subalgebra of linear endomorphisms

The bracket of two $`R`-derivations of a commutative $`R`-algebra $`A` is the commutator of their
underlying endomorphisms ({name}`Derivation.commutator_coe_linear_map`). This file packages the
inclusion of the {name}`Derivation`s of $`A` into the $`R`-linear endomorphisms
{name}`Module.End` of $`A` as an injective morphism of Lie algebras, where the endomorphisms are
bracketed by their ring commutator. It is the analogue for derivations of
Mathlib's {name (scope := "Mathlib.Algebra.Lie.Derivation.Basic")}`LieDerivation.toLinearMapLieHom`,
and it moves identities between brackets of derivations and powers in the associative algebra
{name}`Module.End` of $`A` over $`R`.

## Main declarations

* {forward}`Derivation.toLinearMapLieHom`: the inclusion of derivations into linear endomorphisms,
  as a morphism of Lie algebras.
* {forward}`Derivation.toLinearMapLieHom_injective`: this morphism is injective.
* {forward}`Derivation.lie_smul_smul`: the bracket
  $`[a \cdot D, b \cdot D] = (a D(b) - b D(a)) \cdot D`.
-/

public section

namespace Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section

variable (R A)

/-- The inclusion of derivations into {lean}`R`-linear endomorphisms, as a morphism of Lie algebras
for the commutator bracket of {lean}`Module.End R A`. -/
def toLinearMapLieHom : Derivation R A A →ₗ⁅R⁆ Module.End R A where
  toFun D := D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := commutator_coe_linear_map

end

/-- {name}`toLinearMapLieHom` sends a derivation to its underlying endomorphism. -/
@[simp]
theorem toLinearMapLieHom_apply (D : Derivation R A A) :
    toLinearMapLieHom R A D = (D : Module.End R A) :=
  (rfl)

/-- A derivation is determined by its underlying endomorphism. -/
theorem toLinearMapLieHom_injective : Function.Injective (toLinearMapLieHom R A) :=
  fun _ _ h ↦ ext fun a ↦ by simpa using LinearMap.congr_fun h a

/-- The Lie bracket of two scalar multiples $`a \cdot D` and $`b \cdot D` of a derivation {lean}`D`
is {lean}`(a * D b - b * D a) • D`. -/
theorem lie_smul_smul (D : Derivation R A A) (a b : A) :
    ⁅a • D, b • D⁆ = (a * D b - b * D a) • D := by
  ext c
  simp only [commutator_apply, smul_apply, smul_eq_mul, leibniz]
  ring

end Derivation
