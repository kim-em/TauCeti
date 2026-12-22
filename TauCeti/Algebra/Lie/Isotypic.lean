/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotypic Lie modules

This file defines isotypy for Lie modules over a commutative ring. It is the Lie-module analogue of
Mathlib's module-theoretic {forward (full := LieModule.IsIsotypicOfType)}`IsIsotypicOfType`,
{forward (full := LieModule.IsIsotypic)}`IsIsotypic`, and
{forward (full := LieModule.isotypicComponent)}`isotypicComponent` interface. The definitions here
do not depend on a universal enveloping algebra; the comparison with Mathlib's module-theoretic
interface lives in {module -checked}`TauCeti.Algebra.Lie.UniversalEnveloping.Isotypic`.

## Main definitions

* {forward}`LieModule.IsIsotypicOfType` and {forward}`LieModule.IsIsotypic`: Lie-module isotypy.
* {forward}`LieModule.isotypicComponent`: the sum of Lie submodules equivalent to a fixed type.

## References

* {module -checked}`Mathlib.RingTheory.SimpleModule.Isotypic` (Junyan Xu): the module-theoretic
  definitions and proof pattern ported here to Lie submodules and Lie-module equivalences.
-/

public section

universe u v w

namespace LieModule

variable (R : Type u) (L : Type v) (M : Type w)
variable [CommRing R] [LieRing L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- A Lie module {lean}`M` is isotypic of type {lean}`S` if every irreducible Lie submodule of
{lean}`M` is equivalent to {lean}`S`. -/
def IsIsotypicOfType (S : Type*) [AddCommGroup S] [Module R S]
    [LieRingModule L S] : Prop :=
  ∀ (P : LieSubmodule R L M) [IsIrreducible R L P], Nonempty (P ≃ₗ⁅R,L⁆ S)

/-- Lie isotypy of a fixed type means that every irreducible Lie submodule is equivalent to that
type. -/
theorem isIsotypicOfType_iff (S : Type*) [AddCommGroup S] [Module R S]
    [LieRingModule L S] :
    IsIsotypicOfType R L M S ↔
      ∀ (P : LieSubmodule R L M) [IsIrreducible R L P], Nonempty (P ≃ₗ⁅R,L⁆ S) :=
  Iff.rfl

/-- A Lie module is isotypic if all its irreducible Lie submodules are equivalent. -/
def IsIsotypic : Prop :=
  ∀ (P : LieSubmodule R L M) [IsIrreducible R L P], IsIsotypicOfType R L M P

/-- A Lie module is isotypic exactly when it is isotypic of the type of each irreducible Lie
submodule. -/
theorem isIsotypic_iff :
    IsIsotypic R L M ↔
      ∀ (P : LieSubmodule R L M) [IsIrreducible R L P], IsIsotypicOfType R L M P :=
  Iff.rfl

variable {R L M}

/-- A fixed isotypic type makes every pair of irreducible Lie submodules equivalent. -/
theorem IsIsotypicOfType.isIsotypic {S : Type*} [AddCommGroup S] [Module R S]
    [LieRingModule L S] (h : IsIsotypicOfType R L M S) :
    IsIsotypic R L M :=
  fun P _ Q _ => ⟨(h Q).some.trans (h P).some.symm⟩

variable (R L M)

/-- The Lie isotypic component of type {lean}`S`, defined as the sum of all Lie submodules
equivalent to {lean}`S`. -/
noncomputable def isotypicComponent (S : Type*) [AddCommGroup S] [Module R S]
    [LieRingModule L S] : LieSubmodule R L M :=
  sSup {P | Nonempty (P ≃ₗ⁅R,L⁆ S)}

/-- The Lie isotypic component is the sum of all Lie submodules equivalent to its type. -/
theorem isotypicComponent_def (S : Type*) [AddCommGroup S] [Module R S]
    [LieRingModule L S] :
    isotypicComponent R L M S =
      sSup {P : LieSubmodule R L M | Nonempty (P ≃ₗ⁅R,L⁆ S)} :=
  (rfl)

/-- The Lie isotypic component is below {lean}`N` exactly when every submodule equivalent to its
type is below {lean}`N`. -/
@[simp]
theorem isotypicComponent_le_iff (S : Type*) [AddCommGroup S] [Module R S]
    [LieRingModule L S] (N : LieSubmodule R L M) :
    isotypicComponent R L M S ≤ N ↔
      ∀ P : LieSubmodule R L M, Nonempty (P ≃ₗ⁅R,L⁆ S) → P ≤ N := by
  simp [isotypicComponent_def]

/-- A Noetherian module has trivial isotypic component for a type that is not finitely
generated. -/
theorem isotypicComponent_eq_bot_of_not_finite [IsNoetherian R M] (S : Type*) [AddCommGroup S]
    [Module R S] [LieRingModule L S] (hS : ¬ Module.Finite R S) :
    isotypicComponent R L M S = ⊥ := by
  rw [isotypicComponent_def, sSup_eq_bot]
  rintro P ⟨e⟩
  exact absurd (Module.Finite.equiv e.toLinearEquiv) hS

end LieModule

namespace LieSubmodule

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- A Lie submodule equivalent to {lean}`S` is contained in the Lie isotypic component of type
{lean}`S`. -/
theorem le_isotypicComponent_of_equiv (P : LieSubmodule R L M)
    {S : Type*} [AddCommGroup S] [Module R S] [LieRingModule L S]
    (h : Nonempty (P ≃ₗ⁅R,L⁆ S)) :
    P ≤ LieModule.isotypicComponent R L M S :=
  LieModule.isotypicComponent_def R L M S ▸ le_sSup h

/-- A Lie submodule is contained in its Lie isotypic component. -/
theorem le_isotypicComponent (P : LieSubmodule R L M) :
    P ≤ LieModule.isotypicComponent R L M P :=
  P.le_isotypicComponent_of_equiv ⟨.refl⟩

end LieSubmodule
