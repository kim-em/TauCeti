/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
import scripts.DocRoles

set_option doc.verso true

/-!
# The general linear Lie algebra $`\mathfrak{gl}(M)` of a module

For a module $`M` over a commutative ring $`R`, Mathlib makes {name}`Module.End` $`R` $`M` a Lie
algebra under the commutator bracket only through the local instances
{name}`LieRing.ofAssociativeRing` and {name}`LieAlgebra.ofAssociativeAlgebra`. This file names that
Lie algebra as a type of its own, so that it can carry global Lie algebra and Lie module instances.

## Main definitions

* {forward}`TauCeti.EndLie` $`R` $`M`: $`\operatorname{End}(M)` as the Lie algebra
  $`\mathfrak{gl}(M)` acting on $`M`.
* {forward}`TauCeti.EndLie.equiv` $`R` $`M`: the identification of $`\mathfrak{gl}(M)` with the
  algebra {name}`Module.End` $`R` $`M`.

## Main statements

* {forward}`TauCeti.EndLie.lie_apply`: an element of $`\mathfrak{gl}(M)` acts on $`M` as the
  corresponding endomorphism.
* {forward}`TauCeti.EndLie.equiv_lie`: the bracket of $`\mathfrak{gl}(M)` is the commutator of
  endomorphisms.
-/

public section

namespace TauCeti

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- $`\operatorname{End}(M)` as the Lie algebra $`\mathfrak{gl}(M)`, with the commutator bracket,
acting on {lean}`M`. It is identified with the algebra {lean}`Module.End R M` by
{forward}`TauCeti.EndLie.equiv`. -/
-- The body is exposed because the module system unfolds only exposed definitions when checking
-- public declarations, and the instances below are those of `Module.End R M`.
@[expose] def EndLie : Type _ := Module.End R M

namespace EndLie

instance instRing : Ring (EndLie R M) := inferInstanceAs (Ring (Module.End R M))
instance instAlgebra : Algebra R (EndLie R M) :=
  inferInstanceAs (Algebra R (Module.End R M))
instance instLieRing : LieRing (EndLie R M) := LieRing.ofAssociativeRing
instance instLieAlgebra : LieAlgebra R (EndLie R M) :=
  LieAlgebra.ofAssociativeAlgebra
instance instLieRingModule : LieRingModule (EndLie R M) M :=
  Module.End.instLieRingModule
instance instLieModule : LieModule R (EndLie R M) M :=
  Module.End.instLieModule

/-- The identification of $`\mathfrak{gl}(M)` with the algebra {lean}`Module.End R M`. -/
def equiv : EndLie R M ≃ₐ[R] Module.End R M :=
  AlgEquiv.refl

variable {R M}

/-- An element of $`\mathfrak{gl}(M)` acts on {lean}`M` as the corresponding endomorphism. -/
@[simp]
theorem lie_apply (X : EndLie R M) (m : M) : ⁅X, m⁆ = equiv R M X m :=
  (rfl)

/-- The bracket of $`\mathfrak{gl}(M)` is the commutator of endomorphisms. -/
@[simp]
theorem equiv_lie (X Y : EndLie R M) :
    equiv R M ⁅X, Y⁆ = equiv R M X * equiv R M Y - equiv R M Y * equiv R M X := by
  rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

end EndLie

end TauCeti
