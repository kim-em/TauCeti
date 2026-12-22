/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# A Lie subalgebra acts on an ideal by derivations

A Lie subalgebra $`H` of $`L` acts on a Lie ideal $`S` of $`L`, and on every $`L`-module, by
restricting the actions of $`L`. These actions are compatible: $`H` acts on every $`L`-module
through derivations of the action of $`S`, and in particular acts on $`S` by derivations. Mathlib
records the analogous towers
{lean}`∀ {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (I : LieIdeal R L) (M : Type) [AddCommGroup M] [LieRingModule L M], IsLieTower L I M`
and
{lean}`∀ {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (I : LieIdeal R L) (M : Type) [AddCommGroup M] [LieRingModule L M], IsLieTower I L M`
for an ideal $`I`, and
{lean}`∀ {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (L' : LieSubalgebra R L) (M : Type) [AddCommGroup M] [LieRingModule L M], IsLieTower L' L M`
for a Lie subalgebra $`L'`, but not this one.

## Main results

* {forward}`LieIdeal.instIsLieTower`: $`H` acts on an $`L`-module through derivations of the action
  of $`S`.
* {forward}`LieIdeal.instIsLieTowerSelf`: $`H` acts on $`S` by derivations.
-/

public section

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (S : LieIdeal R L) (H : LieSubalgebra R L)

/-- A Lie subalgebra {lean}`H` acts on an {lean}`L`-module through derivations of the action of an
ideal {lean}`S`, both actions being restricted from that of {lean}`L`. -/
instance instIsLieTower {M : Type*} [AddCommGroup M] [LieRingModule L M] : IsLieTower H S M where
  leibniz_lie y x m := leibniz_lie (y : L) (x : L) m

/-- A Lie subalgebra {lean}`H` acts on an ideal {lean}`S` by derivations. -/
instance instIsLieTowerSelf : IsLieTower H S S where
  leibniz_lie y x z := Subtype.ext (leibniz_lie (y : L) (x : L) (z : L))

end LieIdeal
