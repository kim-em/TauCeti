/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

set_option doc.verso true

/-!
# Ring homomorphisms are homomorphisms of
{name (full := FirstOrder.Language.ring)}`Language.ring`-structures

In rings whose {name (full := FirstOrder.Language.ring)}`Language.ring`-structure is the usual one
({name}`FirstOrder.Ring.CompatibleRing`), every ring homomorphism commutes with the interpretations
of the function symbols $`+`, $`*`, $`-`, $`0`, $`1`, and
{name (full := FirstOrder.Language.ring)}`Language.ring` has no relation symbols. So every
{name}`RingHomClass` is a {name}`FirstOrder.Language.StrongHomClass` for
{name (full := FirstOrder.Language.ring)}`Language.ring`. Mathlib's general lemmas about
homomorphisms of structures then apply to ring homomorphisms; for instance
{name}`FirstOrder.Language.HomClass.realize_term` says that a ring homomorphism commutes with the
realization of ring terms.

Mathlib's {name}`FirstOrder.Ring.languageEquivEquivRingEquiv` is the corresponding statement for
isomorphisms.
-/

public section

namespace FirstOrder.Ring

open FirstOrder FirstOrder.Language

variable {F R S : Type*} [NonAssocRing R] [NonAssocRing S] [CompatibleRing R] [CompatibleRing S]
  [FunLike F R S] [RingHomClass F R S]

/-- A ring homomorphism between rings with their usual {name}`Language.ring`-structures is a
homomorphism of {name}`Language.ring`-structures. -/
instance (priority := 100) strongHomClassOfRingHomClass : StrongHomClass Language.ring F R S where
  map_fun f {_} g x := by cases g <;> simp
  map_rel _ {_} r := isEmptyElim r

end FirstOrder.Ring
