/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Hom

set_option doc.verso true

/-!
# Group-like elements as coalgebra maps out of the base ring

A group-like element $`a` of an $`R`-coalgebra $`A` is the image of $`1` under the coalgebra map
$`R \to A`, $`r \mapsto r \cdot a`. Such a map is determined by its value at $`1`
({name}`CoalgHom.ext_of_ring`). This supplies, for instance, the unit map of a bialgebra whose unit
is only known to be group-like.
-/

public section

namespace IsGroupLikeElem

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A] {a : A}

/-- The coalgebra map $`R \to A`, $`r \mapsto r \cdot a`, attached to a group-like element
{lean}`a`. -/
noncomputable def toCoalgHom (ha : IsGroupLikeElem R a) : R →ₗc[R] A where
  toLinearMap := LinearMap.toSpanSingleton R A a
  counit_comp := by ext; simp [ha.counit_eq_one]
  map_comp_comul := by ext; simp [ha.comul_eq_tmul_self]

/-- The coalgebra map attached to a group-like element {lean}`a` sends {lean}`r` to $`r \cdot a`. -/
@[simp]
theorem toCoalgHom_apply (ha : IsGroupLikeElem R a) (r : R) : ha.toCoalgHom r = r • a :=
  (rfl)

end IsGroupLikeElem
