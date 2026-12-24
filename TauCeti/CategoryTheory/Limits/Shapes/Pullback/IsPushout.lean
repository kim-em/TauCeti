/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms out of a pushout square

If $`P` is a pushout of $`f : Z \longrightarrow X` and $`g : Z \longrightarrow Y` with inclusions
$`\operatorname{inl}` and $`\operatorname{inr}`, a morphism $`p : P \longrightarrow W` is determined
by its restrictions $`\operatorname{inl} \gg p` and $`\operatorname{inr} \gg p`. Read through the
canonical isomorphism $`P \cong \operatorname{pushout}(f, g)`, it is therefore the morphism
{name (full := CategoryTheory.Limits.pushout.desc)}`pushout.desc` glued from them
({forward}`CategoryTheory.IsPushout.eq_isoPushout_hom_comp_desc`). This lets a property of
{name (full := CategoryTheory.Limits.pushout.desc)}`pushout.desc` established once, for instance by
a gluing criterion, be transferred to any morphism out of $`P` with the right restrictions.
-/

public section

namespace CategoryTheory.IsPushout

open Limits

variable {C : Type*} [Category* C] {Z X Y P W : C} {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P}
  {inr : Y ⟶ P}

/-- *A morphism out of a pushout is glued from its restrictions*: if {lean}`inl ≫ p = a` and
{lean}`inr ≫ p = b`, then {lean}`p` is
{name (full := CategoryTheory.Limits.pushout.desc)}`pushout.desc` applied to {lean}`a` and {lean}`b`
read through the canonical isomorphism {lean}`P ≅ pushout f g`. -/
theorem eq_isoPushout_hom_comp_desc (h : IsPushout f g inl inr) [HasPushout f g] {p : P ⟶ W}
    {a : X ⟶ W} {b : Y ⟶ W} (ha : inl ≫ p = a) (hb : inr ≫ p = b) (w : f ≫ a = g ≫ b) :
    p = h.isoPushout.hom ≫ pushout.desc a b w := by
  apply h.hom_ext
  · rw [← Category.assoc, inl_isoPushout_hom, pushout.inl_desc, ha]
  · rw [← Category.assoc, inr_isoPushout_hom, pushout.inr_desc, hb]

end CategoryTheory.IsPushout
