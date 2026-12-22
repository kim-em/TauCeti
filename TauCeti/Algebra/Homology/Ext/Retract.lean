/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Retract
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}` out of a retract

If $`X` is a retract of $`Y`, then $`\operatorname{Ext}^n(X, Z)` is a retract of
$`\operatorname{Ext}^n(Y, Z)`, so it vanishes whenever $`\operatorname{Ext}^n(Y, Z)` does
({forward}`CategoryTheory.Retract.subsingleton_ext`). This is the single-degree, single-target form
of the argument behind Mathlib's
{name (scope := "Mathlib.CategoryTheory.Abelian.Projective.Dimension")}`CategoryTheory.Retract.hasProjectiveDimensionLT`;
it applies, for instance, to direct summands of modules whose higher $`\operatorname{Ext}` into a
given module vanishes.
-/

public section

open CategoryTheory Abelian

universe w v u

namespace CategoryTheory.Retract

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}

/-- {name}`Ext` out of a retract {lean}`X` of {lean}`Y` vanishes in every degree in which
{name}`Ext` out of {lean}`Y` does, since $`\operatorname{Ext}^n(X, Z)` is a retract of
$`\operatorname{Ext}^n(Y, Z)`. -/
theorem subsingleton_ext (h : Retract X Y) (Z : C) (n : ℕ) [Subsingleton (Ext.{w} Y Z n)] :
    Subsingleton (Ext.{w} X Z n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← Ext.mk₀_id_comp x, ← h.retract, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero,
    Subsingleton.elim ((Ext.mk₀ h.r).comp x (zero_add n)) 0, Ext.comp_zero]

end CategoryTheory.Retract
