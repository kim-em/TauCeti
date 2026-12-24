/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps factoring through a lift into a pullback

If a map $`r : W \longrightarrow \operatorname{pullback}(f_1, f_2)` has components $`u` and $`v`,
and a map $`l : P \longrightarrow W` satisfies $`l \gg r` equals
{name (full := CategoryTheory.Limits.pullback.lift)}`pullback.lift` applied to $`b_1`, $`b_2` and
the compatibility proof $`hb`, then $`l \gg u = b_1` and $`l \gg v = b_2`
({forward}`CategoryTheory.Limits.comp_eq_of_comp_eq_pullback_lift`). This extracts both components
of a lifting problem into a pullback in one step.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C]

/-- A map {lean}`l` whose composite with a map {lean}`r` into a pullback is
{lean}`pullback.lift b₁ b₂ hb` has composites {lean}`b₁` and {lean}`b₂` with the components
{lean}`u` and {lean}`v` of {lean}`r`. -/
theorem comp_eq_of_comp_eq_pullback_lift {P W Y₁ Y₂ Z : C} {f₁ : Y₁ ⟶ Z} {f₂ : Y₂ ⟶ Z}
    [HasPullback f₁ f₂] {r : W ⟶ pullback f₁ f₂} {u : W ⟶ Y₁} {v : W ⟶ Y₂}
    (hu : r ≫ pullback.fst _ _ = u) (hv : r ≫ pullback.snd _ _ = v) {l : P ⟶ W} {b₁ : P ⟶ Y₁}
    {b₂ : P ⟶ Y₂} {hb : b₁ ≫ f₁ = b₂ ≫ f₂} (h : l ≫ r = pullback.lift b₁ b₂ hb) :
    l ≫ u = b₁ ∧ l ≫ v = b₂ :=
  ⟨by rw [← hu, ← Category.assoc, h, pullback.lift_fst],
    by rw [← hv, ← Category.assoc, h, pullback.lift_snd]⟩

end CategoryTheory.Limits
