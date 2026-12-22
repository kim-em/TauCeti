/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Category.Preorder
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}` restrictions along preorder functors

For a functor $`Q` from a preorder $`P` into an abelian category $`\mathcal{A}` with
$`\operatorname{Ext}` groups, this file records functoriality and equality reflection for
$`\operatorname{Ext}` precomposition along $`Q(\operatorname{homOfLE}(\_))`.

## Main results

* {forward}`CategoryTheory.Functor.mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp`: composition of
  $`\operatorname{Ext}` restrictions along $`Q(\operatorname{homOfLE}(\_))`.
* {forward}`CategoryTheory.Functor.eq_of_mk₀_map_homOfLE_comp_eq`: restriction along
  {name}`CategoryTheory.Functor.map` of $`Q` applied to {name}`CategoryTheory.homOfLE` of
  {name}`Eq.ge` of $`h` for $`h : X = Y` is injective on $`\operatorname{Ext}`.
-/

public section

open CategoryTheory Abelian

universe t u v uP

namespace CategoryTheory.Functor

variable {P : Type uP} [Preorder P] {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  [HasExt.{t} 𝒜] (Q : P ⥤ 𝒜)

/-- Composition of {name}`Ext` restrictions along {lean}`Q.map (homOfLE _)` for a functor from a
preorder. -/
theorem mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp {X Y Z : P} (h₁ : X ≤ Y) (h₂ : Y ≤ Z)
    {F : 𝒜} {n : ℕ} (z : Ext.{t} (Q.obj Z) F n) :
    (Ext.mk₀ (Q.map (homOfLE h₁))).comp ((Ext.mk₀ (Q.map (homOfLE h₂))).comp z (zero_add n))
      (zero_add n) = (Ext.mk₀ (Q.map (homOfLE (h₁.trans h₂)))).comp z (zero_add n) := by
  rw [Ext.mk₀_comp_mk₀_assoc, ← Q.map_comp, homOfLE_comp]

/-- If $`X = Y` in a preorder, restriction along {lean}`Q.map (homOfLE h.ge)` is injective on
{name}`Ext`. -/
theorem eq_of_mk₀_map_homOfLE_comp_eq {X Y : P} (h : X = Y) {F : 𝒜} {n : ℕ}
    {z z' : Ext.{t} (Q.obj X) F n}
    (hz : (Ext.mk₀ (Q.map (homOfLE h.ge))).comp z (zero_add n) =
      (Ext.mk₀ (Q.map (homOfLE h.ge))).comp z' (zero_add n)) : z = z' := by
  subst h
  simpa [homOfLE_refl] using hz

end CategoryTheory.Functor
