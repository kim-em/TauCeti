/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
import scripts.DocRoles

set_option doc.verso true

/-!
# Cones along initial functors

For an initial functor $`F : C \rightsquigarrow D`, Mathlib's
{name}`CategoryTheory.Functor.Initial.conesEquiv` identifies the category of cones over
$`G : D \rightsquigarrow E` with the category of cones over $`F \ggg G`, and both of its unit and
counit are the identity on cone points. This file records the resulting bijection between natural
transformations $`\operatorname{const}(X) \longrightarrow G` and
$`\operatorname{const}(X) \longrightarrow F \ggg G` for a fixed apex $`X`, given by whiskering along
$`F`. It is the form in which initiality is used to compare constant presheaves on two sites.

{forward}`CategoryTheory.Limits.IsLimit.whiskerOfCofinal` combines Mathlib's
{name}`Monotone.final_functor_iff` with
{name (full := CategoryTheory.Functor.Initial.isLimitWhiskerEquiv)}`Functor.Initial.isLimitWhiskerEquiv`:
a limit cone over an inverse system remains a limit after restriction along a cofinal monotone map
from a directed preorder.
-/

public section

namespace CategoryTheory.Functor.Initial

open Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]
  (F : C ⥤ D) [F.Initial] (G : D ⥤ E) (X : E)

/-- For an initial functor {lean}`F : C ⥤ D`, whiskering along {lean}`F` identifies cones with apex
{lean}`X` over {lean}`G : D ⥤ E` with cones with apex {lean}`X` over {lean}`F ⋙ G`; the inverse is
{name}`Initial.extendCone`. -/
noncomputable def constHomEquiv :
    ((Functor.const D).obj X ⟶ G) ≃ ((Functor.const C).obj X ⟶ F ⋙ G) where
  toFun π := Functor.whiskerLeft F π
  invFun π := (extendCone.obj (Cone.mk X π)).π
  left_inv π := by
    ext Y
    exact (π.naturality (homToLift F Y)).symm.trans (Category.id_comp _)
  right_inv π := by
    ext Y
    exact limit_cone_comp_aux (Cone.mk X π) Y

@[simp]
lemma constHomEquiv_apply (π : (Functor.const D).obj X ⟶ G) :
    constHomEquiv F G X π = Functor.whiskerLeft F π := (rfl)

end CategoryTheory.Functor.Initial

namespace CategoryTheory.Limits.IsLimit

/-- Restriction along a cofinal monotone map from a directed preorder preserves a limit
cone over an inverse system. -/
noncomputable def whiskerOfCofinal {J K C : Type*} [Preorder J] [Preorder K]
    [IsDirectedOrder J] [Category* C] {F : Kᵒᵖ ⥤ C} {c : Cone F} (hc : IsLimit c)
    (φ : J →o K) (hφ : ∀ k, ∃ j, k ≤ φ j) : IsLimit (c.whisker φ.monotone.functor.op) := by
  letI : φ.monotone.functor.Final := φ.monotone.final_functor_iff.mpr hφ
  exact (Functor.Initial.isLimitWhiskerEquiv φ.monotone.functor.op c).symm hc

end CategoryTheory.Limits.IsLimit
