/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero objects and adjunctions

Let $`L \dashv R` be an adjunction. The identity of $`L(b)` corresponds to a morphism
$`b \longrightarrow R(L(b))`, and the identity of $`R(c)` corresponds to a morphism
$`L(R(c)) \longrightarrow c`. So $`L(b)` is zero as soon as $`R(L(b))` is zero, and $`R(c)` is zero
as soon as $`L(R(c))` is zero.

For two adjunctions, the same holds for the composites. In a recollement with
$`j_! \dashv j^* \dashv j_*` and $`i^* \dashv i_* \dashv i^!`, the relation $`j^* i_* = 0` gives
$`i^* j_! = 0` and $`i^! j_* = 0` in this way.

## Main results

* {forward}`CategoryTheory.Adjunction.isZero_left_obj`: $`L(b)` is zero if $`R(L(b))` is zero.
* {forward}`CategoryTheory.Adjunction.isZero_right_obj`: $`R(c)` is zero if $`L(R(c))` is zero.
* {forward}`CategoryTheory.Adjunction.isZero_comp_left_obj`: for $`F \dashv G` and $`L \dashv R`
  with $`G R = 0`, the composite $`L F` is zero.
* {forward}`CategoryTheory.Adjunction.isZero_comp_right_obj`: for $`G \dashv H` and $`R \dashv S`
  with $`G R = 0`, the composite $`S H` is zero.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {B C : Type*} [Category* B] [Category* C] {L : B ⥤ C} {R : C ⥤ B}

/-- For an adjunction {lean}`L ⊣ R`, the object $`L(b)` is zero if $`R(L(b))` is zero. -/
theorem isZero_left_obj [HasZeroMorphisms C] (adj : L ⊣ R) (b : B)
    (h : IsZero (R.obj (L.obj b))) : IsZero (L.obj b) :=
  (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv b (L.obj b)).injective (h.eq_of_tgt _ _))

/-- For an adjunction {lean}`L ⊣ R`, the object $`R(c)` is zero if $`L(R(c))` is zero. -/
theorem isZero_right_obj [HasZeroMorphisms B] (adj : L ⊣ R) (c : C)
    (h : IsZero (L.obj (R.obj c))) : IsZero (R.obj c) :=
  (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv (R.obj c) c).symm.injective (h.eq_of_src _ _))

variable {D U Z : Type*} [Category* D] [Category* U] [Category* Z] [HasZeroMorphisms Z]

/-- Let {lean}`F ⊣ G` and {lean}`L ⊣ R` with $`G(R(z))` zero for each $`z`. Then
{lean}`L.obj (F.obj u)` is zero for each {lean}`u`. In a recollement this is $`i^* j_! = 0`. -/
theorem isZero_comp_left_obj {F : U ⥤ D} {G : D ⥤ U} {L : D ⥤ Z} {R : Z ⥤ D} (adj₁ : F ⊣ G)
    (adj₂ : L ⊣ R) (hGR : ∀ z, IsZero (G.obj (R.obj z))) (u : U) : IsZero (L.obj (F.obj u)) :=
  (adj₁.comp adj₂).isZero_left_obj u (hGR _)

/-- Let {lean}`G ⊣ H` and {lean}`R ⊣ S` with $`G(R(z))` zero for each $`z`. Then
{lean}`S.obj (H.obj u)` is zero for each {lean}`u`. In a recollement this is $`i^! j_* = 0`. -/
theorem isZero_comp_right_obj {G : D ⥤ U} {H : U ⥤ D} {R : Z ⥤ D} {S : D ⥤ Z} (adj₁ : G ⊣ H)
    (adj₂ : R ⊣ S) (hGR : ∀ z, IsZero (G.obj (R.obj z))) (u : U) : IsZero (S.obj (H.obj u)) :=
  (adj₂.comp adj₁).isZero_right_obj u (hGR _)

end CategoryTheory.Adjunction
