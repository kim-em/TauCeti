/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Limits
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sheaf of algebras of locally constant functions

For a commutative ring $`R` and a topological space $`X`, the locally constant $`R`-valued functions
form a sheaf of $`R`-algebras on $`X` ({forward}`TopCat.locallyConstantAlgCatPresheaf` of $`X` and
$`R`), the constant sheaf $`R_X` regarded as a sheaf of $`R`-algebras. Its algebra of sections over
an open $`U` is {name}`LocallyConstant` functions from $`U` to $`R`. It is the coefficient sheaf of
the Čech cohomology with constant coefficients $`R`, and the algebra structure on sections is what
the cup product of Čech cochains multiplies
({name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Basic")}`TauCeti.CategoryTheory.cechCup`).

A continuous map $`f : X \longrightarrow Y` pulls locally constant functions back: composing with
$`f` gives a morphism from $`R_Y` to the pushforward of $`R_X` along $`f`
({forward}`TopCat.Hom.locallyConstantAlgCatComap` of $`f` and $`R`). This is the coefficient map of
the pullback of Čech cohomology with constant coefficients along $`f`.

## Main definitions

* {forward}`TopCat.locallyConstantAlgCatPresheaf` of $`X` and $`R`: the presheaf of $`R`-algebras of
  locally constant $`R`-valued functions on $`X`.
* {forward}`TopCat.Hom.locallyConstantAlgCatComap` of $`f` and $`R`: the morphism
  $`R_Y \longrightarrow f_* R_X` composing locally constant functions with $`f`.

## Main results

* {forward}`TopCat.isSheaf_locallyConstantAlgCatPresheaf`: locally constant functions glue.
* {forward}`TopCat.locallyConstantAlgCatPresheaf_comp_forget₂`: forgetting the algebra structure
  gives the presheaf of rings {name}`TopCat.locallyConstantRingCatPresheaf` of $`X` and $`R`.
* {forward}`TopCat.Hom.locallyConstantAlgCatComap_id`,
  {forward}`TopCat.Hom.locallyConstantAlgCatComap_comp`: composing with continuous maps is
  functorial.
-/

public section

open CategoryTheory TopologicalSpace

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

/-- The presheaf of {lean}`R`-algebras of locally constant {lean}`R`-valued functions on {lean}`X`.
-/
@[expose] def locallyConstantAlgCatPresheaf : X.Presheaf (AlgCat.{u} R) where
  obj U := AlgCat.of R (LocallyConstant U.unop R)
  map i := AlgCat.ofHom
    (LocallyConstant.comapₐ R ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)

@[simp]
theorem locallyConstantAlgCatPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantAlgCatPresheaf X R).obj U = AlgCat.of R (LocallyConstant U.unop R) :=
  (rfl)

variable {X R}

@[simp]
theorem locallyConstantAlgCatPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop R) :
    (locallyConstantAlgCatPresheaf X R).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ := (rfl)

variable (X R)

/-- Forgetting the algebra structure, the presheaf of {lean}`R`-algebras of locally constant
functions is the presheaf of rings of locally constant functions. -/
theorem locallyConstantAlgCatPresheaf_comp_forget₂ :
    locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) RingCat.{u} =
      locallyConstantRingCatPresheaf X R :=
  (rfl)

/-- Locally constant functions glue: the presheaf of {lean}`R`-algebras of locally constant
{lean}`R`-valued functions is a sheaf. -/
theorem isSheaf_locallyConstantAlgCatPresheaf : (locallyConstantAlgCatPresheaf X R).IsSheaf :=
  (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ (AlgCat.{u} R) RingCat.{u})).mpr
    ((locallyConstantAlgCatPresheaf_comp_forget₂ X R).symm ▸
      isSheaf_locallyConstantRingCatPresheaf X R)

variable {X} {Y : TopCat.{u}} (f : X ⟶ Y)

/-- Composition with a continuous map $`f : X \longrightarrow Y`, as the morphism from the presheaf
of {lean}`R`-algebras of locally constant functions on {lean}`Y` to the pushforward along {lean}`f`
of the presheaf of {lean}`R`-algebras of locally constant functions on {lean}`X`: a locally constant
function $`g` on an open $`U \subseteq Y` goes to $`g \circ f` on $`f^{-1}(U)`. -/
def Hom.locallyConstantAlgCatComap :
    locallyConstantAlgCatPresheaf Y R ⟶
      (Presheaf.pushforward (AlgCat.{u} R) f).obj (locallyConstantAlgCatPresheaf X R) where
  app U := AlgCat.ofHom (LocallyConstant.comapₐ R (f.hom.restrictPreimage U.unop))
  naturality _ _ _ := rfl

/-- The component of {lean}`f.locallyConstantAlgCatComap R` at {lean}`U` composes with the
restriction of {lean}`f` to $`f^{-1}(U) \longrightarrow U`. -/
theorem Hom.locallyConstantAlgCatComap_app_apply (U : (Opens Y)ᵒᵖ)
    (g : LocallyConstant U.unop R) :
    (f.locallyConstantAlgCatComap R).app U g = g.comap (f.hom.restrictPreimage U.unop) :=
  (rfl)

/-- Composing with the identity is the canonical identification $`\mathbb{1}_* R_X \cong R_X`. -/
theorem Hom.locallyConstantAlgCatComap_id :
    Hom.locallyConstantAlgCatComap R (𝟙 X) =
      (Presheaf.Pushforward.id (locallyConstantAlgCatPresheaf X R)).inv := by
  ext U g
  rfl

/-- Composing with $`f \gg g` is composing with {lean}`g` and then with {lean}`f`:
$`R_Z \longrightarrow g_* R_Y \longrightarrow g_* f_* R_X \cong (f \gg g)_* R_X`. -/
theorem Hom.locallyConstantAlgCatComap_comp {Z : TopCat.{u}} (g : Y ⟶ Z) :
    Hom.locallyConstantAlgCatComap R (f ≫ g) =
      g.locallyConstantAlgCatComap R ≫
        (Presheaf.pushforward (AlgCat.{u} R) g).map (f.locallyConstantAlgCatComap R) ≫
          (Presheaf.Pushforward.comp f g (locallyConstantAlgCatPresheaf X R)).inv := by
  ext U h
  rfl

end TopCat
