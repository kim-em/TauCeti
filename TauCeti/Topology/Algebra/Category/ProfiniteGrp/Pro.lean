/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import TauCeti.CategoryTheory.Pro.Basic
public import TauCeti.Topology.Algebra.Category.ProfiniteGrp.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Profinite groups as pro-groups

A profinite group $`H` is the limit of its finite quotients $`H / N`, over the open normal subgroups
$`N` of $`H`. Remembering the diagram of these quotients rather than its limit, $`H` defines a
pro-group {forward_lean}`ProfiniteGrp.toPro.obj H`, presented by the cofiltered diagram
$`N \mapsto H / N` of groups. A continuous homomorphism $`f : H \longrightarrow H'` induces the
pro-morphism whose stage at an open normal subgroup $`N` of $`H'` is the homomorphism induced by
$`f` on the quotients $`H / f^{-1}(N) \longrightarrow H' / N`. This is the functor
{forward}`ProfiniteGrp.toPro` to the pro-category of groups.

The basic construction is {forward}`ProfiniteGrp.toProConstMap`. A continuous homomorphism
$`\varphi` from $`H` to a finite group $`A` factors through a finite quotient,
$`\varphi = \operatorname{proj}(N) \gg g`, and the pro-morphism
$`\operatorname{toProConstMap}(\varphi)` from {forward_lean (ns := ProfiniteGrp)}`toPro.obj H` to
the constant pro-group $`A` is the class of $`g` at the stage $`N`. This does not depend on the
factorization, because the finite quotients of $`H` form a cofiltered limit, so continuous
homomorphisms from $`H` to $`A` are the filtered colimit of those from its finite quotients
({name}`ProfiniteGrp.isColimitMapCoconeOpYonedaObj`).

## Main definitions

* $`\operatorname{toProConstMap}(\varphi)`: the pro-morphism from
  {forward_lean (ns := ProfiniteGrp)}`toPro.obj H` to the constant pro-group of a finite group $`A`
  induced by a continuous homomorphism $`\varphi : H \longrightarrow A`.
* {forward_lean}`ProfiniteGrp.toProMap f`: the pro-morphism induced by a continuous homomorphism
  $`f`.
* {forward}`ProfiniteGrp.toPro`: the functor sending a profinite group to the pro-group of its
  finite quotients.

## Main results

* {forward}`ProfiniteGrp.toProConstMap_proj_comp`:
  $`\operatorname{toProConstMap}(\operatorname{proj}(N) \gg g)` is the class of $`g` at the stage
  $`N`.
* {forward}`ProfiniteGrp.toProMap_π`: the stages of {forward_lean (ns := ProfiniteGrp)}`toProMap f`.
* {forward}`ProfiniteGrp.toProMap_comp_toProConstMap`:
  $`\operatorname{toProMap}(f) \gg \operatorname{toProConstMap}(\varphi)` is
  $`\operatorname{toProConstMap}(f \gg \varphi)`.

## References

* A. Schmidt and J. Stix, _Anabelian geometry with étale homotopy types_, Ann. of Math. 184
  (2016), discussion before Corollary 2.5.
* M. Artin and B. Mazur, _Étale homotopy_, Lecture Notes in Math. 100, Appendix, §§1–2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti

universe u

namespace ProfiniteGrp

variable {H H' : ProfiniteGrp.{u}} {A B : ProfiniteGrp.{u}} [Finite A] [Finite B]

variable (H A) in
/-- The cocone, with vertex the pro-morphisms from the pro-group of finite quotients of {lean}`H` to
the constant pro-group {lean}`A`, whose leg at $`N` sends $`g : H / N \longrightarrow A` to its
class at the stage $`N`. -/
private def toProConstCocone : Cocone (H.diagram.op ⋙ yoneda.obj A) where
  pt := Pro.mk (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⟶
    Pro.const.obj ((forget₂ ProfiniteGrp GrpCat).obj A)
  ι :=
    { app N := TypeCat.ofHom fun g ↦
        Pro.π (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) N.unop ≫
          Pro.const.map ((forget₂ ProfiniteGrp GrpCat).map g)
      naturality N N' b := by
        ext g
        dsimp
        rw [Functor.map_comp, Functor.map_comp]
        exact Pro.π_naturality_assoc (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) b.unop _ }

/-- The pro-morphism from the pro-group of finite quotients of {lean}`H` to the constant pro-group
of a finite group {lean}`A` induced by a continuous homomorphism $`\varphi : H \longrightarrow A`:
if {forward_lean}`φ = proj N ≫ g`, it is the class of $`g` at the stage $`N`
({forward}`ProfiniteGrp.toProConstMap_proj_comp`). -/
def toProConstMap (φ : H ⟶ A) :
    Pro.mk (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⟶
      Pro.const.obj ((forget₂ ProfiniteGrp GrpCat).obj A) :=
  (isColimitMapCoconeOpYonedaObj.{u, u} H.isLimitCone A).desc (toProConstCocone H A) φ

/-- {lean}`toProConstMap (proj N ≫ g)` is the class of {lean}`g` at the stage {lean}`N`. -/
@[simp]
theorem toProConstMap_proj_comp {N : OpenNormalSubgroup H} (g : H.diagram.obj N ⟶ A) :
    toProConstMap (proj N ≫ g) =
      Pro.π (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) N ≫
        Pro.const.map ((forget₂ ProfiniteGrp GrpCat).map g) :=
  ConcreteCategory.congr_hom
    ((isColimitMapCoconeOpYonedaObj.{u, u} H.isLimitCone A).fac (toProConstCocone H A) (op N)) g

/-- The projection of the pro-group of finite quotients of {lean}`H` to its stage {lean}`N` is
induced by the projection $`H \longrightarrow H / N`. -/
@[simp]
theorem toProConstMap_proj (N : OpenNormalSubgroup H) :
    toProConstMap (proj N) = Pro.π (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) N := by
  simpa using toProConstMap_proj_comp (𝟙 (H.diagram.obj N))

/-- {name}`toProConstMap` is natural in the finite target. -/
theorem toProConstMap_comp (φ : H ⟶ A) (h : A ⟶ B) :
    toProConstMap (φ ≫ h) =
      toProConstMap φ ≫ Pro.const.map ((forget₂ ProfiniteGrp GrpCat).map h) := by
  obtain ⟨N, g, rfl⟩ := exists_proj_comp_eq φ
  simp [Category.assoc, ← Functor.map_comp]

/-- The pro-morphism between the pro-groups of finite quotients induced by a continuous homomorphism
$`f : H \longrightarrow H'`: its stage at an open normal subgroup $`N` of {lean}`H'` is the
homomorphism $`H / f^{-1}(N) \longrightarrow H' / N` induced by {lean}`f`, that is,
{forward_lean}`toProConstMap (f ≫ proj N)` ({forward}`ProfiniteGrp.toProMap_π`). -/
def toProMap (f : H ⟶ H') :
    Pro.mk (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⟶
      Pro.mk (H'.diagram ⋙ forget₂ ProfiniteGrp GrpCat) :=
  Pro.lift (F := H'.diagram ⋙ forget₂ ProfiniteGrp GrpCat)
    { pt := Pro.mk (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat)
      π :=
        { app N := toProConstMap (f ≫ proj N)
          naturality N N' b := by
            dsimp
            rw [Category.id_comp, ← toProConstMap_comp, Category.assoc]
            exact congrArg (fun g ↦ toProConstMap (f ≫ g)) (H'.cone.w b).symm } }

/-- The stage at {lean}`N` of the pro-morphism induced by a continuous homomorphism {lean}`f`. -/
@[reassoc (attr := simp)]
theorem toProMap_π (f : H ⟶ H') (N : OpenNormalSubgroup H') :
    toProMap f ≫ Pro.π (H'.diagram ⋙ forget₂ ProfiniteGrp GrpCat) N =
      toProConstMap (f ≫ proj N) :=
  Pro.lift_π _ N

/-- The pro-morphism induced by $`f : H \longrightarrow H'` sends {lean}`toProConstMap φ` to
{lean}`toProConstMap (f ≫ φ)`. -/
@[reassoc (attr := simp)]
theorem toProMap_comp_toProConstMap (f : H ⟶ H') (φ : H' ⟶ A) :
    toProMap f ≫ toProConstMap φ = toProConstMap (f ≫ φ) := by
  obtain ⟨N, g, rfl⟩ := exists_proj_comp_eq φ
  rw [toProConstMap_proj_comp, toProMap_π_assoc, ← toProConstMap_comp, Category.assoc]

/-- {name}`toProMap` preserves identities. -/
@[simp]
theorem toProMap_id (H : ProfiniteGrp.{u}) : toProMap (𝟙 H) = 𝟙 _ :=
  Pro.hom_ext fun N ↦ by simp

/-- {name}`toProMap` preserves composition. -/
@[simp, reassoc]
theorem toProMap_comp {H'' : ProfiniteGrp.{u}} (f : H ⟶ H') (g : H' ⟶ H'') :
    toProMap (f ≫ g) = toProMap f ≫ toProMap g :=
  Pro.hom_ext fun N ↦ by simp

/-- The functor sending a profinite group $`H` to the pro-group presented by its finite quotients
$`H / N`, over the open normal subgroups $`N` of $`H`, and a continuous homomorphism to the induced
pro-morphism {name}`ProfiniteGrp.toProMap`. It is reducible, so that {forward_lean}`toPro.obj H` is
the presented pro-object, to which the stage projections {name}`Pro.π` and the formula for
morphisms apply, and {forward_lean}`toPro.map f` is {forward_lean}`toProMap f`. The formula is
{name (scope := "TauCeti.CategoryTheory.Pro.Hom")}`Pro.homEquiv`
-/
abbrev toPro : ProfiniteGrp.{u} ⥤ Pro GrpCat.{u} where
  obj H := Pro.mk (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat)
  map := toProMap
  map_id := toProMap_id
  map_comp := toProMap_comp

end ProfiniteGrp
