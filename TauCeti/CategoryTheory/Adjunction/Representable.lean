/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Representable presheaves restricted along a left adjoint

Let $`L : C \to D` be left adjoint to $`R : D \to C`. If a presheaf $`F` on $`D` is represented by
$`Y : D`, then its restriction $`F \circ L^{\mathrm{op}}` to $`C` is represented by $`R(Y)`, through
the natural bijections
$`(X \longrightarrow R(Y)) \simeq (L(X) \longrightarrow Y) \simeq F(\operatorname{op}(L(X)))`.

For example, restricting a presheaf on schemes over $`S` along
{name (full := CategoryTheory.Over.map)}`Over.map`
$`g : \operatorname{Over}(S') \to \operatorname{Over}(S)` for a morphism $`g : S' \longrightarrow S`
is base change of functors of points, and its right adjoint
{name (scope := "Mathlib.CategoryTheory.Comma.Over.Pullback") (full := CategoryTheory.Over.pullback)}`Over.pullback`
$`g` sends a representing $`S`-scheme to the representing $`S'`-scheme. Mathlib's
{name}`CategoryTheory.Adjunction.representableBy` is the case of $`F = \operatorname{yoneda}(Y)`,
represented by $`Y`.

As a special case, if $`U_0` is a terminal object of $`C` and the restriction
$`F \circ \operatorname{Over.forget}(U_0)^{\mathrm{op}}` is represented by
{name (full := CategoryTheory.Over.mk)}`Over.mk` applied to
{name (full := CategoryTheory.Limits.IsTerminal.from)}`IsTerminal.from` $`X` for the terminality
proof hU₀, then $`F` itself is represented by $`X`
({forward}`CategoryTheory.Functor.RepresentableBy.ofOverIsTerminal`).

## Main declarations

* {forward}`CategoryTheory.Adjunction.representableByComp`: $`F \circ L^{\mathrm{op}}` is
  represented by $`R(Y)` when $`F` is represented by $`Y`.
* {forward}`CategoryTheory.Adjunction.compYonedaIso_hom_app_app_apply` and
  {forward}`CategoryTheory.Adjunction.compYonedaIso_inv_app_app_apply`: evaluation formulas for
  {name (full := CategoryTheory.Adjunction.compYonedaIso)}`Adjunction.compYonedaIso`.
* {forward}`CategoryTheory.Functor.RepresentableBy.ofOverIsTerminal`: $`F` is represented by $`X`
  when its restriction to $`\operatorname{Over}(U_0)` at a terminal object $`U_0` is represented by
  {name (full := CategoryTheory.Over.mk)}`Over.mk` applied to
  {name (full := CategoryTheory.Limits.IsTerminal.from)}`IsTerminal.from` $`X` for the terminality
  proof hU₀.
-/

public section

namespace CategoryTheory

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Adjunction

section RepresentableBy

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {F : Dᵒᵖ ⥤ Type w} {Y : D}

/-- If {lean}`L ⊣ R` and the presheaf {lean}`F` on {lean}`D` is represented by {lean}`Y`, then its
restriction {lean}`L.op ⋙ F` along {lean}`L` is represented by {lean}`R.obj Y`: a morphism
$`X \longrightarrow R(Y)` corresponds to its adjoint $`L(X) \longrightarrow Y`, hence to an element
of $`F(\operatorname{op}(L(X)))`. -/
def representableByComp (e : F.RepresentableBy Y) : (L.op ⋙ F).RepresentableBy (R.obj Y) where
  homEquiv := (adj.homEquiv _ _).symm.trans e.homEquiv
  homEquiv_comp f g := by simp [adj.homEquiv_naturality_left_symm, e.homEquiv_comp]

/-- The representation {name}`representableByComp` sends {lean}`φ : X ⟶ R.obj Y` to the element of
$`F(\operatorname{op}(L(X)))` corresponding to its adjoint {lean}`L.obj X ⟶ Y`. -/
@[simp]
lemma representableByComp_homEquiv_apply (e : F.RepresentableBy Y) {X : C} (φ : X ⟶ R.obj Y) :
    (adj.representableByComp e).homEquiv φ = e.homEquiv ((adj.homEquiv _ _).symm φ) :=
  (rfl)

end RepresentableBy

/-- Evaluating the forward component of {lean}`adj.compYonedaIso` at {lean}`X` and {lean}`W` applies
the inverse adjunction equivalence {lean}`(adj.homEquiv W.unop X).symm`. -/
@[simp]
lemma compYonedaIso_hom_app_app_apply {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₁} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : D) (W : Cᵒᵖ)
    (s : W.unop ⟶ R.obj X) :
    dsimp% ((adj.compYonedaIso.hom.app X).app W) s = (adj.homEquiv W.unop X).symm s := by
  simp only [compYonedaIso, NatIso.ofComponents_hom_app, Iso.symm_hom, Equiv.toIso_inv_hom_apply]

/-- Evaluating the inverse component of {lean}`adj.compYonedaIso` at {lean}`X` and {lean}`W` applies
the adjunction equivalence {lean}`adj.homEquiv W.unop X`. -/
@[simp]
lemma compYonedaIso_inv_app_app_apply {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₁} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : D) (W : Cᵒᵖ)
    (s : L.obj W.unop ⟶ X) :
    dsimp% ((adj.compYonedaIso.inv.app X).app W) s = adj.homEquiv W.unop X s := by
  simp only [compYonedaIso, NatIso.ofComponents_inv_app, Iso.symm_inv, Equiv.toIso_hom_hom_apply]

end Adjunction

namespace Functor.RepresentableBy

/-- If {lean}`U₀` is a terminal object of {lean}`C` and the restriction
{lean}`(Over.forget U₀).op ⋙ F` of a presheaf {lean}`F : Cᵒᵖ ⥤ Type w` to {lean}`Over U₀` is
represented by {lean}`Over.mk (hU₀.from X)`, then {lean}`F` is represented by {lean}`X`. -/
def ofOverIsTerminal {U₀ : C} (hU₀ : Limits.IsTerminal U₀) {F : Cᵒᵖ ⥤ Type w} {X : C}
    (e : ((Over.forget U₀).op ⋙ F).RepresentableBy (Over.mk (hU₀.from X))) :
    F.RepresentableBy X where
  homEquiv {Y} :=
    { toFun φ := e.homEquiv (X := Over.mk (hU₀.from Y)) (Over.homMk φ (hU₀.hom_ext _ _))
      invFun y := ((e.homEquiv (X := Over.mk (hU₀.from Y))).symm y).left
      left_inv φ := by simp
      right_inv y := by
        refine (congrArg (e.homEquiv (X := Over.mk (hU₀.from Y))) ?_).trans
          ((e.homEquiv (X := Over.mk (hU₀.from Y))).apply_symm_apply y)
        ext1
        exact Over.homMk_left _ _ }
  homEquiv_comp {Y' Y} f φ := by
    have hcomp :
        (Over.homMk (f ≫ φ) (hU₀.hom_ext _ _) : Over.mk (hU₀.from Y') ⟶ Over.mk (hU₀.from X)) =
          (Over.homMk f (hU₀.hom_ext _ _) : Over.mk (hU₀.from Y') ⟶ Over.mk (hU₀.from Y)) ≫
            (Over.homMk φ (hU₀.hom_ext _ _) : Over.mk (hU₀.from Y) ⟶ Over.mk (hU₀.from X)) := by
      ext1
      simp only [Over.comp_left, Over.homMk_left]
    exact (congrArg (e.homEquiv (X := Over.mk (hU₀.from Y'))) hcomp).trans (e.homEquiv_comp _ _)

/-- The representation {name}`ofOverIsTerminal` sends $`\varphi : Y \longrightarrow X` to the
section corresponding via {lean}`e` to the induced morphism
{lean}`Over.mk (hU₀.from Y) ⟶ Over.mk (hU₀.from X)` over {lean}`U₀`. -/
@[simp]
lemma ofOverIsTerminal_homEquiv_apply {U₀ : C} (hU₀ : Limits.IsTerminal U₀)
    {F : Cᵒᵖ ⥤ Type w} {X : C}
    (e : ((Over.forget U₀).op ⋙ F).RepresentableBy (Over.mk (hU₀.from X)))
    {Y : C} (φ : Y ⟶ X) :
    (ofOverIsTerminal hU₀ e).homEquiv φ =
      e.homEquiv (X := Over.mk (hU₀.from Y)) (Over.homMk φ (hU₀.hom_ext _ _)) :=
  (rfl)

end Functor.RepresentableBy

end CategoryTheory
