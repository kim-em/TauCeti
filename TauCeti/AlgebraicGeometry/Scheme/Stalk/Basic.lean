/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Germs of pulled-back sections and stalk algebras over a specified image

For a morphism of schemes $`f : X \longrightarrow Y`, opens $`U` of $`Y` and $`V \le f^{-1}(U)` of
$`X`, and a point $`x \in V`, the square
{forward (full := AlgebraicGeometry.Scheme.Hom.appLE_germ)}`appLE_germ` moves the germ at $`x` past
the pulled-back sections {name}`AlgebraicGeometry.Scheme.Hom.appLE` of $`f` at $`U`, $`V` and $`e`
through the stalk map at $`x`. It is a simp lemma, after which {tactic}`simp` continues with
Mathlib's {name (full := AlgebraicGeometry.Scheme.Hom.germ_stalkMap)}`germ_stalkMap`;
{forward (full := AlgebraicGeometry.Scheme.Hom.appLE_germ_of_apply_eq)}`appLE_germ_of_apply_eq` is
its version at a point $`y` specified to equal $`f(x)`.

For such a point $`y`,
{forward (full := AlgebraicGeometry.Scheme.Hom.stalkAlgebraOfApplyEq)}`stalkAlgebraOfApplyEq` makes
$`\mathcal{O}_{X,x}` an algebra over $`\mathcal{O}_{Y,y}` through the specialization map of stalks
and the stalk map of $`f`. It is characterised by
{forward (full := AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebraOfApplyEq)}`algebraMap_stalkAlgebraOfApplyEq`,
its compatibility with germs
{forward (full := AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebraOfApplyEq_comp_germ)}`algebraMap_stalkAlgebraOfApplyEq_comp_germ`,
and its value
{forward (full := AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebraOfApplyEq_rfl)}`algebraMap_stalkAlgebraOfApplyEq_rfl`
at $`y = f(x)`; its algebra map is local by
{forward (full := AlgebraicGeometry.Scheme.Hom.isLocalHom_algebraMap_stalkAlgebraOfApplyEq)}`isLocalHom_algebraMap_stalkAlgebraOfApplyEq`.
Stating these over a specified $`y` avoids transporting along an equation of points when the image
is only known propositionally, as for points of a fibre.

These declarations are adapted from the [lookahead
formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/678c1bad7a8c53d6cffb49946b9fefc73d4c0435).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- Pullback to a smaller open commutes with taking germs at a point over a specified image. -/
@[reassoc]
theorem appLE_germ_of_apply_eq (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) {x : X} {y : Y} (h : f x = y) (hx : x ∈ V) (hy : y ∈ U) :
    f.appLE U V e ≫ X.presheaf.germ V x hx =
      Y.presheaf.germ U y hy ≫ Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫
        f.stalkMap x := by
  subst y
  simp only [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.app_eq_appLE,
    ← X.presheaf.germ_res (homOfLE e) x hx, Scheme.Hom.appLE_map_assoc]

/-- Pullback to a smaller open commutes with taking germs at a point, through the stalk map at that
point. The membership {lean}`f x ∈ U` is stated through {name}`mem_preimage`, so that {tactic}`simp`
continues with Mathlib's {name}`germ_stalkMap`. -/
@[reassoc (attr := simp)]
theorem appLE_germ (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) {x : X}
    (hx : x ∈ V) :
    f.appLE U V e ≫ X.presheaf.germ V x hx =
      Y.presheaf.germ U (f x) (f.mem_preimage.mp (e hx)) ≫ f.stalkMap x := by
  have := f.appLE_germ_of_apply_eq U V e rfl hx (f.mem_preimage.mp (e hx))
  rwa [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at this

/-- The local ring $`\mathcal{O}_{Y,y}` maps to the local ring $`\mathcal{O}_{X,x}` of a point over
{lean}`y`, through the stalk map of {lean}`f` at {lean}`x`. -/
@[instance_reducible]
noncomputable def stalkAlgebraOfApplyEq (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    Algebra (Y.presheaf.stalk y) (X.presheaf.stalk x) :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom.toAlgebra

/-- The algebra map of {name}`stalkAlgebraOfApplyEq` is the specialization map of stalks followed by
the stalk map of {lean}`f`. -/
@[simp]
theorem algebraMap_stalkAlgebraOfApplyEq (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    algebraMap (Y.presheaf.stalk y) (X.presheaf.stalk x) =
      (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom := by
  -- The definition is unexposed; its body is `RingHom.toAlgebra` of this ring hom.
  unfold stalkAlgebraOfApplyEq
  rfl

/-- The algebra map on stalks at equal image points commutes with germs of pulled-back sections. -/
theorem algebraMap_stalkAlgebraOfApplyEq_comp_germ (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    {x : X} {y : Y} (h : f x = y) (hx : x ∈ V) (hy : y ∈ U) :
    letI := f.stalkAlgebraOfApplyEq h
    (algebraMap (Y.presheaf.stalk y) (X.presheaf.stalk x)).comp
        (Y.presheaf.germ U y hy).hom =
      (X.presheaf.germ V x hx).hom.comp (f.appLE U V e).hom := by
  let _ := f.stalkAlgebraOfApplyEq h
  rw [f.algebraMap_stalkAlgebraOfApplyEq h]
  exact (congrArg CommRingCat.Hom.hom (f.appLE_germ_of_apply_eq U V e h hx hy)).symm

/-- Over the image point itself, the algebra map of {name}`stalkAlgebraOfApplyEq` is the stalk map
of {lean}`f`. -/
theorem algebraMap_stalkAlgebraOfApplyEq_rfl (f : X ⟶ Y) (x : X) :
    letI := f.stalkAlgebraOfApplyEq (rfl : f x = f x)
    algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) = (f.stalkMap x).hom := by
  simp [algebraMap_stalkAlgebraOfApplyEq]

/-- The algebra map of {name}`stalkAlgebraOfApplyEq` is a local homomorphism, so it induces a map of
residue fields. -/
theorem isLocalHom_algebraMap_stalkAlgebraOfApplyEq (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    IsLocalHom (algebraMap (Y.presheaf.stalk y) (X.presheaf.stalk x)) := by
  subst h
  rw [algebraMap_stalkAlgebraOfApplyEq_rfl]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
