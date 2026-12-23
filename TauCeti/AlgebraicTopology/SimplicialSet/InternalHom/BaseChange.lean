/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of relative functor complexes

Consider a pullback square of simplicial sets with sides $`t : E' \longrightarrow E`,
$`p' : E' \longrightarrow B'`, $`p : E \longrightarrow B` and $`b : B' \longrightarrow B`, and a map
$`f : K \longrightarrow B'`. A map $`K \otimes \Delta[n] \longrightarrow E'` over $`f` is the same
as a map $`K \otimes \Delta[n] \longrightarrow E` over $`f \gg b`, by the universal property of the
pullback. So postcomposition with $`t` is an isomorphism
$`\operatorname{Fun}_{B'}(K, E') \cong \operatorname{Fun}_B(K, E)` of relative functor complexes
({forward}`SSet.ihomOver.isoOfIsPullback`). For $`f` the identity of $`B'`, it identifies the
sections of $`p'` with the functors from $`B'` to $`E` over $`b`; this is how the algebras over an
$`\infty`-operad in a pulled-back symmetric monoidal quasicategory are compared with maps of
$`\infty`-operads.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

universe u

namespace SSet.ihomOver

variable {K E E' B B' : SSet.{u}} {t : E' ⟶ E} {p' : E' ⟶ B'} {p : E ⟶ B} {b : B' ⟶ B}
  {f : K ⟶ B'} {g : K ⟶ B}

/-- *Base change of relative functor complexes.* For a pullback square with sides
$`t : E' \longrightarrow E`, $`p' : E' \longrightarrow B'`, $`p : E \longrightarrow B` and
$`b : B' \longrightarrow B`, and maps $`f : K \longrightarrow B'` and $`g : K \longrightarrow B`
with $`f \gg b = g`, postcomposition with {lean}`t` is an isomorphism
$`\operatorname{Fun}_{B'}(K, E') \cong \operatorname{Fun}_B(K, E)` from the functors over {lean}`f`
to the functors over {lean}`g`. It is the fibre comparison {name}`SSet.fiber.isoOfIsPullback` of the
image of the square under {lean}`ihom K`, which preserves pullbacks. -/
noncomputable def isoOfIsPullback (sq : IsPullback t p' p b) (h : f ≫ b = g) :
    (ihomOver p' f : SSet) ≅ ihomOver p g :=
  Subcomplex.eqToIso (ihomOver_eq_fiber p' f) ≪≫
    fiber.isoOfIsPullback ((ihom K).map_isPullback sq) ((ihomObj₀Equiv K B').symm f) ≪≫
    Subcomplex.eqToIso (by
      rw [ihomOver_eq_fiber]
      exact congrArg _ ((Equiv.eq_symm_apply _).2 (by
        rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, h])))

/-- Base change is postcomposition with {lean}`t` on the ambient internal homs. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_hom_ι (sq : IsPullback t p' p b) (h : f ≫ b = g) :
    (isoOfIsPullback sq h).hom ≫ (ihomOver p g).ι = (ihomOver p' f).ι ≫ (ihom K).map t := by
  simp only [isoOfIsPullback, Iso.trans_hom, Subcomplex.eqToIso_hom, Category.assoc,
    Subcomplex.homOfLE_ι, fiber.isoOfIsPullback_hom_ι, Subcomplex.homOfLE_ι_assoc]

/-- On simplices, base change is postcomposition with {lean}`t` in the ambient internal homs. -/
@[simp]
lemma isoOfIsPullback_hom_app_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    {n : SimplexCategoryᵒᵖ} (v : (ihomOver p' f : SSet).obj n) :
    dsimp% ((isoOfIsPullback sq h).hom.app n v).val = ((ihom K).map t).app n v.val :=
  congrArg (fun φ ↦ φ.app n v) (isoOfIsPullback_hom_ι sq h)

/-- Under the universal property, base change postcomposes a family of functors over {lean}`f` with
{lean}`t`. -/
lemma homEquiv_comp_isoOfIsPullback_hom_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    {Z : SSet.{u}} (φ : Z ⟶ ihomOver p' f) :
    (homEquiv (φ ≫ (isoOfIsPullback sq h).hom)).val = (homEquiv φ).val ≫ t := by
  rw [homEquiv_apply_coe, homEquiv_apply_coe, Category.assoc, isoOfIsPullback_hom_ι,
    ← Category.assoc, uncurry_natural_right]

/-- Under the universal property, the inverse of base change is the lift to the pullback of a
family of functors over {lean}`g` and the projection to {lean}`K` followed by {lean}`f`. -/
lemma homEquiv_comp_isoOfIsPullback_inv_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    {Z : SSet.{u}} (φ : Z ⟶ ihomOver p g) :
    (homEquiv (φ ≫ (isoOfIsPullback sq h).inv)).val =
      sq.lift (homEquiv φ).val (fst K Z ≫ f)
        (by rw [(homEquiv φ).property, Category.assoc, h]) := by
  refine sq.hom_ext ?_ ?_
  · rw [sq.lift_fst, ← homEquiv_comp_isoOfIsPullback_hom_coe sq h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · rw [sq.lift_snd, (homEquiv _).property]

/-- On vertices, base change postcomposes a functor over {lean}`f` with {lean}`t`. -/
lemma obj₀Equiv_isoOfIsPullback_hom_app_coe (sq : IsPullback t p' p b) (h : f ≫ b = g)
    (v : (ihomOver p' f : SSet) _⦋0⦌) :
    (obj₀Equiv ((isoOfIsPullback sq h).hom.app _ v)).val = (obj₀Equiv v).val ≫ t := by
  simp

/-- On vertices, the inverse of base change sends a functor over {lean}`g` to its unique lift to
{lean}`E'` over {lean}`f`. -/
lemma obj₀Equiv_isoOfIsPullback_inv_app_coe_comp (sq : IsPullback t p' p b) (h : f ≫ b = g)
    (v : (ihomOver p g : SSet) _⦋0⦌) :
    (obj₀Equiv ((isoOfIsPullback sq h).inv.app _ v)).val ≫ t = (obj₀Equiv v).val := by
  rw [← obj₀Equiv_isoOfIsPullback_hom_app_coe sq h, Iso.inv_hom_id_app_apply]

end SSet.ihomOver
