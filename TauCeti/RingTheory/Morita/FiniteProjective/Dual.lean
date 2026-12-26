/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Dual
public import TauCeti.RingTheory.Morita.FiniteProjective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of finitely generated projective modules over a ring and over
$`\operatorname{SingleObj}(A^{\mathrm{mop}})`

For a ring $`A`, left $`A`-modules are modules over the one-object category
$`\operatorname{SingleObj}(A^{\mathrm{mop}})` ({name}`TauCeti.moduleCatEquivModCat`), right
$`A`-modules are modules over its opposite ({name}`TauCeti.moduleCatMulOppositeEquivModCatOp`), and
the finitely generated projectives on both sides correspond
({name}`TauCeti.finiteProjectiveModulesEquivProj`). This file shows that these comparisons carry the
ring dual $`\operatorname{Hom}_A(P, A)` of a finitely generated projective left module $`P`, a right
$`A`-module, to the regular dual $`P^\vee = \operatorname{Hom}(P, \operatorname{Hom}(-, \ast))` of
the corresponding module over $`\operatorname{SingleObj}(A^{\mathrm{mop}})`
({name}`TauCeti.ModCat.projDualFunctor`), naturally in $`P`
({forward}`TauCeti.finiteProjectiveModulesEquivProjDualIso` and
{forward}`TauCeti.finiteProjectiveModulesEquivProjDualIso_hom_naturality`).

The comparison rests on the additive equivalence {name}`TauCeti.dualAddEquivHomYoneda` (from
{module}`TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj`) between linear forms $`P \to A` and
morphisms from the image of $`P` to the representable module $`\operatorname{Hom}(-, *)`, the image
of the regular module $`A`. It turns the right action of $`A^{mop}` on linear forms into
postcomposition on $`\operatorname{Hom}(-, *)` ({name}`TauCeti.dualAddEquivHomYoneda_smul`) and
precomposition of linear forms into precomposition of morphisms
({name}`TauCeti.dualAddEquivHomYoneda_comp`).

This comparison is used in {module -checked}`TauCeti.Algebra.Homology.BalancedTor.Transpose` to
identify the Auslander–Reiten transpose of a ring with
{name (scope := "TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Transpose")}`TauCeti.ModCat.transpose`
({name (scope := "TauCeti.Algebra.Homology.BalancedTor.Transpose")}`TauCeti.moduleCatMulOppositeEquivModCatOpTransposeIso`).

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), §3, p. 18, for rings as
  one-object preadditive categories.
* M. Auslander and M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), Chapter 2,
  §1, p. 48, for the dual $`\operatorname{Hom}_A(-, A)` of finitely generated projectives.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable (A : Type u) [Ring A]

open Opposite

/-- Linear forms on a finitely generated projective left {lean}`A`-module {lean}`P` are the value at
the object of {lean}`SingleObj Aᵐᵒᵖ` of the regular dual of the image of {lean}`P`. -/
private noncomputable def dualAddEquivProjDualValue
    (P : (finiteProjectiveModules A).FullSubcategory) :
    Module.Dual A P.obj ≃+ ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
      (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj.obj.obj
        (op (op (SingleObj.star Aᵐᵒᵖ))) :=
  (dualAddEquivHomYoneda A P.obj).trans <|
    (Linear.homCongr ℤ (eqToIso (finiteProjectiveModulesEquivProj_functor_obj_obj A P).symm)
      (Iso.refl _)).toAddEquiv.trans (ModCat.projDualValueEquiv _ _).symm

/-- The comparison {name}`dualAddEquivProjDualValue` precomposes the image of a linear form with the
identification of underlying modules, then passes to the dual. -/
private theorem dualAddEquivProjDualValue_apply
    (P : (finiteProjectiveModules A).FullSubcategory) (φ : Module.Dual A P.obj) :
    dualAddEquivProjDualValue A P φ = (ModCat.projDualValueEquiv _ _).symm
      (eqToHom (finiteProjectiveModulesEquivProj_functor_obj_obj A P) ≫
        dualAddEquivHomYoneda A P.obj φ) := by
  simp only [dualAddEquivProjDualValue, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, Linear.homCongr_apply, eqToIso.inv, Iso.refl_hom,
    Category.comp_id]

/-- The comparison {name}`dualAddEquivProjDualValue` intertwines the right action of $`b : A^{mop}`
on linear forms with the action of {lean}`b` on the dual. -/
private theorem dualAddEquivProjDualValue_smul
    (P : (finiteProjectiveModules A).FullSubcategory) (b : Aᵐᵒᵖ) (φ : Module.Dual A P.obj) :
    dualAddEquivProjDualValue A P (b • φ) =
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj.obj.map
          (Quiver.Hom.op (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) b))
          (dualAddEquivProjDualValue A P φ) := by
  rw [dualAddEquivProjDualValue_apply, dualAddEquivProjDualValue_apply,
    dualAddEquivHomYoneda_smul, ← Category.assoc, ModCat.projDualValueEquiv_symm_comp_yoneda_map]

/-- The comparison {name}`dualAddEquivProjDualValue` turns precomposition of linear forms with
{lean}`u` into the dual of the image of {lean}`u`. -/
private theorem dualAddEquivProjDualValue_comp
    {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) (φ : Module.Dual A Q.obj) :
    dualAddEquivProjDualValue A P (φ ∘ₗ u.hom.hom) =
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).map
        ((finiteProjectiveModulesEquivProj A).functor.map u).op).hom.hom.app _
          (dualAddEquivProjDualValue A Q φ) := by
  rw [dualAddEquivProjDualValue_apply, dualAddEquivProjDualValue_apply,
    ← ModCat.projDualValueEquiv_symm_comp, finiteProjectiveModulesEquivProj_functor_map_hom,
    dualAddEquivHomYoneda_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- For a finitely generated projective left {lean}`A`-module {lean}`P`, the right module
$`\operatorname{Hom}_A(P, A)` corresponds under {lean}`moduleCatMulOppositeEquivModCatOp A` to the
regular dual $`P^\vee` of the corresponding finitely generated projective module over
{lean}`SingleObj Aᵐᵒᵖ`. -/
noncomputable def finiteProjectiveModulesEquivProjDualIso
    (P : (finiteProjectiveModules A).FullSubcategory) :
    (moduleCatMulOppositeEquivModCatOp A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) ≅
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun _ ↦ (dualAddEquivProjDualValue A P).toAddCommGrpIso) (by
      intro X Y f
      -- `SingleObj Aᵐᵒᵖ` has the single object `star`, so `X` and `Y` are `op (op star)`
      -- definitionally.
      obtain rfl : X = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
      obtain rfl : Y = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
      obtain ⟨g, rfl⟩ : ∃ g, Quiver.Hom.op (Quiver.Hom.op g) = f := ⟨f.unop.unop, rfl⟩
      ext φ
      rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      -- Both components are `dualAddEquivProjDualValue A P` by construction.
      exact dualAddEquivProjDualValue_smul A P g φ))

/-- The comparison {name}`finiteProjectiveModulesEquivProjDualIso` is natural: precomposition with
$`u : P \longrightarrow Q` on linear forms corresponds to the regular dual of the image of
{lean}`u`. -/
theorem finiteProjectiveModulesEquivProjDualIso_hom_naturality
    {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) :
    (moduleCatMulOppositeEquivModCatOp A).functor.map
        (ModuleCat.ofHom (u.hom.hom.lcomp Aᵐᵒᵖ A)) ≫
        (finiteProjectiveModulesEquivProjDualIso A P).hom =
      (finiteProjectiveModulesEquivProjDualIso A Q).hom ≫
        ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).map
          ((finiteProjectiveModulesEquivProj A).functor.map u).op).hom := by
  ext X φ
  -- `SingleObj Aᵐᵒᵖ` has the single object `star`, so `X` is `op (op star)` definitionally.
  obtain rfl : X = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
  -- The components are `dualAddEquivProjDualValue`, and `lcomp` sends `φ` to `φ ∘ₗ u` by
  -- definition.
  exact dualAddEquivProjDualValue_comp A u φ

end TauCeti
