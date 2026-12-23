/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ExteriorPower
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of duals of vector bundles on an affine scheme

For a finite locally free sheaf $`E` on $`\operatorname{Spec} R`, the $`n`-th exterior power of the
dual is the dual of the $`n`-th exterior power: $`\bigwedge^n (E^\vee) \cong (\bigwedge^n E)^\vee`.
When $`E` has constant rank $`r`, the case $`n = r` is $`\det (E^\vee) \cong (\det E)^\vee`.

The sheaf $`E` is $`\widetilde{M}` for the finite projective module
$`M = \Gamma(\operatorname{Spec} R, E)`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquiv)}`FiniteLocallyFreeSheaf.finiteProjectiveEquiv`),
and the isomorphism is assembled from the module isomorphism
$`\bigwedge^n (M^*) \simeq (\bigwedge^n M)^*` ({name}`exteriorPower.pairingDualEquiv`) and the
compatibility of $`M \mapsto \widetilde{M}` with exterior powers
({name}`TauCeti.AlgebraicGeometry.tildeExteriorPowerIso`) and with duals
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso)}`FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso`).

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfFiniteProjective)}`FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfFiniteProjective`:
  $`\bigwedge^n (\widetilde{M}^\vee) \cong (\bigwedge^n \widetilde{M})^\vee` for a finite projective
  $`R`-module $`M`;
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfSpec)}`FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfSpec`:
  $`\bigwedge^n (E^\vee) \cong (\bigwedge^n E)^\vee` for every finite locally free sheaf $`E` on
  $`\operatorname{Spec} R`.
* {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerFiniteProjectiveEquivDualIso_hom_hom)}`FiniteLocallyFreeSheaf.exteriorPowerFiniteProjectiveEquivDualIso_hom_hom`:
  the sheaf comparison underlying both is the sheafified pairing {name}`exteriorPower.pairingDual`;
  the lemmas
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfFiniteProjective_def)}`FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfFiniteProjective_def`
  and
  {forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfSpec_def)}`FiniteLocallyFreeSheaf.exteriorPowerDualIsoOfSpec_def`
  express the two isomorphisms through it.

## References

* N. Bourbaki, _Algebra I_, Chapter III, §11 (duality in the exterior algebra).
* R. Hartshorne, _Algebraic Geometry_, Proposition II.5.2 and Exercise II.5.16.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {R : CommRingCat.{u}}

/-- The sheaf associated with $`\bigwedge^n M` is the {lean}`n`-th exterior power of the sheaf
associated with a module {lean}`M`, as finite locally free sheaves. -/
def finiteProjectiveEquivExteriorPowerIso
    (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (finiteProjectiveEquiv R).functor.obj (FiniteProjectiveModules.exteriorPower M n) ≅
      (exteriorPower (Spec R) n).obj ((finiteProjectiveEquiv R).functor.obj M) :=
  ObjectProperty.isoMk _ (tildeExteriorPowerIso n M.obj ≪≫
    eqToIso (exteriorPower_obj_obj (X := Spec R) n ((finiteProjectiveEquiv R).functor.obj M)).symm)

/-- The sheaf version of $`\bigwedge^n (M^*) \simeq (\bigwedge^n M)^*`: the {lean}`n`-th exterior
power of the sheaf associated with $`M^*` is the sheaf associated with $`(\bigwedge^n M)^*`. -/
def exteriorPowerFiniteProjectiveEquivDualIso
    (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (exteriorPower (Spec R) n).obj
        ((finiteProjectiveEquiv R).functor.obj (FiniteProjectiveModules.dual R M)) ≅
      (finiteProjectiveEquiv R).functor.obj
        (FiniteProjectiveModules.dual R (FiniteProjectiveModules.exteriorPower M n)) :=
  ObjectProperty.isoMk _ (eqToIso (exteriorPower_obj_obj (X := Spec R) n
      ((finiteProjectiveEquiv R).functor.obj (FiniteProjectiveModules.dual R M))) ≪≫
    (tildeExteriorPowerIso n (ModuleCat.of R (Module.Dual R M.obj))).symm ≪≫
    (tilde.functor R).mapIso (exteriorPower.pairingDualEquiv R M.obj n).toModuleIso)

/-- The comparison {name}`finiteProjectiveEquivExteriorPowerIso` is {name}`tildeExteriorPowerIso`.
-/
@[simp]
theorem finiteProjectiveEquivExteriorPowerIso_hom_hom
    (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (finiteProjectiveEquivExteriorPowerIso M n).hom.hom =
      (tildeExteriorPowerIso n M.obj).hom ≫
        eqToHom (exteriorPower_obj_obj (X := Spec R) n
          ((finiteProjectiveEquiv R).functor.obj M)).symm :=
  (rfl)

/-- The inverse of the comparison {name}`finiteProjectiveEquivExteriorPowerIso` is the inverse of
{name}`tildeExteriorPowerIso`. -/
@[simp]
theorem finiteProjectiveEquivExteriorPowerIso_inv_hom
    (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (finiteProjectiveEquivExteriorPowerIso M n).inv.hom =
      eqToHom (exteriorPower_obj_obj (X := Spec R) n ((finiteProjectiveEquiv R).functor.obj M)) ≫
        (tildeExteriorPowerIso n M.obj).inv :=
  (rfl)

/-- The sheaf comparison {name}`exteriorPowerFiniteProjectiveEquivDualIso` is the sheafified pairing
{name}`exteriorPower.pairingDual`. -/
@[simp]
theorem exteriorPowerFiniteProjectiveEquivDualIso_hom_hom
    (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (exteriorPowerFiniteProjectiveEquivDualIso M n).hom.hom =
      eqToHom (exteriorPower_obj_obj (X := Spec R) n
          ((finiteProjectiveEquiv R).functor.obj (FiniteProjectiveModules.dual R M))) ≫
        (tildeExteriorPowerIso n (ModuleCat.of R (Module.Dual R M.obj))).inv ≫
        (tilde.functor R).map (ModuleCat.ofHom (exteriorPower.pairingDual R M.obj n)) := by
  have h : ModuleCat.ofHom (exteriorPower.pairingDual R M.obj n) =
      (exteriorPower.pairingDualEquiv R M.obj n).toModuleIso.hom :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      congrFun (exteriorPower.coe_pairingDualEquiv (R := R) (M := M.obj) n).symm x)
  rw [h]
  rfl

/-- *Exterior powers of the dual on {lean}`Spec R`, for an associated sheaf.* For a finite
projective {lean}`R`-module {lean}`M`, the {lean}`n`-th exterior power of the dual of
$`\widetilde{M}` is the dual of $`\bigwedge^n \widetilde{M}`. It is the sheaf version of
$`\bigwedge^n (M^*) \simeq (\bigwedge^n M)^*` ({name}`exteriorPower.pairingDualEquiv`), transported
through the compatibility of $`M \mapsto \widetilde{M}` with exterior powers and duals. -/
def exteriorPowerDualIsoOfFiniteProjective (M : (finiteProjectiveModules R).FullSubcategory)
    (n : ℕ) :
    (exteriorPower (Spec R) n).obj (dual ((finiteProjectiveEquiv R).functor.obj M)) ≅
      dual ((exteriorPower (Spec R) n).obj ((finiteProjectiveEquiv R).functor.obj M)) :=
  (exteriorPower (Spec R) n).mapIso (finiteProjectiveEquivDualIso R M).symm ≪≫
    exteriorPowerFiniteProjectiveEquivDualIso M n ≪≫
    finiteProjectiveEquivDualIso R (FiniteProjectiveModules.exteriorPower M n) ≪≫
    dualIsoOfIso (finiteProjectiveEquivExteriorPowerIso M n).symm

/-- {name}`exteriorPowerDualIsoOfFiniteProjective` is the sheafified pairing
{name}`exteriorPowerFiniteProjectiveEquivDualIso`, composed with the comparisons of
$`M \mapsto \widetilde{M}` with duals ({name}`finiteProjectiveEquivDualIso`) and exterior powers
({name}`finiteProjectiveEquivExteriorPowerIso`). -/
theorem exteriorPowerDualIsoOfFiniteProjective_def
    (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    exteriorPowerDualIsoOfFiniteProjective M n =
      (exteriorPower (Spec R) n).mapIso (finiteProjectiveEquivDualIso R M).symm ≪≫
        exteriorPowerFiniteProjectiveEquivDualIso M n ≪≫
        finiteProjectiveEquivDualIso R (FiniteProjectiveModules.exteriorPower M n) ≪≫
        dualIsoOfIso (finiteProjectiveEquivExteriorPowerIso M n).symm :=
  (rfl)

/-- *Exterior powers of the dual on an affine scheme.* For every finite locally free sheaf {lean}`E`
on {lean}`Spec R`, the {lean}`n`-th exterior power of the dual of {lean}`E` is the dual of
$`\bigwedge^n E`. For {lean}`E` of constant rank $`r` and $`n = r` this is
$`\det (E^\vee) \cong (\det E)^\vee`. The sheaf {lean}`E` is identified with the sheaf associated
with its global sections, where {name}`exteriorPowerDualIsoOfFiniteProjective` applies. -/
def exteriorPowerDualIsoOfSpec (E : FiniteLocallyFreeSheaf (Spec R)) (n : ℕ) :
    (exteriorPower (Spec R) n).obj (dual E) ≅ dual ((exteriorPower (Spec R) n).obj E) :=
  (exteriorPower (Spec R) n).mapIso
      (dualIsoOfIso ((finiteProjectiveEquiv R).counitIso.app E)) ≪≫
    exteriorPowerDualIsoOfFiniteProjective ((finiteProjectiveEquiv R).inverse.obj E) n ≪≫
    (dualIsoOfIso ((exteriorPower (Spec R) n).mapIso
      ((finiteProjectiveEquiv R).counitIso.app E))).symm

/-- {lean}`exteriorPowerDualIsoOfSpec E n` is {name}`exteriorPowerDualIsoOfFiniteProjective` for the
global sections of {lean}`E`, transported along the counit $`\widetilde{\Gamma(E)} \cong E`. -/
theorem exteriorPowerDualIsoOfSpec_def (E : FiniteLocallyFreeSheaf (Spec R)) (n : ℕ) :
    exteriorPowerDualIsoOfSpec E n =
      (exteriorPower (Spec R) n).mapIso
          (dualIsoOfIso ((finiteProjectiveEquiv R).counitIso.app E)) ≪≫
        exteriorPowerDualIsoOfFiniteProjective ((finiteProjectiveEquiv R).inverse.obj E) n ≪≫
        (dualIsoOfIso ((exteriorPower (Spec R) n).mapIso
          ((finiteProjectiveEquiv R).counitIso.app E))).symm :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
