/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of symmetric powers over affine opens

For a quasi-coherent $`\mathcal{O}_X`-module $`M` on a scheme $`X` and an affine open $`U`, the
sections of the symmetric power $`\operatorname{Sym}^n M` over $`U` are the $`n`-th symmetric power
of the $`\Gamma(X, U)`-module of sections of $`M` over $`U`:

$`\operatorname{Sym}^n_{\Gamma(X, U)} \Gamma(M, U) \simeq \Gamma(\operatorname{Sym}^n M, U)`.

The map is the canonical one: $`\operatorname{Sym}^n M` is the sheafification of the presheaf of
modules $`V \mapsto \operatorname{Sym}^n_{\Gamma(X, V)} \Gamma(M, V)`, and the map is the
sheafification unit at $`U`. No finiteness, freeness or flatness assumption on $`M` is needed.

It is an instance of {name}`AlgebraicGeometry.IsAffineOpen.bijective_app_of_isLocalizedModule`,
since the restrictions of the sectionwise symmetric powers from $`U` to its basic opens are
localizations
({name (full := AlgebraicGeometry.Scheme.Modules.isLocalizedModule_symmetricPower_map_basicOpen)}`Scheme.Modules.isLocalizedModule_symmetricPower_map_basicOpen`).
This extends the affine computation {name}`TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso` on
$`\operatorname{Spec} R` to the sections over every affine open of an arbitrary scheme. The modules
$`\Gamma(\operatorname{Sym}^n M, U)` are the homogeneous components of the graded ring of sections
over $`U` of the graded symmetric algebra of $`M`.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.bijective_symmetricPower_unit_app`: the sheafification
  unit $`\operatorname{Sym}^n_{\Gamma(X, U)} \Gamma(M, U) \to \Gamma(\operatorname{Sym}^n M, U)` is
  bijective for quasi-coherent $`M` and affine $`U`;
* {forward}`AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso`: the resulting isomorphism
  of $`\Gamma(X, U)`-modules, characterized by
  {forward (full := AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso_hom_apply)}`symmetricPowerSectionsIso_hom_apply`;
  it is natural in $`M`
  ({forward (full := AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso_hom_naturality)}`symmetricPowerSectionsIso_hom_naturality`)
  and compatible with restriction to smaller affine opens
  ({forward (full := AlgebraicGeometry.Scheme.Modules.symmetricPowerSectionsIso_hom_restrict)}`symmetricPowerSectionsIso_hom_restrict`).

## References

* R. Hartshorne, _Algebraic Geometry_, Proposition II.5.2 and Exercise II.5.16.
-/

public section

open CategoryTheory Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}

/-- *Sections of symmetric powers over affine opens.* For a quasi-coherent {lean}`M` and an affine
open {lean}`U`, the sheafification unit
$`\operatorname{Sym}^n_{\Gamma(X, U)} \Gamma(M, U) \to \Gamma(\operatorname{Sym}^n M, U)` is
bijective. -/
theorem bijective_symmetricPower_unit_app (hU : IsAffineOpen U) (n : ℕ) :
    Function.Bijective
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) n).obj M.val)).app
          (op U)) := by
  exact hU.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _
    fun f ↦ M.isLocalizedModule_symmetricPower_map_basicOpen hU f n

/-- *Sections of symmetric powers over affine opens.* For a quasi-coherent {lean}`M` and an affine
open {lean}`U`, the isomorphism of $`\Gamma(X, U)`-modules
$`\operatorname{Sym}^n_{\Gamma(X, U)} \Gamma(M, U) \cong \Gamma(\operatorname{Sym}^n M, U)` given by
the sheafification unit of the sectionwise symmetric power
({forward}`symmetricPowerSectionsIso_hom_apply`). -/
def symmetricPowerSectionsIso (hU : IsAffineOpen U) (n : ℕ) :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n ≅
      (sectionsFunctor U).obj ((SheafOfModules.symmetricPower X.sheaf n).obj M) :=
  (LinearEquiv.ofBijective
    (PresheafOfModules.Hom.app' (R := X.presheaf)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) n).obj M.val)) (op U)).hom
    (M.bijective_symmetricPower_unit_app hU n)).toModuleIso ≪≫
  (sectionsFunctor U).mapIso (SheafOfModules.symmetricPowerIso n M).symm

/-- The isomorphism {name}`symmetricPowerSectionsIso` is the sheafification unit of the sectionwise
symmetric power, followed by the defining identification {name}`SheafOfModules.symmetricPowerIso` of
the symmetric power with that sheafification. -/
@[simp]
lemma symmetricPowerSectionsIso_hom_apply (hU : IsAffineOpen U) (n : ℕ)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n) :
    (M.symmetricPowerSectionsIso hU n).hom x =
      (SheafOfModules.symmetricPowerIso n M).inv.val.app (op U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) n).obj M.val)).app
            (op U) x) :=
  -- The hom of the composite isomorphism is the sheafification unit at `U` (the underlying map
  -- of `LinearEquiv.ofBijective`) followed by the component at `U` of `symmetricPowerIso.inv`.
  (rfl)

/-- {name}`symmetricPowerSectionsIso` is natural in the quasi-coherent module: for
$`\varphi : M \longrightarrow N`, it intertwines $`\operatorname{Sym}^n` of the map of sections of
{lean}`φ` over {lean}`U` with the map of sections of $`\operatorname{Sym}^n \varphi`. -/
@[reassoc]
lemma symmetricPowerSectionsIso_hom_naturality {N : X.Modules} [N.IsQuasicoherent] (φ : M ⟶ N)
    (hU : IsAffineOpen U) (n : ℕ) :
    ModuleCat.symmetricPower.map ((sectionsFunctor U).map φ) n ≫
        (N.symmetricPowerSectionsIso hU n).hom =
      (M.symmetricPowerSectionsIso hU n).hom ≫
        (sectionsFunctor U).map ((SheafOfModules.symmetricPower X.sheaf n).map φ) := by
  ext x
  -- after `symmetricPowerSectionsIso_hom_apply`, this is naturality of the sheafification unit
  exact (SheafOfModules.symmetricPower_map_val_app_unit n φ (op U) x).symm

/-- {name}`symmetricPowerSectionsIso` is compatible with restriction to a smaller affine open
$`V \le U`: the restriction of the image of {lean}`x` is the image of the restriction of {lean}`x`
in the sectionwise symmetric power, which is $`\operatorname{Sym}^n` of the restriction map of
{lean}`M` ({name}`PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply`). -/
lemma symmetricPowerSectionsIso_hom_restrict (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (i : V ⟶ U) (n : ℕ)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).symmetricPower n) :
    ((SheafOfModules.symmetricPower X.sheaf n).obj M).val.map i.op
        ((M.symmetricPowerSectionsIso hU n).hom x) =
      (M.symmetricPowerSectionsIso hV n).hom
        (((PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) n).obj M.val).map i.op
          x) :=
  -- naturality of `symmetricPowerIso.inv`, then of the sheafification unit
  Eq.trans
    (PresheafOfModules.naturality_apply (SheafOfModules.symmetricPowerIso n M).inv.val i.op _).symm
    (congrArg _ (PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) n).obj M.val)) i.op x).symm)

end AlgebraicGeometry.Scheme.Modules
