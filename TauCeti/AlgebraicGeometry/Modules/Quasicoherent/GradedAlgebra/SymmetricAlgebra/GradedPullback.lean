/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of the graded symmetric algebra

For a morphism of schemes $`g : X \longrightarrow Y` and a quasicoherent sheaf $`F` on $`Y`, the
pullback of the graded symmetric algebra of $`F` is the graded symmetric algebra of the pullback of
$`F`:

$`g^*(\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)`

as graded quasicoherent algebras on $`X`. This refines the isomorphism
{name}`TauCeti.AlgebraicGeometry.pullbackSymmetricAlgebraIso` of the underlying (ungraded)
quasicoherent algebras: the morphism
$`\operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)` of graded algebras extends
the pullback of $`F \cong \operatorname{Sym}^1 F`, and its direct sum is the inverse of
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`pullbackSymmetricAlgebraIso`
({forward (full := TauCeti.AlgebraicGeometry.toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback)}`toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback`),
so it is an isomorphism because a morphism of graded quasicoherent algebras whose direct sum is an
isomorphism is one
({name (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isIso_of_isIso_toQuasicoherentAlgebra_map)}`GradedQuasicoherentAlgebra.isIso_of_isIso_toQuasicoherentAlgebra_map`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraIso`: the isomorphism
  $`g^*(\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)` of graded quasicoherent algebras.
* {forward}`TauCeti.AlgebraicGeometry.symmetricAlgebraPullbackToPullback_degreeOne`: in degree one,
  the inverse $`\operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)` of this
  isomorphism is the pullback of $`F \cong \operatorname{Sym}^1 F`; as morphisms of module sheaves,
  this is
  {forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback)}`gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback`.
* {forward}`TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE`:
  on sections, the isomorphism $`g^*(\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)` sends
  the pullback of the image of a section $`s` of $`F` in $`\operatorname{Sym}^1 F` to the image of
  the pullback of $`s` in $`\operatorname{Sym}^1(g^* F)`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

open GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (F : QuasicoherentSheaf Y)

/-- The pullback of the identification $`F \cong \operatorname{Sym}^1 F`, as a morphism from
$`g^* F` to the degree-one component of $`g^*(\operatorname{Sym} F)`. -/
abbrev pullbackDegreeOneSymmetricAlgebra :
    (QuasicoherentSheaf.pullback g).obj F ⟶
      degreeOne.obj
        ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)) :=
  (QuasicoherentSheaf.pullback g).map ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app F) ≫
    (pullbackDegreeIso g 1).inv.app _

/-- The morphism of graded quasicoherent algebras
$`\operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)` extending the pullback of the
identification $`F \cong \operatorname{Sym}^1 F`. -/
def symmetricAlgebraPullbackToPullback :
    (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F) ⟶
      (GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F) :=
  gradedSymmetricAlgebraLift (pullbackDegreeOneSymmetricAlgebra g F)

/-- On generators, the direct sum of {name}`symmetricAlgebraPullbackToPullback`, followed by the
comparison
$`\bigoplus_n g^* \operatorname{Sym}^n F \cong g^*\left(\bigoplus_n \operatorname{Sym}^n F\right)`,
is the pullback of the inclusion $`F \longrightarrow \operatorname{Sym} F`. -/
theorem symmetricAlgebraι_comp_symmetricAlgebraPullbackToPullback :
    symmetricAlgebraι ((QuasicoherentSheaf.pullback g).obj F) ≫
        (toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F)).hom.hom.hom ≫
          ((pullbackToQuasicoherentAlgebraIso g).inv.app
            ((gradedSymmetricAlgebra Y).obj F)).hom.hom.hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g F) ≫
        (Scheme.Modules.pullback g).map (symmetricAlgebraι F) ≫
          eqToHom (QuasicoherentAlgebra.pullback_obj_X g _).symm := by
  have h := congrArg InducedCategory.Hom.hom
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
      (pullbackDegreeOneSymmetricAlgebra g F))
  rw [symmetricAlgebraι_def, symmetricAlgebraι_def]
  rw [ObjectProperty.FullSubcategory.comp_hom, degree_map_hom] at h
  simp only [ObjectProperty.FullSubcategory.comp_hom, QuasicoherentSheaf.pullback_map_hom,
    pullbackDegreeIso_inv_app_hom] at h
  -- The goal composes `ιTotal` (typed in `X.Modules`) with the direct sums of morphisms of
  -- quasicoherent algebras (typed in `SheafOfModules X.ringCatSheaf`). These categories agree only
  -- up to unfolding `Scheme.Modules`, so already the first `Category.assoc` fails under `rw`, and
  -- every rewrite of this chain needs `erw`.
  erw [Category.assoc, Category.assoc, ιTotal_toQuasicoherentAlgebra_map_assoc, Category.assoc,
    ιTotal_pullbackToQuasicoherentAlgebraIso_inv_app, Functor.map_comp, Functor.map_comp,
    eqToHom_map]
  -- The same mismatch defeats `simp only [eqToHom_trans, ...]` on the remaining carrier
  -- transports, so they are cancelled for abstract modules, as in
  -- `pullbackToQuasicoherentAlgebraIso`: once every transport is substituted away, `key` is `h`
  -- post-composed with the pullback of the inclusion `ιTotal _ 1`.
  have key {P Q Q' R R' S T T' U V W : X.Modules} (a : P ⟶ Q) (e₁ : Q = Q') (θ : Q' ⟶ R)
      (e₂ : R = R') (e₃ : P = S) (m : S ⟶ T) (e₄ : T = T') (e₅ : T' = R') (e₆ : R = U)
      (n : U ⟶ V) (e₇ : V = W) (e₉ : T = U)
      (h : a ≫ eqToHom e₁ ≫ θ ≫ eqToHom e₂ = (eqToHom e₃ ≫ m ≫ eqToHom e₄) ≫ eqToHom e₅) :
      a ≫ eqToHom e₁ ≫ θ ≫ eqToHom e₆ ≫ n ≫ eqToHom e₇ =
        eqToHom e₃ ≫ (m ≫ eqToHom e₉ ≫ n) ≫ eqToHom e₇ := by
    subst e₁ e₃ e₄ e₇ e₉ e₂ e₅
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    rw [reassoc_of% h]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ h

/-- The direct sum of {name}`symmetricAlgebraPullbackToPullback`, followed by the comparison
$`\bigoplus_n g^* \operatorname{Sym}^n F \cong g^*\left(\bigoplus_n \operatorname{Sym}^n F\right)`,
is the inverse of {name}`pullbackSymmetricAlgebraIso`. -/
theorem toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback :
    toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F) ≫
        (pullbackToQuasicoherentAlgebraIso g).inv.app ((gradedSymmetricAlgebra Y).obj F) =
      (pullbackSymmetricAlgebraIso g F).inv := by
  refine ObjectProperty.hom_ext _ (symmetricAlgebra_hom_ext ?_)
  rw [symmetricAlgebraι_comp_pullbackSymmetricAlgebraIso_inv]
  exact symmetricAlgebraι_comp_symmetricAlgebraPullbackToPullback g F

/-- The morphism $`\operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)` is an
isomorphism, since its direct sum is. -/
instance isIso_symmetricAlgebraPullbackToPullback :
    IsIso (symmetricAlgebraPullbackToPullback g F) := by
  have : IsIso (toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F)) := by
    have h := toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback g F
    have h' : toQuasicoherentAlgebra.map (symmetricAlgebraPullbackToPullback g F) =
        (pullbackSymmetricAlgebraIso g F).inv ≫
          (pullbackToQuasicoherentAlgebraIso g).hom.app ((gradedSymmetricAlgebra Y).obj F) := by
      rw [← h, Category.assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm
    rw [h']
    infer_instance
  exact isIso_of_isIso_toQuasicoherentAlgebra_map _

/-- *Pullback of the graded symmetric algebra.* For a morphism of schemes $`g : X \longrightarrow Y`
and a quasicoherent sheaf {lean}`F` on {lean}`Y`, the pullback $`g^*(\operatorname{Sym} F)` of the
graded symmetric algebra of {lean}`F` is isomorphic, as a graded quasicoherent algebra on {lean}`X`,
to the graded symmetric algebra $`\operatorname{Sym}(g^* F)` of the pullback of {lean}`F`. -/
def pullbackGradedSymmetricAlgebraIso :
    (GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F) ≅
      (gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F) :=
  (asIso (symmetricAlgebraPullbackToPullback g F)).symm

/-- The inverse of {name}`pullbackGradedSymmetricAlgebraIso` is the comparison morphism
{name}`symmetricAlgebraPullbackToPullback`
$`: \operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)`. -/
@[simp]
theorem pullbackGradedSymmetricAlgebraIso_inv :
    (pullbackGradedSymmetricAlgebraIso g F).inv = symmetricAlgebraPullbackToPullback g F :=
  (rfl)

/-- In degree one, {name}`symmetricAlgebraPullbackToPullback`
$`: \operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)` (the inverse of
{name}`pullbackGradedSymmetricAlgebraIso`) is the pullback of the identification
$`F \cong \operatorname{Sym}^1 F`, through $`g^* F \cong \operatorname{Sym}^1(g^* F)`. -/
@[reassoc]
theorem symmetricAlgebraPullbackToPullback_degreeOne :
    (gradedSymmetricAlgebraDegreeOneIso X).inv.app _ ≫
        degreeOne.map (symmetricAlgebraPullbackToPullback g F) =
      pullbackDegreeOneSymmetricAlgebra g F :=
  gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift _

/-- In degree one, {name}`symmetricAlgebraPullbackToPullback`
$`: \operatorname{Sym}(g^* F) \longrightarrow g^*(\operatorname{Sym} F)` carries the identification
$`g^* F \cong \operatorname{Sym}^1(g^* F)` to the pullback of the identification
$`F \cong \operatorname{Sym}^1 F`, as morphisms of module sheaves. -/
@[reassoc]
theorem gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback :
    (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv ≫
        (symmetricAlgebraPullbackToPullback g F).hom.hom.hom 1 =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g F) ≫
        (Scheme.Modules.pullback g).map (gradedSymmetricAlgebraXOneIso F).inv ≫
          eqToHom (pullback_obj_obj_X g _ 1).symm := by
  have h := congrArg InducedCategory.Hom.hom (symmetricAlgebraPullbackToPullback_degreeOne g F)
  simp only [ObjectProperty.FullSubcategory.comp_hom, degree_map_hom,
    gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, QuasicoherentSheaf.pullback_map_hom,
    pullbackDegreeIso_inv_app_hom] at h
  rw [gradedSymmetricAlgebraXOneIso_inv, gradedSymmetricAlgebraXOneIso_inv]
  -- `h` and the goal mix the categories `X.Modules` and `SheafOfModules X.ringCatSheaf`, and
  -- describe `Sym¹` through different but equal objects, so the transports are cancelled for
  -- abstract modules, as in `symmetricAlgebraι_comp_symmetricAlgebraPullbackToPullback`
  have key {P Q Q' R R' T T' : X.Modules} {C C' D D' : Y.Modules} (a : P ⟶ Q) (e₁ : Q = Q')
      (e₂ : Q' = R) (θ : R ⟶ R') (e₃ : R' = T') (e₄ : P = (Scheme.Modules.pullback g).obj C')
      (b : C' ⟶ C) (eb : C = D) (eb' : C = D') (e₆ : (Scheme.Modules.pullback g).obj D = T)
      (e₇ : T = T') (e₈ : Q = R) (e₉ : (Scheme.Modules.pullback g).obj D' = R')
      (h : (a ≫ eqToHom e₁) ≫ eqToHom e₂ ≫ θ ≫ eqToHom e₃ =
        (eqToHom e₄ ≫ (Scheme.Modules.pullback g).map (b ≫ eqToHom eb) ≫ eqToHom e₆) ≫
          eqToHom e₇) :
      (a ≫ eqToHom e₈) ≫ θ =
        eqToHom e₄ ≫ (Scheme.Modules.pullback g).map (b ≫ eqToHom eb') ≫ eqToHom e₉ := by
    subst e₁ e₂ eb eb' e₆ e₇ e₃ e₄
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    exact h
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ h

/-- In degree one, the isomorphism $`g^*(\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)`
sends the pullback of the image of a section {lean}`s` of {lean}`F` in $`\operatorname{Sym}^1 F` to
the image of the pullback of {lean}`s` in $`\operatorname{Sym}^1(g^* F)`. -/
theorem pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE {V : X.Opens}
    {U : Y.Opens} (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    ((pullbackGradedSymmetricAlgebraIso g F).hom.hom.hom.hom 1).app V
      (Scheme.Modules.Hom.app
        (eqToHom (pullback_obj_obj_X g ((gradedSymmetricAlgebra Y).obj F) 1).symm) V
        (g.pullbackSectionsLE _ U V hVU ((gradedSymmetricAlgebraXOneIso F).inv.app U s))) =
      (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
        (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
          (g.pullbackSectionsLE F.obj U V hVU s)) := by
  -- the inverse `Sym (g^* F) ⟶ g^* (Sym F)` sends the right-hand side to the section the
  -- left-hand side is applied to
  have hm := (eqToHom_comp_iff (QuasicoherentSheaf.pullback_obj_obj g F).symm _ _).mpr
    (gradedSymmetricAlgebraXOneIso_inv_comp_symmetricAlgebraPullbackToPullback g F)
  have hs := (congr(Scheme.Modules.Hom.app $hm V (g.pullbackSectionsLE F.obj U V hVU s))).trans
    (congrArg (Scheme.Modules.Hom.app
      (eqToHom (pullback_obj_obj_X g ((gradedSymmetricAlgebra Y).obj F) 1).symm) V)
      (Scheme.Hom.pullbackSectionsLE_naturality g F.obj U V hVU _ s))
  refine (congrArg _ hs.symm).trans ?_
  -- and the composite `Sym (g^* F) ⟶ g^* (Sym F) ⟶ Sym (g^* F)` is the identity
  have hinv := congrArg (fun φ ↦ Scheme.Modules.Hom.app (φ.hom.hom.hom 1) V
    ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
      (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
        (g.pullbackSectionsLE F.obj U V hVU s))))
    (pullbackGradedSymmetricAlgebraIso g F).inv_hom_id
  rw [pullbackGradedSymmetricAlgebraIso_inv] at hinv
  exact hinv

/-- Taking the direct sum of {name}`pullbackGradedSymmetricAlgebraIso` recovers the isomorphism
{name}`pullbackSymmetricAlgebraIso` of quasicoherent algebras, through the comparison
$`g^*\left(\bigoplus_n \operatorname{Sym}^n F\right) \cong \bigoplus_n g^* \operatorname{Sym}^n F`.
-/
theorem pullbackToQuasicoherentAlgebraIso_hom_app_comp_map_pullbackGradedSymmetricAlgebraIso_hom :
    (pullbackToQuasicoherentAlgebraIso g).hom.app ((gradedSymmetricAlgebra Y).obj F) ≫
        toQuasicoherentAlgebra.map (pullbackGradedSymmetricAlgebraIso g F).hom =
      (pullbackSymmetricAlgebraIso g F).hom := by
  rw [← cancel_epi (pullbackSymmetricAlgebraIso g F).inv, Iso.inv_hom_id,
    ← toQuasicoherentAlgebra_map_symmetricAlgebraPullbackToPullback, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← Functor.map_comp, ← pullbackGradedSymmetricAlgebraIso_inv,
    Iso.inv_hom_id]
  exact CategoryTheory.Functor.map_id _ _

end

end TauCeti.AlgebraicGeometry
