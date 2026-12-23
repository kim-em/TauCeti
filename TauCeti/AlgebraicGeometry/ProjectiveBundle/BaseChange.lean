/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf.Iso
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of projective bundles

For a morphism of schemes $`g : X \longrightarrow Y` and a quasi-coherent module $`E` on $`Y`, the
projective bundle $`P(g^* E) = \operatorname{Proj}_X(\operatorname{Sym} g^* E)` is the base change
of $`P(E) = \operatorname{Proj}_Y(\operatorname{Sym} E)` along $`g`: the square

$`P(g^* E) \longrightarrow P(E)`, $`X \longrightarrow Y`

formed by the structure morphisms is cartesian
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback)}`ProjectiveBundles.projectiveBundle.isPullback`).

The morphism $`P(g^* E) \longrightarrow P(E)` is the composite of the isomorphism of relative
$`\operatorname{Proj}`s induced by the isomorphism of graded algebras
$`g^* (\operatorname{Sym} E) \cong \operatorname{Sym}(g^* E)`
({name}`TauCeti.AlgebraicGeometry.pullbackGradedSymmetricAlgebraIso`) with the projection
$`\operatorname{Proj}_X(g^* \operatorname{Sym} E) \longrightarrow \operatorname{Proj}_Y(\operatorname{Sym} E)`
of the base change of relative $`\operatorname{Proj}`
({name (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjPullbackHom)}`GradedQuasicoherentAlgebra.relativeProjPullbackHom`),
which is cartesian over $`g` by
{name (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isPullback_relativeProjPullbackHom)}`GradedQuasicoherentAlgebra.isPullback_relativeProjPullbackHom`.

The morphism $`P(g^* F) \longrightarrow P(F)` pulls every twisting sheaf $`\mathcal{O}(m)` of
$`P(F)` back to the twisting sheaf $`\mathcal{O}(m)` of $`P(g^* F)`
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafIso)}`ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafIso`),
and it pulls the tautological quotient $`\pi^* F \longrightarrow \mathcal{O}(1)` of $`P(F)` back to
the tautological quotient $`\pi^* g^* F \longrightarrow \mathcal{O}(1)` of $`P(g^* F)`
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom_pullback_universalQuotient)}`ProjectiveBundles.projectiveBundle.pullbackHom_pullback_universalQuotient`).
The comparison of twisting sheaves is that of the base change of relative $`\operatorname{Proj}`
({name (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom)}`GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom`),
transported along $`g^* (\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)`. The compatibility
with the tautological quotients is checked on pullbacks of sections $`s` of $`F` over affine opens
$`U` of $`Y`, restricted to the preimages of the affine opens $`V \le g^{-1} U` of $`X`, where both
sides are the section $`g^* s / 1`
({forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf)}`projectiveBundle.pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf`).

## Main declarations

* {forward_lean}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom g F`: the
  morphism $`P(g^* F) \longrightarrow P(F)` over $`g`, characterized by
  {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.relativeProjPullbackIso_inv_pullbackHom)}`relativeProjPullbackIso_inv_pullbackHom`.
* {forward}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isPullback`: formation of
  the projective bundle commutes with arbitrary base change.
* {forward_lean}`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHomTwistingSheafIso g F m`:
  the isomorphism $`(P(g^* F) \longrightarrow P(F))^* \mathcal{O}(m) \cong \mathcal{O}(m)`.
* {forward (full := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.pullbackHom_pullback_universalQuotient)}`projectiveBundle.pullbackHom_pullback_universalQuotient`:
  the base change preserves the tautological quotient.

## References

* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3), for base change
  of relative $`\operatorname{Proj}`.
* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
-/

public section

open CategoryTheory Limits

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (F : QuasicoherentSheaf Y)

/-- The projective bundle of the pullback $`g^* F` is the relative {name}`Proj` of the pullback of
the graded symmetric algebra of {lean}`F`: the isomorphism of relative {name}`Proj`s induced by
$`g^* (\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)`. -/
def relativeProjPullbackIso :
    projectiveBundle X ((QuasicoherentSheaf.pullback g).obj F).obj ≅
      ((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProj :=
  CommMon.relativeProjMapIso
    ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F))

/-- The isomorphism {name}`relativeProjPullbackIso` is the morphism of relative {name}`Proj`s
induced by the isomorphism of graded algebras
$`g^* (\operatorname{Sym} F) \cong \operatorname{Sym}(g^* F)`. -/
theorem relativeProjPullbackIso_hom :
    (relativeProjPullbackIso g F).hom =
      CommMon.relativeProjMap
        (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
        (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
        ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) :=
  CommMon.relativeProjMapIso_hom _

/-- The isomorphism {name}`relativeProjPullbackIso` lies over {lean}`X`. -/
@[reassoc (attr := simp)]
theorem relativeProjPullbackIso_hom_relativeProjToBase :
    (relativeProjPullbackIso g F).hom ≫
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase =
      projection X ((QuasicoherentSheaf.pullback g).obj F).obj :=
  CommMon.relativeProjMapIso_hom_relativeProjToBase _

/-- The morphism $`P(g^* F) \longrightarrow P(F)` of projective bundles over
$`g : X \longrightarrow Y`: the identification of $`P(g^* F)` with the relative {name}`Proj` of
$`g^* (\operatorname{Sym} F)`, followed by the projection of the base change of relative
{name}`Proj`. -/
def pullbackHom :
    projectiveBundle X ((QuasicoherentSheaf.pullback g).obj F).obj ⟶ projectiveBundle Y F.obj :=
  (relativeProjPullbackIso g F).hom ≫ relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g

/-- The morphism {name}`pullbackHom` is the identification {name}`relativeProjPullbackIso` followed
by the projection
$`\operatorname{Proj}_X(g^* \operatorname{Sym} F) \longrightarrow \operatorname{Proj}_Y(\operatorname{Sym} F)`
of the base change of relative {name}`Proj`.
-/
theorem pullbackHom_def :
    pullbackHom g F =
      (relativeProjPullbackIso g F).hom ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g :=
  (rfl)

/-- Through the identification {name}`relativeProjPullbackIso`, the morphism {name}`pullbackHom` is
the projection
$`\operatorname{Proj}_X(g^* \operatorname{Sym} F) \longrightarrow \operatorname{Proj}_Y(\operatorname{Sym} F)`
of the base change of relative {name}`Proj`. -/
@[reassoc (attr := simp)]
theorem relativeProjPullbackIso_inv_pullbackHom :
    (relativeProjPullbackIso g F).inv ≫ pullbackHom g F =
      relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g :=
  Iso.inv_hom_id_assoc _ _

/-- *Formation of the projective bundle commutes with arbitrary base change.* For a morphism of
schemes $`g : X \longrightarrow Y` and a quasi-coherent module {lean}`F` on {lean}`Y`, the square
formed by $`P(g^* F) \longrightarrow P(F)`, the structure morphisms and {lean}`g` is cartesian. -/
theorem isPullback :
    IsPullback (projection X ((QuasicoherentSheaf.pullback g).obj F).obj) (pullbackHom g F) g
      (projection Y F.obj) := by
  have h := (isPullback_relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g).flip
  have h₀ : IsPullback (relativeProjPullbackIso g F).hom
      (projection X ((QuasicoherentSheaf.pullback g).obj F).obj)
      ((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h' := (h₀.paste_horiz h).flip
  rw [Category.id_comp] at h'
  exact h'

/-- The morphism $`P(g^* F) \longrightarrow P(F)` lies over $`g : X \longrightarrow Y`. -/
@[reassoc (attr := simp)]
theorem pullbackHom_projection :
    pullbackHom g F ≫ projection Y F.obj =
      projection X ((QuasicoherentSheaf.pullback g).obj F).obj ≫ g :=
  (isPullback g F).w.symm

section TwistingSheaf

/-- The comparison
$`\operatorname{pullbackHom}(g, F)^* \mathcal{O}(m) \longrightarrow \mathcal{O}(m)` of the twisting
sheaves of $`P(F)` and $`P(g^* F)`: the comparison of twisting sheaves along the base change
$`\operatorname{Proj}_X(g^* \operatorname{Sym} F) \longrightarrow \operatorname{Proj}_Y(\operatorname{Sym} F)`
of relative {name}`Proj`, pulled back along the identification of $`P(g^* F)` with
$`\operatorname{Proj}_X(g^* \operatorname{Sym} F)`, followed by the comparison of twisting sheaves
along this identification. -/
def pullbackHomTwistingSheafHom (m : ℤ) :
    (Scheme.Modules.pullback (pullbackHom g F)).obj (twistingSheaf Y F.obj m).obj ⟶
      (twistingSheaf X ((QuasicoherentSheaf.pullback g).obj F).obj m).obj :=
  (Scheme.Modules.pullbackComp (relativeProjPullbackIso g F).hom
      (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)).inv.app _ ≫
    (Scheme.Modules.pullback (relativeProjPullbackIso g F).hom).map
      (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g m) ≫
    (Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app _ ≫
    CommMon.relativeProjTwistingSheafMap
      (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
      ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
      (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) m

/-- The comparison {name}`pullbackHomTwistingSheafHom` is the comparison of twisting sheaves along
the base change
$`\operatorname{Proj}_X(g^* \operatorname{Sym} F) \longrightarrow \operatorname{Proj}_Y(\operatorname{Sym} F)`
of relative {name}`Proj`, pulled back along the identification {name}`relativeProjPullbackIso`,
followed by the comparison of twisting sheaves along this identification; {name}`pullbackHom_def`
transports the source. -/
theorem pullbackHomTwistingSheafHom_def (m : ℤ) :
    pullbackHomTwistingSheafHom g F m =
      (Scheme.Modules.pullbackCongr (pullbackHom_def g F)).hom.app _ ≫
      (Scheme.Modules.pullbackComp (relativeProjPullbackIso g F).hom
          (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)).inv.app _ ≫
        (Scheme.Modules.pullback (relativeProjPullbackIso g F).hom).map
          (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g m) ≫
        (Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app _ ≫
        CommMon.relativeProjTwistingSheafMap
          (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
          (B := ((GradedQuasicoherentAlgebra.pullback g).obj
            ((gradedSymmetricAlgebra Y).obj F)).obj)
          ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
          (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) m := by
  rw [pullbackHomTwistingSheafHom]
  exact (Category.id_comp _).symm

/-- The comparison of twisting sheaves along $`P(g^* F) \longrightarrow P(F)` is an isomorphism. -/
instance isIso_pullbackHomTwistingSheafHom (m : ℤ) :
    IsIso (pullbackHomTwistingSheafHom g F m) := by
  have e₁ : IsIso (((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom.hom.hom
      1) :=
    inferInstanceAs (IsIso ((pullbackGradedSymmetricAlgebraIso g F).hom.hom.hom.hom 1))
  have e₂ : IsIso (CommMon.relativeProjTwistingSheafMap
      (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
      ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
      (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) m) :=
    CommMon.isIso_relativeProjTwistingSheafMap_of_epi_one _ _ m
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra _)
  have e₃ : IsIso ((Scheme.Modules.pullback (relativeProjPullbackIso g F).hom).map
      (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g m)) :=
    Functor.map_isIso _ _
  rw [pullbackHomTwistingSheafHom_def]
  exact IsIso.comp_isIso' ((Scheme.Modules.pullbackCongr (pullbackHom_def g F)).app _).isIso_hom
    (IsIso.comp_isIso' ((Scheme.Modules.pullbackComp _ _).app _).isIso_inv
      (IsIso.comp_isIso' e₃
        (IsIso.comp_isIso' ((Scheme.Modules.pullbackCongr _).app _).isIso_hom e₂)))

/-- The canonical isomorphism
$`\operatorname{pullbackHom}(g, F)^* \mathcal{O}(m) \cong \mathcal{O}(m)` of the twisting sheaves of
$`P(F)` and $`P(g^* F)`. -/
def pullbackHomTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (pullbackHom g F)).obj (twistingSheaf Y F.obj m).obj ≅
      (twistingSheaf X ((QuasicoherentSheaf.pullback g).obj F).obj m).obj :=
  asIso (pullbackHomTwistingSheafHom g F m)

/-- The forward map of {name}`pullbackHomTwistingSheafIso` is the comparison of twisting sheaves. -/
@[simp]
theorem pullbackHomTwistingSheafIso_hom (m : ℤ) :
    (pullbackHomTwistingSheafIso g F m).hom = pullbackHomTwistingSheafHom g F m :=
  (rfl)

/-- Through the identification of $`P(g^* F)` with
$`\operatorname{Proj}_X(g^* \operatorname{Sym} F)`, the comparison of twisting sheaves sends the
pullback of the section $`b / 1` attached to $`b \in \Gamma((g^* \operatorname{Sym} F)_1, V)` to the
section attached to its image in $`\operatorname{Sym}^1(g^* F)`. -/
private theorem relativeProjTwistingSheafMap_app_pullbackSectionsLE (V : X.AffineZariskiSite)
    (b : Γ(((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj.X 1,
      V.toOpens))
    (hW : projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V.toOpens ≤
      (relativeProjPullbackIso g F).hom ⁻¹ᵁ
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase ⁻¹ᵁ V.toOpens) :
    ((Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app
        (((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1) ≫
      CommMon.relativeProjTwistingSheafMap
        (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
        (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
        ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) 1).app _
      ((relativeProjPullbackIso g F).hom.pullbackSectionsLE
        (((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1)
        (((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase ⁻¹ᵁ V.toOpens) _ hW
        ((((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app
            V.toOpens b)) =
      ((((gradedSymmetricAlgebra X).obj
          ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app
        V.toOpens
        ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom.hom.hom 1).app
          V.toOpens b) :
        Γ((twistingSheaf X ((QuasicoherentSheaf.pullback g).obj F).obj 1).obj,
          projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V.toOpens)) := by
  -- move the pullback along the identification `P(g^* F) ≅ Proj_X (g^* Sym F)` to the morphism of
  -- relative `Proj`s it is, and write it as a restriction of the pullback over the full preimage
  refine (congrArg _ ((Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ hW
    (relativeProjPullbackIso_hom g F) _).trans
      (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _))).trans
        ((Scheme.Modules.Hom.naturality_apply _ _ _).trans ?_)
  refine (congrArg _
    (CommMon.relativeProjTwistingSheafMap_app_pullbackSections_relativeProjToTwistingSheaf
      _ _ 1 Nat.cast_one V b)).trans ((Functor.map_comp_apply _ _ _ _).symm.trans ?_)
  -- what remains is a restriction from the preimage of `V` to itself, which is the identity as
  -- the morphisms of opens are proofs of inclusions
  exact ConcreteCategory.congr_hom ((((gradedSymmetricAlgebra X).obj
    ((QuasicoherentSheaf.pullback g).obj F)).obj.relativeProjTwistingSheaf 1).presheaf.map_id _) _

/-- The tautological quotient of $`P(g^* F)` sends the pullback of a section {lean}`s` of {lean}`F`
along $`P(g^* F) \longrightarrow X \longrightarrow Y`, over the preimage of an open
$`V \le g^{-1} U`, to the section $`g^* s / 1` of $`\mathcal{O}(1)`. -/
private theorem universalQuotient_app_pullbackSectionsLE_comp {U : Y.Opens} {V : X.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    ((Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
      (Scheme.Modules.pullback (projection X _)).map
        (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
      universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj).app _
        ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU) s) =
      (((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj
          F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app V
        ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
            (g.pullbackSectionsLE F.obj U V hVU s))) := by
  rw [← Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE g F.obj U
    (projection X ((QuasicoherentSheaf.pullback g).obj F).obj) V hVU
    (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) le_rfl s)).trans ?_
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_self _ _ _ _)).trans ?_
  exact universalQuotient_app_pullbackSections X _ V _

/-- The preimage in $`P(g^* F)` of an open $`V \le g^{-1} U` of {lean}`X` lies in the preimage under
$`P(g^* F) \longrightarrow P(F)` of the preimage of {lean}`U` in $`P(F)`. -/
theorem projection_preimage_le_pullbackHom_preimage {U : Y.Opens} {V : X.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) :
    projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V ≤
      pullbackHom g F ⁻¹ᵁ projection Y F.obj ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, pullbackHom_projection, Scheme.Hom.comp_preimage]
  exact (projection X _).preimage_mono hVU

/-- *The comparison of twisting sheaves sends the pullback of $`s / 1` to $`g^* s / 1`.* For affine
opens {lean}`U` of {lean}`Y` and $`V \le g^{-1} U` of {lean}`X` and a section {lean}`s` of {lean}`F`
over {lean}`U`, the comparison {lean}`pullbackHomTwistingSheafHom g F 1` sends the pullback along
$`P(g^* F) \longrightarrow P(F)` of the section $`s / 1` of $`\mathcal{O}(1)` on $`P(F)` to the
section $`g^* s / 1` of $`\mathcal{O}(1)` on $`P(g^* F)`, over the preimage of {lean}`V`. -/
theorem pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (s : Γ(F.obj, U)) :
    (pullbackHomTwistingSheafHom g F 1).app _
      ((pullbackHom g F).pullbackSectionsLE _ (projection Y F.obj ⁻¹ᵁ U) _
        (projection_preimage_le_pullbackHom_preimage g F hVU)
        ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
          ((gradedSymmetricAlgebraXOneIso F).inv.app U s))) =
      (((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj
          F)).obj.relativeProjToTwistingSheaf Nat.cast_one).app V
        ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback g).obj F)).inv.app V
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) V
            (g.pullbackSectionsLE F.obj U V hVU s))) := by
  have hW : projection X ((QuasicoherentSheaf.pullback g).obj F).obj ⁻¹ᵁ V ≤
      (relativeProjPullbackIso g F).hom ⁻¹ᵁ
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjToBase ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, relativeProjPullbackIso_hom_relativeProjToBase]
  -- `pullbackHom g F` is the identification `P(g^* F) ≅ Proj_X (g^* Sym F)` followed by the base
  -- change of relative `Proj`, along which the comparison sends `s / 1` to `g^* s / 1`
  have hx : (pullbackHom g F).pullbackSectionsLE (twistingSheaf Y F.obj 1).obj
      (projection Y F.obj ⁻¹ᵁ U) _ (projection_preimage_le_pullbackHom_preimage g F hVU)
      ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
        ((gradedSymmetricAlgebraXOneIso F).inv.app U s)) =
      ((relativeProjPullbackIso g F).hom ≫
        relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g).pullbackSectionsLE
          (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1)
          (projection Y F.obj ⁻¹ᵁ U) _
          (hW.trans (Scheme.Hom.preimage_mono _
            (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage _ g hVU)))
      ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
        ((gradedSymmetricAlgebraXOneIso F).inv.app U s)) :=
    Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ (pullbackHom_def g F) _
  have hP := (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
    (relativeProjPullbackHom ((gradedSymmetricAlgebra Y).obj F) g)
    (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1)
    (projection Y F.obj ⁻¹ᵁ U) (relativeProjPullbackIso g F).hom _
    (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage _ g hVU)
    (relativeProjPullbackTwistingSheafHom ((gradedSymmetricAlgebra Y).obj F) g 1) hW
    ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf Nat.cast_one).app U
      ((gradedSymmetricAlgebraXOneIso F).inv.app U s))).trans (congrArg _
    (relativeProjPullbackTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf _ g
      1 Nat.cast_one (V := ⟨V, hV⟩) (U := ⟨U, hU⟩) hVU
      ((gradedSymmetricAlgebraXOneIso F).inv.app U s)))
  rw [pullbackHomTwistingSheafHom_def, hx]
  refine (congrArg (fun z ↦
    ((Scheme.Modules.pullbackCongr (relativeProjPullbackIso_hom g F)).hom.app
      (((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra Y).obj F)).obj.relativeProjTwistingSheaf 1) ≫
    CommMon.relativeProjTwistingSheafMap
      (A := ((gradedSymmetricAlgebra X).obj ((QuasicoherentSheaf.pullback g).obj F)).obj)
      (B := ((GradedQuasicoherentAlgebra.pullback g).obj ((gradedSymmetricAlgebra Y).obj F)).obj)
      ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g F)).hom
      (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso _ U) 1).app _ z) hP).trans ?_
  -- along the identification, `g^* s / 1` is carried to the section attached to the image of
  -- `g^* s` in `Sym¹ (g^* F)`
  refine (relativeProjTwistingSheafMap_app_pullbackSectionsLE g F ⟨V, hV⟩ _ hW).trans ?_
  exact congrArg _ (pullbackGradedSymmetricAlgebraIso_hom_app_pullbackSectionsLE g F hVU s)

/-- The two quotient maps in {forward}`pullbackHom_pullback_universalQuotient` agree on the pullback
of a section {lean}`s` of {lean}`F` over an affine open {lean}`U` of {lean}`Y`, restricted to the
preimage of an affine open $`V \le g^{-1} U` of {lean}`X`: both are the section $`g^* s / 1` of
$`\mathcal{O}(1)`. -/
private theorem pullbackHom_pullback_universalQuotient_app {U : Y.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(F.obj, U)) :
    (quotientOfMap F (pullbackHom_projection g F) ≫ pullbackHomTwistingSheafHom g F 1).app _
        ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU) s) =
      ((Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
        (Scheme.Modules.pullback (projection X _)).map
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
        universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj).app _
          ((projection X _ ≫ g).pullbackSectionsLE F.obj U _ ((projection X _).preimage_mono hVU)
            s) := by
  refine Eq.trans ?_ (universalQuotient_app_pullbackSectionsLE_comp g F hVU s).symm
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h := quotientOfMap_app_pullbackSectionsLE F (pullbackHom_projection g F) U
    ((projection X _).preimage_mono hVU) s
  have he := congrArg (fun x ↦ (pullbackHom g F).pullbackSectionsLE _ _ _
    (projection_preimage_le_pullbackHom_preimage g F hVU) x)
    (universalQuotient_app_pullbackSections Y F.obj U s)
  exact (congrArg (fun x ↦ (pullbackHomTwistingSheafHom g F 1).app _ x) (h.trans he)).trans
    (pullbackHomTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf g F hU hV hVU s)

/-- *The base change $`P(g^* F) \longrightarrow P(F)` pulls the tautological quotient back to the
tautological quotient.* Through the identifications of pullbacks along
$`P(g^* F) \longrightarrow P(F) \longrightarrow Y` and
$`P(g^* F) \longrightarrow X \longrightarrow Y`, the pullback of
$`\pi^* F \longrightarrow \mathcal{O}(1)` followed by the comparison of twists
{lean}`pullbackHomTwistingSheafHom g F 1` is the tautological quotient
$`\pi^* g^* F \longrightarrow \mathcal{O}(1)` of $`P(g^* F)`.
-/
@[reassoc]
theorem pullbackHom_pullback_universalQuotient :
    quotientOfMap F (pullbackHom_projection g F) ≫ pullbackHomTwistingSheafHom g F 1 =
      (Scheme.Modules.pullbackComp (projection X _) g).inv.app F.obj ≫
        (Scheme.Modules.pullback (projection X _)).map
          ((QuasicoherentSheaf.pullbackCompιIso g).inv.app F) ≫
          universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj := by
  rw [QuasicoherentSheaf.pullbackCompιIso_inv_app]
  exact Scheme.Modules.pullback_comp_hom_ext_of_isAffineOpen (projection X _) g
    fun U hU V hV hVU s ↦ pullbackHom_pullback_universalQuotient_app g F hU hV hVU s

/-- The universal quotient commutes with base change under the canonical source and twist
comparisons. -/
@[reassoc]
theorem pullbackHom_pullback_universalQuotient_comp_pullbackHomTwistingSheafIso_hom :
    let π := projection Y F.obj
    let π' := projection X ((QuasicoherentSheaf.pullback g).obj F).obj
    let m := pullbackHom g F
    (Scheme.Modules.pullback m).map (universalQuotient Y F.obj) ≫
        (pullbackHomTwistingSheafIso g F 1).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq
          (⟨pullbackHom_projection g F⟩ : CommSq m π' π g)).hom.app F.obj ≫
        (Scheme.Modules.pullback π').map (eqToHom (QuasicoherentSheaf.pullback_obj_obj g F).symm) ≫
        universalQuotient X ((QuasicoherentSheaf.pullback g).obj F).obj := by
  intro π π' m
  have h := pullbackHom_pullback_universalQuotient g F
  rw [quotientOfMap_def, QuasicoherentSheaf.pullbackCompιIso_inv_app] at h
  have hc := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app
    (⟨pullbackHom_projection g F⟩ : CommSq m π' π g) F.obj
  rw [pullbackHomTwistingSheafIso_hom]
  refine Eq.trans ?_ (congrArg (· ≫ _) hc).symm
  simp only [Category.assoc] at h ⊢
  exact (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp m π).app F.obj)).mp
    ((Iso.inv_comp_eq ((Scheme.Modules.pullbackCongr (pullbackHom_projection g F)).app F.obj)).mp h)

end TwistingSheaf

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
