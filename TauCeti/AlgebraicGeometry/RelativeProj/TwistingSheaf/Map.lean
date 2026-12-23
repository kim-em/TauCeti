/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.Map
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# The morphism of twisting sheaves induced by a morphism of graded algebras

Let $`\varphi : B \longrightarrow A` be a morphism of graded algebras on a scheme $`X` with
quasi-coherent homogeneous components, inducing
$`\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B)`
({name}`CategoryTheory.CommMon.relativeProjMap`). Over every affine open $`U` of $`X`, the morphism
of projective spectra
$`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U)) \longrightarrow \operatorname{Proj} (\bigoplus n, \Gamma(B_n, U))`
induces a morphism of twisting sheaves ({name}`AlgebraicGeometry.Proj.twistingSheafMap`). This file
pushes them forward to morphisms
$`\mathcal{O}(n) \longrightarrow (\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B))_* (\iota_U)_* \mathcal{O}(n)`
on $`\operatorname{Proj}_X(B)`, the components from which the morphism
$`(\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B))^* \mathcal{O}(n) \longrightarrow \mathcal{O}(n)`
is glued. It is the relative form of the comparison morphism of Stacks, Lemma 27.11.5 (01N1), which
on affine charts is an isomorphism when every point of $`\operatorname{Proj}_X(A)` lies in some
$`D_+(\varphi b)` with $`b` of degree one, as for the graded map
$`\operatorname{Sym} A_1 \longrightarrow A` of an algebra generated in degree one.

## Main definitions

* {forward}`CategoryTheory.CommMon.relativeProjTwistingSheafMapChart` applied to φ, hφ, n and U:
  over the chart above an affine open $`U`, the morphism
  $`(\iota_U)_* \mathcal{O}(n) \longrightarrow (\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B))_* (\iota_U)_* \mathcal{O}(n)`
  induced by the morphism of twisting sheaves of
  $`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U)) \longrightarrow \operatorname{Proj} (\bigoplus n, \Gamma(B_n, U))`.
* {forward}`CategoryTheory.CommMon.relativeProjTwistingSheafMapComponent` applied to φ, hφ, n and U:
  its adjoint
  $`(\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B))^* \mathcal{O}(n) \longrightarrow (\iota_U)_* \mathcal{O}(n)`,
  precomposed with the projection of $`\mathcal{O}(n)`.
* {forward}`CategoryTheory.CommMon.relativeProjTwistingSheafMap` applied to φ, hφ and n: the glued
  morphism
  $`(\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B))^* \mathcal{O}(n) \longrightarrow \mathcal{O}(n)`.

## Main results

* {forward}`CategoryTheory.CommMon.relativeProjTwistingSheafMapChart_transition`: the chart
  components are compatible with the transition morphisms of the twisting sheaves of the charts, so
  that they glue.
* {forward}`CategoryTheory.CommMon.relativeProjTwistingSheafMap_comp_π`: the glued morphism,
  followed by the projection to a chart, is the adjoint chart component.
* {forward}`CategoryTheory.CommMon.homEquiv_relativeProjTwistingSheafMap_comp_π`: the morphism
  $`\mathcal{O}(n) \longrightarrow f_* \mathcal{O}(n)` adjoint to the glued morphism, followed by
  the projection to a chart, is the chart component.

## Implementation notes

The glued modules and the morphisms between them live on the {name}`CategoryTheory.Limits.colimit`
of the gluing diagram, which is the relative $`\operatorname{Proj}` only after unfolding
{name}`CategoryTheory.CommMon.relativeProj`, so the pushforwards and pullbacks along
{name}`CategoryTheory.CommMon.relativeProjMap` are stated with these colimits as explicit arguments,
and the computations on sections use {tactic}`erw` and explicit term chains rather than
{tactic}`simp`.

## References

* [The Stacks Project, Lemma 27.11.5 (01N1)](https://stacks.math.columbia.edu/tag/01N1)
* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
-/

public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} {A B : CommMon (GradedObject ℕ X.Modules)}
  [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (φ : B ⟶ A)
  (hφ : ∀ U : X.Opens, IsAffineOpen U →
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U)) (n : ℤ)

/-- Over the chart of $`\operatorname{Proj}_X(B)` above an affine open {lean}`U` of {name}`X`, the
morphism
$`(\iota_U)_* \mathcal{O}(n) \longrightarrow (\operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B))_* (\iota_U)_* \mathcal{O}(n)`
given by the morphism of twisting sheaves of
$`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U)) \longrightarrow \operatorname{Proj} (\bigoplus n, \Gamma(B_n, U))`.
-/
def relativeProjTwistingSheafMapChart (U : X.AffineZariskiSite) :
    (Scheme.Modules.pushforward (colimit.ι B.relativeProjGluingData.functor U)).obj
        ((B.relativeProjTwistingSheafGlueData n).obj U) ⟶
      (Scheme.Modules.pushforward (X := colimit A.relativeProjGluingData.functor)
        (Y := colimit B.relativeProjGluingData.functor) (CommMon.relativeProjMap φ hφ)).obj
        ((Scheme.Modules.pushforward (colimit.ι A.relativeProjGluingData.functor U)).obj
          ((A.relativeProjTwistingSheafGlueData n).obj U)) :=
  (Scheme.Modules.pushforward (colimit.ι B.relativeProjGluingData.functor U)).map
      (Proj.twistingSheafMap (CommMon.gradedSectionsGradedHom φ U.toOpens)
          (hφ U.toOpens U.property) n) ≫
    (Scheme.Modules.pushforwardComp
      (Proj.map (CommMon.gradedSectionsGradedHom φ U.toOpens) (hφ U.toOpens U.property))
      (colimit.ι B.relativeProjGluingData.functor U)).hom.app
        (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n) ≫
    (Scheme.Modules.pushforwardCongr (CommMon.ι_relativeProjMap φ hφ U).symm).hom.app
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n) ≫
    (Scheme.Modules.pushforwardComp (Z := colimit B.relativeProjGluingData.functor)
      (colimit.ι A.relativeProjGluingData.functor U) (CommMon.relativeProjMap φ hφ)).inv.app
        (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n)

/-- On sections, the chart component of the morphism of twisting sheaves is the morphism of
twisting sheaves of the chart, followed by the restriction along
$`\iota_U^{-1} f^{-1} W = (\operatorname{Proj.map} \_)^{-1} \iota_U^{-1} W`. -/
theorem relativeProjTwistingSheafMapChart_app_apply
    (U : X.AffineZariskiSite) (W : (colimit B.relativeProjGluingData.functor).Opens)
    (t : Γ(Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) n,
      colimit.ι B.relativeProjGluingData.functor U ⁻¹ᵁ W)) :
    (CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app W t =
      (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n).presheaf.map
        (eqToHom (show colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ
            CommMon.relativeProjMap φ hφ ⁻¹ᵁ W =
            Proj.map (CommMon.gradedSectionsGradedHom φ U.toOpens) (hφ U.toOpens U.property) ⁻¹ᵁ
              colimit.ι B.relativeProjGluingData.functor U ⁻¹ᵁ W from
          congrArg (· ⁻¹ᵁ W) (CommMon.ι_relativeProjMap φ hφ U))).op
        ((Proj.twistingSheafMap (CommMon.gradedSectionsGradedHom φ U.toOpens)
          (hφ U.toOpens U.property) n).app (colimit.ι B.relativeProjGluingData.functor U ⁻¹ᵁ W) t)
              :=
  (rfl)

/-- The chart components of the morphism of twisting sheaves are compatible with the transition
morphisms of the twisting sheaves of the charts. -/
theorem relativeProjTwistingSheafMapChart_transition
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    CommMon.relativeProjTwistingSheafMapChart φ hφ n V ≫
      (Scheme.Modules.pushforward (X := colimit A.relativeProjGluingData.functor)
        (Y := colimit B.relativeProjGluingData.functor) (CommMon.relativeProjMap φ hφ)).map
        ((A.relativeProjTwistingSheafGlueData n).transition i) =
      (B.relativeProjTwistingSheafGlueData n).transition i ≫
        CommMon.relativeProjTwistingSheafMapChart φ hφ n U := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  -- `relativeProjMap` is typed on `relativeProj`, the glued modules on `colimit _`, so the goal
  -- is not type-correct at instance transparency and `rw` cannot rewrite it
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app,
    ModulesGlueData.transition_app_apply]
  refine Eq.trans ?_ (congrArg
    (fun x ↦ (CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app W x)
    ((B.relativeProjTwistingSheafGlueData n).transition_app_apply i W t)).symm
  -- by `relativeProjTwistingSheafMapChart_app_apply` and `relativeProjTwistingSheafGlueData_map`
  -- (both by definition), both sides are restrictions of morphisms of twisting sheaves of the
  -- charts along the two equal composites `res ∘ φ_V = φ_U ∘ res`
  exact Proj.res_twistingSheafMap_app_res_of_comp_eq _ (hφ V.toOpens V.property) _
    (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i) _
    (B.irrelevant_le_map_restrictGradedSections_toOpensFunctor i) _ (hφ U.toOpens U.property)
    (CommMon.gradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom φ
      ((Scheme.AffineZariskiSite.toOpensFunctor X).map i)).symm n _ _ _ _ t

/-- The composites of the projections of $`\mathcal{O}(n)` on $`\operatorname{Proj}_X(B)` with the
chart components of the morphism of twisting sheaves are compatible with the transition morphisms of
the charts of $`\operatorname{Proj}_X(A)`. -/
theorem π_relativeProjTwistingSheafMapChart_transition
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (B.relativeProjTwistingSheafGlueData n).π V ≫
      CommMon.relativeProjTwistingSheafMapChart φ hφ n V ≫
        (Scheme.Modules.pushforward (X := colimit A.relativeProjGluingData.functor)
          (Y := colimit B.relativeProjGluingData.functor) (CommMon.relativeProjMap φ hφ)).map
          ((A.relativeProjTwistingSheafGlueData n).transition i) =
      (B.relativeProjTwistingSheafGlueData n).π U ≫
        CommMon.relativeProjTwistingSheafMapChart φ hφ n U := by
  rw [CommMon.relativeProjTwistingSheafMapChart_transition, ModulesGlueData.π_transition_assoc]

/-- Over the chart of $`\operatorname{Proj}_X(A)` above an affine open {lean}`U` of {name}`X`, the
morphism $`f^* \mathcal{O}(n) \longrightarrow (\iota_U)_* \mathcal{O}(n)` adjoint to the chart
component of the morphism of twisting sheaves. -/
def relativeProjTwistingSheafMapComponent (U : X.AffineZariskiSite) :
    (Scheme.Modules.pullback (X := colimit A.relativeProjGluingData.functor)
        (Y := colimit B.relativeProjGluingData.functor) (CommMon.relativeProjMap φ hφ)).obj
        (B.relativeProjTwistingSheafGlueData n).glued ⟶
      (Scheme.Modules.pushforward (colimit.ι A.relativeProjGluingData.functor U)).obj
        ((A.relativeProjTwistingSheafGlueData n).obj U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (X := colimit A.relativeProjGluingData.functor)
    (Y := colimit B.relativeProjGluingData.functor)
    (CommMon.relativeProjMap φ hφ)).homEquiv _ _).symm
      ((B.relativeProjTwistingSheafGlueData n).π U ≫
        CommMon.relativeProjTwistingSheafMapChart φ hφ n U)

/-- The adjoint chart components of the morphism of twisting sheaves are compatible with the
transition morphisms of the charts of $`\operatorname{Proj}_X(A)`. -/
theorem relativeProjTwistingSheafMapComponent_transition
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    CommMon.relativeProjTwistingSheafMapComponent φ hφ n V ≫
        (A.relativeProjTwistingSheafGlueData n).transition i =
      CommMon.relativeProjTwistingSheafMapComponent φ hφ n U := by
  rw [CommMon.relativeProjTwistingSheafMapComponent, CommMon.relativeProjTwistingSheafMapComponent,
    ← Adjunction.homEquiv_naturality_right_symm, Category.assoc,
    CommMon.π_relativeProjTwistingSheafMapChart_transition]

/-- *The morphism of twisting sheaves induced by a morphism of graded algebras*: for
$`\varphi : B \longrightarrow A` inducing
$`f : \operatorname{Proj}_X(A) \longrightarrow \operatorname{Proj}_X(B)`, the morphism
$`f^* \mathcal{O}(n) \longrightarrow \mathcal{O}(n)` glued from the morphisms of twisting sheaves of
the charts
$`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U)) \longrightarrow \operatorname{Proj} (\bigoplus n, \Gamma(B_n, U))`.
-/
def relativeProjTwistingSheafMap :
    (Scheme.Modules.pullback (CommMon.relativeProjMap φ hφ)).obj (B.relativeProjTwistingSheaf n) ⟶
      A.relativeProjTwistingSheaf n :=
  (A.relativeProjTwistingSheafGlueData n).lift
    (CommMon.relativeProjTwistingSheafMapComponent φ hφ n)
    (CommMon.relativeProjTwistingSheafMapComponent_transition φ hφ n)

/-- The glued morphism of twisting sheaves, followed by the projection of $`\mathcal{O}(n)` on
$`\operatorname{Proj}_X(A)` to a chart, is the adjoint chart component. -/
@[simp]
theorem relativeProjTwistingSheafMap_comp_π
    (U : X.AffineZariskiSite) :
    CommMon.relativeProjTwistingSheafMap φ hφ n ≫ (A.relativeProjTwistingSheafGlueData n).π U =
      CommMon.relativeProjTwistingSheafMapComponent φ hφ n U :=
  (A.relativeProjTwistingSheafGlueData n).lift_π _
    (CommMon.relativeProjTwistingSheafMapComponent_transition φ hφ n) U

/-- The morphism $`\mathcal{O}(n) \longrightarrow f_* \mathcal{O}(n)` adjoint to the glued morphism
of twisting sheaves, followed by the projection of $`\mathcal{O}(n)` on $`\operatorname{Proj}_X(A)`
to a chart, is the chart component. -/
@[simp]
theorem homEquiv_relativeProjTwistingSheafMap_comp_π
    (U : X.AffineZariskiSite) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (X := colimit A.relativeProjGluingData.functor)
      (Y := colimit B.relativeProjGluingData.functor) (CommMon.relativeProjMap φ hφ)).homEquiv _ _
        (CommMon.relativeProjTwistingSheafMap φ hφ n)) ≫
      (Scheme.Modules.pushforward (X := colimit A.relativeProjGluingData.functor)
        (Y := colimit B.relativeProjGluingData.functor) (CommMon.relativeProjMap φ hφ)).map
        ((A.relativeProjTwistingSheafGlueData n).π U) =
      (B.relativeProjTwistingSheafGlueData n).π U ≫
        CommMon.relativeProjTwistingSheafMapChart φ hφ n U := by
  -- `relativeProjMap` is typed on `relativeProj`, the glued modules on `colimit _`, so the
  -- naturality of the adjunction is applied as a term rather than by `rw`
  exact ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv_naturality_right _ _).symm.trans
    ((congrArg ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _)
      (CommMon.relativeProjTwistingSheafMap_comp_π φ hφ n U)).trans
      (Equiv.apply_symm_apply _ _))

end

end CategoryTheory.CommMon
