/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisting sheaves of the relative $`\operatorname{Proj}` of a pulled-back graded algebra

Let $`g : X \longrightarrow Y` be a morphism of schemes, $`A` a graded quasicoherent algebra on
$`Y`, and $`h : \operatorname{Proj}_X(g^* A) \longrightarrow \operatorname{Proj}_Y(A)` the
projection
{forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`relativeProjPullbackHom A g`
of the relative $`\operatorname{Proj}` of $`g^* A` onto that of $`A`. This file constructs the
comparison morphism of twisting sheaves

$`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)`

({forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom)}`GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom`),
for every $`n \in \mathbb{Z}`.

Over affine opens $`V \le g^{-1} U`, the chart
$`\operatorname{Proj} (\bigoplus n, \Gamma(g^* A_n, V))` maps to the chart
$`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U))` by
{name (full := AlgebraicGeometry.Proj.map)}`Proj.map` of the pullback of sections, and the twisting
sheaves of the charts are related by {name}`AlgebraicGeometry.Proj.twistingSheafMap`. Composing with
the projection of the glued twisting sheaf $`\mathcal{O}_A(n)` to the chart over $`U` gives
morphisms $`\mathcal{O}_A(n) \longrightarrow h_* (\iota_V)_* \mathcal{O}(n)`
({forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTwistingSheafChartHom)}`relativeProjTwistingSheafChartHom`).
They are compatible with restriction in $`V`
({forward}`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTwistingSheafChartHom_comp_transition`)
and in $`U`
({forward}`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTwistingSheafChartHom_eq_of_le`),
hence do not depend on $`U`
({forward}`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTwistingSheafChartHom_eq`):
two choices agree on the charts over common basic opens, which cover the chart over $`V`. Their
adjoints form a compatible family over the affine opens of $`X` lying over some affine open of $`Y`,
which is a downward closed set of charts covering the relative $`\operatorname{Proj}` of $`g^* A`,
so they glue by {name}`TauCeti.ModulesGlueData.liftOfCover`.

## Main definitions

* {forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom A g n`:
  the comparison $`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom_π)}`GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom_π`:
  over the chart of an affine open $`V \le g^{-1} U`, the comparison is adjoint to the map of
  twisting sheaves induced by pullback of sections from $`U` to $`V`.
* {forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjPullbackTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf)}`relativeProjPullbackTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf`
  (in
  {forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`GradedQuasicoherentAlgebra`):
  the comparison sends the pullback of the section $`b / 1` attached to $`b \in \Gamma(A_j, U)` to
  the section attached to the pullback of $`b`, over the preimage of every affine open
  $`V \le g^{-1} U`.

## References

* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3)

The chart comparison and its gluing are adapted from the [relative Proj base-change
formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/8bf602f6c2bed52e7e390df1ba2c2de30f8a6dfb)
by [roed-math](https://github.com/roed-math).
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

universe u

namespace GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y) (n : ℤ)

/-- The comparison of twisting sheaves over affine opens $`V \le g^{-1} U`: the projection of
$`\mathcal{O}_A(n)` to the chart over {lean}`U` followed by the map of twisting sheaves along
$`\operatorname{Proj} (\bigoplus n, \Gamma(g^* A_n, V)) \longrightarrow \operatorname{Proj} (\bigoplus n, \Gamma(A_n, U))`,
as a morphism $`\mathcal{O}_A(n) \longrightarrow h_* (\iota_V)_* \mathcal{O}(n)`. -/
noncomputable def relativeProjTwistingSheafChartHom {V : X.AffineZariskiSite}
    {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    A.obj.relativeProjTwistingSheaf n ⟶
      (Scheme.Modules.pushforward (relativeProjPullbackHom A g)).obj
        ((Scheme.Modules.pushforward (((pullback g).obj A).obj.relativeProjCover.f V)).obj
          (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n)) :=
  (A.obj.relativeProjTwistingSheafGlueData n).π U ≫
    (Scheme.Modules.pushforward (A.obj.relativeProjCover.f U)).map
      (Proj.twistingSheafMap (A.pullbackGradedSectionsGradedHom g hV)
        (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) n) ≫
    (Scheme.Modules.pushforwardComp (Proj.map (A.pullbackGradedSectionsGradedHom g hV)
        (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property))
        (A.obj.relativeProjCover.f U)).hom.app
        (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n) ≫
    (Scheme.Modules.pushforwardCongr
      (relativeProjCover_f_relativeProjPullbackHom A g V U hV).symm).hom.app
        (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n) ≫
    (Scheme.Modules.pushforwardComp (((pullback g).obj A).obj.relativeProjCover.f V)
      (relativeProjPullbackHom A g)).inv.app
        (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n)

/-- On sections over {lean}`W`, the chart comparison is the map of twisting sheaves applied to the
projection of the section to the chart over {lean}`U`, restricted along
$`\iota_V^{-1} h^{-1} W = (\operatorname{Proj.map})^{-1} \iota_U^{-1} W`. -/
theorem relativeProjTwistingSheafChartHom_app_apply {V : X.AffineZariskiSite}
    {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) (W : A.obj.relativeProj.Opens)
    (s : Γ(A.obj.relativeProjTwistingSheaf n, W)) :
    (A.relativeProjTwistingSheafChartHom g n hV).app W s =
      (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n).presheaf.map
        (eqToHom (show ((pullback g).obj A).obj.relativeProjCover.f V ⁻¹ᵁ
            relativeProjPullbackHom A g ⁻¹ᵁ W =
          Proj.map (A.pullbackGradedSectionsGradedHom g hV)
            (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) ⁻¹ᵁ
            A.obj.relativeProjCover.f U ⁻¹ᵁ W from
          congrArg (fun f ↦ f ⁻¹ᵁ W) (relativeProjCover_f_relativeProjPullbackHom A g V U hV))).op
        ((Proj.twistingSheafMap (A.pullbackGradedSectionsGradedHom g hV)
          (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) n).app
            (A.obj.relativeProjCover.f U ⁻¹ᵁ W)
          (((A.obj.relativeProjTwistingSheafGlueData n).π U).app W s)) :=
  (rfl)

/-- The chart comparison over $`V \le g^{-1} U'` does not change when {lean}`U'` is replaced by an
affine open {lean}`U` of {lean}`Y` of which it is a basic open. -/
private theorem relativeProjTwistingSheafChartHom_eq_of_le {V : X.AffineZariskiSite}
    {U U' : Y.AffineZariskiSite} (i : U' ⟶ U)
    (hV' : V.toOpens ≤ g ⁻¹ᵁ U'.toOpens) :
    A.relativeProjTwistingSheafChartHom g n
        (hV'.trans (g.preimage_mono (toOpens_mono (leOfHom i)))) =
      A.relativeProjTwistingSheafChartHom g n hV' := by
  let hV := hV'.trans (g.preimage_mono (toOpens_mono (leOfHom i)))
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine (A.relativeProjTwistingSheafChartHom_app_apply g n hV W s).trans
    (Eq.trans ?_ (A.relativeProjTwistingSheafChartHom_app_apply g n hV' W s).symm)
  have key := ((A.obj.relativeProjTwistingSheafGlueData n).transition_app_apply i W
    (((A.obj.relativeProjTwistingSheafGlueData n).π U).app W s)).symm.trans
      ((A.obj.relativeProjTwistingSheafGlueData n).transition_app_π_app i W s)
  have h1 := (Proj.twistingSheafMap_app_apply_res_of_eq_comp
    (A.obj.restrictGradedSectionsGradedHom ((toOpensFunctor Y).map i))
    (A.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
    (A.pullbackGradedSectionsGradedHom g hV')
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV' U'.property V.property) _ _
    (pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom g A
      ((toOpensFunctor Y).map i) hV').symm n (V := A.obj.relativeProjCover.f U ⁻¹ᵁ W)
    (V' := A.obj.relativeProjCover.f U' ⁻¹ᵁ W)
    (W := ((pullback g).obj A).obj.relativeProjCover.f V ⁻¹ᵁ relativeProjPullbackHom A g ⁻¹ᵁ W)
    (congrArg (fun f ↦ f ⁻¹ᵁ W) (relativeProjCover_f_relativeProjPullbackHom A g V U hV))
    (congrArg (fun f ↦ f ⁻¹ᵁ W) (relativeProjCover_f_relativeProjPullbackHom A g V U' hV'))
    (congrArg (fun f ↦ f ⁻¹ᵁ W)
      (A.obj.relativeProjGluingData_functor_map_comp_relativeProjCover_f i).symm)
    (((A.obj.relativeProjTwistingSheafGlueData n).π U).app W s))
  refine h1.trans ?_
  exact congrArg (fun t ↦ (Proj.twistingSheaf
    (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n).presheaf.map (eqToHom _).op
      ((Proj.twistingSheafMap (A.pullbackGradedSectionsGradedHom g hV')
        (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV' U'.property V.property) n).app
          (A.obj.relativeProjCover.f U' ⁻¹ᵁ W) t)) key

/-- The chart comparisons are compatible with the transition maps of the twisting sheaf of the
relative {name}`Proj` of $`g^* A`. -/
private theorem relativeProjTwistingSheafChartHom_comp_transition {V V' : X.AffineZariskiSite}
    {U : Y.AffineZariskiSite} (a : V' ⟶ V)
    (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    A.relativeProjTwistingSheafChartHom g n hV ≫
        (Scheme.Modules.pushforward (relativeProjPullbackHom A g)).map
          ((((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).transition a) =
      A.relativeProjTwistingSheafChartHom g n ((toOpens_mono (leOfHom a)).trans hV) := by
  let hV' := (toOpens_mono (leOfHom a)).trans hV
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h1 := Proj.twistingSheafMap_app_apply_res_of_eq_comp
    (A.pullbackGradedSectionsGradedHom g hV)
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property)
    (((pullback g).obj A).obj.restrictGradedSectionsGradedHom ((toOpensFunctor X).map a))
    (((pullback g).obj A).obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor a)
    (A.pullbackGradedSectionsGradedHom g hV')
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV' U.property V'.property)
    (restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom g A hV
      ((toOpensFunctor X).map a)).symm n
    (V := A.obj.relativeProjCover.f U ⁻¹ᵁ W)
    (V' := ((pullback g).obj A).obj.relativeProjCover.f V ⁻¹ᵁ relativeProjPullbackHom A g ⁻¹ᵁ W)
    (W := ((pullback g).obj A).obj.relativeProjCover.f V' ⁻¹ᵁ relativeProjPullbackHom A g ⁻¹ᵁ W)
    (congrArg (fun f ↦ f ⁻¹ᵁ W) (relativeProjCover_f_relativeProjPullbackHom A g V' U hV'))
    (congrArg (fun f ↦ f ⁻¹ᵁ relativeProjPullbackHom A g ⁻¹ᵁ W)
      (((pullback g).obj A).obj.relativeProjGluingData_functor_map_comp_relativeProjCover_f a).symm)
    (congrArg (fun f ↦ f ⁻¹ᵁ W) (relativeProjCover_f_relativeProjPullbackHom A g V U hV))
    (((A.obj.relativeProjTwistingSheafGlueData n).π U).app W s)
  -- as in `relativeProjTwistingSheafChartHom_eq` below, the section is stated over `h⁻¹ W`
  let t : Γ((Scheme.Modules.pushforward (((pullback g).obj A).obj.relativeProjCover.f V)).obj
      (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n),
      relativeProjPullbackHom A g ⁻¹ᵁ W) := (A.relativeProjTwistingSheafChartHom g n hV).app W s
  have h2 := (((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).transition_app_apply a
    (relativeProjPullbackHom A g ⁻¹ᵁ W) t
  have h3 := A.relativeProjTwistingSheafChartHom_app_apply g n hV' W s
  have h4 := A.relativeProjTwistingSheafChartHom_app_apply g n hV W s
  refine h2.trans (Eq.trans ?_ (h3.trans h1).symm)
  exact congrArg (fun t ↦
    ((((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).obj V').presheaf.map
    (eqToHom _).op (((((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).map a).app
      (((pullback g).obj A).obj.relativeProjCover.f V ⁻¹ᵁ relativeProjPullbackHom A g ⁻¹ᵁ W) t)) h4

/-- *The chart comparison does not depend on the affine open of {lean}`Y`* below which {lean}`V`
lies. -/
private theorem relativeProjTwistingSheafChartHom_eq {V : X.AffineZariskiSite}
    {U₁ U₂ : Y.AffineZariskiSite} (h₁ : V.toOpens ≤ g ⁻¹ᵁ U₁.toOpens)
    (h₂ : V.toOpens ≤ g ⁻¹ᵁ U₂.toOpens) :
    A.relativeProjTwistingSheafChartHom g n h₁ = A.relativeProjTwistingSheafChartHom g n h₂ := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  let x : Γ((Scheme.Modules.pushforward (((pullback g).obj A).obj.relativeProjCover.f V)).obj
      (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n),
      relativeProjPullbackHom A g ⁻¹ᵁ W) := (A.relativeProjTwistingSheafChartHom g n h₁).app W s
  let y : Γ((Scheme.Modules.pushforward (((pullback g).obj A).obj.relativeProjCover.f V)).obj
      (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n),
      relativeProjPullbackHom A g ⁻¹ᵁ W) := (A.relativeProjTwistingSheafChartHom g n h₂).app W s
  -- sections of the pushforward along `h` over `W` are sections over `h⁻¹ W`; stating them so
  -- keeps the unifier from unfolding the pushforwards below
  change x = y
  refine ModulesGlueData.eq_of_transition_app_eq_of_le_cover
    (((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n)
    (fun i W hW ↦
      (((pullback g).obj A).obj.bijective_relativeProjTwistingSheafGlueData_map_app n i W hW).1)
    {k | ∃ U : Y.AffineZariskiSite, U ≤ U₁ ∧ U ≤ U₂ ∧ k.toOpens ≤ g ⁻¹ᵁ U.toOpens}
    (fun f ⟨U, hU₁, hU₂, hk⟩ ↦ ⟨U, hU₁, hU₂, (toOpens_mono (leOfHom f)).trans hk⟩) ?_
    fun k ⟨U, hU₁, hU₂, hk⟩ a ↦ ?_
  · rintro _ ⟨z, rfl⟩
    have hz : ((pullback g).obj A).obj.relativeProjCover.f V z ∈
        ((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens := by
      rw [CommMon.relativeProjToBase_preimage _ V]
      exact ⟨z, rfl⟩
    obtain ⟨l, hl, -, hl₁, hl₂⟩ :=
      g.exists_affinePair_le (i := ⟨(V, U₁), h₁⟩) (j := ⟨(V, U₂), h₂⟩) le_rfl le_rfl hz
    refine ⟨l.val.1, ⟨l.val.2, hl₁.2, hl₂.2, l.property⟩, ?_⟩
    -- the charts of the glued twisting sheaf are by definition those of the relative `Proj`
    change _ ∈ (((pullback g).obj A).obj.relativeProjCover.f l.val.1).opensRange
    rw [← CommMon.relativeProjToBase_preimage _ l.val.1]
    exact hl
  · have e₁ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · W)
      (A.relativeProjTwistingSheafChartHom_comp_transition g n a h₁)) s
    have e₂ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · W)
      (A.relativeProjTwistingSheafChartHom_comp_transition g n a h₂)) s
    have e₃ := (A.relativeProjTwistingSheafChartHom_eq_of_le g n (homOfLE hU₁) hk).trans
      (A.relativeProjTwistingSheafChartHom_eq_of_le g n (homOfLE hU₂) hk).symm
    exact e₁.trans ((congrArg (fun φ ↦ (Scheme.Modules.Hom.app φ W) s) e₃).trans e₂.symm)

/-- The morphism $`h^* \mathcal{O}(n) \longrightarrow (\iota_V)_* \mathcal{O}(n)` adjoint to
{name}`relativeProjTwistingSheafChartHom`, for an affine open {lean}`V` of {lean}`X` lying over some
affine open of {lean}`Y`. -/
private noncomputable def pullbackRelativeProjTwistingSheafChartHom {V : X.AffineZariskiSite}
    (hV : ∃ U : Y.AffineZariskiSite, V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    (Scheme.Modules.pullback (relativeProjPullbackHom A g)).obj
        (A.obj.relativeProjTwistingSheaf n) ⟶
      (Scheme.Modules.pushforward (((pullback g).obj A).obj.relativeProjCover.f V)).obj
        (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm
    (A.relativeProjTwistingSheafChartHom g n hV.choose_spec)

/-- Transposes along $`f^* \dashv f_*` of equal morphisms with equal data are equal. The value of
{name}`pullbackRelativeProjTwistingSheafChartHom` and the statements below write the same data with
different instance proofs, or through the charts and through the gluing diagram; this lemma lets
the kernel compare the data one at a time, instead of comparing the transposes themselves, which
unfolds both. -/
private theorem homEquiv_symm_heq {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {M : Y.Modules} {M' : Y'.Modules} {N : X.Modules} {N' : X'.Modules}
    {x : M ⟶ (Scheme.Modules.pushforward f).obj N}
    {x' : M' ⟶ (Scheme.Modules.pushforward f').obj N'}
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') (hM : M ≍ M') (hN : N ≍ N') (hx : x ≍ x') :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm x ≍
      ((Scheme.Modules.pullbackPushforwardAdjunction f').homEquiv M' N').symm x' := by
  subst hX hY
  cases hf
  cases hM
  cases hN
  cases hx
  rfl

/-- The morphism {name}`pullbackRelativeProjTwistingSheafChartHom` is adjoint to the chart
comparison for any affine open {lean}`U` of {lean}`Y` with $`V \le g^{-1} U`. -/
private theorem pullbackRelativeProjTwistingSheafChartHom_eq {V : X.AffineZariskiSite}
    (hV : ∃ U : Y.AffineZariskiSite, V.toOpens ≤ g ⁻¹ᵁ U.toOpens) {U : Y.AffineZariskiSite}
    (hU : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    A.pullbackRelativeProjTwistingSheafChartHom g n hV =
      ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm
        (A.relativeProjTwistingSheafChartHom g n hU) := by
  rw [pullbackRelativeProjTwistingSheafChartHom]
  exact eq_of_heq (homEquiv_symm_heq rfl rfl .rfl .rfl .rfl
    (heq_of_eq (A.relativeProjTwistingSheafChartHom_eq g n hV.choose_spec hU)))

/-- The morphisms {name}`pullbackRelativeProjTwistingSheafChartHom` are compatible with the
transition maps of the twisting sheaf of the relative {name}`Proj` of $`g^* A`. -/
private theorem pullbackRelativeProjTwistingSheafChartHom_comp_transition
    {V V' : X.AffineZariskiSite}
    (f : V' ⟶ V) (hV : ∃ U : Y.AffineZariskiSite, V.toOpens ≤ g ⁻¹ᵁ U.toOpens)
    (hV' : ∃ U : Y.AffineZariskiSite, V'.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    A.pullbackRelativeProjTwistingSheafChartHom g n hV ≫
        (((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).transition f =
      A.pullbackRelativeProjTwistingSheafChartHom g n hV' := by
  -- both sides are first written as transposes stated here, so that the naturality of the
  -- transpose and the compatibility of the chart comparisons apply without unfolding
  rw [A.pullbackRelativeProjTwistingSheafChartHom_eq g n hV hV.choose_spec,
    A.pullbackRelativeProjTwistingSheafChartHom_eq g n hV'
      ((toOpens_mono (leOfHom f)).trans hV.choose_spec)]
  exact (Adjunction.homEquiv_naturality_right_symm _ _ _).symm.trans
    (eq_of_heq (homEquiv_symm_heq rfl rfl .rfl .rfl .rfl
      (heq_of_eq (A.relativeProjTwistingSheafChartHom_comp_transition g n f hV.choose_spec))))

/-- *The comparison of twisting sheaves along the base change of a relative {name}`Proj`*: the
morphism $`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)` for the projection $`h` of
the relative {name}`Proj` of $`g^* A` onto that of {lean}`A`, glued from the chart comparisons over
the affine opens $`V \le g^{-1} U`. -/
noncomputable def relativeProjPullbackTwistingSheafHom :
    (Scheme.Modules.pullback (relativeProjPullbackHom A g)).obj
        (A.obj.relativeProjTwistingSheaf n) ⟶
      ((pullback g).obj A).obj.relativeProjTwistingSheaf n :=
  (((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).liftOfCover
    (((pullback g).obj A).obj.bijective_relativeProjTwistingSheafGlueData_map_app n)
    {V | ∃ U : Y.AffineZariskiSite, V.toOpens ≤ g ⁻¹ᵁ U.toOpens}
    (fun f ⟨U, hU⟩ ↦ ⟨U, (toOpens_mono (leOfHom f)).trans hU⟩)
    (exists_mem_opensRange_relativeProjCover_f A g)
    (fun _ ↦ A.pullbackRelativeProjTwistingSheafChartHom g n)
    fun f hV ↦ A.pullbackRelativeProjTwistingSheafChartHom_comp_transition g n f hV _

/-- Over the chart of an affine open $`V \le g^{-1} U`, the comparison of twisting sheaves is
adjoint to the map of twisting sheaves induced by pullback of sections from {lean}`U` to {lean}`V`.
-/
@[reassoc]
theorem relativeProjPullbackTwistingSheafHom_π {V : X.AffineZariskiSite}
    {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    relativeProjPullbackTwistingSheafHom A g n ≫
        (((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).π V =
      ((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm
        (A.relativeProjTwistingSheafChartHom g n hV) :=
  ((((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).liftOfCover_π
    (((pullback g).obj A).obj.bijective_relativeProjTwistingSheafGlueData_map_app n)
    {V | ∃ U : Y.AffineZariskiSite, V.toOpens ≤ g ⁻¹ᵁ U.toOpens}
    (fun f ⟨U, hU⟩ ↦ ⟨U, (toOpens_mono (leOfHom f)).trans hU⟩)
    (exists_mem_opensRange_relativeProjCover_f A g)
    (fun _ ↦ A.pullbackRelativeProjTwistingSheafChartHom g n)
    (fun f hV ↦ A.pullbackRelativeProjTwistingSheafChartHom_comp_transition g n f hV _)
    ⟨U, hV⟩).trans (A.pullbackRelativeProjTwistingSheafChartHom_eq g n _ hV)

/-- *The comparison of twisting sheaves sends $`b / 1` to $`g^* b / 1`.* For affine opens {lean}`U`
of {lean}`Y` and $`V \le g^{-1} U` of {lean}`X` and $`b \in \Gamma(A_j, U)`, the comparison
$`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)` sends the pullback of the section of
$`\mathcal{O}_A(n)` attached to {lean}`b` by the graded map, restricted to the preimage of
{lean}`V`, to the section of $`\mathcal{O}_{g^* A}(n)` attached to the pullback of {lean}`b` to
{lean}`V`. -/
theorem relativeProjPullbackTwistingSheafHom_app_pullbackSectionsLE_relativeProjToTwistingSheaf
    {j : ℕ} (h : (j : ℤ) = n) {V : X.AffineZariskiSite} {U : Y.AffineZariskiSite}
    (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) (b : Γ(A.obj.X j, U.toOpens)) :
    (relativeProjPullbackTwistingSheafHom A g n).app _
        ((relativeProjPullbackHom A g).pullbackSectionsLE (A.obj.relativeProjTwistingSheaf n)
          (A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens)
          (((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens)
          (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage A g hV)
          ((A.obj.relativeProjToTwistingSheaf h).app U.toOpens b)) =
      ((((pullback g).obj A).obj.relativeProjToTwistingSheaf h).app V.toOpens
        ((eqToHom (pullback_obj_obj_X g A j).symm).app V.toOpens
          (g.pullbackSectionsLE (A.obj.X j) U.toOpens V.toOpens hV b)) :
          Γ(((pullback g).obj A).obj.relativeProjTwistingSheaf n,
            ((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens)) := by
  -- both sides are sections over the chart of `V`, so it suffices to compare their projections
  -- to the chart, where the right-hand side is `g^* b / 1`
  have hW : ((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens ≤
      (Limits.colimit.ι ((pullback g).obj A).obj.relativeProjGluingData.functor V).opensRange :=
    (CommMon.relativeProjToBase_preimage _ V).le
  apply ((((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).bijective_π_app
    (((pullback g).obj A).obj.bijective_relativeProjTwistingSheafGlueData_map_app n) hW).injective
  refine Eq.trans ?_ (CommMon.π_app_relativeProjToTwistingSheaf_app ((pullback g).obj A).obj h V
    ((eqToHom (pullback_obj_obj_X g A j).symm).app V.toOpens
      (g.pullbackSectionsLE (A.obj.X j) U.toOpens V.toOpens hV b))).symm
  -- on the chart, the comparison is adjoint to the chart comparison over `U`; the relative `Proj`
  -- and its presentation as a colimit agree only up to unfolding, so the steps are chained with
  -- `Eq.trans` rather than rewritten
  refine (congr($(relativeProjPullbackTwistingSheafHom_π A g n hV).app
    (((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens)
    ((relativeProjPullbackHom A g).pullbackSectionsLE (A.obj.relativeProjTwistingSheaf n)
      (A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens)
      (((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens)
      (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage A g hV)
      ((A.obj.relativeProjToTwistingSheaf h).app U.toOpens b)))).trans ?_
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _)).trans ?_
  refine (Scheme.Modules.Hom.naturality_apply _ _ _).trans ?_
  have hA := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply
    (relativeProjPullbackHom A g)
    (((Scheme.Modules.pullbackPushforwardAdjunction _).homEquiv _ _).symm
      (A.relativeProjTwistingSheafChartHom g n hV)) (A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens)
    ((A.obj.relativeProjToTwistingSheaf h).app U.toOpens b)
  rw [Equiv.apply_symm_apply] at hA
  refine (congrArg (fun z : Γ((Scheme.Modules.pushforward
      (((pullback g).obj A).obj.relativeProjCover.f V)).obj
        (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n),
      relativeProjPullbackHom A g ⁻¹ᵁ A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens) ↦
    ((Scheme.Modules.pushforward (((pullback g).obj A).obj.relativeProjCover.f V)).obj
      (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens)
        n)).presheaf.map
          (homOfLE (relativeProjToBase_preimage_le_relativeProjPullbackHom_preimage A g hV)).op z)
    hA.symm).trans ?_
  refine (congrArg _ (relativeProjTwistingSheafChartHom_app_apply A g n hV _ _)).trans ?_
  -- the chart comparison sends the projection `b / 1` of the section attached to `b` to the
  -- fraction of the pullback of `b`
  have hB := CommMon.π_app_relativeProjToTwistingSheaf_app A.obj h U b
  have hC := Proj.twistingSheafMap_app_toTwistingSheaf (A.pullbackGradedSectionsGradedHom g hV)
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property)
    (Limits.colimit.ι A.obj.relativeProjGluingData.functor U ⁻¹ᵁ
      (A.obj.relativeProjToBase ⁻¹ᵁ U.toOpens))
    h ⟨DirectSum.of _ j b, A.obj.of_mem_gradedSectionsGrading j b⟩
  -- the twisting sheaves are typed through the cover of the relative `Proj` in `hB` and `hC`
  erw [hB, hC]
  exact congrArg (Proj.toTwistingSheaf _ h _) (Subtype.ext
    ((pullbackGradedSectionsGradedHom_apply g A hV _).trans (pullbackGradedSections_of g A hV j b)))

end GradedQuasicoherentAlgebra

end TauCeti.AlgebraicGeometry
