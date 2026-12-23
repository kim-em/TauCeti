/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.TwistingSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisting sheaves of a relative $`\operatorname{Proj}` commute with base change

Let $`g : X \longrightarrow Y` be a morphism of schemes, $`A` a graded quasicoherent algebra on
$`Y`, and $`h : \operatorname{Proj}_X(g^* A) \longrightarrow \operatorname{Proj}_Y(A)` the
projection
{forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`relativeProjPullbackHom A g`,
which makes the relative $`\operatorname{Proj}` of $`g^* A` the base change of that of $`A` along
$`g`
({name}`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isPullback_relativeProjPullbackHom`).
This file proves that the comparison of twisting sheaves
$`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)`
({forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`relativeProjPullbackTwistingSheafHom`)
is an isomorphism for every $`n \in \mathbb{Z}`
({forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isIso_relativeProjPullbackTwistingSheafHom)}`isIso_relativeProjPullbackTwistingSheafHom`),
with no flatness, finiteness or degree-one hypothesis, and whatever the degree-zero part of $`A`.

Isomorphisms of modules are local, so it suffices to pull the comparison back to the charts
$`\iota_V : \operatorname{Proj}(\bigoplus_n \Gamma(g^* A_n, V)) \longrightarrow \operatorname{Proj}_X(g^* A)`
over the affine opens $`V \le g^{-1} U` of $`X`, with $`U` an affine open of $`Y`. Followed by the
restriction isomorphism of $`\mathcal{O}_{g^* A}(n)` on the chart, the pulled-back comparison is the
transpose of the chart comparison
{forward_lean (ns := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra)}`relativeProjTwistingSheafChartHom`.
Moving the transposes across the commutative square $`\iota_V \gg h = p \gg \iota_U`, with $`p` a
map {name}`AlgebraicGeometry.Proj.map`
({name}`AlgebraicGeometry.Scheme.Modules.isIso_homEquiv_symm_homEquiv_symm_of_comm`), this transpose
is the pullback of the restriction isomorphism of $`\mathcal{O}_A(n)` on the chart over $`U`,
followed by the comparison of twisting sheaves along
$`\operatorname{Proj}(\bigoplus_n \Gamma(g^* A_n, V)) \longrightarrow \operatorname{Proj}(\bigoplus_n \Gamma(A_n, U))`.
Since the graded ring of sections of $`g^* A` over $`V` is the base change of that of $`A` over $`U`
({name (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isBaseChange_pullbackGradedSections)}`isBaseChange_pullbackGradedSections`),
the latter is an isomorphism by
{name}`AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isIso_relativeProjPullbackTwistingSheafHom)}`GradedQuasicoherentAlgebra.isIso_relativeProjPullbackTwistingSheafHom`:
  the comparison $`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)` is an isomorphism.

## Implementation notes

The transposes are computed in separate lemmas: the charts of the relative $`\operatorname{Proj}`
are indexed by the index type of its open cover, which is
{name (full := AlgebraicGeometry.Scheme.AffineZariskiSite)}`Scheme.AffineZariskiSite` only after
unfolding, so the kernel needs long definitional unfoldings to identify the same morphisms written
through the cover and through the gluing diagram, and a single proof exceeds its time limit.

## References

* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3)
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

universe u

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y) (n : ℤ)

/-- Transport of the invertibility of a transpose $`f^* M \longrightarrow N` along equalities of its
data. The same transposes are written through the charts of the relative {name}`Proj`, through the
gluing diagram and through {name}`Proj` of the graded sections. The kernel compares two such
transposes by unfolding both, which takes minutes, but compares their data one at a time quickly.
The uses below name the schemes {lean}`X` and {lean}`X'` so that they are written exactly as in the
statements being compared. -/
private theorem isIso_homEquiv_symm_congr {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {M : Y.Modules} {M' : Y'.Modules} {N : X.Modules} {N' : X'.Modules}
    {x : M ⟶ (Scheme.Modules.pushforward f).obj N}
    {x' : M' ⟶ (Scheme.Modules.pushforward f').obj N'}
    (h : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm x))
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') (hM : M ≍ M') (hN : N ≍ N') (hx : x ≍ x') :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f').homEquiv M' N').symm x') := by
  subst hX hY
  cases hf
  cases hM
  cases hN
  cases hx
  exact h

/-- The morphism of twisting sheaves along
$`\operatorname{Proj}(\bigoplus_n \Gamma(g^* A_n, V)) \longrightarrow \operatorname{Proj}(\bigoplus_n \Gamma(A_n, U))`
is adjoint to an isomorphism, since this morphism is a base change. -/
private theorem isIso_homEquiv_symm_twistingSheafMap {V : X.AffineZariskiSite}
    {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction
      (Proj.map (A.pullbackGradedSectionsGradedHom g hV)
        (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property))).homEquiv
      (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens) n)
      (Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n)).symm
        (Proj.twistingSheafMap (A.pullbackGradedSectionsGradedHom g hV)
          (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) n)) := by
  let := (g.appLE U.toOpens V.toOpens hV).hom.toAlgebra
  let := algebraPullbackGradedSections g A hV
  have := isScalarTower_pullbackGradedSections g A hV
  have h := Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange _
    (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) _
    (isBaseChange_pullbackGradedSections g A hV U.property V.property) n
  -- the comparison `Proj.pullbackTwistingSheafMap` is by definition this transpose
  rwa [← (Equiv.symm_apply_eq _).mpr ((Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap
    _ _ n).symm.trans (Adjunction.homEquiv_unit _ _ _ _).symm)] at h

/-- The transpose of the chart comparison over $`V \le g^{-1} U`, along $`h` and then along the
chart $`\iota_V`, is an isomorphism. -/
private theorem isIso_homEquiv_symm_relativeProjTwistingSheafChartHom {V : X.AffineZariskiSite}
    {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction
      (((pullback g).obj A).obj.relativeProjCover.f V)).homEquiv _ _).symm
      (((Scheme.Modules.pullbackPushforwardAdjunction (relativeProjPullbackHom A g)).homEquiv
        _ _).symm (A.relativeProjTwistingSheafChartHom g n hV))) := by
  refine Scheme.Modules.isIso_homEquiv_symm_homEquiv_symm_of_comm
    (b := A.obj.relativeProjCover.f U) (A.relativeProjCover_f_relativeProjPullbackHom g V U hV)
    (M := A.obj.relativeProjTwistingSheaf n)
    (M' := Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens) n)
    (N := Proj.twistingSheaf (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens) n)
    (x := (A.obj.relativeProjTwistingSheafGlueData n).π U)
    (y := Proj.twistingSheafMap (A.pullbackGradedSectionsGradedHom g hV)
      (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property) n)
    ?_ (A.obj.isIso_homEquiv_symm_π n U)
    (isIso_homEquiv_symm_congr (f := Proj.map (A.pullbackGradedSectionsGradedHom g hV)
        (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U.property V.property))
      (X' := ((pullback g).obj A).obj.relativeProjCover.X V) (Y' := A.obj.relativeProjCover.X U)
      (A.isIso_homEquiv_symm_twistingSheafMap g n hV) rfl rfl .rfl .rfl .rfl .rfl)
  -- on sections, both sides are the morphism of twisting sheaves of the charts applied to the
  -- projection to the chart over `U`, followed by the same restriction; `pushforwardComp` and
  -- `pushforwardCongr` act on sections as the identity and as a restriction
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  rw [relativeProjTwistingSheafChartHom_app_apply]
  rfl

/-- The comparison of twisting sheaves followed by the projection to the chart over {lean}`V` is
adjoint to an isomorphism, for an affine open {lean}`V` of {lean}`X` lying over an affine open of
{lean}`Y`. -/
private theorem isIso_homEquiv_symm_relativeProjPullbackTwistingSheafHom_comp_π
    {V : X.AffineZariskiSite} {U : Y.AffineZariskiSite} (hV : V.toOpens ≤ g ⁻¹ᵁ U.toOpens) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction
      (((pullback g).obj A).obj.relativeProjCover.f V)).homEquiv _ _).symm
        (relativeProjPullbackTwistingSheafHom A g n ≫
          (((pullback g).obj A).obj.relativeProjTwistingSheafGlueData n).π V)) :=
  isIso_homEquiv_symm_congr (X := ((pullback g).obj A).obj.relativeProjCover.X V)
    (X' := ((pullback g).obj A).obj.relativeProjCover.X V)
    (A.isIso_homEquiv_symm_relativeProjTwistingSheafChartHom g n hV)
    rfl rfl .rfl .rfl .rfl (heq_of_eq (relativeProjPullbackTwistingSheafHom_π A g n hV).symm)

/-- *The twisting sheaves of a relative {name}`Proj` commute with base change.* For a morphism
$`g : X \longrightarrow Y` and a graded quasicoherent algebra {lean}`A` on {lean}`Y`, the comparison
$`h^* \mathcal{O}_A(n) \longrightarrow \mathcal{O}_{g^* A}(n)` along the projection
$`h : \operatorname{Proj}_X(g^* A) \longrightarrow \operatorname{Proj}_Y(A)` is an isomorphism for
every $`n \in \mathbb{Z}`. -/
instance isIso_relativeProjPullbackTwistingSheafHom :
    IsIso (relativeProjPullbackTwistingSheafHom A g n) := by
  refine (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange
    (fun V : {V : X.AffineZariskiSite // ∃ U : Y.AffineZariskiSite, V.toOpens ≤ g ⁻¹ᵁ U.toOpens} ↦
      ((pullback g).obj A).obj.relativeProjCover.f V.val) ?_ _).mpr fun V ↦ ?_
  · refine top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
    obtain ⟨V, hV, hx⟩ := exists_mem_opensRange_relativeProjCover_f A g x
    exact ⟨⟨V, hV⟩, hx⟩
  -- on the chart over `V`, the comparison followed by the transpose of the projection to the chart
  -- is the transpose of the comparison followed by the projection
  obtain ⟨U, hV⟩ := V.property
  have h₂ := (congrArg (fun f ↦ IsIso f) (Adjunction.homEquiv_naturality_left_symm _ _ _)).mp
    (A.isIso_homEquiv_symm_relativeProjPullbackTwistingSheafHom_comp_π g n hV)
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ ?_ h₂
  exact isIso_homEquiv_symm_congr (X := ((pullback g).obj A).obj.relativeProjCover.X V.val)
    (X' := ((pullback g).obj A).obj.relativeProjCover.X V.val)
    (((pullback g).obj A).obj.isIso_homEquiv_symm_π n V.val) rfl rfl .rfl .rfl .rfl .rfl

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
