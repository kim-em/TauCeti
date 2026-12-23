/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# Total direct images along open immersions

For an open immersion $`j : U \longrightarrow X`, this file compares the total direct image
$`Rj_{*} : D(\mathcal{O}_U) \longrightarrow D(\mathcal{O}_X)`
({name}`AlgebraicGeometry.Scheme.Hom.totalDirectImage`) with derived restriction $`K \mapsto K|_U`
({name}`AlgebraicGeometry.Scheme.Hom.derivedRestrict`).

* {forward (full := AlgebraicGeometry.Scheme.Modules.isKInjective_restrictFunctor_mapHomologicalComplex_obj)}`Scheme.Modules.isKInjective_restrictFunctor_mapHomologicalComplex_obj`:
  restriction along an open immersion preserves K-injective complexes, because up to an equivalence
  it is right adjoint to the exact functor of extension by zero.
* {forward (full := AlgebraicGeometry.Scheme.Hom.derivedRestrictAdjunction)}`Scheme.Hom.derivedRestrictAdjunction`:
  derived restriction is left adjoint to total direct image.
* {forward (full := AlgebraicGeometry.Scheme.Hom.totalDirectImageCompDerivedRestrictIso)}`Scheme.Hom.totalDirectImageCompDerivedRestrictIso`:
  the derived counit $`(Rj_{*} K)|_U \cong K`, induced by the counit isomorphism
  $`(j_{*} M)|_U \cong M` of module sheaves.
* {forward (full := AlgebraicGeometry.Scheme.Hom.totalDirectImageRestrict)}`Scheme.Hom.totalDirectImageRestrict`:
  for open immersions $`i : W \longrightarrow U` and $`j : U \longrightarrow X` with composite $`k`,
  the restriction map $`Rj_{*} K \longrightarrow Rk_{*}(K|_W)`, induced by the restriction map
  $`j_{*} M \longrightarrow k_{*}(M|_W)` of module sheaves
  ({name (full := AlgebraicGeometry.Scheme.Modules.pushforwardRestriction)}`Scheme.Modules.pushforwardRestriction`,
  constructed with its termwise properties in
  {module}`TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward`).
* {forward (full := AlgebraicGeometry.Scheme.Hom.derivedRestrict_map_totalDirectImageRestrict_app)}`Scheme.Hom.derivedRestrict_map_totalDirectImageRestrict_app`:
  restricted to $`W`, the restriction map followed by the derived counit of $`k` is the restriction
  of the derived counit of $`j`.
* {forward}`TauCeti.AlgebraicGeometry.Coherent.isIso_derivedRestrict_map_totalDirectImageRestrict_app`:
  for opens $`W \le V` and $`U` of $`X` with $`U \sqcap V \le W`, the restriction map
  $`R(\iota_V)_{*} K \longrightarrow R(\iota_W)_{*}(K|_W)` becomes an isomorphism after restriction
  to $`U`, a base change property of open immersions.

Natural transformations out of $`Rj_{*}` and out of $`Rj_{*} \ggg G` for any functor $`G` are
constructed and compared through the universal property of right derived functors
({name}`CategoryTheory.Functor.isRightDerivedFunctor_rightDerivedFunctor_comp`), so that they are
determined by their values on all complexes; isomorphisms are checked on K-injective complexes,
where $`Rj_{*}` is computed termwise. These are the inputs of the gluing of objects of
$`D(\mathcal{O}_X)` along two opens,
{name (scope := "TauCeti.AlgebraicGeometry.Modules.Derived.GluingTwoOpens")}`TauCeti.AlgebraicGeometry.Coherent.exists_derivedGluing_two_opens`.

## References

* [Stacks: Lemma 20.45.1](https://stacks.math.columbia.edu/tag/08DG), whose proof uses these
  comparisons.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Functor TauCeti

universe w₁ w₂ w₃ w₄ u

namespace AlgebraicGeometry.Scheme.Modules

/-- Restriction along an open immersion sends K-injective complexes of module sheaves to
K-injective complexes. Restriction to an open subscheme is, up to an equivalence, a right adjoint
whose left adjoint, extension by zero, is exact. -/
theorem isKInjective_restrictFunctor_mapHomologicalComplex_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (I : CochainComplex Y.Modules ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective (((restrictFunctor f).mapHomologicalComplex (.up ℤ)).obj I) := by
  have hU (U : Y.Opens) (J : CochainComplex Y.Modules ℤ) [J.IsKInjective] :
      CochainComplex.IsKInjective
        (((restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).obj J) := by
    exact CochainComplex.isKInjective_map_of_adjunction (extendByZeroAdjunction U) J
  let e := f.isoOpensRange
  have := hU f.opensRange I
  -- Restriction along the isomorphism `e` is an equivalence, with left adjoint its inverse.
  let adj : (restrictEquivalence e).inverse ⊣ restrictFunctor e.hom :=
    (restrictEquivalence e).symm.toAdjunction.ofNatIsoRight
      (eqToIso (by rw [Equivalence.symm_inverse, restrictEquivalence_functor]))
  exact (CochainComplex.isKInjective_iff_of_iso
    ((Functor.mapHomologicalComplexCompIso (restrictFunctorOpensRangeIso f) (.up ℤ)).app I)).1
      (CochainComplex.isKInjective_map_of_adjunction adj _)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {W U X : Scheme.{u}} [HasDerivedCategory.{w₁} W.Modules]
  [HasDerivedCategory.{w₂} U.Modules] [HasDerivedCategory.{w₃} X.Modules]

section Counit

variable (j : U ⟶ X) [IsOpenImmersion j]

/-- The transformation $`(j_{*} K)|_U \longrightarrow K` on complexes of module sheaves on {lean}`U`
induced by the counit of the adjunction between restriction and pushforward along the open immersion
{lean}`j`, from which {forward}`Scheme.Hom.totalDirectImageCompDerivedRestrictIso` is derived. -/
private def totalDirectImageCompDerivedRestrictAux :
    ((pushforward j).mapHomotopyCategory (.up ℤ) ⋙ Qh) ⋙ j.derivedRestrict ⟶ Qh ⋙ 𝟭 _ :=
  Quotient.natTransLift _
    { app K := (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient _ _).obj (((pushforward j).mapHomologicalComplex _).obj K)) ≫
        Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (restrictAdjunction j).counit _).app K))
      naturality K L f := by
        have h := (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.naturality
          ((HomotopyCategory.quotient _ _).map (((pushforward j).mapHomologicalComplex _).map f))
        dsimp at h ⊢
        simp only [HomotopyCategory.quotient_functor_map, Functor.mapHomotopyCategory_map]
        rw [reassoc_of% h, ← Qh.map_comp, Category.assoc, ← Qh.map_comp, ← Functor.map_comp,
          ← Functor.map_comp]
        congr 3
        exact (NatTrans.mapHomologicalComplex (restrictAdjunction j).counit _).naturality f }

private lemma totalDirectImageCompDerivedRestrictAux_app (K : CochainComplex U.Modules ℤ) :
    (totalDirectImageCompDerivedRestrictAux j).app ((HomotopyCategory.quotient _ _).obj K) =
      (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient _ _).obj (((pushforward j).mapHomologicalComplex _).obj K)) ≫
        Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (restrictAdjunction j).counit _).app K)) :=
  Quotient.natTransLift_app _ _ _ _ K

/-- On a complex {lean}`K` placed in the homotopy category, the auxiliary transformation of
{name}`Scheme.Hom.totalDirectImageCompDerivedRestrictAux` is an isomorphism, induced by the counit
isomorphism $`(j_{*} M)|_U \cong M` of module sheaves. -/
private instance (K : HomotopyCategory U.Modules (.up ℤ)) :
    IsIso ((totalDirectImageCompDerivedRestrictAux j).app K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [totalDirectImageCompDerivedRestrictAux_app]
  have : IsIso ((NatTrans.mapHomologicalComplex (restrictAdjunction j).counit (.up ℤ)).app K) :=
    inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex
      (asIso (restrictAdjunction j).counit) (.up ℤ)).hom.app K))
  infer_instance

/-- The derived counit $`(Rj_{*} K)|_U \cong K` for an open immersion $`j : U \longrightarrow X` and
$`K \in D(\mathcal{O}_U)`: the total direct image along {lean}`j` followed by derived restriction
along {lean}`j` is the identity of $`D(\mathcal{O}_U)`. It is induced by the counit isomorphism
$`(j_{*} M)|_U \cong M` of module sheaves, through the universal property of the right derived
functor $`Rj_{*} \ggg j^{*}` of $`j_{*} \ggg j^{*}`; it is an isomorphism because every complex is
quasi-isomorphic to a K-injective one. -/
def totalDirectImageCompDerivedRestrictIso :
    j.totalDirectImage ⋙ j.derivedRestrict ≅ 𝟭 _ :=
  let τ := (j.totalDirectImage ⋙ j.derivedRestrict).rightDerivedDesc
      (whiskerRight (pushforward j).rightDerivedFunctorUnith j.derivedRestrict ≫
        (associator _ _ _).hom)
      (HomotopyCategory.quasiIso U.Modules (.up ℤ)) (𝟭 _)
      (totalDirectImageCompDerivedRestrictAux j)
  have : IsIso τ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    refine (NatTrans.isIso_app_iff_of_iso _
      (asIso ((kInjectiveReplacementAdjunction U.Modules).counit.app A))).1 ?_
    have h := rightDerived_fac_app (j.totalDirectImage ⋙ j.derivedRestrict)
      (whiskerRight (pushforward j).rightDerivedFunctorUnith j.derivedRestrict ≫
        (associator _ _ _).hom) (HomotopyCategory.quasiIso U.Modules (.up ℤ)) (𝟭 _)
      (totalDirectImageCompDerivedRestrictAux j) ((kInjectiveReplacement U.Modules).obj A)
    simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, Category.comp_id] at h
    exact IsIso.of_isIso_fac_left h
  asIso τ

/-- The derived counit {name}`Scheme.Hom.totalDirectImageCompDerivedRestrictIso` on the image of a
complex {lean}`K` is induced by the counit $`(j_{*} K)|_U \cong K` of module sheaves, up to the
comparison $`F(K) \longrightarrow RF(K)` of the total direct image and the identification of derived
restriction on complexes. -/
@[reassoc]
lemma totalDirectImageCompDerivedRestrictIso_hom_app_fac
    (K : CochainComplex U.Modules ℤ) :
    j.derivedRestrict.map ((pushforward j).rightDerivedFunctorUnith.app
        ((HomotopyCategory.quotient _ _).obj K)) ≫
      (totalDirectImageCompDerivedRestrictIso j).hom.app
        (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient _ _).obj (((pushforward j).mapHomologicalComplex _).obj K)) ≫
        Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (restrictAdjunction j).counit _).app K)) := by
  rw [← totalDirectImageCompDerivedRestrictAux_app]
  simpa [totalDirectImageCompDerivedRestrictIso] using rightDerived_fac_app
    (j.totalDirectImage ⋙ j.derivedRestrict)
    (whiskerRight (pushforward j).rightDerivedFunctorUnith j.derivedRestrict ≫
        (associator _ _ _).hom) (HomotopyCategory.quasiIso U.Modules (.up ℤ)) _
    (totalDirectImageCompDerivedRestrictAux j) ((HomotopyCategory.quotient _ _).obj K)

/-- Derived restriction along an open immersion is left adjoint to its total direct image. -/
def derivedRestrictAdjunction : j.derivedRestrict ⊣ j.totalDirectImage :=
  (restrictAdjunction j).mapDerivedCategoryAdjunction

/-- The unit of the derived adjunction along an open immersion is induced by the unit of the
adjunction between restriction and pushforward of module sheaves, on the homotopy category. -/
@[reassoc]
lemma derivedRestrictAdjunction_unit_fac_app (K : HomotopyCategory X.Modules (.up ℤ)) :
    j.derivedRestrictAdjunction.unit.app (Qh.obj K) ≫
        j.totalDirectImage.map ((Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.app K) =
      Qh.map (((restrictAdjunction j).mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        (pushforward j).rightDerivedFunctorUnith.app
          (((Modules.restrictFunctor j).mapHomotopyCategory (.up ℤ)).obj K) :=
  (restrictAdjunction j).mapDerivedCategoryAdjunction_unit_fac_app K

/-- The counit of the derived adjunction along an open immersion is induced by the counit of the
adjunction between restriction and pushforward of module sheaves, on the homotopy category. -/
@[reassoc]
lemma derivedRestrictAdjunction_counit_fac_app (K : HomotopyCategory U.Modules (.up ℤ)) :
    j.derivedRestrict.map ((pushforward j).rightDerivedFunctorUnith.app K) ≫
        j.derivedRestrictAdjunction.counit.app (Qh.obj K) =
      (Modules.restrictFunctor j).mapDerivedCategoryFactorsh.hom.app
          (((pushforward j).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map (((restrictAdjunction j).mapHomotopyCategory (.up ℤ)).counit.app K) :=
  (restrictAdjunction j).mapDerivedCategoryAdjunction_counit_fac_app K

/-- The counit of the derived adjunction along an open immersion is the canonical
identification of the restriction of its total direct image with the identity. -/
@[simp]
theorem derivedRestrictAdjunction_counit :
    (j.derivedRestrictAdjunction).counit = j.totalDirectImageCompDerivedRestrictIso.hom := by
  apply (j.totalDirectImage ⋙ j.derivedRestrict).rightDerived_ext
    (whiskerRight (pushforward j).rightDerivedFunctorUnith j.derivedRestrict ≫
      (associator _ _ _).hom) (HomotopyCategory.quasiIso U.Modules (.up ℤ))
  ext K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have hc : ((restrictAdjunction j).mapHomologicalComplex (.up ℤ)).counit.app K =
      ((restrictAdjunction j).counit.mapHomologicalComplex (.up ℤ)).app K := by
    ext n
    simp
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    Category.comp_id]
  rw [derivedRestrictAdjunction_counit_fac_app, totalDirectImageCompDerivedRestrictIso_hom_app_fac,
    Adjunction.mapHomotopyCategory_counit_app, hc]
  -- The two sides differ only in the object at which `mapDerivedCategoryFactorsh.hom` is taken:
  -- `(pushforward j).mapHomotopyCategory` applied to the class of `K`, versus the class of the
  -- degreewise pushforward of `K`. These agree definitionally, because
  -- `Functor.mapHomotopyCategory` is a `Quotient.lift` (the components of
  -- `Functor.mapHomotopyCategoryFactors` are identities, `mapHomotopyCategoryFactors_hom_app`).
  -- Mathlib has no object-level rewrite lemma for this, and rewriting the object fails because
  -- it also occurs in the types of the composed morphisms.
  rfl

/-- The counit of the derived adjunction along an open immersion is invertible. -/
instance : IsIso j.derivedRestrictAdjunction.counit := by
  rw [derivedRestrictAdjunction_counit]
  infer_instance

/-- Total direct image along an open immersion is fully faithful. -/
def fullyFaithfulTotalDirectImage : j.totalDirectImage.FullyFaithful :=
  j.derivedRestrictAdjunction.fullyFaithfulROfIsIsoCounit

instance : j.totalDirectImage.Full := j.fullyFaithfulTotalDirectImage.full

instance : j.totalDirectImage.Faithful := j.fullyFaithfulTotalDirectImage.faithful

/-- The unit of the derived adjunction along an open immersion is invertible after
restriction to the open subscheme. -/
instance isIso_derivedRestrict_map_unit (K : DerivedCategory X.Modules) :
    IsIso (j.derivedRestrict.map (j.derivedRestrictAdjunction.unit.app K)) :=
  inferInstanceAs (IsIso ((whiskerRight j.derivedRestrictAdjunction.unit j.derivedRestrict).app K))

/-- The total direct image along a composite whose first map is an open immersion is the
composite of the total direct image functors. -/
def totalDirectImageCompIsoOfIsOpenImmersion (f : X ⟶ W) :
    (j ≫ f).totalDirectImage ≅ j.totalDirectImage ⋙ f.totalDirectImage :=
  NatIso.rightDerivedFunctor (pushforwardComp j f).symm ≪≫
    (pushforward j).rightDerivedFunctorCompIsoOfAdjunction (pushforward f) (restrictAdjunction j)

/-- The comparison $`R(j \gg f)_{*} \cong Rf_{*} \circ Rj_{*}` along an open immersion {lean}`j` is
induced by the identification of pushforward along a composite, on the homotopy category. -/
@[reassoc]
lemma totalDirectImageCompIsoOfIsOpenImmersion_hom_app_fac (f : X ⟶ W)
    (K : HomotopyCategory U.Modules (.up ℤ)) :
    (pushforward (j ≫ f)).rightDerivedFunctorUnith.app K ≫
        (j.totalDirectImageCompIsoOfIsOpenImmersion f).hom.app (Qh.obj K) =
      Qh.map ((NatIso.mapHomotopyCategory (pushforwardComp j f).symm (.up ℤ)).hom.app K) ≫
        Qh.map ((mapHomotopyCategoryCompIso
          (Iso.refl (pushforward j ⋙ pushforward f)) (.up ℤ)).inv.app K) ≫
        (pushforward f).rightDerivedFunctorUnith.app
          (((pushforward j).mapHomotopyCategory (.up ℤ)).obj K) ≫
        f.totalDirectImage.map ((pushforward j).rightDerivedFunctorUnith.app K) := by
  simp only [totalDirectImageCompIsoOfIsOpenImmersion, Iso.trans_hom, NatTrans.comp_app,
    rightDerivedFunctorCompIsoOfAdjunction_eq]
  rw [NatIso.comp_rightDerivedFunctor_hom_app_assoc, comp_rightDerivedFunctorCompIso_hom_app]

/-- The total direct image along a morphism {lean}`g` factoring as $`j \gg f` with {lean}`j` an open
immersion is the composite of the total direct image functors along {lean}`j` and {lean}`f`. -/
def totalDirectImageCompIsoOfIsOpenImmersionOfEq (f : X ⟶ W) {g : U ⟶ W} (h : j ≫ f = g) :
    g.totalDirectImage ≅ j.totalDirectImage ⋙ f.totalDirectImage :=
  NatIso.rightDerivedFunctor (pushforwardCongr h).symm ≪≫
    j.totalDirectImageCompIsoOfIsOpenImmersion f

/-- The comparison $`Rg_{*} \cong Rf_{*} \circ Rj_{*}` for $`j \gg f = g` is the comparison for
$`j \gg f`, after the identification of pushforward along {lean}`g` with pushforward along
$`j \gg f`. -/
@[reassoc]
lemma totalDirectImageCompIsoOfIsOpenImmersionOfEq_hom_app_fac (f : X ⟶ W) {g : U ⟶ W}
    (h : j ≫ f = g) (K : HomotopyCategory U.Modules (.up ℤ)) :
    (pushforward g).rightDerivedFunctorUnith.app K ≫
        (j.totalDirectImageCompIsoOfIsOpenImmersionOfEq f h).hom.app (Qh.obj K) =
      Qh.map ((NatIso.mapHomotopyCategory (pushforwardCongr h).symm (.up ℤ)).hom.app K) ≫
        (pushforward (j ≫ f)).rightDerivedFunctorUnith.app K ≫
        (j.totalDirectImageCompIsoOfIsOpenImmersion f).hom.app (Qh.obj K) := by
  simp only [totalDirectImageCompIsoOfIsOpenImmersionOfEq, Iso.trans_hom, NatTrans.comp_app]
  rw [NatIso.comp_rightDerivedFunctor_hom_app_assoc]

end Counit

section Restriction

variable (i : W ⟶ U) (j : U ⟶ X) (k : W ⟶ X) (w : i ≫ j = k) [IsOpenImmersion i]

/-- The transformation $`j_{*} K \longrightarrow Rk_{*}(K|_W)` on complexes of module sheaves on
{lean}`U` induced by the restriction map {name}`Scheme.Modules.pushforwardRestriction`, from which
{forward}`Scheme.Hom.totalDirectImageRestrict` is derived. -/
private def totalDirectImageRestrictAux :
    (pushforward j).mapHomotopyCategory (.up ℤ) ⋙ Qh ⟶
      Qh ⋙ i.derivedRestrict ⋙ k.totalDirectImage :=
  Quotient.natTransLift _
    { app K := Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app K)) ≫
        (pushforward k).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj (((Modules.restrictFunctor i).mapHomologicalComplex
            _).obj K)) ≫
        k.totalDirectImage.map ((Modules.restrictFunctor i).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj K))
      naturality K L f := by
        have h₁ := (pushforward k).rightDerivedFunctorUnith.naturality
          ((HomotopyCategory.quotient _ _).map
            (((Modules.restrictFunctor i).mapHomologicalComplex _).map f))
        have h₂ := (Modules.restrictFunctor i).mapDerivedCategoryFactorsh.inv.naturality
          ((HomotopyCategory.quotient _ _).map f)
        -- `(restrictFunctor i ⋙ pushforward k).mapHomologicalComplex` is the composite of the
        -- functors on complexes by definition.
        have h₃ : ((pushforward j).mapHomologicalComplex _).map f ≫
            (NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app L =
            (NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app K ≫
              ((pushforward k).mapHomologicalComplex _).map
                (((Modules.restrictFunctor i).mapHomologicalComplex _).map f) :=
          (NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) (.up ℤ)).naturality f
        dsimp at h₁ h₂ ⊢
        simp only [HomotopyCategory.quotient_functor_map, Functor.mapHomotopyCategory_map]
        rw [← Qh.map_comp_assoc, ← Functor.map_comp, h₃, Functor.map_comp, Qh.map_comp_assoc,
          reassoc_of% h₁]
        simp only [Category.assoc, ← Functor.map_comp]
        rw [h₂] }

private lemma totalDirectImageRestrictAux_app (K : CochainComplex U.Modules ℤ) :
    (totalDirectImageRestrictAux i j k w).app ((HomotopyCategory.quotient _ _).obj K) =
      Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app K)) ≫
        (pushforward k).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj (((Modules.restrictFunctor i).mapHomologicalComplex
            _).obj K)) ≫
        k.totalDirectImage.map ((Modules.restrictFunctor i).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj K)) :=
  Quotient.natTransLift_app _ _ _ _ K

/-- The restriction map $`Rj_{*} K \longrightarrow Rk_{*}(K|_W)` for open immersions
$`i : W \longrightarrow U` and $`j : U \longrightarrow X` with $`i \gg j = k`, natural in
$`K \in D(\mathcal{O}_U)`: the morphism of right derived functors induced by the restriction map
$`j_{*} M \longrightarrow k_{*}(M|_W)` of module sheaves
({name}`Scheme.Modules.pushforwardRestriction`). -/
def totalDirectImageRestrict : j.totalDirectImage ⟶ i.derivedRestrict ⋙ k.totalDirectImage :=
  j.totalDirectImage.rightDerivedDesc (pushforward j).rightDerivedFunctorUnith
    (HomotopyCategory.quasiIso U.Modules (.up ℤ)) _ (totalDirectImageRestrictAux i j k w)

/-- On the image of a complex {lean}`K`, the restriction map
{name}`Scheme.Hom.totalDirectImageRestrict` is induced by the restriction map of module sheaves, up
to the comparisons $`F(K) \longrightarrow RF(K)` of the total direct images and the identification
of derived restriction on complexes. -/
@[reassoc]
lemma totalDirectImageRestrict_app_fac
    (K : CochainComplex U.Modules ℤ) :
    (pushforward j).rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj K) ≫
      (totalDirectImageRestrict i j k w).app (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app K)) ≫
        (pushforward k).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj (((Modules.restrictFunctor i).mapHomologicalComplex
            _).obj K)) ≫
        k.totalDirectImage.map ((Modules.restrictFunctor i).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj K)) := by
  rw [← totalDirectImageRestrictAux_app]
  exact rightDerived_fac_app _ _ _ _ _ _

end Restriction

section Compatibility

variable (i : W ⟶ U) (j : U ⟶ X) (k : W ⟶ X) (w : i ≫ j = k) [IsOpenImmersion i]
  [IsOpenImmersion j] [IsOpenImmersion k]

omit [HasDerivedCategory W.Modules] [HasDerivedCategory U.Modules] [HasDerivedCategory X.Modules] in
/-- The restriction map of complexes followed by the counit of {lean}`k` is the restriction to
{lean}`W` of the counit of {lean}`j`, termwise by
{name}`Scheme.Modules.restrictFunctorComp_inv_app_comp_restrictFunctor_map_pushforwardRestriction_app`.
-/
private lemma mapHomologicalComplex_restrictFunctorComp_inv_comp_pushforwardRestriction
    (K : CochainComplex U.Modules ℤ) :
    (NatTrans.mapHomologicalComplex
        ((restrictFunctorComp i j).inv ≫ (restrictFunctorCongr w).hom) _).app
        (((pushforward j).mapHomologicalComplex _).obj K) ≫
      ((Modules.restrictFunctor k).mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app K) ≫
        (NatTrans.mapHomologicalComplex (restrictAdjunction k).counit _).app
          (((Modules.restrictFunctor i).mapHomologicalComplex _).obj K) =
      ((Modules.restrictFunctor i).mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex (restrictAdjunction j).counit _).app K) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  simpa using restrictFunctorComp_inv_app_comp_restrictFunctor_map_pushforwardRestriction_app
    i j k w (K.X n)

/-- The compatibility of restriction maps with derived counits on the image of a complex {lean}`K`,
after precomposition with the comparison $`F(K) \longrightarrow RF(K)` of the total direct image
along {lean}`j`.
-/
private lemma derivedRestrict_map_totalDirectImageRestrict_app_aux
    (K : CochainComplex U.Modules ℤ) :
    k.derivedRestrict.map ((pushforward j).rightDerivedFunctorUnith.app
        ((HomotopyCategory.quotient _ _).obj K)) ≫
      k.derivedRestrict.map ((totalDirectImageRestrict i j k w).app
        (Qh.obj ((HomotopyCategory.quotient _ _).obj K))) ≫
        (totalDirectImageCompDerivedRestrictIso k).hom.app
          (i.derivedRestrict.obj (Qh.obj ((HomotopyCategory.quotient _ _).obj K))) =
      k.derivedRestrict.map ((pushforward j).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj K)) ≫
        (derivedRestrictComp i j k w).inv.app
          (j.totalDirectImage.obj (Qh.obj ((HomotopyCategory.quotient _ _).obj K))) ≫
          i.derivedRestrict.map ((totalDirectImageCompDerivedRestrictIso j).hom.app
            (Qh.obj ((HomotopyCategory.quotient _ _).obj K))) := by
  -- Both sides are computed on the complex `K` by the factorization lemmas of the restriction map
  -- and of the derived counits, and reduce to the identity of complexes
  -- `mapHomologicalComplex_restrictFunctorComp_inv_comp_pushforwardRestriction`. The source of
  -- `pushforwardRestriction` is `restrictFunctor i ⋙ pushforward k`, whose functor on complexes
  -- agrees with the composite of the functors on complexes only by definition; the two `erw`
  -- steps and the final `rfl` match these objects.
  have e₁ := (totalDirectImageCompDerivedRestrictIso k).hom.naturality
    ((Modules.restrictFunctor i).mapDerivedCategoryFactorsh.inv.app
      ((HomotopyCategory.quotient _ _).obj K))
  have e₂ := (derivedRestrictComp i j k w).inv.naturality
    ((pushforward j).rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj K))
  have e₃ := (Modules.restrictFunctor k).mapDerivedCategoryFactorsh.hom.naturality
    ((HomotopyCategory.quotient _ _).map
      ((NatTrans.mapHomologicalComplex (pushforwardRestriction i j k w) _).app K))
  have e₄ := (Modules.restrictFunctor i).mapDerivedCategoryFactorsh.hom.naturality
    ((HomotopyCategory.quotient _ _).map
      ((NatTrans.mapHomologicalComplex (restrictAdjunction j).counit _).app K))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Functor.mapHomotopyCategory_obj_quotient_obj] at e₁ e₂ ⊢
  simp only [Functor.comp_obj, Functor.comp_map, Functor.mapHomotopyCategory_map] at e₃ e₄
  rw [← Functor.map_comp_assoc, totalDirectImageRestrict_app_fac]
  simp only [Functor.map_comp, Category.assoc]
  rw [e₁, totalDirectImageCompDerivedRestrictIso_hom_app_fac_assoc
      k (((Modules.restrictFunctor i).mapHomologicalComplex _).obj K),
    reassoc_of% e₂, ← Functor.map_comp, totalDirectImageCompDerivedRestrictIso_hom_app_fac,
    ← cancel_epi ((derivedRestrictComp i j k w).hom.app (Qh.obj
      ((HomotopyCategory.quotient _ _).obj (((pushforward j).mapHomologicalComplex _).obj K)))),
    Iso.hom_inv_id_app_assoc]
  erw [reassoc_of% e₃]
  rw [derivedRestrictComp_hom_app_Qh_obj_assoc, Functor.map_comp, ← cancel_mono
    ((Modules.restrictFunctor i).mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient _ _).obj K))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [e₄, Category.comp_id, ← Qh.map_comp, ← Qh.map_comp, ← Functor.map_comp,
    mapHomologicalComplex_restrictFunctorComp_inv_comp_pushforwardRestriction]
  rfl

/-- *Restriction maps restrict to counits.* Restricted to {lean}`W` along {lean}`k`, the restriction
map $`Rj_{*} K \longrightarrow Rk_{*}(K|_W)` followed by the derived counit $`(Rk_{*} L)|_W \cong L`
of {lean}`k` is the restriction to {lean}`W` of the derived counit $`(Rj_{*} K)|_U \cong K` of
{lean}`j`, up to the comparison $`((Rj_{*} K)|_U)|_W \cong (Rj_{*} K)|_W` of
{name}`Scheme.Hom.derivedRestrictComp`. -/
@[reassoc]
theorem derivedRestrict_map_totalDirectImageRestrict_app (A : DerivedCategory U.Modules) :
    k.derivedRestrict.map ((totalDirectImageRestrict i j k w).app A) ≫
        (totalDirectImageCompDerivedRestrictIso k).hom.app (i.derivedRestrict.obj A) =
      (derivedRestrictComp i j k w).inv.app (j.totalDirectImage.obj A) ≫
        i.derivedRestrict.map ((totalDirectImageCompDerivedRestrictIso j).hom.app A) := by
  -- Both sides are natural transformations out of `Rj_* ⋙ k^*`, a right derived functor, so they
  -- agree once they agree on the images of all complexes.
  have key : whiskerRight (totalDirectImageRestrict i j k w) k.derivedRestrict ≫
      (associator _ _ _).hom ≫
        whiskerLeft i.derivedRestrict (totalDirectImageCompDerivedRestrictIso k).hom ≫
          (rightUnitor _).hom =
      whiskerLeft j.totalDirectImage (derivedRestrictComp i j k w).inv ≫
        (associator _ _ _).inv ≫
          whiskerRight (totalDirectImageCompDerivedRestrictIso j).hom i.derivedRestrict ≫
            (leftUnitor _).hom := by
    apply (j.totalDirectImage ⋙ k.derivedRestrict).rightDerived_ext
      (whiskerRight (pushforward j).rightDerivedFunctorUnith k.derivedRestrict ≫
        (associator _ _ _).hom) (HomotopyCategory.quasiIso U.Modules (.up ℤ))
    ext K
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    simpa using derivedRestrict_map_totalDirectImageRestrict_app_aux i j k w K
  simpa using NatTrans.congr_app key A

end Compatibility

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}} {U V W : X.Opens} [HasDerivedCategory.{w₁} U.toScheme.Modules]
  [HasDerivedCategory.{w₂} V.toScheme.Modules] [HasDerivedCategory.{w₃} W.toScheme.Modules]
  [HasDerivedCategory.{w₄} X.Modules]

/-- *Restriction maps are isomorphisms away from $`V \setminus W`.* For opens $`W \le V` and
{lean}`U` of {lean}`X` with $`U \sqcap V \le W`, the restriction map
$`R(\iota_V)_{*} K \longrightarrow R(\iota_W)_{*}(K|_W)` becomes an isomorphism after restriction to
{lean}`U`, for every $`K \in D(\mathcal{O}_V)`. It is computed on a K-injective replacement of $`K`,
whose restriction to {lean}`W` is K-injective, from the corresponding isomorphism of module sheaves
{name}`Scheme.Modules.isIso_restrictFunctor_map_pushforwardRestriction_app`. -/
theorem isIso_derivedRestrict_map_totalDirectImageRestrict_app (hWV : W ≤ V) (hUVW : U ⊓ V ≤ W)
    (B : DerivedCategory V.toScheme.Modules) :
    IsIso (U.ι.derivedRestrict.map
      (((X.homOfLE hWV).totalDirectImageRestrict V.ι W.ι (X.homOfLE_ι hWV)).app B)) := by
  let ρ := (X.homOfLE hWV).totalDirectImageRestrict V.ι W.ι (X.homOfLE_ι hWV)
  refine (NatTrans.isIso_app_iff_of_iso (whiskerRight ρ U.ι.derivedRestrict)
    (asIso ((kInjectiveReplacementAdjunction _).counit.app B))).1 ?_
  let K := ((kInjectiveReplacement V.toScheme.Modules).obj B).as
  -- An object of the homotopy category is the image of its underlying complex `K`, so that the
  -- factorization lemma of the restriction map applies.
  change IsIso (U.ι.derivedRestrict.map (ρ.app (Qh.obj ((HomotopyCategory.quotient _ _).obj K))))
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient _ _).obj K).as :=
    isKInjective_kInjectiveReplacement_obj_as B
  have : CochainComplex.IsKInjective ((HomotopyCategory.quotient _ _).obj
      (((Scheme.Modules.restrictFunctor (X.homOfLE hWV)).mapHomologicalComplex
        (.up ℤ)).obj K)).as :=
    isKInjective_restrictFunctor_mapHomologicalComplex_obj (X.homOfLE hWV) K
  have h := Scheme.Hom.totalDirectImageRestrict_app_fac (X.homOfLE hWV) V.ι W.ι
    (X.homOfLE_ι hWV) K
  rw [← IsIso.eq_inv_comp] at h
  -- The restriction map of complexes is an isomorphism after restriction to `U`.
  let τ := (NatTrans.mapHomologicalComplex
    (pushforwardRestriction (X.homOfLE hWV) V.ι W.ι (X.homOfLE_ι hWV)) (.up ℤ)).app K
  have : IsIso (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (.up ℤ)).map τ) := by
    have (n : ℤ) : IsIso ((((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex
        (.up ℤ)).map τ).f n) :=
      isIso_restrictFunctor_map_pushforwardRestriction_app hWV hUVW (K.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  have hτ := (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryFactorsh.hom.naturality
    ((HomotopyCategory.quotient _ _).map τ)
  simp only [Functor.comp_map, Functor.mapHomotopyCategory_map] at hτ
  have : IsIso (U.ι.derivedRestrict.map (Qh.map ((HomotopyCategory.quotient _ _).map τ))) := by
    have : IsIso (U.ι.derivedRestrict.map (Qh.map ((HomotopyCategory.quotient _ _).map τ)) ≫
        (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryFactorsh.hom.app _) := by
      rw [hτ]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryFactorsh.hom.app _)
  rw [h]
  simp only [Functor.map_comp]
  infer_instance

end TauCeti.AlgebraicGeometry.Coherent
