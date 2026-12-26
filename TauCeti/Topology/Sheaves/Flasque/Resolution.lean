/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Basic
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
public import TauCeti.Topology.Sheaves.Flasque.Locality
public import TauCeti.Topology.Sheaves.Flasque.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Flasque resolutions compute the derived functors of global sections

Let $`R` be a commutative ring and $`X` a topological space. Flasque sheaves of $`R`-modules form a
class adapted to the global sections functor $`\Gamma`, in the sense of
{module}`TauCeti.CategoryTheory.Abelian.AcyclicResolution`: injective sheaves are flasque, the
cokernel of a monomorphism between flasque sheaves is flasque, and $`\Gamma` keeps a short exact
sequence $`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` with
$`F_1` flasque exact ({name}`CategoryTheory.ShortComplex.ShortExact.map_Γ_of_isFlasque`). Hence a
flasque resolution
$`0 \longrightarrow F \longrightarrow K^0 \longrightarrow K^1 \longrightarrow \cdots` computes the
right derived functors of $`\Gamma`: $`R^n\Gamma(F) \cong H^n(\Gamma(K))`. More generally, a bounded
below complex $`K` of flasque sheaves computes the bounded below right derived functor of $`\Gamma`:
the natural map $`\Gamma(K) \longrightarrow R\Gamma(K)` is an isomorphism in the bounded below
derived category of $`R`-modules. No hypothesis is made on $`X`.

The right derived functors of $`\Gamma` are Mathlib's {name}`CategoryTheory.Functor.rightDerived`,
defined through injective resolutions, and its bounded below right derived functor is Mathlib's
{name}`CategoryTheory.Functor.rightDerivedFunctorPlus`. Additivity of $`\Gamma`, which they require,
and the existence of the derived categories are kept as instance arguments.

## Main definitions and results

* {forward}`CategoryTheory.Sheaf.quasiIso_map_Γ_of_isFlasque`: for a flasque resolution $`K` and a
  comparison map $`\varphi : K \longrightarrow I` to an injective resolution, $`\Gamma(\varphi)` is
  a quasi-isomorphism.
* {forward}`CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque`:
  $`R^n\Gamma(F) \cong H^n(\Gamma(K))` for a flasque resolution $`K` of $`F`, characterized through
  any injective resolution and comparison map by
  {forward}`CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap`, and in degree
  $`0` by
  {forward}`CategoryTheory.Sheaf.toRightDerivedZero_app_comp_rightDerivedΓObjIsoOfIsFlasque_hom`.
* {forward}`CategoryTheory.Sheaf.rightDerivedΓIsoOfIsFlasque`: the natural isomorphism for a
  functorial flasque resolution.
* {forward}`CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque`: for a
  bounded below complex $`K` of flasque sheaves, $`\Gamma(K) \longrightarrow R\Gamma(K)` is an
  isomorphism in $`D^+(R)`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition III.1.2A and
  Lemma III.2.4.
* The Stacks Project, Cohomology of Sheaves, Lemma 20.12.3 (tag 09SY), and Derived Categories,
  Lemma 13.15.6 (tag 05T8) and Lemma 13.16.7 (tag 015E).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace CochainComplex

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  [(Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive]

variable {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
  {K : CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ}
  (ι : (single₀ _).obj F ⟶ K) [QuasiIso ι] (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj)

private lemma shortExact_map_Γ_of_isFlasque
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) (hS : S.ShortExact)
    (h₁ : isFlasque X _ S.X₁) (_ : isFlasque X _ S.X₂) :
    (S.map (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))).ShortExact :=
  have : TopCat.Presheaf.IsFlasque S.X₁.obj := isFlasque_iff.mp h₁
  hS.map_Γ_of_isFlasque

include hK in
/-- *Flasque resolutions compute the derived functors of global sections.* For a flasque resolution
$`\iota : F[0] \longrightarrow K` of a sheaf of {lean}`R`-modules {lean}`F` and a morphism
$`\varphi : K \longrightarrow I` compatible with {lean}`ι` and an injective resolution {lean}`I` of
{lean}`F`, the map of global sections $`\Gamma(K) \longrightarrow \Gamma(I)` is a quasi-isomorphism.
-/
theorem quasiIso_map_Γ_of_isFlasque (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex)
    (hφ : ι ≫ φ = I.ι) :
    QuasiIso (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).map
      φ) :=
  InjectiveResolution.quasiIso_map_of_comp_eq (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) isFlasque_of_injective
    isFlasque_X₃_of_shortExact shortExact_map_Γ_of_isFlasque ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) I φ hφ

include hK in
/-- *$`R^n\Gamma(F) \cong H^n(\Gamma(K))` for a flasque resolution {lean}`K` of {lean}`F`.* The
isomorphism is induced by global sections of any comparison map from {lean}`K` to an injective
resolution of {lean}`F`
({forward}`CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap`). -/
noncomputable def rightDerivedΓObjIsoOfIsFlasque (n : ℕ) :
    ((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n).obj F ≅
      (HomologicalComplex.homologyFunctor _ _ n).obj
        (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj K) :=
  Functor.rightDerivedObjIsoOfResolution (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) isFlasque_of_injective
    isFlasque_X₃_of_shortExact shortExact_map_Γ_of_isFlasque ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n

/-- The isomorphism {name}`rightDerivedΓObjIsoOfIsFlasque` is compatible with the identification of
$`R^n\Gamma(F)` through any injective resolution {lean}`I` of {lean}`F` and any comparison map
$`\varphi : K \longrightarrow I`. -/
@[reassoc]
lemma rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap (n : ℕ) (I : InjectiveResolution F)
    (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    (rightDerivedΓObjIsoOfIsFlasque ι hK n).hom ≫
      (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _) ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ =
          (I.isoRightDerivedObj (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)) n).hom :=
  Functor.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ _ ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n I φ hφ

/-- In degree $`0`, the comparison {name}`rightDerivedΓObjIsoOfIsFlasque` sends a global section of
{lean}`F`, viewed in $`R^0\Gamma(F)`, to the cohomology class of its image in $`\Gamma(K^0)`. -/
@[reassoc]
lemma toRightDerivedZero_app_comp_rightDerivedΓObjIsoOfIsFlasque_hom :
    (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).toRightDerivedZero.app F ≫
        (rightDerivedΓObjIsoOfIsFlasque ι hK 0).hom =
      (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
        K).liftCycles ((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map
          (fromSingle₀Equiv K F ι).val) 1 (by simp)
          (CochainComplex.map_augmentation_comp_d
            (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
            (fromSingle₀Equiv K F ι).property) ≫
        (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
          K).homologyπ 0 :=
  Functor.toRightDerivedZero_app_comp_rightDerivedObjIsoOfResolution_hom _ _ _ _ _ ι
    (fun n ↦ isFlasque_iff.mpr (hK n))

/-- A functorial flasque resolution computes the native right derived functors of global
sections, naturally in the sheaf. No injectivity of the terms of the resolution is assumed. -/
noncomputable def rightDerivedΓIsoOfIsFlasque
    (K : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⥤
      CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ)
    (ι : single₀ _ ⟶ K) [∀ F, QuasiIso (ι.app F)]
    (hK : ∀ F n, TopCat.Presheaf.IsFlasque ((K.obj F).X n).obj) (n : ℕ) :
    (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n ≅
      K ⋙ (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n :=
  Functor.rightDerivedIsoOfResolution (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) isFlasque_of_injective
    isFlasque_X₃_of_shortExact shortExact_map_Γ_of_isFlasque K ι
    (fun F n ↦ isFlasque_iff.mpr (hK F n)) n

/-- Each component of the functorial flasque comparison is the comparison for that resolution.
-/
@[simp]
lemma rightDerivedΓIsoOfIsFlasque_app
    (K : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⥤
      CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ)
    (ι : single₀ _ ⟶ K) [∀ F, QuasiIso (ι.app F)]
    (hK : ∀ F n, TopCat.Presheaf.IsFlasque ((K.obj F).X n).obj) (n : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (rightDerivedΓIsoOfIsFlasque K ι hK n).app F =
      rightDerivedΓObjIsoOfIsFlasque (ι.app F) (hK F) n := by
  simp [rightDerivedΓIsoOfIsFlasque, rightDerivedΓObjIsoOfIsFlasque]

variable [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))]
  [HasDerivedCategory (ModuleCat.{u} R)]

/-- *Bounded below flasque complexes compute the derived functor of global sections.* For a bounded
below complex {lean}`L` of flasque sheaves of {lean}`R`-modules, the natural map
$`\Gamma(L) \longrightarrow R\Gamma(L)` to the bounded below right derived functor of global
sections is an isomorphism in the bounded below derived category of {lean}`R`-modules. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque
    (L : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hL : ∀ n, TopCat.Presheaf.IsFlasque (L.obj.X n).obj) :
    IsIso ((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerivedFunctorPlusUnit.app
      L) :=
  Functor.isIso_rightDerivedFunctorPlusUnit_app _ (isFlasque X _) isFlasque_X₃_of_shortExact
    shortExact_map_Γ_of_isFlasque
    isFlasque_of_injective L
    (fun n ↦ isFlasque_iff.mpr (hL n))

end CategoryTheory.Sheaf
