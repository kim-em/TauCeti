/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The derived category of an affine scheme

For a commutative ring $`A`, this file proves that $`M \mapsto \widetilde{M}` induces an equivalence
$`D(A) \simeq D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`, given by
{forward_lean (ns := TauCeti.AlgebraicGeometry.Coherent)}`DQCoh.affineEquiv A` ([Stacks, Lemma
36.3.5](https://stacks.math.columbia.edu/tag/06Z0)), whose quasi-inverse is derived global sections
{forward_lean (ns := TauCeti.AlgebraicGeometry.Coherent.DQCoh)}`derivedModuleSpecΓFunctor A`, the
right derived functor of global sections on unbounded complexes.

* {forward (full := TauCeti.AlgebraicGeometry.Coherent.isIso_tildeDerivedAdjunction_unit)}`isIso_tildeDerivedAdjunction_unit`:
  the unit of the derived adjunction
  $`(M \mapsto \widetilde{M}) \dashv R\Gamma(\operatorname{Spec} A, -)` is an isomorphism, so that
  $`D(A) \to D(\mathcal{O}_{\operatorname{Spec} A})` is fully faithful
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.fullyFaithfulMapDerivedCategoryTildeFunctor)}`fullyFaithfulMapDerivedCategoryTildeFunctor`).
* {forward (full := TauCeti.AlgebraicGeometry.Coherent.isIso_tildeDerivedAdjunction_counit_app)}`isIso_tildeDerivedAdjunction_counit_app`:
  its counit is an isomorphism on $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`, and the
  essential image of $`D(A) \to D(\mathcal{O}_{\operatorname{Spec} A})` is
  $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff)}`DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff`).
* {forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv)}`DQCoh.affineEquiv`: the
  derived adjunction restricted to $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})` is an
  equivalence. Its functor is induced by $`M \mapsto \widetilde{M}`
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquivFunctorIso)}`DQCoh.affineEquivFunctorIso`),
  termwise on complexes
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquivFunctorFactors)}`DQCoh.affineEquivFunctorFactors`),
  its quasi-inverse is $`R\Gamma(\operatorname{Spec} A, -)`
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquivInverseIso)}`DQCoh.affineEquivInverseIso`),
  and its unit and counit are those of the derived adjunction
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv_unitIso_hom_app)}`DQCoh.affineEquiv_unitIso_hom_app`,
  {forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv_counitIso_hom_app_hom)}`DQCoh.affineEquiv_counitIso_hom_app_hom`).
* The equivalence is compatible with the standard $`t`-structures. Its functor
  $`M \mapsto \widetilde{M}` is exact, so it commutes with cohomology and, being faithful, preserves
  and reflects complexes with cohomology in degrees $`\le n` or $`\ge n`
  ({name (full := CategoryTheory.Functor.isLE_mapDerivedCategory_obj_iff)}`Functor.isLE_mapDerivedCategory_obj_iff`,
  {name (full := CategoryTheory.Functor.isGE_mapDerivedCategory_obj_iff)}`Functor.isGE_mapDerivedCategory_obj_iff`).
  Since the functor induced by an exact functor is $`t`-exact
  ({name (full := CategoryTheory.Functor.tExact_mapDerivedCategory)}`Functor.tExact_mapDerivedCategory`),
  so is its factorization through $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`
  ({name (full := CategoryTheory.ObjectProperty.tExact_lift)}`ObjectProperty.tExact_lift`): the
  functor of
  {forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv)}`DQCoh.affineEquiv` is a
  $`t`-exact triangulated functor for the standard $`t`-structure
  {forward_lean (ns := TauCeti.AlgebraicGeometry.Coherent)}`DQCoh.tStructure (AlgebraicGeometry.Spec A)`
  of $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.affineEquiv_functor_tExact)}`DQCoh.affineEquiv_functor_tExact`).
  Dually, on $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})` derived global sections
  satisfy $`H^n(R\Gamma(\operatorname{Spec} A, K)) \cong \Gamma(\operatorname{Spec} A, H^n(K))`
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.homologyDerivedModuleSpecΓIso)}`DQCoh.homologyDerivedModuleSpecΓIso`)
  and are $`t`-exact
  ({forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff)}`DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff`,
  {forward (full := TauCeti.AlgebraicGeometry.Coherent.DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff)}`DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff`).

The input is the computation of global sections of K-injective complexes with quasi-coherent
cohomology in {module}`TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections`, which rests on
the vanishing of the cohomology of quasi-coherent sheaves on affine schemes.

## References

* [Stacks: Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0), the derived category of an
  affine scheme.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' u

section AffineEquiv

open CochainComplex HomologicalComplex ZeroObject

variable {A : CommRingCat.{u}}

variable [HasDerivedCategory.{w} (Spec A).Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- *The unit of the derived adjunction is an isomorphism*: for every complex {lean}`M` of
{lean}`A`-modules, $`M \to R\Gamma(\operatorname{Spec} A, \widetilde{M})` is an isomorphism in
$`D(A)`. -/
instance isIso_tildeDerivedAdjunction_unit_app (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((tildeDerivedAdjunction A).unit.app M) := by
  suffices h : ∀ K : HomotopyCategory (ModuleCat.{u} A) (.up ℤ),
      IsIso ((tildeDerivedAdjunction A).unit.app (Qh.obj K)) from
    (NatTrans.isIso_app_iff_of_iso _ (Qh.objObjPreimageIso M)).1 (h _)
  intro K
  -- the unit of `M ↦ M~ ⊣ Γ` is an isomorphism, also on complexes
  have h₁ : IsIso (Qh.map ((tilde.adjunction.mapHomotopyCategory (.up ℤ)).unit.app K)) := by
    -- every object of the homotopy category is the class of its underlying complex
    rw [show K = (HomotopyCategory.quotient _ _).obj K.as from rfl,
      Adjunction.mapHomotopyCategory_unit_app]
    have (i : ℤ) :
        IsIso (((tilde.adjunction.mapHomologicalComplex (.up ℤ)).unit.app K.as).f i) := by
      rw [Adjunction.mapHomologicalComplex_unit_app_f]
      infer_instance
    have := HomologicalComplex.Hom.isIso_of_components
      ((tilde.adjunction.mapHomologicalComplex (.up ℤ)).unit.app K.as)
    infer_instance
  -- global sections of `M~` compute derived global sections
  have h₂ : IsIso ((moduleSpecΓFunctor (R := A)).rightDerivedFunctorUnith.app
      ((tilde.functor A).mapHomotopyCategory (.up ℤ) |>.obj K)) := by
    rw [Functor.rightDerivedFunctorUnith_app]
    let X := ((tilde.functor A).mapHomotopyCategory (.up ℤ)).obj K
    have : IsIso (Qh.map (((moduleSpecΓFunctor (R := A)).mapHomotopyCategory _).map
        ((kInjectiveReplacementAdjunction _).unit.app X))) := by
      obtain ⟨f, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective
        ((kInjectiveReplacementAdjunction _).unit.app X)
      have := quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app f hf
      rw [isIso_Qh_map_iff, ← hf, Functor.mapHomotopyCategory_map,
        HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
      exact TauCeti.AlgebraicGeometry.Scheme.Modules.quasiIso_map_moduleSpecΓFunctor_of_tilde K.as f
    infer_instance
  have : IsIso ((tildeDerivedAdjunction A).unit.app (Qh.obj K) ≫ (derivedModuleSpecΓFunctor A).map
      ((tilde.functor A).mapDerivedCategoryFactorsh.hom.app K)) := by
    rw [tildeDerivedAdjunction_unit_fac_app]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedModuleSpecΓFunctor A).map
    ((tilde.functor A).mapDerivedCategoryFactorsh.hom.app K))

/-- *Derived global sections are conservative on
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`*: an object of
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})` whose derived global sections vanish is
zero. -/
private lemma isZero_of_isZero_derivedModuleSpecΓFunctor_obj {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (h : IsZero ((derivedModuleSpecΓFunctor A).obj K)) : IsZero K := by
  -- `K` is represented by its K-injective replacement `J`
  let J := ((kInjectiveReplacement _).obj K).as
  let eK : Q.obj J ≅ K := ((quotientCompQhIso _).app J).symm ≪≫
    (asIso (kInjectiveReplacementAdjunction _).counit).app K
  have hJ (i : ℤ) : (J.homology i).IsQuasicoherent :=
    (Scheme.Modules.isQuasicoherent _).prop_of_iso
      ((homologyFunctor _ i).mapIso eK.symm ≪≫ (homologyFunctorFactors _ i).app J)
      (DQCoh.mem_iff.1 hK i)
  -- the global sections of `J` are acyclic, hence so is `J`
  have hΓ : IsZero (Q.obj (((moduleSpecΓFunctor (R := A)).mapHomologicalComplex _).obj J)) :=
    h.of_iso ((Functor.rightDerivedFunctorObjIso _ J).symm ≪≫
      (derivedModuleSpecΓFunctor A).mapIso eK)
  have hJ' (m : ℤ) : J.ExactAt m := by
    refine TauCeti.AlgebraicGeometry.Scheme.Modules.exactAt_of_exactAt_map_sectionsFunctor hJ m ?_
    rw [← exactAt_map_moduleSpecΓFunctor_iff, HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((homologyFunctor _ m).map_isZero hΓ).of_iso ((homologyFunctorFactors _ m).app _).symm
  -- an acyclic complex is zero in the derived category
  have : QuasiIso (0 : J ⟶ 0) := (quasiIso_iff _).2 fun m ↦
    (quasiIsoAt_iff_exactAt' _ m
      (ExactAt.of_isZero ((HomologicalComplex.eval _ _ m).map_isZero (isZero_zero _)))).2 (hJ' m)
  exact (Q.map_isZero (isZero_zero _)).of_iso (asIso (Q.map (0 : J ⟶ 0))) |>.of_iso eK.symm

/-- The unit $`\mathbb{1} \to R\Gamma(\operatorname{Spec} A, \widetilde{(-)})` of the derived
adjunction is an isomorphism. -/
instance isIso_tildeDerivedAdjunction_unit : IsIso (tildeDerivedAdjunction A).unit :=
  NatIso.isIso_of_isIso_app _

variable (A) in
/-- *$`D(A)` embeds into $`D(\mathcal{O}_{\operatorname{Spec} A})`*: the functor
$`D(A) \to D(\mathcal{O}_{\operatorname{Spec} A})` induced by $`M \mapsto \widetilde{M}` is fully
faithful. -/
noncomputable def fullyFaithfulMapDerivedCategoryTildeFunctor :
    (tilde.functor A).mapDerivedCategory.FullyFaithful :=
  (tildeDerivedAdjunction A).fullyFaithfulLOfIsIsoUnit

instance : (tilde.functor A).mapDerivedCategory.Full :=
  (fullyFaithfulMapDerivedCategoryTildeFunctor A).full

instance : (tilde.functor A).mapDerivedCategory.Faithful :=
  (fullyFaithfulMapDerivedCategoryTildeFunctor A).faithful

/-- *The counit of the derived adjunction is an isomorphism on $`D_{\mathrm{QCoh}}`*: for {lean}`K`
in $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`, the map
$`\widetilde{R\Gamma(\operatorname{Spec} A, K)} \to K` is an isomorphism. -/
theorem isIso_tildeDerivedAdjunction_counit_app {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) : IsIso ((tildeDerivedAdjunction A).counit.app K) := by
  -- derived global sections invert the counit, by the triangle identity
  have : IsIso ((derivedModuleSpecΓFunctor A).map ((tildeDerivedAdjunction A).counit.app K)) :=
    by infer_instance
  -- the cone of the counit lies in `D_QCoh` and has vanishing derived global sections
  obtain ⟨Z, g, h, hT⟩ :=
    Pretriangulated.distinguished_cocone_triangle ((tildeDerivedAdjunction A).counit.app K)
  have hZ : DQCoh (Spec A) Z := (DQCoh (Spec A)).ext_of_isTriangulatedClosed₃ _ hT
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A _) hK
  have hRZ : IsZero ((derivedModuleSpecΓFunctor A).obj Z) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      ((derivedModuleSpecΓFunctor A).map_distinguished _ hT)).2 this
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_isZero_derivedModuleSpecΓFunctor_obj hZ hRZ)

/-- The essential image of $`D(A) \to D(\mathcal{O}_{\operatorname{Spec} A})`, induced by
$`M \mapsto \widetilde{M}`, is $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`. -/
theorem DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff
    (K : DerivedCategory (Spec A).Modules) :
    (tilde.functor A).mapDerivedCategory.essImage K ↔ DQCoh (Spec A) K :=
  ⟨fun ⟨_, ⟨e⟩⟩ ↦ (DQCoh (Spec A)).prop_of_iso e (DQCoh.mapDerivedCategory_tildeFunctor_obj A _),
    fun hK ↦ (tildeDerivedAdjunction A).isIso_counit_app_iff_mem_essImage.1
      (isIso_tildeDerivedAdjunction_counit_app hK)⟩

variable (A) in
/-- The derived adjunction $`M \mapsto \widetilde{M} \dashv R\Gamma(\operatorname{Spec} A, -)`,
restricted to $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`, into which
$`M \mapsto \widetilde{M}` sends $`D(A)`. -/
private noncomputable def tildeDerivedAdjunctionDQCoh :
    (DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
        (DQCoh.mapDerivedCategory_tildeFunctor_obj A) ⊣
      (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A :=
  (tildeDerivedAdjunction A).restrictFullyFaithful (Functor.FullyFaithful.id _)
    (DQCoh (Spec A)).fullyFaithfulι
    (Functor.leftUnitor _ ≪≫ ((DQCoh (Spec A)).liftCompιIso _ _).symm) (Functor.rightUnitor _).symm

/-- The unit of the restricted derived adjunction is that of the derived adjunction, hence an
isomorphism. -/
private instance (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((tildeDerivedAdjunctionDQCoh A).unit.app M) := by
  have : IsIso ((𝟭 _).map ((tildeDerivedAdjunctionDQCoh A).unit.app M)) := by
    unfold tildeDerivedAdjunctionDQCoh
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    infer_instance
  simpa only [Functor.id_map] using this

/-- The counit of the restricted derived adjunction is that of the derived adjunction on
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`, hence an isomorphism. -/
private instance (K : (DQCoh (Spec A)).FullSubcategory) :
    IsIso ((tildeDerivedAdjunctionDQCoh A).counit.app K) := by
  have : IsIso ((tildeDerivedAdjunction A).counit.app ((DQCoh (Spec A)).ι.obj K)) :=
    isIso_tildeDerivedAdjunction_counit_app K.property
  have : IsIso ((DQCoh (Spec A)).ι.map ((tildeDerivedAdjunctionDQCoh A).counit.app K)) := by
    unfold tildeDerivedAdjunctionDQCoh
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    infer_instance
  exact (DQCoh (Spec A)).fullyFaithfulι.isIso_of_isIso_map _

variable (A) in
/-- *The derived category of an affine scheme* ([Stacks, Lemma
36.3.5](https://stacks.math.columbia.edu/tag/06Z0)). For a commutative ring {lean}`A`, the functor
induced by $`M \mapsto \widetilde{M}` is an equivalence
$`D(A) \simeq D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})` between the unbounded derived
category of {lean}`A`-modules and the complexes of $`\mathcal{O}_{\operatorname{Spec} A}`-modules
with quasi-coherent cohomology. Its quasi-inverse is derived global sections
$`R\Gamma(\operatorname{Spec} A, -)`; it is the derived adjunction {lean}`tildeDerivedAdjunction A`,
restricted to $`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`. -/
noncomputable def DQCoh.affineEquiv :
    DerivedCategory (ModuleCat.{u} A) ≌ (DQCoh (Spec A)).FullSubcategory :=
  (tildeDerivedAdjunctionDQCoh A).toEquivalence

/-- The functor of {name}`DQCoh.affineEquiv` is $`M \mapsto \widetilde{M}` on derived categories. -/
@[simp]
lemma DQCoh.affineEquiv_functor_obj_obj (M : DerivedCategory (ModuleCat.{u} A)) :
    ((DQCoh.affineEquiv A).functor.obj M).obj = (tilde.functor A).mapDerivedCategory.obj M :=
  (rfl)

/-- The quasi-inverse of {name}`DQCoh.affineEquiv` is derived global sections. -/
@[simp]
lemma DQCoh.affineEquiv_inverse_obj (K : (DQCoh (Spec A)).FullSubcategory) :
    (DQCoh.affineEquiv A).inverse.obj K = (derivedModuleSpecΓFunctor A).obj K.obj :=
  (rfl)

variable (A) in
/-- The functor of the affine equivalence, followed by the inclusion of
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})` into
$`D(\mathcal{O}_{\operatorname{Spec} A})`, is naturally the functor induced by
$`M \mapsto \widetilde{M}` on derived categories. -/
noncomputable def DQCoh.affineEquivFunctorIso :
    (DQCoh.affineEquiv A).functor ⋙ (DQCoh (Spec A)).ι ≅ (tilde.functor A).mapDerivedCategory :=
  (DQCoh (Spec A)).liftCompιIso _ _

variable (A) in
/-- The inverse of the affine equivalence is naturally derived global sections, restricted to
complexes with quasi-coherent cohomology. -/
noncomputable def DQCoh.affineEquivInverseIso :
    (DQCoh.affineEquiv A).inverse ≅ (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A :=
  Iso.refl _

/-- On morphisms, the functor of {name}`DQCoh.affineEquiv` is the functor induced by
$`M \mapsto \widetilde{M}`, under the identification {name}`DQCoh.affineEquivFunctorIso`. -/
lemma DQCoh.affineEquiv_functor_map_hom {M N : DerivedCategory (ModuleCat.{u} A)} (f : M ⟶ N) :
    ((DQCoh.affineEquiv A).functor.map f).hom =
      (DQCoh.affineEquivFunctorIso A).hom.app M ≫ (tilde.functor A).mapDerivedCategory.map f ≫
        (DQCoh.affineEquivFunctorIso A).inv.app N :=
  (NatIso.naturality_2 (DQCoh.affineEquivFunctorIso A) f).symm

/-- On morphisms, the quasi-inverse of {name}`DQCoh.affineEquiv` is derived global sections, under
the identification {name}`DQCoh.affineEquivInverseIso`. -/
lemma DQCoh.affineEquiv_inverse_map {K L : (DQCoh (Spec A)).FullSubcategory} (f : K ⟶ L) :
    (DQCoh.affineEquiv A).inverse.map f =
      (DQCoh.affineEquivInverseIso A).hom.app K ≫ (derivedModuleSpecΓFunctor A).map f.hom ≫
        (DQCoh.affineEquivInverseIso A).inv.app L :=
  (NatIso.naturality_2 (DQCoh.affineEquivInverseIso A) f).symm

/-- The unit of {name}`DQCoh.affineEquiv` is the unit of the derived adjunction
{lean}`tildeDerivedAdjunction A`, under the identifications of its functor and of its quasi-inverse.
-/
@[reassoc]
lemma DQCoh.affineEquiv_unitIso_hom_app (M : DerivedCategory (ModuleCat.{u} A)) :
    (DQCoh.affineEquiv A).unitIso.hom.app M ≫
        (DQCoh.affineEquivInverseIso A).hom.app ((DQCoh.affineEquiv A).functor.obj M) ≫
        (derivedModuleSpecΓFunctor A).map ((DQCoh.affineEquivFunctorIso A).hom.app M) =
      (tildeDerivedAdjunction A).unit.app M := by
  -- `DQCoh.affineEquiv` is by definition the equivalence of the restricted adjunction, and its
  -- comparisons are by definition those along which the derived adjunction is restricted
  have h : (DQCoh.affineEquiv A).unitIso.hom.app M =
      (tildeDerivedAdjunction A).unit.app M ≫
        (derivedModuleSpecΓFunctor A).map (𝟙 _ ≫ (DQCoh.affineEquivFunctorIso A).inv.app M) ≫
        (DQCoh.affineEquivInverseIso A).inv.app ((DQCoh.affineEquiv A).functor.obj M) :=
    (tildeDerivedAdjunction A).map_restrictFullyFaithful_unit_app (Functor.FullyFaithful.id _)
      (DQCoh (Spec A)).fullyFaithfulι
      (Functor.leftUnitor _ ≪≫ ((DQCoh (Spec A)).liftCompιIso _ _).symm)
      (Functor.rightUnitor _).symm M
  rw [h, Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The counit of {name}`DQCoh.affineEquiv` is the counit of the derived adjunction
{lean}`tildeDerivedAdjunction A`, under the identifications of its functor and of its quasi-inverse.
-/
@[reassoc]
lemma DQCoh.affineEquiv_counitIso_hom_app_hom (K : (DQCoh (Spec A)).FullSubcategory) :
    ((DQCoh.affineEquiv A).counitIso.hom.app K).hom =
      (DQCoh.affineEquivFunctorIso A).hom.app ((DQCoh.affineEquiv A).inverse.obj K) ≫
        (tilde.functor A).mapDerivedCategory.map ((DQCoh.affineEquivInverseIso A).hom.app K) ≫
        (tildeDerivedAdjunction A).counit.app K.obj := by
  -- as for the unit, the comparisons are by definition those of the restricted adjunction
  have h : ((DQCoh.affineEquiv A).counitIso.hom.app K).hom =
      ((DQCoh.affineEquivFunctorIso A).hom.app ((DQCoh.affineEquiv A).inverse.obj K) ≫ 𝟙 _) ≫
        (tilde.functor A).mapDerivedCategory.map ((DQCoh.affineEquivInverseIso A).hom.app K) ≫
        (tildeDerivedAdjunction A).counit.app K.obj :=
    (tildeDerivedAdjunction A).map_restrictFullyFaithful_counit_app (Functor.FullyFaithful.id _)
      (DQCoh (Spec A)).fullyFaithfulι
      (Functor.leftUnitor _ ≪≫ ((DQCoh (Spec A)).liftCompιIso _ _).symm)
      (Functor.rightUnitor _).symm K
  rw [h, Category.comp_id]

variable (A) in
/-- On complexes, the equivalence {lean}`DQCoh.affineEquiv A` followed by the inclusion of
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})` into
$`D(\mathcal{O}_{\operatorname{Spec} A})` is $`M \mapsto \widetilde{M}` applied termwise: the
comparison {name}`Functor.mapDerivedCategoryFactors` of the derived functor of
$`M \mapsto \widetilde{M}`. -/
noncomputable def DQCoh.affineEquivFunctorFactors :
    DerivedCategory.Q ⋙ (DQCoh.affineEquiv A).functor ⋙ (DQCoh (Spec A)).ι ≅
      (tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft DerivedCategory.Q (DQCoh.affineEquivFunctorIso A) ≪≫
    (tilde.functor A).mapDerivedCategoryFactors

/-- {name}`DQCoh.affineEquivFunctorFactors` is {name}`DQCoh.affineEquivFunctorIso` on the class of a
complex, followed by {name}`Functor.mapDerivedCategoryFactors`. -/
@[simp]
lemma DQCoh.affineEquivFunctorFactors_hom_app (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (DQCoh.affineEquivFunctorFactors A).hom.app K =
      (DQCoh.affineEquivFunctorIso A).hom.app (DerivedCategory.Q.obj K) ≫
        (tilde.functor A).mapDerivedCategoryFactors.hom.app K :=
  (rfl)

/-- *Derived global sections commute with cohomology on $`D_{\mathrm{QCoh}}`.* For a complex $`K` of
$`\mathcal{O}_{\operatorname{Spec} A}`-modules with quasi-coherent cohomology,
$`H^n(R\Gamma(\operatorname{Spec} A, K)) \cong \Gamma(\operatorname{Spec} A, H^n(K))`, naturally in
$`K`. It comes from the counit isomorphism $`\widetilde{R\Gamma(\operatorname{Spec} A, K)} \cong K`,
the commutation $`H^n(\widetilde{M}) \cong \widetilde{H^n(M)}` of the exact functor
$`M \mapsto \widetilde{M}` with cohomology, and
$`\Gamma(\operatorname{Spec} A, \widetilde{N}) \cong N`. -/
noncomputable def DQCoh.homologyDerivedModuleSpecΓIso (n : ℤ) :
    (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A ⋙ homologyFunctor (ModuleCat.{u} A) n ≅
      (DQCoh (Spec A)).ι ⋙ homologyFunctor (Spec A).Modules n ⋙ moduleSpecΓFunctor :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (asIso tilde.adjunction.unit) ≪≫
    Functor.isoWhiskerLeft ((DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A)
      (Functor.isoWhiskerRight ((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).symm
        moduleSpecΓFunctor) ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (F := (DQCoh (Spec A)).ι ⋙ derivedModuleSpecΓFunctor A ⋙
          (tilde.functor A).mapDerivedCategory) (G := (DQCoh (Spec A)).ι)
        (fun K ↦ have := isIso_tildeDerivedAdjunction_counit_app K.property
          asIso ((tildeDerivedAdjunction A).counit.app K.obj))
        fun f ↦ (tildeDerivedAdjunction A).counit.naturality f.hom)
      (homologyFunctor (Spec A).Modules n ⋙ moduleSpecΓFunctor)

/-- The component of {name}`DQCoh.homologyDerivedModuleSpecΓIso` at {lean}`K`: the unit
$`H^n(R\Gamma(K)) \to \Gamma(\widetilde{H^n(R\Gamma(K))})`, followed by global sections of
$`\widetilde{H^n(R\Gamma(K))} \cong H^n(\widetilde{R\Gamma(K)})` and of the map induced on $`H^n` by
the counit $`\widetilde{R\Gamma(K)} \to K`. -/
lemma DQCoh.homologyDerivedModuleSpecΓIso_hom_app (n : ℤ) (K : (DQCoh (Spec A)).FullSubcategory) :
    (DQCoh.homologyDerivedModuleSpecΓIso n).hom.app K =
      tilde.adjunction.unit.app _ ≫
        moduleSpecΓFunctor.map
          (((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso n).inv.app
            ((derivedModuleSpecΓFunctor A).obj K.obj)) ≫
        moduleSpecΓFunctor.map ((homologyFunctor (Spec A).Modules n).map
          ((tildeDerivedAdjunction A).counit.app K.obj)) := by
  simp [DQCoh.homologyDerivedModuleSpecΓIso]

/-- *Derived global sections on $`D_{\mathrm{QCoh}}` are $`t`-exact*: for a complex {lean}`K` of
$`\mathcal{O}_{\operatorname{Spec} A}`-modules with quasi-coherent cohomology,
$`R\Gamma(\operatorname{Spec} A, K)` has cohomology concentrated in degrees $`\le n` if and only if
{lean}`K` does. -/
@[simp]
lemma DQCoh.isLE_derivedModuleSpecΓFunctor_obj_iff {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (n : ℤ) :
    ((derivedModuleSpecΓFunctor A).obj K).IsLE n ↔ K.IsLE n := by
  have := isIso_tildeDerivedAdjunction_counit_app hK
  let e : (tilde.functor A).mapDerivedCategory.obj ((derivedModuleSpecΓFunctor A).obj K) ≅ K :=
    asIso ((tildeDerivedAdjunction A).counit.app K)
  rw [← (tilde.functor A).isLE_mapDerivedCategory_obj_iff]
  exact ⟨fun _ ↦ TStructure.t.isLE_of_iso e n, fun _ ↦ TStructure.t.isLE_of_iso e.symm n⟩

/-- *Derived global sections on $`D_{\mathrm{QCoh}}` are $`t`-exact*: for a complex {lean}`K` of
$`\mathcal{O}_{\operatorname{Spec} A}`-modules with quasi-coherent cohomology,
$`R\Gamma(\operatorname{Spec} A, K)` has cohomology concentrated in degrees $`\ge n` if and only if
{lean}`K` does. -/
@[simp]
lemma DQCoh.isGE_derivedModuleSpecΓFunctor_obj_iff {K : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (n : ℤ) :
    ((derivedModuleSpecΓFunctor A).obj K).IsGE n ↔ K.IsGE n := by
  have := isIso_tildeDerivedAdjunction_counit_app hK
  let e : (tilde.functor A).mapDerivedCategory.obj ((derivedModuleSpecΓFunctor A).obj K) ≅ K :=
    asIso ((tildeDerivedAdjunction A).counit.app K)
  rw [← (tilde.functor A).isGE_mapDerivedCategory_obj_iff]
  exact ⟨fun _ ↦ TStructure.t.isGE_of_iso e n, fun _ ↦ TStructure.t.isGE_of_iso e.symm n⟩

variable (A) in
/-- The functor of {name}`DQCoh.affineEquiv`, induced by $`M \mapsto \widetilde{M}`, commutes with
shifts: it is the functor $`D(A) \to D(\mathcal{O}_{\operatorname{Spec} A})` induced by
$`M \mapsto \widetilde{M}`, with values in
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`. -/
noncomputable instance DQCoh.commShiftAffineEquivFunctor :
    (DQCoh.affineEquiv A).functor.CommShift ℤ :=
  inferInstanceAs (((DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).CommShift ℤ)

/-- The identification {name}`DQCoh.affineEquivFunctorIso` of the functor of
{name}`DQCoh.affineEquiv` with the functor $`D(A) \to D(\mathcal{O}_{\operatorname{Spec} A})`
induced by $`M \mapsto \widetilde{M}` is compatible with the shifts. -/
instance DQCoh.affineEquivFunctorIso_hom_commShift :
    NatTrans.CommShift (DQCoh.affineEquivFunctorIso A).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift ((DQCoh (Spec A)).liftCompιIso
    (tilde.functor A).mapDerivedCategory (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).hom ℤ)

variable (A) in
/-- The functor of {name}`DQCoh.affineEquiv`, induced by $`M \mapsto \widetilde{M}`, is a
triangulated functor. -/
instance DQCoh.affineEquiv_functor_isTriangulated : (DQCoh.affineEquiv A).functor.IsTriangulated :=
  inferInstanceAs ((DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).IsTriangulated

variable (A) in
/-- *The affine equivalence is $`t`-exact*: the functor of {lean}`DQCoh.affineEquiv A`, induced by
$`M \mapsto \widetilde{M}`, is $`t`-exact for the standard $`t`-structure of $`D(A)` and the
standard $`t`-structure {lean}`DQCoh.tStructure (Spec A)` of
$`D_{\mathrm{QCoh}}(\mathcal{O}_{\operatorname{Spec} A})`, because $`M \mapsto \widetilde{M}` is
exact. -/
instance DQCoh.affineEquiv_functor_tExact :
    (DQCoh.affineEquiv A).functor.TExact TStructure.t (DQCoh.tStructure (Spec A)) :=
  inferInstanceAs (((DQCoh (Spec A)).lift (tilde.functor A).mapDerivedCategory
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A)).TExact TStructure.t (DQCoh.tStructure (Spec A)))

end AffineEquiv

section AffineScheme

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- On an affine scheme, every derived object with quasi-coherent cohomology can be represented
by a complex with quasi-coherent terms. -/
theorem DQCoh.exists_iso_Q_obj_of_isAffine [IsAffine X] {K : DerivedCategory X.Modules}
    (hK : DQCoh X K) :
    ∃ P : CochainComplex X.Modules ℤ, (∀ n, (P.X n).IsQuasicoherent) ∧ Nonempty (Q.obj P ≅ K) := by
  let A := Γ(X, ⊤)
  let := IsGrothendieckAbelian.hasDerivedCategory (ModuleCat.{u} A)
  let := IsGrothendieckAbelian.hasDerivedCategory (Spec A).Modules
  let e := X.isoSpec
  obtain ⟨M, ⟨i⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff
    (e.inv.derivedRestrict.obj K)).mpr (DQCoh.restrict e.inv hK)
  let P := Q.objPreimage M
  let F := tilde.functor A ⋙ Scheme.Modules.restrictFunctor e.hom
  let F' := (tilde.functor A).mapDerivedCategory ⋙ e.hom.derivedRestrict
  refine ⟨(F.mapHomologicalComplex (.up ℤ)).obj P, fun n ↦ ?_, ⟨?_⟩⟩
  · exact inferInstanceAs
      (((Scheme.Modules.restrictFunctor e.hom).obj ((tilde.functor A).obj (P.X n))).IsQuasicoherent)
  · exact (F.mapDerivedCategoryFactors.app P).symm ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm.app (Q.obj P) ≪≫
      F'.mapIso (Q.objObjPreimageIso M) ≪≫ e.hom.derivedRestrict.mapIso i ≪≫
      (e.hom.derivedRestrictComp e.inv (𝟙 X) e.hom_inv_id).app K ≪≫
      (Scheme.derivedRestrictId X).app K

end AffineScheme

end TauCeti.AlgebraicGeometry.Coherent
