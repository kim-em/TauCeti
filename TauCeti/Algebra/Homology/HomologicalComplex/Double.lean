/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Linear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps of two-term complexes

For a morphism $`g : X_0 \longrightarrow X_1` and adjacent degrees $`i_0 \ne i_1` of a complex shape
$`c`, Mathlib's {name}`HomologicalComplex.double` applied to $`g` and hi₀₁ is the two-term complex
$`X_0 \longrightarrow X_1`. This file provides the inclusion of $`X_1` in degree $`i_1`, the
projection onto $`X_0` in degree $`i_0`, the degreewise splitting of the short complex
$`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]` they form, and the
map of two-term complexes induced by a commutative square. It also compares the two-term complex of
$`F(g)` with the termwise image under a functor $`F` of the two-term complex of $`g`, and computes
the homology of the two-term complex: it is a kernel of $`g` in degree $`i_0`, a cokernel of $`g` in
degree $`i_1`, and zero in every other degree; so the two-term complex of an isomorphism is acyclic.
Nothing depends on the shape $`c`.

The structural maps and {forward}`HomologicalComplex.doubleMap` need zero morphisms and a zero
object; the degreewise splitting and the acyclicity of the two-term complex of an isomorphism need a
preadditive category with a zero object.

## Main definitions

* {forward}`HomologicalComplex.doubleι₁` and {forward}`HomologicalComplex.doubleπ₀`: the maps
  $`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1)` and
  $`(X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]`.
* {forward}`HomologicalComplex.doubleShortComplex`: the short complex
  $`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]`.
* {forward}`HomologicalComplex.doubleSplitting`: its degreewise splitting.
* {forward}`HomologicalComplex.doubleMap`: the map of two-term complexes induced by a commutative
  square, with its components {forward (full := HomologicalComplex.doubleMap_f₀)}`doubleMap_f₀` and
  {forward (full := HomologicalComplex.doubleMap_f₁)}`doubleMap_f₁`, functoriality
  {forward (full := HomologicalComplex.doubleMap_id)}`doubleMap_id` and
  {forward (full := HomologicalComplex.doubleMap_comp)}`doubleMap_comp`, and naturality of
  {forward (full := HomologicalComplex.doubleι₁)}`doubleι₁` and
  {forward (full := HomologicalComplex.doubleπ₀)}`doubleπ₀`.
* {forward}`HomologicalComplex.doubleToMapHomologicalComplex`: the comparison
  $`(F X_0 \longrightarrow F X_1) \longrightarrow F (X_0 \longrightarrow X_1)` for a functor $`F`,
  compatible with {forward (full := HomologicalComplex.doubleι₁)}`doubleι₁` and Mathlib's
  {name (full := HomologicalComplex.singleMapHomologicalComplex)}`singleMapHomologicalComplex`
  ({forward}`HomologicalComplex.doubleι₁_comp_doubleToMapHomologicalComplex`).
* {forward}`HomologicalComplex.doubleHomologyIso₀` and
  {forward}`HomologicalComplex.doubleHomologyIso₁`: the homology of $`X_0 \longrightarrow X_1` in
  degree $`i_0` is the point of any limit kernel fork of $`g`, and in degree $`i_1` the point of any
  colimit cokernel cofork of $`g`, compatibly with the inclusion into $`X_0` and the projection from
  $`X_1` ({forward}`HomologicalComplex.homologyπ_doubleHomologyIso₀_hom_ι` and
  {forward}`HomologicalComplex.π_doubleHomologyIso₁_inv_homologyι`).
* {forward}`HomologicalComplex.isZero_double_homology`: the homology vanishes in every other degree.
* {forward}`HomologicalComplex.acyclic_double_of_isIso`: the two-term complex of an isomorphism is
  acyclic.
* {forward}`HomologicalComplex.double_smul_d`: in a linear category, the differential of
  $`X_0 --f \cdot g-\to X_1` is $`f` times that of $`X_0 --g-\to X_1`, the two complexes having the
  same terms.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

namespace HomologicalComplex

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {X₀ X₁ : C} {g : X₀ ⟶ X₁} {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)
  {Y₀ Y₁ : C} {g' : Y₀ ⟶ Y₁} (τ₀ : X₀ ⟶ Y₀) (τ₁ : X₁ ⟶ Y₁) (comm : τ₀ ≫ g' = g ≫ τ₁)

/-- The map of two-term complexes
$`(X_0 \longrightarrow X_1) \longrightarrow (Y_0 \longrightarrow Y_1)` induced by a commutative
square. -/
noncomputable def doubleMap : double g hi₀₁ ⟶ double g' hi₀₁ :=
  mkHomFromDouble hi₀₁ h (τ₀ ≫ (doubleXIso₀ g' hi₀₁).inv) (τ₁ ≫ (doubleXIso₁ g' hi₀₁ h).inv)
    (by simp [double_d g' hi₀₁ h, reassoc_of% comm])
    (fun k _ ↦ by rw [double_d_eq_zero₀ g' hi₀₁ _ _ h.symm, comp_zero])

/-- The degree-{lean}`i₀` component of {name}`doubleMap` is {lean}`τ₀`. -/
@[simp]
theorem doubleMap_f₀ : (doubleMap hi₀₁ h τ₀ τ₁ comm).f i₀ =
    (doubleXIso₀ g hi₀₁).hom ≫ τ₀ ≫ (doubleXIso₀ g' hi₀₁).inv :=
  mkHomFromDouble_f₀ _ _ _ _ _ _

/-- The degree-{lean}`i₁` component of {name}`doubleMap` is {lean}`τ₁`. -/
@[simp]
theorem doubleMap_f₁ : (doubleMap hi₀₁ h τ₀ τ₁ comm).f i₁ =
    (doubleXIso₁ g hi₀₁ h).hom ≫ τ₁ ≫ (doubleXIso₁ g' hi₀₁ h).inv :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

variable (g) in
@[simp]
theorem doubleMap_id : doubleMap hi₀₁ h (𝟙 X₀) (𝟙 X₁) (by simp) = 𝟙 (double g hi₀₁) := by
  ext <;> simp

theorem doubleMap_comp {Z₀ Z₁ : C} {g'' : Z₀ ⟶ Z₁} (σ₀ : Y₀ ⟶ Z₀) (σ₁ : Y₁ ⟶ Z₁)
    (comm' : σ₀ ≫ g'' = g' ≫ σ₁) :
    doubleMap hi₀₁ h (τ₀ ≫ σ₀) (τ₁ ≫ σ₁) (by simp [comm', reassoc_of% comm]) =
      doubleMap hi₀₁ h τ₀ τ₁ comm ≫ doubleMap hi₀₁ h σ₀ σ₁ comm' := by
  ext <;> simp

variable (g) [DecidableEq ι]

/-- The inclusion of {lean}`X₁`, in degree {lean}`i₁`, into the two-term complex
$`X_0 \longrightarrow X_1`. -/
noncomputable def doubleι₁ : (single C c i₁).obj X₁ ⟶ double g hi₀₁ :=
  mkHomFromSingle (doubleXIso₁ g hi₀₁ h).inv fun k _ ↦ by
    rw [double_d_eq_zero₀ g hi₀₁ _ _ h.symm, comp_zero]

@[simp]
theorem doubleι₁_f₁ : (doubleι₁ g hi₀₁ h).f i₁ =
    (singleObjXSelf c i₁ X₁).hom ≫ (doubleXIso₁ g hi₀₁ h).inv :=
  mkHomFromSingle_f _ _

instance : IsIso ((doubleι₁ g hi₀₁ h).f i₁) := by
  rw [doubleι₁_f₁]
  infer_instance

/-- The projection of the two-term complex $`X_0 \longrightarrow X_1` onto {lean}`X₀`, in degree
{lean}`i₀`. -/
noncomputable def doubleπ₀ : double g hi₀₁ ⟶ (single C c i₀).obj X₀ :=
  mkHomFromDouble hi₀₁ h (singleObjXSelf c i₀ X₀).inv 0 (by simp [single_obj_d]) (by simp)

@[simp]
theorem doubleπ₀_f₀ : (doubleπ₀ g hi₀₁ h).f i₀ =
    (doubleXIso₀ g hi₀₁).hom ≫ (singleObjXSelf c i₀ X₀).inv :=
  mkHomFromDouble_f₀ _ _ _ _ _ _

instance : IsIso ((doubleπ₀ g hi₀₁ h).f i₀) := by
  rw [doubleπ₀_f₀]
  infer_instance

/-- The short complex $`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]`
splitting off the term in degree {lean}`i₁`. -/
noncomputable abbrev doubleShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (doubleι₁ g hi₀₁ h) (doubleπ₀ g hi₀₁ h)
    (from_single_hom_ext ((isZero_single_obj_X c i₀ X₀ i₁ h.symm).eq_of_tgt _ _))

variable {g}

/-- The projection onto the degree-{lean}`i₀` term is natural. -/
@[reassoc (attr := simp)]
theorem doubleMap_doubleπ₀ : doubleMap hi₀₁ h τ₀ τ₁ comm ≫ doubleπ₀ g' hi₀₁ h =
    doubleπ₀ g hi₀₁ h ≫ (single C c i₀).map τ₀ := by
  ext
  · simp [doubleπ₀_f₀, single_map_f_self]
  · exact (isZero_single_obj_X c i₀ Y₀ i₁ h.symm).eq_of_tgt _ _

/-- The inclusion of the degree-{lean}`i₁` term is natural. -/
@[reassoc (attr := simp)]
theorem doubleι₁_doubleMap : doubleι₁ g hi₀₁ h ≫ doubleMap hi₀₁ h τ₀ τ₁ comm =
    (single C c i₁).map τ₁ ≫ doubleι₁ g' hi₀₁ h := by
  apply from_single_hom_ext
  simp [doubleι₁_f₁, single_map_f_self]

end ZeroMorphisms

section Homology

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {X₀ X₁ : C} (g : X₀ ⟶ X₁) {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

include h

/-- The cycles of the two-term complex $`X_0 \longrightarrow X_1` in degree {lean}`i₀`, with their
inclusion into {lean}`X₀`, are a kernel of {lean}`g`. -/
noncomputable def doubleCyclesIsKernel [(double g hi₀₁).HasHomology i₀] :
    IsLimit (KernelFork.ofι (f := g) ((double g hi₀₁).iCycles i₀ ≫ (doubleXIso₀ g hi₀₁).hom)
      (by simpa [double_d g hi₀₁ h] using
        (double g hi₀₁).iCycles_d i₀ i₁ =≫ (doubleXIso₁ g hi₀₁ h).hom)) :=
  KernelFork.isLimitOfIsLimitOfIff ((double g hi₀₁).cyclesIsKernel i₀ i₁ (c.next_eq' hi₀₁)) g
    (doubleXIso₀ g hi₀₁) fun W φ ↦ by
      rw [double_d g hi₀₁ h]
      refine ⟨fun H ↦ by simpa using H =≫ (doubleXIso₁ g hi₀₁ h).hom, fun H ↦ ?_⟩
      simp [reassoc_of% H]

/-- The opcycles of the two-term complex $`X_0 \longrightarrow X_1` in degree {lean}`i₁`, with their
projection from {lean}`X₁`, are a cokernel of {lean}`g`. -/
noncomputable def doubleOpcyclesIsCokernel [(double g hi₀₁).HasHomology i₁] :
    IsColimit (CokernelCofork.ofπ (f := g)
      ((doubleXIso₁ g hi₀₁ h).inv ≫ (double g hi₀₁).pOpcycles i₁)
      (by simpa [double_d g hi₀₁ h] using
        (doubleXIso₀ g hi₀₁).inv ≫= (double g hi₀₁).d_pOpcycles i₀ i₁)) :=
  -- `HomologicalComplex.opcyclesIsCokernel` also asks for homology in degree `i₀`, so this uses
  -- the cokernel property of the short complex in degree `i₁`, whose source is `c.prev i₁ = i₀`.
  CokernelCofork.isColimitOfIsColimitOfIff ((double g hi₀₁).sc i₁).opcyclesIsCokernel g
    (doubleXIso₁ g hi₀₁ h).symm fun W φ ↦ by
      obtain rfl := c.prev_eq' hi₀₁
      dsimp
      rw [double_d g hi₀₁ h]
      refine ⟨fun H ↦ by simpa using (doubleXIso₀ g hi₀₁).inv ≫= H, fun H ↦ ?_⟩
      rw [Category.assoc, Category.assoc, H, comp_zero]

omit h

variable {g hi₀₁}

/-- The homology in degree {lean}`i₀` of the two-term complex $`X_0 \longrightarrow X_1` is the
kernel of {lean}`g`. -/
noncomputable def doubleHomologyIso₀ [(double g hi₀₁).HasHomology i₀] (h : i₀ ≠ i₁)
    {kf : KernelFork g} (hkf : IsLimit kf) : (double g hi₀₁).homology i₀ ≅ kf.pt :=
  ((double g hi₀₁).isoHomologyπ (c.prev i₀) i₀ rfl (double_d_eq_zero₁ g hi₀₁ _ _ h)).symm ≪≫
    IsLimit.conePointUniqueUpToIso (doubleCyclesIsKernel g hi₀₁ h) hkf

/-- The homology in degree {lean}`i₁` of the two-term complex $`X_0 \longrightarrow X_1` is the
cokernel of {lean}`g`. -/
noncomputable def doubleHomologyIso₁ [(double g hi₀₁).HasHomology i₁] (h : i₀ ≠ i₁)
    {cc : CokernelCofork g} (hcc : IsColimit cc) : (double g hi₀₁).homology i₁ ≅ cc.pt :=
  (double g hi₀₁).isoHomologyι i₁ (c.next i₁) rfl (double_d_eq_zero₀ g hi₀₁ _ _ h.symm) ≪≫
    IsColimit.coconePointUniqueUpToIso (doubleOpcyclesIsCokernel g hi₀₁ h) hcc

/-- Under {name}`doubleHomologyIso₀`, the inclusion of the kernel of {lean}`g` into {lean}`X₀` is
the inclusion of the cycles in degree {lean}`i₀`. -/
@[reassoc (attr := simp)]
theorem homologyπ_doubleHomologyIso₀_hom_ι [(double g hi₀₁).HasHomology i₀] (h : i₀ ≠ i₁)
    {kf : KernelFork g} (hkf : IsLimit kf) :
    (double g hi₀₁).homologyπ i₀ ≫ (doubleHomologyIso₀ h hkf).hom ≫ kf.ι =
      (double g hi₀₁).iCycles i₀ ≫ (doubleXIso₀ g hi₀₁).hom := by
  rw [doubleHomologyIso₀, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isoHomologyπ_hom_inv_id_assoc]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- Under {name}`doubleHomologyIso₁`, the projection of {lean}`X₁` onto the cokernel of {lean}`g` is
the projection onto the opcycles in degree {lean}`i₁`. -/
@[reassoc (attr := simp)]
theorem π_doubleHomologyIso₁_inv_homologyι [(double g hi₀₁).HasHomology i₁] (h : i₀ ≠ i₁)
    {cc : CokernelCofork g} (hcc : IsColimit cc) :
    cc.π ≫ (doubleHomologyIso₁ h hcc).inv ≫ (double g hi₀₁).homologyι i₁ =
      (doubleXIso₁ g hi₀₁ h).inv ≫ (double g hi₀₁).pOpcycles i₁ := by
  rw [doubleHomologyIso₁, Iso.trans_inv, Category.assoc, isoHomologyι_inv_hom_id,
    Category.comp_id]
  exact IsColimit.comp_coconePointUniqueUpToIso_inv _ _ WalkingParallelPair.one

variable (g hi₀₁) in
/-- The homology of the two-term complex $`X_0 \longrightarrow X_1` vanishes outside degrees
{lean}`i₀` and {lean}`i₁`. -/
theorem isZero_double_homology (k : ι) [(double g hi₀₁).HasHomology k] (h₀ : k ≠ i₀)
    (h₁ : k ≠ i₁) : IsZero ((double g hi₀₁).homology k) :=
  ((double g hi₀₁).exactAt_iff_isZero_homology k).mp
    (ExactAt.of_isZero (isZero_double_X g hi₀₁ k h₀ h₁))

end Homology

section Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type*} [Category D] [HasZeroMorphisms D] [HasZeroObject D] (F : C ⥤ D)
  [F.PreservesZeroMorphisms] {X₀ X₁ : C} (g : X₀ ⟶ X₁) {ι : Type*} {c : ComplexShape ι}
  {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

/-- The comparison $`(F X_0 \longrightarrow F X_1) \longrightarrow F (X_0 \longrightarrow X_1)` from
the two-term complex of {lean}`F.map g` to the termwise image under {lean}`F` of the two-term
complex of {lean}`g`. -/
noncomputable def doubleToMapHomologicalComplex :
    double (F.map g) hi₀₁ ⟶ (F.mapHomologicalComplex c).obj (double g hi₀₁) :=
  mkHomFromDouble hi₀₁ h (F.map (doubleXIso₀ g hi₀₁).inv) (F.map (doubleXIso₁ g hi₀₁ h).inv)
    (by
      rw [Functor.mapHomologicalComplex_obj_d, double_d g _ h, ← F.map_comp, ← F.map_comp,
        Iso.inv_hom_id_assoc])
    (fun k _ ↦ by
      rw [Functor.mapHomologicalComplex_obj_d, double_d_eq_zero₀ g _ _ _ h.symm, F.map_zero,
        comp_zero])

@[simp]
theorem doubleToMapHomologicalComplex_f₀ : (doubleToMapHomologicalComplex F g hi₀₁ h).f i₀ =
    (doubleXIso₀ (F.map g) hi₀₁).hom ≫ F.map (doubleXIso₀ g hi₀₁).inv :=
  mkHomFromDouble_f₀ _ _ _ _ _ _

@[simp]
theorem doubleToMapHomologicalComplex_f₁ : (doubleToMapHomologicalComplex F g hi₀₁ h).f i₁ =
    (doubleXIso₁ (F.map g) hi₀₁ h).hom ≫ F.map (doubleXIso₁ g hi₀₁ h).inv :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

/-- The comparison {name}`doubleToMapHomologicalComplex` is compatible with the inclusions of the
degree-{lean}`i₁` terms, through Mathlib's comparison {name}`singleMapHomologicalComplex` of single
complexes. -/
@[reassoc]
theorem doubleι₁_comp_doubleToMapHomologicalComplex [DecidableEq ι] :
    doubleι₁ (F.map g) hi₀₁ h ≫ doubleToMapHomologicalComplex F g hi₀₁ h =
      (singleMapHomologicalComplex F c i₁).inv.app X₁ ≫
        (F.mapHomologicalComplex c).map (doubleι₁ g hi₀₁ h) := by
  apply from_single_hom_ext
  rw [comp_f, comp_f, doubleι₁_f₁, doubleToMapHomologicalComplex_f₁,
    singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f, doubleι₁_f₁]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp]

end Functor

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {X₀ X₁ : C} (g : X₀ ⟶ X₁) {ι : Type*} [DecidableEq ι] {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

/-- The short complex $`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]`
is split in each degree. -/
noncomputable def doubleSplitting (n : ι) :
    ((doubleShortComplex g hi₀₁ h).map (eval C c n)).Splitting :=
  if hn₀ : n = i₀ then
    .ofIsZeroOfIsIso _ (isZero_single_obj_X c i₁ X₁ n (hn₀.trans_ne h))
      (by subst hn₀; exact inferInstanceAs (IsIso ((doubleπ₀ g hi₀₁ h).f n)))
  else if hn₁ : n = i₁ then
    .ofIsIsoOfIsZero _ (by subst hn₁; exact inferInstanceAs (IsIso ((doubleι₁ g hi₀₁ h).f n)))
      (isZero_single_obj_X c i₀ X₀ n hn₀)
  else
    .ofIsZeroOfIsIso _ (isZero_single_obj_X c i₁ X₁ n hn₁)
      (isIso_of_source_target_iso_zero _ (isZero_double_X g hi₀₁ n hn₀ hn₁).isoZero
        (isZero_single_obj_X c i₀ X₀ n hn₀).isoZero)

/-- In degree {lean}`i₀`, the section of the splitting inverts the projection onto {lean}`X₀`. -/
theorem doubleSplitting_s₀ : (doubleSplitting g hi₀₁ h i₀).s =
    (singleObjXSelf c i₀ X₀).hom ≫ (doubleXIso₀ g hi₀₁).inv := by
  rw [← cancel_mono ((doubleπ₀ g hi₀₁ h).f i₀)]
  simpa [doubleπ₀_f₀] using (doubleSplitting g hi₀₁ h i₀).s_g

/-- In degree {lean}`i₁`, the retraction of the splitting inverts the inclusion of {lean}`X₁`. -/
theorem doubleSplitting_r₁ : (doubleSplitting g hi₀₁ h i₁).r =
    (doubleXIso₁ g hi₀₁ h).hom ≫ (singleObjXSelf c i₁ X₁).inv := by
  rw [← cancel_epi ((doubleι₁ g hi₀₁ h).f i₁)]
  simpa [doubleι₁_f₁] using (doubleSplitting g hi₀₁ h i₁).f_r

end Preadditive

section Acyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {X₀ X₁ : C} (g : X₀ ⟶ X₁) [IsIso g] {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

include h

/-- The two-term complex $`X_0 \longrightarrow X_1` of an isomorphism {lean}`g` is acyclic. -/
theorem acyclic_double_of_isIso : (double g hi₀₁).Acyclic := by
  have : IsIso ((double g hi₀₁).d i₀ i₁) := by
    rw [double_d g hi₀₁ h]
    infer_instance
  intro k
  by_cases h₀ : k = i₀
  · subst h₀
    rw [exactAt_iff' _ (c.prev k) k i₁ rfl (c.next_eq' hi₀₁),
      ShortComplex.exact_iff_mono _ (double_d_eq_zero₁ g hi₀₁ _ _ h)]
    exact inferInstanceAs (Mono ((double g hi₀₁).d k i₁))
  by_cases h₁ : k = i₁
  · subst h₁
    rw [exactAt_iff' _ i₀ k (c.next k) (c.prev_eq' hi₀₁) rfl,
      ShortComplex.exact_iff_epi _ (double_d_eq_zero₀ g hi₀₁ _ _ h.symm)]
    exact inferInstanceAs (Epi ((double g hi₀₁).d i₀ k))
  exact ExactAt.of_isZero (isZero_double_X g hi₀₁ k h₀ h₁)

end Acyclic

section Linear

variable {S : Type*} [Semiring S] {C : Type u} [Category.{v} C] [Preadditive C] [Linear S C]
  [HasZeroObject C] {X₀ X₁ : C} {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (hi₀₁ : c.Rel i₀ i₁) (f : S)

/-- The differential of the two-term complex $`X_0 --f \cdot g-\to X_1` is {lean}`f` times that of
$`X_0 --g-\to X_1`. Both complexes have the same terms by definition of {name}`double`, so the two
sides have the same type up to unfolding. -/
lemma double_smul_d (g : X₀ ⟶ X₁) (i j : ι) :
    (double (f • g) hi₀₁).d i j = f • (double g hi₀₁).d i j := by
  -- The comparison isomorphisms `doubleXIso₀`, `doubleXIso₁` and the zero maps of the two
  -- complexes agree up to unfolding `double`; each case closes by `rfl` once the differentials
  -- are computed.
  by_cases hne : i₀ = i₁
  · -- When `i₀ = i₁`, both differentials vanish by definition of `double`.
    have hz (φ : X₀ ⟶ X₁) : (double φ hi₀₁).d i j = 0 := dite_eq_right (by tauto)
    rw [hz, hz, smul_zero]
    rfl
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = i₁
    · subst hj
      rw [double_d _ hi₀₁ hne, double_d _ hi₀₁ hne]
      simp only [Linear.comp_smul, Linear.smul_comp]
      rfl
    · rw [double_d_eq_zero₁ _ hi₀₁ _ _ hj, double_d_eq_zero₁ _ hi₀₁ _ _ hj, smul_zero]
      rfl
  · rw [double_d_eq_zero₀ _ hi₀₁ _ _ hi, double_d_eq_zero₀ _ hi₀₁ _ _ hi, smul_zero]
    rfl

end Linear

end HomologicalComplex
