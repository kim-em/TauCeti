/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dimension.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Biproducts of complexes of modules

A short complex $`K \longrightarrow L_1 \boxplus L_2 \longrightarrow N` of homological complexes of
modules whose maps are {name (full := CategoryTheory.Limits.biprod.lift)}`biprod.lift` of $`a_1`
and $`a_2` and {name (full := CategoryTheory.Limits.biprod.desc)}`biprod.desc` of $`b_1` and $`b_2`
is short exact as soon as, in each degree and under given identifications of the terms with
modules, the linear maps $`(a_1, a_2) : K \to L_1 \times L_2` and
$`b_1 + b_2 : L_1 \times L_2 \to N` form a short exact sequence of modules
({forward}`HomologicalComplex.moduleCat_shortExact_biprod`). Mayer–Vietoris sequences have this
shape.

The comparison uses {name}`ModuleCat.inl_comp_biprodIsoProd_hom` and
{name}`ModuleCat.inr_comp_biprodIsoProd_hom` from
{module}`TauCeti.Algebra.Category.ModuleCat.Biproducts`: under Mathlib's identification
{name}`ModuleCat.biprodIsoProd` of the biproduct of two modules with their product, the biproduct
inclusions are {name}`LinearMap.inl` and {name}`LinearMap.inr`. Along the same identification, bases
of the terms ({name}`HomologicalComplex.X`) of $`K` and $`L` in degree $`i` give the basis
{forward}`HomologicalComplex.biprodXBasis` of the term of $`K \boxplus L` in degree $`i`, and bases
of the homology ({name}`HomologicalComplex.homology`) of $`K` and $`L` in degree $`i` give the basis
{forward}`HomologicalComplex.biprodHomologyBasis` of the homology of $`K \boxplus L` in degree $`i`,
made of their images under the two biproduct inclusions; this is how a direct sum of based
complexes is based on chains and on homology. For complexes of vector spaces with
finite-dimensional terms, the ranks of the differentials of $`K \boxplus L` are the sums of those
of $`K` and $`L` ({forward}`HomologicalComplex.finrank_range_biprod_d`).

On elements, {name (full := CategoryTheory.Limits.biprod.lift)}`biprod.lift` and
{name (full := CategoryTheory.Limits.biprod.desc)}`biprod.desc` act componentwise
({forward}`HomologicalComplex.biprod_desc_f_apply`,
{forward}`HomologicalComplex.biprod_lift_f_apply`), and an element of a term of $`K_1 \boxplus K_2`
is the sum of the inclusions of its two components
({forward}`HomologicalComplex.biprod_inl_fst_add_inr_snd_f_apply`); this is how elements of the
middle term of a Mayer–Vietoris sequence are handled.

Along {name}`ModuleCat.biprodIsoProd`, exactness of a short complex of modules through a biproduct
$`A \boxplus B`, with maps {name (full := CategoryTheory.Limits.biprod.lift)}`biprod.lift` of f₁ and
f₂ into or {name (full := CategoryTheory.Limits.biprod.desc)}`biprod.desc` of g₁ and g₂ out of it,
is exactness ({name}`Function.Exact`) of the pair map {name}`LinearMap.prod` of the underlying
linear maps (hom) of f₁ and f₂ into or the sum map {name}`LinearMap.coprod` of the underlying linear
maps (hom) of g₁ and g₂ out of the product module $`A \times B`
({forward}`CategoryTheory.ShortComplex.moduleCat_exact_biprod_lift_desc_iff`,
{forward}`CategoryTheory.ShortComplex.moduleCat_exact_biprod_lift_iff`,
{forward}`CategoryTheory.ShortComplex.moduleCat_exact_biprod_desc_iff`). This turns the homology
sequences of {module -checked}`TauCeti.Algebra.Homology.HomologySequenceBiprod`, such as the
Mayer–Vietoris sequences, into exact sequences of linear maps through $`A \times B`.

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Section 1.3.
-/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {X A B Z Y : ModuleCat.{v} R}

/-- A short complex $`X \longrightarrow A \boxplus B \longrightarrow Z` of modules with maps
{lean}`biprod.lift f₁ f₂` and {lean}`biprod.desc g₁ g₂` is exact if and only if the pair map
$`X \to A \times B` and the sum map $`A \times B \to Z` are exact. -/
lemma moduleCat_exact_biprod_lift_desc_iff {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z}
    {g₂ : B ⟶ Z} (w : biprod.lift f₁ f₂ ≫ biprod.desc g₁ g₂ = 0) :
    (ShortComplex.mk _ _ w).Exact ↔
      Function.Exact (f₁.hom.prod f₂.hom) (g₁.hom.coprod g₂.hom) := by
  rw [ShortExact.moduleCat_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl R X)
    (e₂ := (ModuleCat.biprodIsoProd A B).toLinearEquiv) (e₃ := LinearEquiv.refl R Z)
    congr(ModuleCat.Hom.hom $(ModuleCat.biprod_lift_comp_biprodIsoProd_hom f₁ f₂)).symm
    congr(ModuleCat.Hom.hom $(ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod g₁ g₂))).symm

/-- A short complex $`Y \longrightarrow X \longrightarrow A \boxplus B` of modules whose second map
is {lean}`biprod.lift f₁ f₂` is exact if and only if its first map and the pair map
$`X \to A \times B` are exact. -/
lemma moduleCat_exact_biprod_lift_iff {δ : Y ⟶ X} {f₁ : X ⟶ A} {f₂ : X ⟶ B}
    (w : δ ≫ biprod.lift f₁ f₂ = 0) :
    (ShortComplex.mk _ _ w).Exact ↔ Function.Exact δ.hom (f₁.hom.prod f₂.hom) := by
  rw [ShortExact.moduleCat_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl R Y)
    (e₂ := LinearEquiv.refl R X) (e₃ := (ModuleCat.biprodIsoProd A B).toLinearEquiv) rfl
    congr(ModuleCat.Hom.hom $(ModuleCat.biprod_lift_comp_biprodIsoProd_hom f₁ f₂)).symm).symm

/-- A short complex $`A \boxplus B \longrightarrow Z \longrightarrow Y` of modules whose first map
is {lean}`biprod.desc g₁ g₂` is exact if and only if the sum map $`A \times B \to Z` and its second
map are exact. -/
lemma moduleCat_exact_biprod_desc_iff {g₁ : A ⟶ Z} {g₂ : B ⟶ Z} {δ : Z ⟶ Y}
    (w : biprod.desc g₁ g₂ ≫ δ = 0) :
    (ShortComplex.mk _ _ w).Exact ↔ Function.Exact (g₁.hom.coprod g₂.hom) δ.hom := by
  rw [ShortExact.moduleCat_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := (ModuleCat.biprodIsoProd A B).toLinearEquiv) (e₂ := LinearEquiv.refl R Z)
    (e₃ := LinearEquiv.refl R Y)
    congr(ModuleCat.Hom.hom $(ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod g₁ g₂)) rfl).symm

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L₁ L₂ N : HomologicalComplex (ModuleCat.{v} R) c}
  {K' L₁' L₂' N' : ι → Type v} [∀ i, AddCommGroup (K' i)] [∀ i, Module R (K' i)]
  [∀ i, AddCommGroup (L₁' i)] [∀ i, Module R (L₁' i)] [∀ i, AddCommGroup (L₂' i)]
  [∀ i, Module R (L₂' i)] [∀ i, AddCommGroup (N' i)] [∀ i, Module R (N' i)]

/-- A short complex $`K \longrightarrow L_1 \boxplus L_2 \longrightarrow N` of complexes of modules,
with maps {lean}`biprod.lift a₁ a₂` and {lean}`biprod.desc b₁ b₂`, is short exact when, in each
degree and under identifications of the terms with modules $`K'(i)`, $`L_1' i`, $`L_2' i`, $`N'(i)`
carrying the components to linear maps $`a_1' i`, $`a_2' i`, $`b_1' i`, $`b_2' i`, the pair map
$`(a_1'(i), a_2'(i))` is injective, the sum map $`b_1'(i) + b_2'(i)` is surjective, and the two are
exact. -/
theorem moduleCat_shortExact_biprod {a₁ : K ⟶ L₁} {a₂ : K ⟶ L₂} {b₁ : L₁ ⟶ N} {b₂ : L₂ ⟶ N}
    (w : biprod.lift a₁ a₂ ≫ biprod.desc b₁ b₂ = 0)
    (eK : ∀ i, K.X i ≅ ModuleCat.of R (K' i)) (eL₁ : ∀ i, L₁.X i ≅ ModuleCat.of R (L₁' i))
    (eL₂ : ∀ i, L₂.X i ≅ ModuleCat.of R (L₂' i)) (eN : ∀ i, N.X i ≅ ModuleCat.of R (N' i))
    (a₁' : ∀ i, K' i →ₗ[R] L₁' i) (a₂' : ∀ i, K' i →ₗ[R] L₂' i)
    (b₁' : ∀ i, L₁' i →ₗ[R] N' i) (b₂' : ∀ i, L₂' i →ₗ[R] N' i)
    (ha₁ : ∀ i, a₁.f i ≫ (eL₁ i).hom = (eK i).hom ≫ ModuleCat.ofHom (a₁' i))
    (ha₂ : ∀ i, a₂.f i ≫ (eL₂ i).hom = (eK i).hom ≫ ModuleCat.ofHom (a₂' i))
    (hb₁ : ∀ i, b₁.f i ≫ (eN i).hom = (eL₁ i).hom ≫ ModuleCat.ofHom (b₁' i))
    (hb₂ : ∀ i, b₂.f i ≫ (eN i).hom = (eL₂ i).hom ≫ ModuleCat.ofHom (b₂' i))
    (hexact : ∀ i, Function.Exact ((a₁' i).prod (a₂' i)) ((b₁' i).coprod (b₂' i)))
    (hinj : ∀ i, Function.Injective ((a₁' i).prod (a₂' i)))
    (hsurj : ∀ i, Function.Surjective ((b₁' i).coprod (b₂' i))) :
    (ShortComplex.mk (biprod.lift a₁ a₂) (biprod.desc b₁ b₂) w).ShortExact := by
  -- In each degree, transport the short exact sequence of modules along the identification of
  -- `(L₁ ⊞ L₂).X i` with the product module `L₁' i × L₂' i`.
  refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  let e₂ := biprodXIso L₁ L₂ i ≪≫ biprod.mapIso (eL₁ i) (eL₂ i) ≪≫ ModuleCat.biprodIsoProd _ _
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (eK i).symm e₂.symm (eN i).symm ?_ ?_)
    (ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero _ _ (hexact i).linearMap_comp_eq_zero) (hexact i)
      (hinj i) (hsurj i))
  -- The two squares commute: compare components of the biproducts.
  · rw [← cancel_mono (biprodXIso L₁ L₂ i).hom]
    apply biprod.hom_ext
    · rw [← cancel_mono (eL₁ i).hom]
      ext x
      simp [e₂, ha₁, reassoc_of% ModuleCat.biprodIsoProd_inv_comp_fst]
    · rw [← cancel_mono (eL₂ i).hom]
      ext x
      simp [e₂, ha₂, reassoc_of% ModuleCat.biprodIsoProd_inv_comp_snd]
  · rw [← cancel_mono (eN i).hom]
    refine (cancel_epi (ModuleCat.biprodIsoProd (.of R (L₁' i)) (.of R (L₂' i))).hom).mp ?_
    apply biprod.hom_ext'
    · ext x
      simp [e₂, hb₁]
    · ext x
      simp [e₂, hb₂]

section Basis

variable {L : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {κ σ : Type*}

/-- The basis of the term {lean}`(K ⊞ L).X i` of a biproduct of complexes of modules made of the
images of a basis {lean}`b` of {lean}`K.X i` under {name}`biprod.inl`, followed by the images of a
basis {lean}`b'` of {lean}`L.X i` under {name}`biprod.inr`. -/
noncomputable def biprodXBasis (b : Module.Basis κ R (K.X i)) (b' : Module.Basis σ R (L.X i)) :
    Module.Basis (κ ⊕ σ) R ((K ⊞ L).X i) :=
  (b.prod b').map (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

variable (K L i) in
/-- Under the identification {lean}`biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of
{lean}`(K ⊞ L).X i` with the product module {lean}`K.X i × L.X i`, the first biproduct inclusion is
{name}`LinearMap.inl`. -/
theorem inl_f_comp_biprodXIso_trans_biprodIsoProd_hom :
    (biprod.inl : K ⟶ K ⊞ L).f i ≫ (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inl R _ _) := by
  simp [← inl_biprodXIso_inv]

variable (K L i) in
/-- Under the identification {lean}`biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of
{lean}`(K ⊞ L).X i` with the product module {lean}`K.X i × L.X i`, the second biproduct inclusion is
{name}`LinearMap.inr`. -/
theorem inr_f_comp_biprodXIso_trans_biprodIsoProd_hom :
    (biprod.inr : L ⟶ K ⊞ L).f i ≫ (biprodXIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inr R _ _) := by
  simp [← inr_biprodXIso_inv]

variable (b : Module.Basis κ R (K.X i)) (b' : Module.Basis σ R (L.X i))

@[simp]
theorem biprodXBasis_inl (k : κ) :
    biprodXBasis b b' (.inl k) = ((biprod.inl : K ⟶ K ⊞ L).f i).hom (b k) := by
  rw [biprodXBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, inl_f_comp_biprodXIso_trans_biprodIsoProd_hom]
  simp

@[simp]
theorem biprodXBasis_inr (k : σ) :
    biprodXBasis b b' (.inr k) = ((biprod.inr : L ⟶ K ⊞ L).f i).hom (b' k) := by
  rw [biprodXBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, inr_f_comp_biprodXIso_trans_biprodIsoProd_hom]
  simp

section HomologyBasis

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

/-- The basis of the homology {lean}`(K ⊞ L).homology i` of a biproduct of complexes of modules made
of the images of a basis $`b` of {lean}`K.homology i` under
{lean}`homologyMap (biprod.inl : K ⟶ K ⊞ L) i`, followed by the images of a basis $`b'` of
{lean}`L.homology i` under {lean}`homologyMap (biprod.inr : L ⟶ K ⊞ L) i`. -/
noncomputable def biprodHomologyBasis (hb : Module.Basis κ R (K.homology i))
    (hb' : Module.Basis σ R (L.homology i)) :
    Module.Basis (κ ⊕ σ) R ((K ⊞ L).homology i) :=
  (hb.prod hb').map (homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

variable (K L i) in
/-- Under the identification {lean}`homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of
{lean}`(K ⊞ L).homology i` with the product module {lean}`K.homology i × L.homology i`, the map
induced on homology by the first biproduct inclusion is {name}`LinearMap.inl`. -/
theorem homologyMap_inl_comp_homologyBiprodIso_trans_biprodIsoProd_hom :
    homologyMap (biprod.inl : K ⟶ K ⊞ L) i ≫
        (homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inl R (K.homology i) (L.homology i)) := by
  have hinl : (biprod.inl : K.homology i ⟶ K.homology i ⊞ L.homology i) ≫
      (homologyBiprodIso K L i).inv = homologyMap (biprod.inl : K ⟶ K ⊞ L) i :=
    biprod.inl_desc _ _
  rw [Iso.trans_hom, ← hinl, Category.assoc, Iso.inv_hom_id_assoc,
    ModuleCat.inl_comp_biprodIsoProd_hom]

variable (K L i) in
/-- Under the identification {lean}`homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _` of
{lean}`(K ⊞ L).homology i` with the product module {lean}`K.homology i × L.homology i`, the map
induced on homology by the second biproduct inclusion is {name}`LinearMap.inr`. -/
theorem homologyMap_inr_comp_homologyBiprodIso_trans_biprodIsoProd_hom :
    homologyMap (biprod.inr : L ⟶ K ⊞ L) i ≫
        (homologyBiprodIso K L i ≪≫ ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inr R (K.homology i) (L.homology i)) := by
  have hinr : (biprod.inr : L.homology i ⟶ K.homology i ⊞ L.homology i) ≫
      (homologyBiprodIso K L i).inv = homologyMap (biprod.inr : L ⟶ K ⊞ L) i :=
    biprod.inr_desc _ _
  rw [Iso.trans_hom, ← hinr, Category.assoc, Iso.inv_hom_id_assoc,
    ModuleCat.inr_comp_biprodIsoProd_hom]

@[simp]
theorem biprodHomologyBasis_inl (hb : Module.Basis κ R (K.homology i))
    (hb' : Module.Basis σ R (L.homology i)) (k : κ) :
    biprodHomologyBasis hb hb' (.inl k) =
      (homologyMap (biprod.inl : K ⟶ K ⊞ L) i).hom (hb k) := by
  rw [biprodHomologyBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    Iso.toLinearEquiv_apply, ← ModuleCat.comp_apply,
    homologyMap_inl_comp_homologyBiprodIso_trans_biprodIsoProd_hom]
  simp

@[simp]
theorem biprodHomologyBasis_inr (hb : Module.Basis κ R (K.homology i))
    (hb' : Module.Basis σ R (L.homology i)) (k : σ) :
    biprodHomologyBasis hb hb' (.inr k) =
      (homologyMap (biprod.inr : L ⟶ K ⊞ L) i).hom (hb' k) := by
  rw [biprodHomologyBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    Iso.toLinearEquiv_apply, ← ModuleCat.comp_apply,
    homologyMap_inr_comp_homologyBiprodIso_trans_biprodIsoProd_hom]
  simp

end HomologyBasis

end Basis

/-! # Ranks of the differentials of a biproduct -/

section Finrank

variable {F : Type*} [DivisionRing F] {K L : HomologicalComplex (ModuleCat.{v} F) c}

/-- The differentials of a biproduct of complexes of vector spaces have images of dimension the sum
of the dimensions of the images of the differentials of the two summands, when the terms of the
summands in the source degree are finite-dimensional. -/
theorem finrank_range_biprod_d (i j : ι) [Module.Finite F (K.X i)] [Module.Finite F (L.X i)] :
    Module.finrank F (LinearMap.range ((K ⊞ L).d i j).hom) =
      Module.finrank F (LinearMap.range (K.d i j).hom) +
        Module.finrank F (LinearMap.range (L.d i j).hom) := by
  let e (k : ι) := biprodXIso K L k ≪≫ ModuleCat.biprodIsoProd (K.X k) (L.X k)
  -- Read in the product modules, the differential of `K ⊞ L` is the product of the differentials.
  have hd : (K ⊞ L).d i j ≫ (e j).hom =
      (e i).hom ≫ ModuleCat.ofHom (LinearMap.prodMap (K.d i j).hom (L.d i j).hom) := by
    apply biprodX_ext_from
    · rw [reassoc_of% (biprod.inl : K ⟶ K ⊞ L).comm i j,
        inl_f_comp_biprodXIso_trans_biprodIsoProd_hom,
        reassoc_of% inl_f_comp_biprodXIso_trans_biprodIsoProd_hom]
      ext x <;> simp
    · rw [reassoc_of% (biprod.inr : L ⟶ K ⊞ L).comm i j,
        inr_f_comp_biprodXIso_trans_biprodIsoProd_hom,
        reassoc_of% inr_f_comp_biprodXIso_trans_biprodIsoProd_hom]
      ext x <;> simp
  have hrange : (LinearMap.range ((K ⊞ L).d i j).hom).map (e j).toLinearEquiv.toLinearMap =
      (LinearMap.range (K.d i j).hom).prod (LinearMap.range (L.d i j).hom) := by
    rw [← LinearMap.range_comp, ← LinearMap.range_prodMap,
      ← LinearMap.range_comp_of_range_eq_top _ (e i).toLinearEquiv.range]
    exact congrArg (fun f ↦ LinearMap.range (ModuleCat.Hom.hom f)) hd
  rw [← LinearEquiv.finrank_map_eq (e j).toLinearEquiv, hrange, Submodule.finrank_prod]

end Finrank

/-! # Elements of biproducts of complexes of modules -/

section Elements

variable {K₁ K₂ : HomologicalComplex (ModuleCat.{v} R) c} (φ₁ : K₁ ⟶ K) (φ₂ : K₂ ⟶ K)
  (ψ₁ : K ⟶ K₁) (ψ₂ : K ⟶ K₂) (i : ι)

/-- {lean}`biprod.desc φ₁ φ₂` sends an element {lean}`x` of a term of {lean}`K₁ ⊞ K₂` to the sum of
the images of its two components. -/
theorem biprod_desc_f_apply (x : (K₁ ⊞ K₂).X i) :
    ((biprod.desc φ₁ φ₂).f i).hom x =
      (φ₁.f i).hom (((biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i).hom x) +
        (φ₂.f i).hom (((biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i).hom x) := by
  simp [biprod.desc_eq]

/-- {lean}`biprod.lift ψ₁ ψ₂` sends an element {lean}`x` of a term of {lean}`K` to the sum of the
inclusions of its two images. -/
theorem biprod_lift_f_apply (x : K.X i) :
    ((biprod.lift ψ₁ ψ₂).f i).hom x =
      ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i).hom ((ψ₁.f i).hom x) +
        ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i).hom ((ψ₂.f i).hom x) := by
  simp [biprod.lift_eq]

variable {i}

/-- The first projection of {lean}`K₁ ⊞ K₂` inverts the first inclusion. -/
@[simp]
theorem biprod_inl_fst_f_apply (x : K₁.X i) :
    (biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i x) = x := by
  rw [← ConcreteCategory.comp_apply, biprod_inl_fst_f, ConcreteCategory.id_apply]

/-- The first projection of {lean}`K₁ ⊞ K₂` vanishes on the second summand. -/
@[simp]
theorem biprod_inr_fst_f_apply (y : K₂.X i) :
    (biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i y) = 0 := by
  simp [← ConcreteCategory.comp_apply]

/-- The second projection of {lean}`K₁ ⊞ K₂` vanishes on the first summand. -/
@[simp]
theorem biprod_inl_snd_f_apply (x : K₁.X i) :
    (biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i x) = 0 := by
  simp [← ConcreteCategory.comp_apply]

/-- The second projection of {lean}`K₁ ⊞ K₂` inverts the second inclusion. -/
@[simp]
theorem biprod_inr_snd_f_apply (y : K₂.X i) :
    (biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i y) = y := by
  rw [← ConcreteCategory.comp_apply, biprod_inr_snd_f, ConcreteCategory.id_apply]

/-- An element of a term of {lean}`K₁ ⊞ K₂` is the sum of the inclusions of its two components. -/
theorem biprod_inl_fst_add_inr_snd_f_apply (x : (K₁ ⊞ K₂).X i) :
    (biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i ((biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f i x) +
      (biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i ((biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f i x) = x := by
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using ConcreteCategory.congr_hom (biprod_total_f K₁ K₂ i) x

end Elements

end HomologicalComplex
