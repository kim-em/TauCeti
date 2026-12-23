/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products and multiplication of ideal sheaves

For ideal sheaves $`I` and $`J` on a scheme $`X`, products of local functions in $`I` and $`J` are
local functions in the product ideal sheaf $`I \cdot J`. This file packages that multiplication,
first on sections and then as a morphism $`I \otimes J \longrightarrow I \cdot J` of
$`\mathcal{O}_X`-modules out of the tensor product. It is the restriction of the multiplication
$`\mathcal{O}_X \otimes \mathcal{O}_X \cong \mathcal{O}_X` of the structure sheaf along the
inclusions of $`I`, $`J` and $`I \cdot J` into $`\mathcal{O}_X`. No hypothesis is placed on $`I` or
$`J`; when $`J` is the ideal sheaf of an effective Cartier divisor the multiplication is an
isomorphism
({name (scope := "TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct")}`AlgebraicGeometry.Scheme.IdealSheafData.tensorProductSheafIso`).

For a finite locally free module sheaf $`M`, a section of $`M` lifting through $`M \otimes I` has
its corresponding dual functional's image ideal contained in $`I`. If the support of $`I` meets the
nonvanishing locus of that functional, $`M \otimes I \to M` is not surjective on global sections.

## Main declarations

* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.mul_mem_sections_mul)}`Scheme.IdealSheafData.mul_mem_sections_mul`:
  products of sections of $`I` and $`J` are sections of $`I \cdot J`, and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.sectionsMul)}`Scheme.IdealSheafData.sectionsMul`
  is the resulting multiplication map $`\Gamma(I, U) \times \Gamma(J, U) \to \Gamma(I \cdot J, U)`;
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.tensorPresheafHom)}`Scheme.IdealSheafData.tensorPresheafHom`:
  the multiplication $`I \otimes J \longrightarrow I \cdot J` on the sectionwise tensor product of
  presheaves of modules;
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.sheafMul)}`Scheme.IdealSheafData.sheafMul`:
  the multiplication morphism $`I \otimes J \longrightarrow I \cdot J` of $`\mathcal{O}_X`-modules,
  characterized by
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.sheafMul_sheafι)}`sheafMul_sheafι` as
  the restriction of the multiplication of $`\mathcal{O}_X`, surjective on sections over affine
  opens
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.sheafMul_app_surjective)}`Scheme.IdealSheafData.sheafMul_app_surjective`)
  and so an epimorphism
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.epi_sheafMul)}`Scheme.IdealSheafData.epi_sheafMul`);
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.tensorPresheafHom)}`tensorPresheafHom`
  is likewise locally surjective
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.isLocallySurjective_tensorPresheafHom)}`Scheme.IdealSheafData.isLocallySurjective_tensorPresheafHom`);
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.sheafιUnit)}`Scheme.IdealSheafData.sheafιUnit`:
  the inclusion $`I \longrightarrow \mathcal{O}_X` read as a morphism to the monoidal unit of
  {name (full := AlgebraicGeometry.Scheme.Modules)}`Scheme.Modules` of $`X`, with its transport rule
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.eqToHom_sheafιUnit)}`Scheme.IdealSheafData.eqToHom_sheafιUnit`;
* {forward (full := AlgebraicGeometry.Scheme.Modules.imageIdealSheaf_le_of_tensorLift)}`Scheme.Modules.imageIdealSheaf_le_of_tensorLift`:
  a tensor lift places the functional's image ideal in the given ideal sheaf;
* {forward (full := AlgebraicGeometry.Scheme.Modules.not_surjective_app_tensorIdeal)}`Scheme.Modules.not_surjective_app_tensorIdeal`:
  an ideal meeting the nonvanishing locus of a dual functional prevents surjectivity on global
  sections.

## References

* The construction of the multiplication map follows the Cartier divisor version
  {name (scope := "TauCeti.AlgebraicGeometry.CartierDivisor.TensorProduct")}`AlgebraicGeometry.Scheme.CartierDivisor.tensorProductSheafIso`
  in {module -checked}`TauCeti.AlgebraicGeometry.CartierDivisor.TensorProduct`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}}

/-- Products of sections of two ideal sheaves are sections of their product. -/
theorem mul_mem_sections_mul {I J : X.IdealSheafData} {U : X.Opens} {s t : Γ(X, U)}
    (hs : s ∈ I.sections U) (ht : t ∈ J.sections U) : s * t ∈ (I * J).sections U := by
  refine (I * J).mem_sections_of_forall_exists fun x hx ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  refine ⟨W, homOfLE hWU, hxW, ?_⟩
  have hsW := I.map_mem_sections (homOfLE hWU) hs
  have htW := J.map_mem_sections (homOfLE hWU) ht
  rw [I.sections_eq_ideal ⟨W, hW⟩] at hsW
  rw [J.sections_eq_ideal ⟨W, hW⟩] at htW
  rw [map_mul, (I * J).sections_eq_ideal ⟨W, hW⟩, ideal_mul]
  exact Ideal.mul_mem_mul hsW htW

variable (I J : X.IdealSheafData) (U : X.Opens)

/-- The product of the ideals of sections is contained in the sections of the product ideal
sheaf. -/
lemma sections_mul_sections_le : I.sections U * J.sections U ≤ (I * J).sections U :=
  Ideal.mul_le.mpr fun _ hs _ ht ↦ mul_mem_sections_mul hs ht

/-- Multiplication of local functions, as a map from sections of {lean}`I` and {lean}`J` to sections
of $`I \cdot J`. -/
def sectionsMul (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) : Γ((I * J).sheaf, U) :=
  (I * J).sectionMk _ (mul_mem_sections_mul (I.sheafι_app_mem U s) (J.sheafι_app_mem U t))

/-- {name}`sectionsMul` multiplies the underlying local functions. -/
@[simp]
lemma sheafι_app_sectionsMul (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    Scheme.Modules.Hom.app (I * J).sheafι U (sectionsMul I J U s t) =
      HMul.hMul (α := Γ(X, U)) (β := Γ(X, U)) (Scheme.Modules.Hom.app I.sheafι U s)
        (Scheme.Modules.Hom.app J.sheafι U t) :=
  sheafι_app_sectionMk _ _ _

/-- On sections built from local functions {lean}`a` and {lean}`b`, {name}`sectionsMul` is the
product $`a \cdot b`. -/
@[simp]
lemma sectionsMul_sectionMk {a b : Γ(X, U)} (ha : a ∈ I.sections U) (hb : b ∈ J.sections U) :
    sectionsMul I J U (I.sectionMk a ha) (J.sectionMk b hb) =
      (I * J).sectionMk (a * b) (mul_mem_sections_mul ha hb) :=
  (I * J).sheafι_app_injective U <| by
    simp only [sectionsMul, sheafι_app_sectionMk]
    -- The two products agree up to the identification of the sections of `𝒪_X` over `U`, as a
    -- module over itself, with the ring `Γ(X, U)`.
    rfl

variable {I J U}

/-- {name}`sectionsMul` is additive in its first argument. -/
@[simp]
lemma sectionsMul_add_left (s s' : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J U (s + s') t = sectionsMul I J U s t + sectionsMul I J U s' t :=
  (I * J).sheafι_app_injective U <| by
    simp only [sectionsMul, map_add, sheafι_app_sectionMk]
    exact add_mul (R := Γ(X, U)) _ _ _

/-- {name}`sectionsMul` is additive in its second argument. -/
@[simp]
lemma sectionsMul_add_right (s : Γ(I.sheaf, U)) (t t' : Γ(J.sheaf, U)) :
    sectionsMul I J U s (t + t') = sectionsMul I J U s t + sectionsMul I J U s t' :=
  (I * J).sheafι_app_injective U <| by
    simp only [sectionsMul, map_add, sheafι_app_sectionMk]
    exact mul_add (R := Γ(X, U)) _ _ _

/-- {name}`sectionsMul` is $`\Gamma(X, U)`-linear in its first argument. -/
@[simp]
lemma sectionsMul_smul_left (r : Γ(X, U)) (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J U (r • s) t = r • sectionsMul I J U s t :=
  (I * J).sheafι_app_injective U <| by
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul (I * J).sheafι r _).symm
    simp only [sectionsMul, sheafι_app_sectionMk]
    refine (congrArg (fun x : Γ(X, U) ↦ x * _)
      (Scheme.Modules.Hom.app_smul I.sheafι r s)).trans ?_
    exact mul_assoc (G := Γ(X, U)) _ _ _

/-- {name}`sectionsMul` is $`\Gamma(X, U)`-linear in its second argument. -/
@[simp]
lemma sectionsMul_smul_right (r : Γ(X, U)) (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J U s (r • t) = r • sectionsMul I J U s t :=
  (I * J).sheafι_app_injective U <| by
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul (I * J).sheafι r _).symm
    simp only [sectionsMul, sheafι_app_sectionMk]
    refine (congrArg (fun x : Γ(X, U) ↦ _ * x)
      (Scheme.Modules.Hom.app_smul J.sheafι r t)).trans ?_
    exact mul_left_comm (G := Γ(X, U)) _ _ _

/-- Restriction commutes with multiplication of sections. -/
@[simp]
lemma sectionsMul_map {V : X.Opens} (i : V ⟶ U) (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J V (I.sheaf.presheaf.map i.op s) (J.sheaf.presheaf.map i.op t) =
      (I * J).sheaf.presheaf.map i.op (sectionsMul I J U s t) :=
  (I * J).sheafι_app_injective V <| by
    simp only [sectionsMul, sheafι_app_sectionMk, sheafι_app_map]
    exact (map_mul (X.presheaf.map i.op).hom _ _).symm

variable (I J U)

/-- The multiplication morphism of presheaves of modules $`I \otimes J \longrightarrow I \cdot J`.
-/
def tensorPresheafHom :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.sheaf.obj) I.sheaf.val
      J.sheaf.val ⟶ (I * J).sheaf.val where
  app U := ModuleCat.MonoidalCategory.tensorLift (fun s t ↦ sectionsMul I J U.unop s t)
    sectionsMul_add_left sectionsMul_smul_left sectionsMul_add_right sectionsMul_smul_right
  naturality f := ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ sectionsMul_map f.unop s t

/-- On a pure tensor of sections over {lean}`U`, {name}`tensorPresheafHom` is {name}`sectionsMul`.
-/
lemma tensorPresheafHom_app_tmul (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    (tensorPresheafHom I J).app (op U) (s ⊗ₜ t) = sectionsMul I J U s t :=
  (rfl)

/-- Over an affine open {lean}`V`, multiplication $`I \otimes J \longrightarrow I \cdot J` is
surjective on sections: the sections of $`I \cdot J` form the ideal $`I(V) J(V)`, the range of
multiplication $`I(V) \otimes J(V) \longrightarrow \Gamma(X, V)`. -/
private lemma tensorPresheafHom_app_surjective {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Surjective ((tensorPresheafHom I J).app (op V)) := by
  -- The inclusion `K ⟶ 𝒪_X` identifies the sections of `K` over `V` with the ideal `K(V)`.
  let ι (K : X.IdealSheafData) : Γ(K.sheaf, V) →ₗ[Γ(X, V)] Γ(X, V) := K.sheafι.appₗ V
  have hι (K : X.IdealSheafData) : ⇑(ι K) = ⇑(K.sheafι.app V) := Modules.Hom.coe_appₗ _ _
  let e (K : X.IdealSheafData) : Γ(K.sheaf, V) ≃ₗ[Γ(X, V)] K.ideal ⟨V, hV⟩ :=
    (K.sheafSectionsEquiv V).trans (LinearEquiv.ofEq _ _ (K.sections_eq_ideal ⟨V, hV⟩))
  have he (K : X.IdealSheafData) (s : Γ(K.sheaf, V)) :
      (e K s : Γ(X, V)) = Scheme.Modules.Hom.app K.sheafι V s :=
    (LinearEquiv.coe_ofEq_apply (K.sections_eq_ideal ⟨V, hV⟩) (K.sheafSectionsEquiv V s)).trans
      (coe_sheafSectionsEquiv_apply K V s)
  -- Under these identifications, multiplication of sections is `Submodule.mulMap`.
  have h : ι (I * J) ∘ₗ ((tensorPresheafHom I J).app (op V)).hom =
      Submodule.mulMap _ _ ∘ₗ (TensorProduct.congr (e I) (e J)).toLinearMap :=
    TensorProduct.ext' fun s t ↦ (congrFun (hι (I * J)) _).trans <|
      (sheafι_app_sectionsMul I J V s t).trans (congrArg₂ (· * ·) (he I s).symm (he J t).symm)
  intro z
  have hz := (I * J).sheafι_app_mem V z
  rw [(I * J).sections_eq_ideal ⟨V, hV⟩, ideal_mul, Pi.mul_apply, ← Submodule.mulMap_range] at hz
  obtain ⟨w, hw⟩ := hz
  refine ⟨(TensorProduct.congr (e I) (e J)).symm w, (I * J).sheafι_app_injective V ?_⟩
  rw [← hw, ← hι (I * J)]
  exact (LinearMap.congr_fun h _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))

/-- *Multiplication of ideal sheaves is locally surjective*, being surjective on sections over
affine opens. -/
lemma isLocallySurjective_tensorPresheafHom :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (tensorPresheafHom I J)) where
  imageSieve_mem {U} z x hx := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    obtain ⟨w, hw⟩ := tensorPresheafHom_app_surjective I J hV
      ((I * J).sheaf.presheaf.map (homOfLE hVU).op z)
    exact ⟨V, homOfLE hVU, ⟨w, hw⟩, hxV⟩

section SheafMul

open MonoidalCategory

/-- The sectionwise monoidal structure on presheaves of modules over the ring sheaf of {lean}`X`.
Instance search does not find it, nor the two instances below, as it cannot unify the topological
sheaf {lean}`X.sheaf` with a sheaf on a site; they are supplied here. -/
local instance : MonoidalCategory
    (_root_.PresheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj) :=
  TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf X.sheaf

/-- The monoidal structure on sheaves of modules over the ring sheaf of {lean}`X`, as on
{lean}`X.Modules`. -/
local instance : MonoidalCategory
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
  TauCeti.SheafOfModules.monoidalCategory X.sheaf

/-- The inclusion of sheaves of modules into presheaves of modules is lax monoidal. -/
local instance :
    (SheafOfModules.forget.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).LaxMonoidal :=
  TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf

/-- On presheaves, multiplication of local functions $`I \otimes J \longrightarrow I \cdot J`
followed by the inclusion into $`\mathcal{O}_X` is the inclusion
$`I \otimes J \longrightarrow \mathcal{O}_X \otimes \mathcal{O}_X` followed by the multiplication of
$`\mathcal{O}_X`. -/
private lemma tensorPresheafHom_comp_sheafι :
    tensorPresheafHom I J ≫ (I * J).sheafι.val =
      (I.sheafι.val ⊗ₘ J.sheafι.val) ≫
        (λ_ (𝟙_ (_root_.PresheafOfModules.{u}
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj))).hom := by
  ext1 U
  refine ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ ?_
  -- Both sides are the product of the two local functions: on the left by
  -- `sheafι_app_sectionMk`, on the right because the left unitor of `𝒪_X(U)` is its
  -- multiplication.
  exact (sheafι_app_sectionMk _ _ _).trans rfl

/-- Multiplication of local functions $`I \otimes J \longrightarrow I \cdot J`, as a morphism of
$`\mathcal{O}_X`-modules out of the tensor product. It is the restriction of the multiplication of
$`\mathcal{O}_X` ({forward}`sheafMul_sheafι`). -/
def sheafMul : I.sheaf ⊗ J.sheaf ⟶ (I * J).sheaf :=
  (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) I.sheaf J.sheaf).hom ≫
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).homEquiv _ _).symm
      (tensorPresheafHom I J)

/-- On underlying presheaves, {name}`sheafMul` is the sectionwise multiplication
{name}`tensorPresheafHom`. -/
private lemma forget_μ_comp_sheafMul :
    Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        I.sheaf J.sheaf ≫
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).map (sheafMul I J) =
    tensorPresheafHom I J :=
  (TauCeti.SheafOfModules.forget_μ_comp_map (R := X.sheaf) (sheafMul I J)).trans
    ((congrArg _ (Iso.inv_hom_id_assoc _ _)).trans (Equiv.apply_symm_apply _ _))

/-- Multiplication $`I \otimes J \longrightarrow I \cdot J`, followed by the inclusion
$`I \cdot J \longrightarrow \mathcal{O}_X`, is the inclusion
$`I \otimes J \longrightarrow \mathcal{O}_X \otimes \mathcal{O}_X` followed by the multiplication
$`\mathcal{O}_X \otimes \mathcal{O}_X \cong \mathcal{O}_X`. As the inclusion is a monomorphism, this
characterizes {name}`sheafMul`. -/
@[reassoc]
theorem sheafMul_sheafι :
    sheafMul I J ≫ (I * J).sheafι = (I.sheafι ⊗ₘ J.sheafι) ≫ (λ_ (𝟙_ X.Modules)).hom := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
  -- The composites are taken in `X.Modules` and in the category of sheaves of modules over
  -- `ringCatSheaf X.sheaf`, which agree only up to unfolding, so they are rewritten with `erw`.
  erw [Functor.map_comp, reassoc_of% forget_μ_comp_sheafMul I J, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc]
  -- The inclusion of sheaves of modules has identity unit map, so its left unitality reads
  -- `μ ≫ forget.map λ = λ` on `𝒪_X`.
  have h := Functor.LaxMonoidal.left_unitality
    (F := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) (𝟙_ _)
  have hε : Functor.LaxMonoidal.ε
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) = 𝟙 _ :=
    TauCeti.SheafOfModules.forget_ε X.sheaf
  rw [hε] at h
  erw [id_whiskerRight, Category.id_comp] at h
  erw [← h]
  exact tensorPresheafHom_comp_sheafι I J

/-- *Multiplication of ideal sheaves is surjective on affine sections.* Over an affine open
{lean}`V`, every section of $`I \cdot J` is the image under {name}`sheafMul` of a section of
$`I \otimes J`: the sections of $`I \cdot J` form the ideal $`I(V) J(V)`, whose elements are sums of
products. -/
theorem sheafMul_app_surjective {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Surjective (Scheme.Modules.Hom.app (sheafMul I J) V) := fun z ↦ by
  obtain ⟨w, rfl⟩ := tensorPresheafHom_app_surjective I J hV z
  -- On sections, `sheafMul` after the comparison of tensor products is `tensorPresheafHom`.
  exact ⟨_, ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.app (op V)) (forget_μ_comp_sheafMul I J)) w⟩

/-- *Multiplication of ideal sheaves is an epimorphism.* Multiplication of local functions
$`I \otimes J \longrightarrow I \cdot J` is an epimorphism of $`\mathcal{O}_X`-modules, for all
ideal sheaves {lean}`I` and {lean}`J`, as it is surjective on sections over affine opens. -/
theorem epi_sheafMul : Epi (sheafMul I J) :=
  Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun _ ↦ sheafMul_app_surjective I J

end SheafMul

section SheafιUnit

open MonoidalCategory

/-- The inclusion $`I \longrightarrow \mathcal{O}_X`, read as a morphism to the monoidal unit of
{lean}`X.Modules`, so that composites with morphisms out of tensor products are formed in a single
category. -/
def sheafιUnit (J : X.IdealSheafData) : J.sheaf ⟶ 𝟙_ X.Modules :=
  J.sheafι

/-- The inclusion $`J \longrightarrow \mathcal{O}_X`, read as a morphism to the monoidal unit, is
{name}`sheafι`. -/
theorem sheafιUnit_def (J : X.IdealSheafData) : J.sheafιUnit = J.sheafι :=
  (rfl)

/-- The inclusion $`J \longrightarrow \mathcal{O}_X`, read as a morphism to the monoidal unit, is a
monomorphism. -/
instance mono_sheafιUnit (J : X.IdealSheafData) : Mono J.sheafιUnit :=
  inferInstanceAs (Mono J.sheafι)

/-- Transport along an equality of ideal sheaves commutes with the inclusions into $`\mathcal{O}_X`.
-/
@[reassoc]
lemma eqToHom_sheafιUnit {J K : X.IdealSheafData} (h : J = K) :
    eqToHom (congrArg sheaf h) ≫ K.sheafιUnit = J.sheafιUnit := by
  subst h
  exact Category.id_comp _

end SheafιUnit

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

open MonoidalCategory MonoidalClosed TauCeti

noncomputable section

variable {X : Scheme.{u}}

/-- If the section corresponding to a functional lifts through tensoring with an ideal sheaf,
the image ideal of the functional is contained in that ideal sheaf. -/
theorem imageIdealSheaf_le_of_tensorLift (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType]
    (I : X.IdealSheafData)
    (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules)
    (t : 𝟙_ X.Modules ⟶ M ⊗ I.sheaf)
    (ht : t ≫ M ◁ I.sheafι ≫ (ρ_ M).hom = dualHomUnitEquiv M φ) :
    φ.imageIdealSheaf ≤ I := by
  let D := (ihom M).obj (𝟙_ X.Modules)
  let : ExactPairing D M := exactPairingOfIsIsoDualTensorIhom
  let i : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
  let ψ : D ⟶ I.sheaf := (λ_ D).inv ≫
    (tensorRightHomEquiv (𝟙_ X.Modules) D M I.sheaf).symm (t ≫ (β_ M I.sheaf).hom)
  have hφ : tensorRightHomEquiv (𝟙_ X.Modules) D M (𝟙_ X.Modules) ((λ_ D).hom ≫ φ) =
      dualHomUnitEquiv M φ ≫ (λ_ M).inv := by
    rw [dualHomUnitEquiv_apply, ← exactPairingOfIsIsoDualTensorIhom_coevaluation]
    dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
    simp only [comp_whiskerRight]
    monoidal
  have hψ : ψ ≫ i = φ := by
    apply (cancel_epi (λ_ D).hom).mp
    apply (tensorRightHomEquiv (𝟙_ X.Modules) D M (𝟙_ X.Modules)).injective
    dsimp only [ψ]
    rw [← Category.assoc, Iso.hom_inv_id_assoc, tensorRightHomEquiv_naturality,
      Equiv.apply_symm_apply, Category.assoc,
      ← BraidedCategory.braiding_naturality_right, hφ, ← ht]
    simp only [braiding_tensorUnit_right, Category.assoc]
    rfl
  exact φ.imageIdealSheaf_le_of_factor I ψ hψ

/-- Tensoring with an ideal sheaf does not surject onto global sections of a finite locally
free sheaf when the ideal support meets the nonvanishing locus of a dual functional. -/
theorem not_surjective_app_tensorIdeal (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType]
    (I : X.IdealSheafData) (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules)
    (x : X) (hxI : x ∈ I.support) (hxφ : x ∉ φ.imageIdealSheaf.support) :
    ¬Function.Surjective ((M ◁ I.sheafι ≫ (ρ_ M).hom).app ⊤) := by
  intro hsurj
  obtain ⟨t, ht⟩ := exists_unitHom_comp_eq_of_surjective_app_top hsurj (dualHomUnitEquiv M φ)
  exact hxφ (IdealSheafData.support_antitone
    (imageIdealSheaf_le_of_tensorLift M I φ t ht) hxI)

end

end AlgebraicGeometry.Scheme.Modules
