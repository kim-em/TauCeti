/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.Cone.Homotopy
public import TauCeti.Analysis.CStarAlgebra.Pullback
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

set_option doc.verso true

/-!
# Mapping cones of ⋆-homomorphisms of C⋆-algebras

For a ℂ-linear non-unital ⋆-homomorphism $`\varphi \colon A \to B` (a {name}`NonUnitalStarAlgHom`)
of non-unital complex C⋆-algebras, the mapping cone {forward}`TauCeti.CStarMappingCone` of
$`\varphi` is the pullback C⋆-algebra
$`C_\varphi = \{(a, f) \in A \times \operatorname{CStarCone}(B) \mid \varphi(a) = f(1)\}` of
$`\varphi` and the cone quotient map {name}`TauCeti.CStarCone.evalOne` (Blackadar, _Operator
Algebras_, II.5.5.10). It inherits the coordinates, the universal property and the kernel
identification of {name}`TauCeti.CStarPullback`.

## Main declarations

* {forward}`TauCeti.CStarMappingCone`: the mapping cone, as {name}`TauCeti.CStarPullback` of
  $`\varphi` and {name}`TauCeti.CStarCone.evalOne`.
* {forward}`TauCeti.CStarMappingCone.map`, {forward}`TauCeti.CStarMappingCone.map_id` and
  {forward}`TauCeti.CStarMappingCone.map_comp`: functoriality for commuting squares.
* {forward}`TauCeti.CStarMappingCone.inr`, {forward}`TauCeti.CStarMappingCone.mem_range_inr_iff`,
  {forward}`TauCeti.CStarMappingCone.exact_inr_fstHom` and
  {forward}`TauCeti.CStarMappingCone.equivKerFstHom`: the extension
  $`0 \to \operatorname{CStarSuspension}(B) \to C_\varphi \to A \to 0`, with inclusion
  $`g \mapsto (0, g)` and projection $`(a, f) \mapsto a`, natural in commuting squares
  ({forward}`TauCeti.CStarMappingCone.map_comp_inr`). Surjectivity of the projection is
  {name}`TauCeti.CStarPullback.fstHom_surjective` applied to $`\varphi` and
  {name}`TauCeti.CStarCone.evalOne_surjective`; the ⋆-isomorphism
  $`C_\varphi / \ker(\operatorname{fstHom}) \cong A` of the quotient by the kernel of
  {name}`TauCeti.CStarPullback.fstHom` is {name}`TauCeti.CStarPullback.quotientKerFstHomEquiv`
  applied to $`\varphi` and {name}`TauCeti.CStarCone.evalOne_surjective` (with
  {name}`TauCeti.CStarPullback.quotientKerFstHomEquiv_mk`).
* {forward}`TauCeti.CStarMappingCone.sectionCLM` and {forward}`TauCeti.CStarMappingCone.sectionCP`:
  the isometric completely positive section $`a \mapsto (a, t \mapsto t \cdot \varphi(a))` of the
  projection, and {forward}`TauCeti.CStarMappingCone.sectionCLM_map_mul_eq_iff`: it is
  multiplicative on a pair $`(a, b)` exactly when $`\varphi(a b) = 0`.
* {forward}`TauCeti.CStarMappingCone.idEquivCone` and
  {forward}`TauCeti.CStarMappingCone.isContractibleCStarAlgebra_id`: $`C_{\mathrm{id}}` is
  ⋆-isomorphic to $`\operatorname{CStarCone}(A)`, hence contractible.
* {forward}`TauCeti.CStarMappingCone.zeroEquivProd`,
  {forward}`TauCeti.CStarMappingCone.not_isContractibleCStarAlgebra_zero` and
  {forward}`TauCeti.CStarMappingCone.isEmpty_starHomotopyEquiv_id_zero`: $`C_0` is ⋆-isomorphic to
  $`A \times \operatorname{CStarSuspension}(B)`, which is not contractible for nontrivial unital
  $`A`, so $`C_{\mathrm{id}}` and $`C_0` differ already for $`A = B = \mathbb{C}`.

The construction follows the mapping cone of the Tau Ceti contributors in
https://github.com/TauCetiProject/TauCeti/pull/41355 (paths, cones, suspensions, mapping cones and
homotopies of C⋆-algebras), rebuilt on {name}`TauCeti.CStarPullback`.

## References

* Bruce Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_,
  II.5.5.10–II.5.5.11.
-/

public section

noncomputable section

open Set unitInterval
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

/-- The mapping cone
$`C_\varphi = \{(a, f) \in A \times \operatorname{CStarCone}(B) \mid \varphi(a) = f(1)\}` of a
$`\star`-homomorphism {lean}`φ : A →⋆ₙₐ[ℂ] B`: the pullback of {lean}`φ` and the cone quotient map
{name}`CStarCone.evalOne`. -/
abbrev CStarMappingCone {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : Type _ :=
  CStarPullback φ (CStarCone.evalOne (A := B))

namespace CStarMappingCone

section Basic

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {φ : A →⋆ₙₐ[ℂ] B}

/-- The defining equation $`\varphi a = f 1` of an element $`(a, f)` of the mapping cone. -/
theorem apply_fst_eq (x : CStarMappingCone φ) : φ x.fst = x.snd 1 :=
  x.condition.trans (CStarCone.evalOne_apply _)

end Basic

section Map

variable {A B C D E F : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra F]

/-- The $`\star`-homomorphism of mapping cones $`(a, f) \mapsto (\alpha a, \beta \circ f)` induced
by a commuting square $`\psi \circ \alpha = \beta \circ \varphi`. -/
def map {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] D)
    (h : ψ.comp α = β.comp φ) : CStarMappingCone φ →⋆ₙₐ[ℂ] CStarMappingCone ψ :=
  CStarPullback.map α (CStarCone.map β) β h (CStarCone.evalOne_comp_map β)

@[simp] theorem fst_map_apply {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) (x : CStarMappingCone φ) :
    (map α β h x).fst = α x.fst := by
  simp [map]

@[simp] theorem snd_map_apply {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) (x : CStarMappingCone φ) :
    (map α β h x).snd = CStarCone.map β x.snd := by
  simp [map]

@[simp] theorem fstHom_comp_map {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) :
    (CStarPullback.fstHom ψ CStarCone.evalOne).comp (map α β h) =
      α.comp (CStarPullback.fstHom φ CStarCone.evalOne) := by
  simp [map]

@[simp] theorem sndHom_comp_map {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) :
    (CStarPullback.sndHom ψ CStarCone.evalOne).comp (map α β h) =
      (CStarCone.map β).comp (CStarPullback.sndHom φ CStarCone.evalOne) := by
  simp [map]

@[simp] theorem map_id (φ : A →⋆ₙₐ[ℂ] B) :
    map (φ := φ) (.id ℂ A) (.id ℂ B) rfl = .id ℂ (CStarMappingCone φ) := by
  ext x : 1
  exact CStarPullback.ext (by simp [map]) (by simp [map])

theorem map_comp {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} {χ : E →⋆ₙₐ[ℂ] F}
    (α₁ : A →⋆ₙₐ[ℂ] C) (β₁ : B →⋆ₙₐ[ℂ] D) (α₂ : C →⋆ₙₐ[ℂ] E) (β₂ : D →⋆ₙₐ[ℂ] F)
    (h₁ : ψ.comp α₁ = β₁.comp φ) (h₂ : χ.comp α₂ = β₂.comp ψ) :
    map (α₂.comp α₁) (β₂.comp β₁)
        (NonUnitalStarAlgHom.ext fun a =>
          (DFunLike.congr_fun h₂ (α₁ a)).trans (congrArg β₂ (DFunLike.congr_fun h₁ a))) =
      (map α₂ β₂ h₂).comp (map α₁ β₁ h₁) := by
  ext x : 1
  exact CStarPullback.ext (by simp [map]) (by simp [map, CStarCone.map_comp])

end Map

section Extension

variable {A B C D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]

variable (φ : A →⋆ₙₐ[ℂ] B)

/-- The inclusion $`g \mapsto (0, g)` of the suspension {lean}`CStarSuspension B` into the mapping
cone, where $`g` is viewed in {lean}`CStarCone B` through {name}`CStarSuspension.toCone`. -/
def inr : CStarSuspension B →⋆ₙₐ[ℂ] CStarMappingCone φ :=
  (CStarPullback.inr φ CStarCone.evalOne).comp
    CStarSuspension.equivKerEvalOne.toNonUnitalStarAlgHom

@[simp] theorem fst_inr_apply (g : CStarSuspension B) : (inr φ g).fst = 0 := by
  simp [inr]

@[simp] theorem snd_inr_apply (g : CStarSuspension B) :
    (inr φ g).snd = CStarSuspension.toCone g := by
  simp [inr]

@[simp] theorem fstHom_comp_inr : (CStarPullback.fstHom φ CStarCone.evalOne).comp (inr φ) = 0 := by
  ext g
  simp

theorem inr_injective : Function.Injective (inr φ) :=
  (CStarPullback.inr_injective φ _).comp CStarSuspension.equivKerEvalOne.injective

theorem isometry_inr : Isometry (inr φ) :=
  NonUnitalStarAlgHom.isometry (inr φ) (inr_injective φ)

/-- The kernel of the projection of the mapping cone onto {lean}`A` is the range of {name}`inr`. -/
theorem mem_range_inr_iff {x : CStarMappingCone φ} : x ∈ range (inr φ) ↔ x.fst = 0 :=
  ⟨fun ⟨g, hg⟩ => hg ▸ fst_inr_apply φ g, fun hx =>
    let ⟨b, hb⟩ := (CStarPullback.mem_range_inr_iff φ _).mpr hx
    let ⟨g, hg⟩ := CStarSuspension.equivKerEvalOne.surjective b
    ⟨g, (congrArg _ hg).trans hb⟩⟩

/-- The extension $`0 \to SB \to C_\varphi \to A \to 0` is exact in the middle. -/
theorem exact_inr_fstHom :
    Function.Exact (inr φ) (CStarPullback.fstHom φ CStarCone.evalOne) :=
  fun x => by rw [mem_range_inr_iff]; simp

/-- The suspension {lean}`CStarSuspension B` is $`\star`-isomorphic to the kernel of the projection
of the mapping cone onto {lean}`A`, through {name}`inr`. -/
def equivKerFstHom :
    CStarSuspension B ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (CStarPullback.fstHom φ CStarCone.evalOne) :=
  CStarSuspension.equivKerEvalOne.trans (CStarPullback.equivKerFstHom φ CStarCone.evalOne)

@[simp] theorem coe_equivKerFstHom_apply (g : CStarSuspension B) :
    (equivKerFstHom φ g : CStarMappingCone φ) = inr φ g := by
  simp [equivKerFstHom, inr]

@[simp] theorem equivKerFstHom_symm_apply
    (x : TwoSidedIdeal.ker (CStarPullback.fstHom φ CStarCone.evalOne)) (t : Ioo (0 : ℝ) 1) :
    (equivKerFstHom φ).symm x t =
      (x : CStarMappingCone φ).snd (Set.inclusion Ioo_subset_Ioc_self t) := by
  simp [equivKerFstHom]

/-- Naturality of {name}`inr` for a commuting square $`\psi \circ \alpha = \beta \circ \varphi`. -/
theorem map_comp_inr {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] D)
    (h : ψ.comp α = β.comp φ) :
    (map α β h).comp (inr φ) = (inr ψ).comp (CStarSuspension.map β) := by
  ext g : 1
  refine CStarPullback.ext (by simp) ?_
  simpa using DFunLike.congr_fun (CStarSuspension.toCone_comp_map β).symm g

/-- The norm of $`(a, t \mapsto t \cdot \varphi a)` in the mapping cone is the norm of {lean}`a`. -/
private theorem norm_mk_linear (a : A) :
    ‖CStarPullback.mk φ CStarCone.evalOne a (CStarCone.linear (φ a))
      (CStarCone.evalOne_linear (φ a)).symm‖ = ‖a‖ := by
  rw [CStarPullback.norm_eq, CStarPullback.fst_mk, CStarPullback.snd_mk, CStarCone.norm_linear]
  exact max_eq_left (NonUnitalStarAlgHom.norm_apply_le φ a)

/-- The cone section $`a \mapsto (a, t \mapsto t \cdot \varphi a)` of the projection of the mapping
cone onto {lean}`A`, as an isometric continuous linear map. -/
def sectionCLM : A →L[ℂ] CStarMappingCone φ :=
  let f : A →ₗ[ℂ] CStarMappingCone φ :=
    { toFun a := CStarPullback.mk φ CStarCone.evalOne a (CStarCone.linear (φ a))
        (CStarCone.evalOne_linear (φ a)).symm
      map_add' a b := CStarPullback.ext (by simp) (by ext t; simp [smul_add])
      map_smul' c a := CStarPullback.ext (by simp) (by ext t; simp [smul_comm (t : ℝ) c]) }
  { f with cont := (AddMonoidHomClass.isometry_of_norm f (norm_mk_linear φ)).continuous }

@[simp] theorem fst_sectionCLM_apply (a : A) : (sectionCLM φ a).fst = a := by
  simp [sectionCLM]

@[simp] theorem snd_sectionCLM_apply (a : A) :
    (sectionCLM φ a).snd = CStarCone.linear (φ a) := by
  simp [sectionCLM]

@[simp] theorem norm_sectionCLM_apply (a : A) : ‖sectionCLM φ a‖ = ‖a‖ :=
  norm_mk_linear φ a

theorem isometry_sectionCLM : Isometry (sectionCLM φ) :=
  AddMonoidHomClass.isometry_of_norm (sectionCLM φ) (norm_sectionCLM_apply φ)

theorem norm_sectionCLM_le_one : ‖sectionCLM φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by simp

/-- The square-root cone element $`t \mapsto \sqrt{t} \cdot b`, used to write the image of
$`\operatorname{star}(R) \cdot R` under the section as $`\operatorname{star}(S) \cdot S`. -/
private def sqrtCone (b : B) : CStarCone B :=
  CStarCone.ofUnitIntervalMap
    ⟨fun t : I => Real.sqrt (t : ℝ) • b,
      (Real.continuous_sqrt.comp continuous_subtypeVal).smul continuous_const⟩
    (by simp)

private theorem sqrtCone_apply (b : B) (t : Ioc (0 : ℝ) 1) :
    sqrtCone b t = Real.sqrt (t : ℝ) • b := by
  simp [sqrtCone]

private theorem evalOne_sqrtCone (b : B) : CStarCone.evalOne (sqrtCone b) = b := by
  simp [sqrtCone_apply]

private theorem star_sqrtCone_mul_sqrtCone_apply (b₁ b₂ : B) (t : Ioc (0 : ℝ) 1) :
    star (sqrtCone b₁ t) * sqrtCone b₂ t = (t : ℝ) • (star b₁ * b₂) := by
  simp [sqrtCone_apply, smul_mul_smul_comm, Real.mul_self_sqrt t.property.1.le]

/-- The element $`(a, t \mapsto \sqrt{t} \cdot \varphi a)` of the mapping cone. -/
private def sqrtSection (a : A) : CStarMappingCone φ :=
  CStarPullback.mk φ CStarCone.evalOne a (sqrtCone (φ a)) (evalOne_sqrtCone _).symm

@[simp] private theorem fst_sqrtSection (a : A) : (sqrtSection φ a).fst = a :=
  CStarPullback.fst_mk _ _ _

@[simp] private theorem snd_sqrtSection (a : A) : (sqrtSection φ a).snd = sqrtCone (φ a) :=
  CStarPullback.snd_mk _ _ _

private theorem map_star_mul_self_sectionCLM {k : ℕ} (R : CStarMatrix (Fin k) (Fin k) A) :
    (star R * R).map (sectionCLM φ).toLinearMap =
      star (R.map (sqrtSection φ)) * R.map (sqrtSection φ) := by
  ext i j : 1
  refine CStarPullback.ext ?_ ?_
  · simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]
  · ext t
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, star_sqrtCone_mul_sqrtCone_apply,
      map_star]

/-- The cone section $`a \mapsto (a, t \mapsto t \cdot \varphi a)` as a completely positive map. It
is contractive, in fact isometric ({name}`norm_sectionCLM_apply`). -/
def sectionCP [PartialOrder A] [StarOrderedRing A] : A →CP CStarMappingCone φ where
  toLinearMap := (sectionCLM φ).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    exact (map_star_mul_self_sectionCLM φ R).symm ▸ star_mul_self_nonneg _

@[simp] theorem sectionCP_apply [PartialOrder A] [StarOrderedRing A] (a : A) :
    sectionCP φ a = sectionCLM φ a :=
  (rfl)

/-- The cone section preserves the product of {lean}`a` and {lean}`b` if and only if
{lean}`φ (a * b) = 0`, since
$`(t \cdot \varphi(a)) \cdot (t \cdot \varphi(b)) = t^2 \cdot \varphi(a \cdot b)`; in particular it
is not multiplicative unless {lean}`φ` vanishes on products. -/
theorem sectionCLM_map_mul_eq_iff (a b : A) :
    sectionCLM φ (a * b) = sectionCLM φ a * sectionCLM φ b ↔ φ (a * b) = 0 := by
  constructor
  · intro h
    let half : Ioc (0 : ℝ) 1 := ⟨2⁻¹, by norm_num, by norm_num⟩
    have hhalf : (2⁻¹ : ℝ) • φ (a * b) = ((2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • φ (a * b) := by
      simpa [half, smul_mul_smul_comm, ← map_mul] using
        DFunLike.congr_fun (congrArg CStarPullback.snd h) half
    have hsub : ((2⁻¹ : ℝ) - (2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • φ (a * b) = 0 := by
      rw [sub_smul, hhalf, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  · intro hab
    refine CStarPullback.ext (by simp) ?_
    ext t
    simp [hab, smul_mul_smul_comm, ← map_mul]

end Extension

section SpecialCases

variable (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The mapping cone of the identity is the cone:
$`C_{\mathrm{id}} \simeq_{\star\text{-alg}} \operatorname{CStarCone}(A)`, $`(a, f) \mapsto f`. -/
def idEquivCone : CStarMappingCone (.id ℂ A) ≃⋆ₐ[ℂ] CStarCone A where
  toFun := CStarPullback.snd
  invFun f := CStarPullback.mk (.id ℂ A) CStarCone.evalOne (CStarCone.evalOne f) f rfl
  left_inv x := CStarPullback.ext (by simpa using x.condition.symm) (by simp)
  right_inv _ := by simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_star' _ := by simp

@[simp] theorem idEquivCone_apply (x : CStarMappingCone (.id ℂ A)) : idEquivCone A x = x.snd := by
  simp [idEquivCone]

@[simp] theorem fst_idEquivCone_symm_apply (f : CStarCone A) :
    ((idEquivCone A).symm f).fst = f 1 := by
  simp [idEquivCone]

@[simp] theorem snd_idEquivCone_symm_apply (f : CStarCone A) :
    ((idEquivCone A).symm f).snd = f := by
  simp [idEquivCone]

/-- The mapping cone of the identity is contractible. -/
theorem isContractibleCStarAlgebra_id :
    IsContractibleCStarAlgebra (CStarMappingCone (.id ℂ A)) :=
  (IsContractibleCStarAlgebra.iff_of_starAlgEquiv (idEquivCone A)).mpr
    (CStarCone.isContractibleCStarAlgebra A)

/-- The mapping cone of the zero map splits:
$`C_0 \simeq_{\star\text{-alg}} A \times \operatorname{CStarSuspension}(B)`. -/
def zeroEquivProd : CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B) ≃⋆ₐ[ℂ] A × CStarSuspension B where
  toFun x := (x.fst, CStarSuspension.ofCone x.snd (by
    rw [← apply_fst_eq]
    simp))
  invFun p := CStarPullback.mk 0 CStarCone.evalOne p.1 (CStarSuspension.toCone p.2) (by simp)
  left_inv x := CStarPullback.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)
  map_mul' _ _ := Prod.ext (by simp) (by ext t; simp)
  map_add' _ _ := Prod.ext (by simp) (by ext t; simp)
  map_smul' _ _ := Prod.ext (by simp) (by ext t; simp)
  map_star' _ := Prod.ext (by simp) (by ext t; simp)

@[simp] theorem fst_zeroEquivProd_apply (x : CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) :
    (zeroEquivProd A B x).1 = x.fst := by
  simp [zeroEquivProd]

@[simp] theorem snd_zeroEquivProd_apply (x : CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))
    (t : Ioo (0 : ℝ) 1) :
    (zeroEquivProd A B x).2 t = x.snd (Set.inclusion Ioo_subset_Ioc_self t) := by
  simp [zeroEquivProd]

@[simp] theorem fst_zeroEquivProd_symm_apply (p : A × CStarSuspension B) :
    ((zeroEquivProd A B).symm p).fst = p.1 := by
  simp [zeroEquivProd]

@[simp] theorem snd_zeroEquivProd_symm_apply (p : A × CStarSuspension B) :
    ((zeroEquivProd A B).symm p).snd = CStarSuspension.toCone p.2 := by
  simp [zeroEquivProd]

/-- The mapping cone of the zero map is contractible if and only if {lean}`A` and
{lean}`CStarSuspension B` are. -/
theorem isContractibleCStarAlgebra_zero_iff :
    IsContractibleCStarAlgebra (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) ↔
      IsContractibleCStarAlgebra A ∧ IsContractibleCStarAlgebra (CStarSuspension B) :=
  (IsContractibleCStarAlgebra.iff_of_starAlgEquiv (zeroEquivProd A B)).trans
    (IsContractibleCStarAlgebra.prod_iff A (CStarSuspension B))

/-- For a nontrivial unital C⋆-algebra {lean}`A`, the mapping cone of the zero map $`A \to B` is not
contractible. -/
theorem not_isContractibleCStarAlgebra_zero (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    ¬IsContractibleCStarAlgebra (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) := fun h =>
  IsContractibleCStarAlgebra.not_of_unital_of_nontrivial
    ((isContractibleCStarAlgebra_zero_iff A B).mp h).1

/-- For a nontrivial unital C⋆-algebra {lean}`A`, the mapping cones of the identity of {lean}`A` and
of the zero map $`A \to B` are not homotopy equivalent; for instance when $`A = B = \mathbb{C}`. -/
theorem isEmpty_starHomotopyEquiv_id_zero (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    IsEmpty (StarHomotopyEquiv (CStarMappingCone (.id ℂ A))
      (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))) :=
  ⟨fun e => not_isContractibleCStarAlgebra_zero B A
    ((IsContractibleCStarAlgebra.iff_of_starHomotopyEquiv e).mp
      (isContractibleCStarAlgebra_id A))⟩

end SpecialCases

end CStarMappingCone

end TauCeti
