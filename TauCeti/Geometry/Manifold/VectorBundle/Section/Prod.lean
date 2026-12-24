/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.RingTheory.Derivation.DifferentialOperator

import TauCeti.Algebra.Module.LinearMap.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of a direct-sum bundle

A section of the direct sum $`E_1 \times^b E_2` of two vector bundles is a pair of sections, one of
each summand, and it is smooth exactly when both components are
({name}`Bundle.contMDiffAt_section_prod_iff`). This file packages the two projections and the two
inclusions of sections,

$`\operatorname{fst}, \operatorname{snd} : \Gamma(E_1 \times^b E_2) \to \Gamma(E_1), \Gamma(E_2)`
and
$`\operatorname{inl}, \operatorname{inr} : \Gamma(E_1), \Gamma(E_2) \to \Gamma(E_1 \times^b E_2)`,

as linear maps ({forward}`ContMDiffSection.fstLinearMap`, {forward}`ContMDiffSection.sndLinearMap`,
{forward}`ContMDiffSection.inlLinearMap`, {forward}`ContMDiffSection.inrLinearMap`). The bundles are
vector bundles over a field $`\mathbb{k}'` above the field $`\mathbb{k}` of the base, such as
complex bundles over a real manifold, and the maps are $`\mathbb{k}'`-linear. They are induced by
fibrewise linear bundle maps, so they commute with multiplication by $`\mathbb{k}'`-valued functions
({forward}`ContMDiffSection.fstLinearMap_smul_function` and its analogues); for
$`\mathbb{k}' = \mathbb{k}` they are differential operators of order $`0`
({forward}`ContMDiffSection.fstLinearMap_mem_differentialOperators_zero` and its analogues). They
satisfy the identities of the biproduct: $`\operatorname{fst}(\operatorname{inl}(s)) = s`,
$`\operatorname{snd}(\operatorname{inl}(s)) = 0`, $`\operatorname{fst}(\operatorname{inr}(s)) = 0`,
$`\operatorname{snd}(\operatorname{inr}(s)) = s` and
$`\operatorname{inl} \circ \operatorname{fst} + \operatorname{inr} \circ \operatorname{snd} = 1`. A
section of $`E_1 \times^b E_2` is determined by its two components
({forward}`ContMDiffSection.prod_ext`), so the sections of $`E_1 \times^b E_2` are the pairs of
sections of $`E_1` and $`E_2` ({forward}`ContMDiffSection.prodLinearEquiv`).

An operator $`P : \Gamma(E_1 \times^b E_2) \to \Gamma(F_1 \times^b F_2)` between direct sums is
therefore a $`2 \times 2` matrix of operators $`P_{ij} : \Gamma(E_j) \to \Gamma(F_i)`. The operator
with matrix $`P_{ij}` is
{forward_lean}`ContMDiffSection.blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂`, sending $`(s_1, s_2)` to
$`(P_{11} s_1 + P_{12} s_2, P_{21} s_1 + P_{22} s_2)`. Its entries are recovered by the projections
and inclusions ({forward}`ContMDiffSection.fstLinearMap_comp_blockLinearMap_comp_inlLinearMap` and
its analogues), and every operator is the block operator of its entries
({forward}`ContMDiffSection.blockLinearMap_entries`). Block operators add entrywise and compose by
matrix multiplication ({forward}`ContMDiffSection.blockLinearMap_add`,
{forward}`ContMDiffSection.blockLinearMap_comp_blockLinearMap`), and a diagonal block operator is
the product of its diagonal entries
({forward}`ContMDiffSection.blockLinearMap_zero₁₂_zero₂₁_eq_prodMap`), so its index is the sum of
the indices of its diagonal entries
({forward}`ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁`). Operators of this form are the
folded operators of index theory: the operator $`[[0, P^*], [P, 0]]` on $`E_0 \oplus E_1` built from
an operator $`P : \Gamma(E_0) \to \Gamma(E_1)`, and the operator $`d + d^*` from the even to the odd
terms of an elliptic complex with two even and two odd terms (longer complexes need iterated block
decompositions).

## Main definitions

* {forward}`ContMDiffSection.fstLinearMap`, {forward}`ContMDiffSection.sndLinearMap`: the components
  of a section of a direct-sum bundle.
* {forward}`ContMDiffSection.inlLinearMap`, {forward}`ContMDiffSection.inrLinearMap`: the sections
  $`(s, 0)` and $`(0, s)`.
* {forward}`ContMDiffSection.prodLinearEquiv`: the sections of $`E_1 \times^b E_2` as pairs of
  sections of $`E_1` and $`E_2`.
* {forward}`ContMDiffSection.blockLinearMap`: the operator between direct sums with a given matrix
  of operators.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {I : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜' F₁]
  [IsScalarTower 𝕜 𝕜' F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜' F₂]
  [IsScalarTower 𝕜 𝕜' F₂] {n : ℕ∞ω}
  {E₁ E₂ : B → Type*} [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, Module 𝕜' (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, Module 𝕜' (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
  [VectorBundle 𝕜' F₁ E₁] [VectorBundle 𝕜' F₂ E₂]

/-! ### Projections and inclusions -/

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The first component $`x \mapsto s(x)_1` of a section $`s` of the direct-sum bundle
{lean}`E₁ ×ᵇ E₂`, as a linear map. -/
def fstLinearMap : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₁, E₁⟯ where
  toFun s := ⟨fun x ↦ (s x).1, Bundle.Prod.contMDiff_fst.comp s.contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The second component $`x \mapsto s(x)_2` of a section $`s` of the direct-sum bundle
{lean}`E₁ ×ᵇ E₂`, as a linear map. -/
def sndLinearMap : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₂, E₂⟯ where
  toFun s := ⟨fun x ↦ (s x).2, Bundle.Prod.contMDiff_snd.comp s.contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The section $`x \mapsto (s x, 0)` of the direct-sum bundle {lean}`E₁ ×ᵇ E₂`, for a section $`s`
of {lean}`E₁`, as a linear map. -/
def inlLinearMap : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ where
  toFun s := ⟨fun x ↦ (s x, 0), Bundle.Prod.contMDiff_inl.comp s.contMDiff⟩
  map_add' s t := by ext x <;> simp
  map_smul' c s := by ext x <;> simp

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The section $`x \mapsto (0, s x)` of the direct-sum bundle {lean}`E₁ ×ᵇ E₂`, for a section $`s`
of {lean}`E₂`, as a linear map. -/
def inrLinearMap : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ where
  toFun s := ⟨fun x ↦ (0, s x), Bundle.Prod.contMDiff_inr.comp s.contMDiff⟩
  map_add' s t := by ext x <;> simp
  map_smul' c s := by ext x <;> simp

@[simp]
theorem fstLinearMap_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : B) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (s x).1 :=
  (rfl)

@[simp]
theorem sndLinearMap_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : B) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (s x).2 :=
  (rfl)

@[simp]
theorem inlLinearMap_apply (s : Cₛ^n⟮I; F₁, E₁⟯) (x : B) :
    inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (s x, 0) :=
  (rfl)

@[simp]
theorem inrLinearMap_apply (s : Cₛ^n⟮I; F₂, E₂⟯) (x : B) :
    inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s x = (0, s x) :=
  (rfl)

/-! ### The biproduct identities -/

@[simp]
theorem fstLinearMap_inlLinearMap (s : Cₛ^n⟮I; F₁, E₁⟯) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = s :=
  (rfl)

@[simp]
theorem sndLinearMap_inrLinearMap (s : Cₛ^n⟮I; F₂, E₂⟯) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = s :=
  (rfl)

@[simp]
theorem sndLinearMap_inlLinearMap (s : Cₛ^n⟮I; F₁, E₁⟯) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = 0 :=
  (rfl)

@[simp]
theorem fstLinearMap_inrLinearMap (s : Cₛ^n⟮I; F₂, E₂⟯) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) = 0 :=
  (rfl)

@[simp]
theorem fstLinearMap_comp_inlLinearMap :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ ∘ₗ inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = LinearMap.id :=
  (rfl)

@[simp]
theorem sndLinearMap_comp_inrLinearMap :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ ∘ₗ inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = LinearMap.id :=
  (rfl)

@[simp]
theorem sndLinearMap_comp_inlLinearMap :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ ∘ₗ inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = 0 := by
  ext s x
  simp

@[simp]
theorem fstLinearMap_comp_inrLinearMap :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ ∘ₗ inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = 0 := by
  ext s x
  simp

/-- Two sections of a direct-sum bundle are equal when their components are. -/
theorem prod_ext {s t : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯}
    (h₁ : fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s = fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ t)
    (h₂ : sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s = sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ t) : s = t := by
  ext x
  · exact congr($h₁ x)
  · exact congr($h₂ x)

/-- A section of a direct-sum bundle is the sum of the inclusions of its two components. -/
theorem inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap :
    inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ ∘ₗ fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ +
        inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ ∘ₗ sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = LinearMap.id := by
  ext s x <;> simp

variable (I F₁ F₂ E₁ E₂ n 𝕜') in
/-- The sections of the direct-sum bundle {lean}`E₁ ×ᵇ E₂` are the pairs of sections of {lean}`E₁`
and {lean}`E₂`: the linear equivalence $`s \mapsto (\operatorname{fst}(s), \operatorname{snd}(s))`,
with inverse $`(s_1, s_2) \mapsto \operatorname{inl}(s_1) + \operatorname{inr}(s_2)`. -/
def prodLinearEquiv : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ ≃ₗ[𝕜'] Cₛ^n⟮I; F₁, E₁⟯ × Cₛ^n⟮I; F₂, E₂⟯ :=
  .ofLinearMap ((fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂).prod (sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂))
    ((inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂).coprod (inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂))
    (by ext p x <;> simp) (by ext s x <;> simp)

@[simp]
theorem prodLinearEquiv_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) :
    prodLinearEquiv 𝕜' I F₁ F₂ n E₁ E₂ s =
      (fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s, sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) :=
  (rfl)

@[simp]
theorem prodLinearEquiv_symm_apply (p : Cₛ^n⟮I; F₁, E₁⟯ × Cₛ^n⟮I; F₂, E₂⟯) :
    (prodLinearEquiv 𝕜' I F₁ F₂ n E₁ E₂).symm p =
      inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ p.1 + inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ p.2 :=
  (rfl)

/-! ### Multiplication by functions -/

section SMulFunction

variable [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜'] (f : C^n⟮I, B; 𝓘(𝕜, 𝕜'), 𝕜'⟯)

@[simp]
theorem fstLinearMap_smul_function (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) :
    fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (f • s) = f • fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s := by
  ext x
  simp

@[simp]
theorem sndLinearMap_smul_function (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) :
    sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (f • s) = f • sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s := by
  ext x
  simp

@[simp]
theorem inlLinearMap_smul_function (s : Cₛ^n⟮I; F₁, E₁⟯) :
    inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (f • s) = f • inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s := by
  ext x <;> simp

@[simp]
theorem inrLinearMap_smul_function (s : Cₛ^n⟮I; F₂, E₂⟯) :
    inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ (f • s) = f • inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s := by
  ext x <;> simp

end SMulFunction

/-! ### Operators of order zero -/

/-- The projection $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_1)` is linear over the smooth functions:
it is a differential operator of order $`0`. -/
theorem fstLinearMap_mem_differentialOperators_zero :
    fstLinearMap 𝕜 I F₁ F₂ n E₁ E₂ ∈ TauCeti.differentialOperators 𝕜 C^n⟮I, B; 𝕜⟯ _ _ 0 :=
  TauCeti.mem_differentialOperators_zero_iff.2 fun f s ↦ by ext x; simp

/-- The projection $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_2)` is linear over the smooth functions:
it is a differential operator of order $`0`. -/
theorem sndLinearMap_mem_differentialOperators_zero :
    sndLinearMap 𝕜 I F₁ F₂ n E₁ E₂ ∈ TauCeti.differentialOperators 𝕜 C^n⟮I, B; 𝕜⟯ _ _ 0 :=
  TauCeti.mem_differentialOperators_zero_iff.2 fun f s ↦ by ext x; simp

/-- The inclusion $`\Gamma(E_1) \to \Gamma(E_1 \times^b E_2)` is linear over the smooth functions:
it is a differential operator of order $`0`. -/
theorem inlLinearMap_mem_differentialOperators_zero :
    inlLinearMap 𝕜 I F₁ F₂ n E₁ E₂ ∈ TauCeti.differentialOperators 𝕜 C^n⟮I, B; 𝕜⟯ _ _ 0 :=
  TauCeti.mem_differentialOperators_zero_iff.2 fun f s ↦ by ext x <;> simp

/-- The inclusion $`\Gamma(E_2) \to \Gamma(E_1 \times^b E_2)` is linear over the smooth functions:
it is a differential operator of order $`0`. -/
theorem inrLinearMap_mem_differentialOperators_zero :
    inrLinearMap 𝕜 I F₁ F₂ n E₁ E₂ ∈ TauCeti.differentialOperators 𝕜 C^n⟮I, B; 𝕜⟯ _ _ 0 :=
  TauCeti.mem_differentialOperators_zero_iff.2 fun f s ↦ by ext x <;> simp

/-! ### Operators between direct sums -/

section Block

variable {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [NormedSpace 𝕜' G₁]
  [IsScalarTower 𝕜 𝕜' G₁]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] [NormedSpace 𝕜' G₂]
  [IsScalarTower 𝕜 𝕜' G₂]
  {Z₁ Z₂ : B → Type*} [∀ x, TopologicalSpace (Z₁ x)] [∀ x, TopologicalSpace (Z₂ x)]
  [∀ x, AddCommGroup (Z₁ x)] [∀ x, Module 𝕜 (Z₁ x)] [∀ x, Module 𝕜' (Z₁ x)]
  [∀ x, AddCommGroup (Z₂ x)] [∀ x, Module 𝕜 (Z₂ x)] [∀ x, Module 𝕜' (Z₂ x)]
  [TopologicalSpace (TotalSpace G₁ Z₁)] [TopologicalSpace (TotalSpace G₂ Z₂)]
  [FiberBundle G₁ Z₁] [FiberBundle G₂ Z₂] [VectorBundle 𝕜 G₁ Z₁] [VectorBundle 𝕜 G₂ Z₂]
  [VectorBundle 𝕜' G₁ Z₁] [VectorBundle 𝕜' G₂ Z₂]

/-- The operator $`\Gamma(E_1 \times^b E_2) \to \Gamma(Z_1 \times^b Z_2)` with matrix
$`[[P_{11}, P_{12}], [P_{21}, P_{22}]]`, sending a section with components $`s_1`, $`s_2` to the
section with components $`P_{11} s_1 + P_{12} s_2` and $`P_{21} s_1 + P_{22} s_2`. -/
def blockLinearMap (P₁₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
    (P₁₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
    (P₂₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)
    (P₂₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯) :
    Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁ × G₂, Z₁ ×ᵇ Z₂⟯ :=
  inlLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ
      (P₁₁ ∘ₗ fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ + P₁₂ ∘ₗ sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂) +
    inrLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ
      (P₂₁ ∘ₗ fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ + P₂₂ ∘ₗ sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂)

variable (P₁₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
  (P₁₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
  (P₂₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)
  (P₂₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)

/-- The block operator is
$`\operatorname{inl} \circ (P_{11} \circ \operatorname{fst} + P_{12} \circ \operatorname{snd}) + \operatorname{inr} \circ (P_{21} \circ \operatorname{fst} + P_{22} \circ \operatorname{snd})`.
-/
theorem blockLinearMap_def :
    blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ =
      inlLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ
          (P₁₁ ∘ₗ fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ + P₁₂ ∘ₗ sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂) +
        inrLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ
          (P₂₁ ∘ₗ fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ + P₂₂ ∘ₗ sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂) :=
  (rfl)

@[simp]
theorem blockLinearMap_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : B) :
    blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ s x =
      (P₁₁ (fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) x + P₁₂ (sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) x,
        P₂₁ (fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) x + P₂₂ (sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) x) := by
  simp [blockLinearMap]

@[simp]
theorem fstLinearMap_comp_blockLinearMap_comp_inlLinearMap :
    fstLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∘ₗ
      inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = P₁₁ := by
  ext s x
  simp

@[simp]
theorem fstLinearMap_comp_blockLinearMap_comp_inrLinearMap :
    fstLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∘ₗ
      inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = P₁₂ := by
  ext s x
  simp

@[simp]
theorem sndLinearMap_comp_blockLinearMap_comp_inlLinearMap :
    sndLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∘ₗ
      inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = P₂₁ := by
  ext s x
  simp

@[simp]
theorem sndLinearMap_comp_blockLinearMap_comp_inrLinearMap :
    sndLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∘ₗ
      inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂ = P₂₂ := by
  ext s x
  simp

@[simp]
theorem fstLinearMap_blockLinearMap (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) :
    fstLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ (blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ s) =
      P₁₁ (fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) + P₁₂ (sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) := by
  ext x
  simp

@[simp]
theorem sndLinearMap_blockLinearMap (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) :
    sndLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ (blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ s) =
      P₂₁ (fstLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) + P₂₂ (sndLinearMap 𝕜' I F₁ F₂ n E₁ E₂ s) := by
  ext x
  simp

@[simp]
theorem blockLinearMap_zero :
    blockLinearMap (0 : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
      (0 : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
      (0 : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)
      (0 : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯) = 0 := by
  ext s x <;> simp

/-- Block operators add entrywise. -/
theorem blockLinearMap_add (Q₁₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
    (Q₁₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁, Z₁⟯)
    (Q₂₁ : Cₛ^n⟮I; F₁, E₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯)
    (Q₂₂ : Cₛ^n⟮I; F₂, E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₂, Z₂⟯) :
    blockLinearMap (P₁₁ + Q₁₁) (P₁₂ + Q₁₂) (P₂₁ + Q₂₁) (P₂₂ + Q₂₂) =
      blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ + blockLinearMap Q₁₁ Q₁₂ Q₂₁ Q₂₂ := by
  ext s x <;> simp <;> abel

/-- *Diagonal operators.* Through {name}`ContMDiffSection.prodLinearEquiv` on both sides, the
diagonal block operator $`[[P_{11}, 0], [0, P_{22}]]` is the product map $`P_{11} \times P_{22}`. -/
theorem blockLinearMap_zero₁₂_zero₂₁_eq_prodMap :
    blockLinearMap P₁₁ 0 0 P₂₂ =
      ((prodLinearEquiv 𝕜' I G₁ G₂ n Z₁ Z₂).symm : _ →ₗ[𝕜'] _) ∘ₗ P₁₁.prodMap P₂₂ ∘ₗ
        (prodLinearEquiv 𝕜' I F₁ F₂ n E₁ E₂ : _ →ₗ[𝕜'] _) := by
  ext s x <;> simp

/-- *The index of a diagonal operator.* When the diagonal entries {lean}`P₁₁` and {lean}`P₂₂` have
finite-dimensional kernels and cokernels, the index of the diagonal block operator
$`[[P_{11}, 0], [0, P_{22}]]` is the sum of their indices. -/
theorem index_blockLinearMap_zero₁₂_zero₂₁ [FiniteDimensional 𝕜' (LinearMap.ker P₁₁)]
    [FiniteDimensional 𝕜' (LinearMap.ker P₂₂)]
    [FiniteDimensional 𝕜' (Cₛ^n⟮I; G₁, Z₁⟯ ⧸ LinearMap.range P₁₁)]
    [FiniteDimensional 𝕜' (Cₛ^n⟮I; G₂, Z₂⟯ ⧸ LinearMap.range P₂₂)] :
    (blockLinearMap P₁₁ 0 0 P₂₂).index = P₁₁.index + P₂₂.index := by
  rw [blockLinearMap_zero₁₂_zero₂₁_eq_prodMap, LinearMap.index_equiv_comp,
    LinearMap.index_comp_equiv, LinearMap.index_prodMap]

/-- Every operator between direct sums is the block operator of its four entries. -/
theorem blockLinearMap_entries
    (P : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; G₁ × G₂, Z₁ ×ᵇ Z₂⟯) :
    blockLinearMap
        (fstLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ P ∘ₗ inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂)
        (fstLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ P ∘ₗ inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂)
        (sndLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ P ∘ₗ inlLinearMap 𝕜' I F₁ F₂ n E₁ E₂)
        (sndLinearMap 𝕜' I G₁ G₂ n Z₁ Z₂ ∘ₗ P ∘ₗ inrLinearMap 𝕜' I F₁ F₂ n E₁ E₂) = P := by
  refine LinearMap.ext fun s ↦ ?_
  conv_rhs => rw [← LinearMap.id_apply (R := 𝕜') s,
    ← inlLinearMap_comp_fstLinearMap_add_inrLinearMap_comp_sndLinearMap]
  ext x <;> simp

/-- The composition of two block operators is the block operator of the product of their
matrices. -/
theorem blockLinearMap_comp_blockLinearMap
    {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedSpace 𝕜' H₁]
    [IsScalarTower 𝕜 𝕜' H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [NormedSpace 𝕜' H₂]
    [IsScalarTower 𝕜 𝕜' H₂]
    {Y₁ Y₂ : B → Type*} [∀ x, TopologicalSpace (Y₁ x)] [∀ x, TopologicalSpace (Y₂ x)]
    [∀ x, AddCommGroup (Y₁ x)] [∀ x, Module 𝕜 (Y₁ x)] [∀ x, Module 𝕜' (Y₁ x)]
    [∀ x, AddCommGroup (Y₂ x)] [∀ x, Module 𝕜 (Y₂ x)] [∀ x, Module 𝕜' (Y₂ x)]
    [TopologicalSpace (TotalSpace H₁ Y₁)] [TopologicalSpace (TotalSpace H₂ Y₂)]
    [FiberBundle H₁ Y₁] [FiberBundle H₂ Y₂] [VectorBundle 𝕜 H₁ Y₁] [VectorBundle 𝕜 H₂ Y₂]
    [VectorBundle 𝕜' H₁ Y₁] [VectorBundle 𝕜' H₂ Y₂]
    (Q₁₁ : Cₛ^n⟮I; G₁, Z₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; H₁, Y₁⟯)
    (Q₁₂ : Cₛ^n⟮I; G₂, Z₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; H₁, Y₁⟯)
    (Q₂₁ : Cₛ^n⟮I; G₁, Z₁⟯ →ₗ[𝕜'] Cₛ^n⟮I; H₂, Y₂⟯)
    (Q₂₂ : Cₛ^n⟮I; G₂, Z₂⟯ →ₗ[𝕜'] Cₛ^n⟮I; H₂, Y₂⟯) :
    blockLinearMap Q₁₁ Q₁₂ Q₂₁ Q₂₂ ∘ₗ blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ =
      blockLinearMap (Q₁₁ ∘ₗ P₁₁ + Q₁₂ ∘ₗ P₂₁) (Q₁₁ ∘ₗ P₁₂ + Q₁₂ ∘ₗ P₂₂)
        (Q₂₁ ∘ₗ P₁₁ + Q₂₂ ∘ₗ P₂₁) (Q₂₁ ∘ₗ P₁₂ + Q₂₂ ∘ₗ P₂₂) := by
  ext s x <;> simp <;> abel

end Block

end ContMDiffSection
