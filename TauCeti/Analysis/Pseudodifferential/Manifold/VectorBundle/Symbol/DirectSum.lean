/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth homogeneous symbols between direct sums of vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E_1`, $`E_2`, $`F_1`, $`F_2` smooth complex
vector bundles over $`M` with finite-dimensional model fibres. A family of linear maps
$`s(x, \xi) : E_{1x} \times E_{2x} \to F_{1x} \times F_{2x}` between the fibres of the direct sums
$`E_1 \times^{b} E_2` and $`F_1 \times^{b} F_2` is a $`2 \times 2` matrix of families
$`s_{ij}(x, \xi) : E_{jx} \to F_{ix}`. This file shows that $`s` is a smooth positively homogeneous
symbol of degree $`m` ({name}`TauCeti.sectionHomogeneousCotangentSymbols`) exactly when its four
entries are ({forward}`TauCeti.prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff`,
{forward}`TauCeti.mem_sectionHomogeneousCotangentSymbols_prod_iff`). This is the symbol-level
counterpart of {name}`TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff`
for operators.

Block symbols occur in index theory: the folded symbol $`[[0, \sigma^*], [\sigma, 0]]` of an
operator and its adjoint, and the external product
$`A = [[\sigma_P \otimes 1, -(1 \otimes \sigma_Q^*)], [1 \otimes \sigma_Q, \sigma_P^* \otimes 1]]`
of two symbols on a product manifold
({name (scope := "TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic")}`ContinuousLinearMap.externalProductBlock`),
act between direct sums of bundles. Once they are smooth homogeneous symbols on the direct sums, the
global quantization
{name}`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq`
and the index theorems for homotopies of symbols, such as
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index")}`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`,
apply to them.

## The argument

The projections $`\Gamma(E_1 \times^{b} E_2) \to \Gamma(E_j)` and the inclusions
$`\Gamma(F_i) \to \Gamma(F_1 \times^{b} F_2)` are operators of order $`0` whose principal symbols
are the fibre projections and inclusions at nonzero covectors
({name}`TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap` and its analogues), and principal
symbols are smooth homogeneous symbols
({name}`TauCeti.sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols`). So the
entries $`pr_i \circ s \circ in_j` and the block $`\sum_{ij} in_i \circ s_{ij} \circ pr_j` are
fibrewise composites of smooth homogeneous symbols
({name}`TauCeti.comp_mem_sectionHomogeneousCotangentSymbols`) at nonzero covectors. At the zero
covector both sides vanish, since smooth homogeneous symbols do
({name}`TauCeti.apply_zero_of_mem_sectionHomogeneousCotangentSymbols`).

## Main results

* {forward}`TauCeti.prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff`: the block symbol with
  entries $`s_{ij}` is a smooth homogeneous symbol of degree $`m` exactly when every $`s_{ij}` is.
* {forward}`TauCeti.mem_sectionHomogeneousCotangentSymbols_prod_iff`: a family of linear maps
  between the fibres of direct sums is a smooth homogeneous symbol of degree $`m` exactly when its
  four entries are.
-/

public section

noncomputable section

open Bundle ContMDiffSection TauCeti
open scoped ContDiff Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ x, AddCommGroup (F₁ x)]
  [∀ x, Module ℝ (F₁ x)] [∀ x, Module ℂ (F₁ x)] [∀ x, TopologicalSpace (F₁ x)]
  [FiberBundle W₁ F₁] [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, AddCommGroup (F₂ x)]
  [∀ x, Module ℝ (F₂ x)] [∀ x, Module ℂ (F₂ x)] [∀ x, TopologicalSpace (F₂ x)]
  [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace TauCeti

/-! ### Sandwiching a symbol between principal symbols of order $`0` -/

section Sandwich

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)] [∀ x, TopologicalSpace (F' x)]
  [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]

/-- A smooth homogeneous symbol $`s : E \to F` of degree {lean}`m`, composed fibrewise on the left
and on the right with fibre maps $`l x : F_x \to F'_x` and $`r x : E'_x \to E_x` that are, at
nonzero covectors, the principal symbols of order $`0` of operators $`L : \Gamma(F) \to \Gamma(F')`
and $`R : \Gamma(E') \to \Gamma(E)`, is a smooth homogeneous symbol $`E' \to F'` of degree
{lean}`m`. -/
private theorem comp_comp_mem_sectionHomogeneousCotangentSymbols
    (L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯)
    (R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    {l : (x : M) → F x →ₗ[ℂ] F' x} {r : (x : M) → E' x →ₗ[ℂ] E x}
    (hL : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      sectionClassicalPrincipalSymbol 0 L x ξ = l x)
    (hR : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      sectionClassicalPrincipalSymbol 0 R x ξ = r x)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) :
    (fun x ξ ↦ l x ∘ₗ s x ξ ∘ₗ r x) ∈ sectionHomogeneousCotangentSymbols n V' E' W' F' m := by
  have h := comp_mem_sectionHomogeneousCotangentSymbols
    (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (m := 0) (P := L))
    (comp_mem_sectionHomogeneousCotangentSymbols hs
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (m := 0) (P := R)))
  rw [add_zero, zero_add] at h
  convert h using 3 with x ξ
  -- Both sides vanish at the zero covector, where `s` does.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs]
  · rw [hL x ξ hξ, hR x ξ hξ]

end Sandwich

/-! ### Block symbols -/

variable
  {s₁₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] F₁ x}
  {s₁₂ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₂ x →ₗ[ℂ] F₁ x}
  {s₂₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] F₂ x}
  {s₂₂ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₂ x →ₗ[ℂ] F₂ x}
  {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
    (E₁ ×ᵇ E₂) x →ₗ[ℂ] (F₁ ×ᵇ F₂) x}

/-- *Entries of a symbol between direct sums.* If $`s : E_1 \times^{b} E_2 \to F_1 \times^{b} F_2`
is a smooth homogeneous symbol of degree {lean}`m`, so is each of its entries
$`pr_i \circ s \circ in_j : E_j \to F_i`; this is the entry $`F_1 \leftarrow E_1`. -/
theorem fst_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (fstLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inlLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap) hs

/-- The entry $`F_1 \leftarrow E_2` of a smooth homogeneous symbol
$`s : E_1 \times^{b} E_2 \to F_1 \times^{b} F_2` of degree {lean}`m` is a smooth homogeneous symbol
of degree {lean}`m`. -/
theorem fst_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (fstLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inrLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap) hs

/-- The entry $`F_2 \leftarrow E_1` of a smooth homogeneous symbol
$`s : E_1 \times^{b} E_2 \to F_1 \times^{b} F_2` of degree {lean}`m` is a smooth homogeneous symbol
of degree {lean}`m`. -/
theorem snd_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (sndLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inlLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap) hs

/-- The entry $`F_2 \leftarrow E_2` of a smooth homogeneous symbol
$`s : E_1 \times^{b} E_2 \to F_1 \times^{b} F_2` of degree {lean}`m` is a smooth homogeneous symbol
of degree {lean}`m`. -/
theorem snd_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m) :
    (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
      sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m :=
  comp_comp_mem_sectionHomogeneousCotangentSymbols (sndLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
    (inrLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap)
    (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap) hs

/-- *Block symbols.* The family $`E_1 \times^{b} E_2 \to F_1 \times^{b} F_2` with matrix
$`[[s_{11}, s_{12}], [s_{21}, s_{22}]]` of smooth homogeneous symbols $`s_{ij} : E_j \to F_i` of
degree {lean}`m`,

$`(x, \xi) \mapsto ((v_1, v_2) \mapsto (s_{11}(x, \xi) v_1 + s_{12}(x, \xi) v_2, s_{21}(x, \xi) v_1 + s_{22}(x, \xi) v_2))`,

is a smooth homogeneous symbol of degree {lean}`m`. -/
theorem prod_coprod_mem_sectionHomogeneousCotangentSymbols
    (h₁₁ : s₁₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m)
    (h₁₂ : s₁₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m)
    (h₂₁ : s₂₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m)
    (h₂₂ : s₂₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m) :
    (fun x ξ ↦ ((s₁₁ x ξ).coprod (s₁₂ x ξ)).prod ((s₂₁ x ξ).coprod (s₂₂ x ξ)) :
        (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
          (E₁ ×ᵇ E₂) x →ₗ[ℂ] (F₁ ×ᵇ F₂) x) ∈
      sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m := by
  -- The block is the sum of the four symbols `inᵢ ∘ sᵢⱼ ∘ prⱼ`.
  convert add_mem
    (add_mem
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inlLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (fstLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap) h₁₁)
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inlLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (sndLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inlLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap) h₁₂))
    (add_mem
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inrLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (fstLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_fstLinearMap) h₂₁)
      (comp_comp_mem_sectionHomogeneousCotangentSymbols (inrLinearMap ℂ _ W₁ W₂ ∞ F₁ F₂)
        (sndLinearMap ℂ _ V₁ V₂ ∞ E₁ E₂) (fun _ _ ↦ sectionClassicalPrincipalSymbol_inrLinearMap)
        (fun _ _ ↦ sectionClassicalPrincipalSymbol_sndLinearMap) h₂₂)) using 1
  ext x ξ : 2
  ext <;> simp

/-- *Block symbols.* The family $`E_1 \times^{b} E_2 \to F_1 \times^{b} F_2` with matrix
$`[[s_{11}, s_{12}], [s_{21}, s_{22}]]` is a smooth homogeneous symbol of degree {lean}`m` exactly
when its four entries $`s_{ij} : E_j \to F_i` are. -/
theorem prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff :
    (fun x ξ ↦ ((s₁₁ x ξ).coprod (s₁₂ x ξ)).prod ((s₂₁ x ξ).coprod (s₂₂ x ξ)) :
        (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
          (E₁ ×ᵇ E₂) x →ₗ[ℂ] (F₁ ×ᵇ F₂) x) ∈
        sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m ↔
      s₁₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m ∧
        s₁₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m ∧
        s₂₁ ∈ sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m ∧
        s₂₂ ∈ sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦
    prod_coprod_mem_sectionHomogeneousCotangentSymbols h₁₁ h₁₂ h₂₁ h₂₂⟩
  · convert fst_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp
  · convert fst_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp
  · convert snd_comp_comp_inl_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp
  · convert snd_comp_comp_inr_mem_sectionHomogeneousCotangentSymbols h using 3 with x ξ
    ext; simp

/-- *Symbols between direct sums.* A family {lean}`s` of linear maps between the fibres of
{lean}`E₁ ×ᵇ E₂` and {lean}`F₁ ×ᵇ F₂` is a smooth homogeneous symbol of degree {lean}`m` exactly
when its four entries $`pr_i \circ s \circ in_j : E_j \to F_i` are. -/
theorem mem_sectionHomogeneousCotangentSymbols_prod_iff :
    s ∈ sectionHomogeneousCotangentSymbols n (V₁ × V₂) (E₁ ×ᵇ E₂) (W₁ × W₂) (F₁ ×ᵇ F₂) m ↔
      (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₁ E₁ W₁ F₁ m ∧
        (fun x ξ ↦ LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₂ E₂ W₁ F₁ m ∧
        (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₁ E₁ W₂ F₂ m ∧
        (fun x ξ ↦ LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x)) ∈
          sectionHomogeneousCotangentSymbols n V₂ E₂ W₂ F₂ m := by
  -- `s` is the block symbol of its entries.
  have hs : s = fun x ξ ↦
      ((LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)).coprod
          (LinearMap.fst ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x))).prod
        ((LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inl ℂ (E₁ x) (E₂ x)).coprod
          (LinearMap.snd ℂ (F₁ x) (F₂ x) ∘ₗ s x ξ ∘ₗ LinearMap.inr ℂ (E₁ x) (E₂ x))) := by
    ext x ξ : 2
    ext v <;> simp [Prod.mk_zero_zero]
  conv_lhs => rw [hs]
  exact prod_coprod_mem_sectionHomogeneousCotangentSymbols_iff

end TauCeti
