/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudodifferential operators between direct sums of vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E_1`, $`E_2`, $`F_1`, $`F_2` smooth complex
vector bundles over $`M` with finite-dimensional model fibres. An operator
$`P : \Gamma(E_1 \oplus E_2) \to \Gamma(F_1 \oplus F_2)` between the sections of the direct sums
$`E_1 \times^b E_2` and $`F_1 \times^b F_2` is a $`2 \times 2` matrix of operators
$`P_{ij} : \Gamma(E_j) \to \Gamma(F_i)` ({name}`ContMDiffSection.blockLinearMap`,
{name}`ContMDiffSection.blockLinearMap_entries`). This file proves that $`P` is a classical
pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`) exactly when its four entries are
({forward}`TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff`,
{forward}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_prod_iff`).

The projections $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_j)` and the inclusions
$`\Gamma(E_j) \to \Gamma(E_1 \times^b E_2)` are linear over the smooth functions, so they are
pseudodifferential operators of order $`0`
({name}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). The entries of
$`P` are the compositions of $`P` with them, and $`P` is the sum of the compositions
$`in_i \circ P_{ij} \circ pr_j`. Both directions are therefore instances of the composition theorem
for operators between bundles
({name}`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`), whose middle bundles here
are the summands and the direct sums, all with finite-dimensional fibres.

Operators between direct sums occur as the folded operators of index theory. For
$`P : \Gamma(E_0) \to \Gamma(E_1)` with formal adjoint $`P^* : \Gamma(E_1) \to \Gamma(E_0)`, the
formally self-adjoint operator $`D_P = [[0, P^*], [P, 0]]` on $`\Gamma(E_0 \oplus E_1)` has order
$`m` exactly when $`P` and $`P^*` do
({forward}`TauCeti.blockLinearMap_zero₁₁_zero₂₂_mem_sectionClassicalPseudodifferentialOperators_iff`).
The direct sum $`P_1 \oplus P_2` of two operators has order $`m` exactly when $`P_1` and $`P_2` do
({forward}`TauCeti.blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff`).
For a complex of operators of order $`m` with two even and two odd terms, the operator $`d + d^*`
from the even to the odd terms is a block operator whose entries are differentials, formal adjoints
of differentials and zeros; longer complexes need iterated block decompositions.

*Principal symbols.* The fibre of $`E_1 \times^b E_2` at $`x` is $`E_{1x} \times E_{2x}`. The
projections and inclusions of sections have as principal symbols of order $`0` the projections and
inclusions of the fibres, at every nonzero covector
({forward}`TauCeti.sectionClassicalPrincipalSymbol_fstLinearMap` and its analogues): they are bundle
maps, whose principal symbols are their fibre maps
({name}`TauCeti.sectionClassicalPrincipalSymbol_eq_of_map_smul`). Since the principal symbol of a
composition is the composition of the principal symbols, the principal symbol of the block operator
$`[[P_{11}, P_{12}], [P_{21}, P_{22}]]` is the block matrix

$`\sigma_m(P)(x, \xi)(v_1, v_2) = (\sigma_m(P_{11})(x, \xi)(v_1) + \sigma_m(P_{12})(x, \xi)(v_2), \sigma_m(P_{21})(x, \xi)(v_1) + \sigma_m(P_{22})(x, \xi)(v_2))`

({forward}`TauCeti.sectionClassicalPrincipalSymbol_blockLinearMap`). Hence the direct sum
$`P_1 \oplus P_2` is elliptic exactly when $`P_1` and $`P_2` are, and so is $`[[0, Q], [P, 0]]`
exactly when $`P` and $`Q` are. In particular the folded operator $`D_P = [[0, P^*], [P, 0]]` of an
operator $`P` and a formal adjoint $`P^*` is elliptic exactly when $`P` is
({forward}`TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff_of_isFormalAdjoint`):
the formal adjoint of an elliptic operator is elliptic.

## Main results

* {forward}`TauCeti.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  {forward}`TauCeti.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  {forward}`TauCeti.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators`,
  {forward}`TauCeti.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators`: the projections
  and inclusions of sections of a direct sum have order $`0`.
* {forward}`TauCeti.blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff`: the block
  operator with entries $`P_{ij}` has order $`m` exactly when every $`P_{ij}` does.
* {forward}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_prod_iff`: an operator between
  direct sums has order $`m` exactly when its four entries do.
* {forward}`TauCeti.blockLinearMap_zero₁₁_zero₂₂_mem_sectionClassicalPseudodifferentialOperators_iff`
  and
  {forward}`TauCeti.blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff`:
  the antidiagonal operator $`[[0, Q], [P, 0]]` and the diagonal operator $`[[P_1, 0], [0, P_2]]`.
* {forward}`TauCeti.sectionClassicalPrincipalSymbol_blockLinearMap`,
  {forward}`TauCeti.sectionClassicalPrincipalSymbol_eq_prod_coprod`: the principal symbol of an
  operator between direct sums is the block matrix of the principal symbols of its entries.
* {forward}`TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₂_zero₂₁_iff` and
  {forward}`TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff`: the diagonal and
  antidiagonal operators are elliptic exactly when their two nonzero entries are, also pointwise
  ({forward}`TauCeti.isSectionClassicalEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff`,
  {forward}`TauCeti.isSectionClassicalEllipticAt_blockLinearMap_zero₁₁_zero₂₂_iff`).
* {forward}`TauCeti.isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff_of_isFormalAdjoint`:
  the folded operator $`[[0, P^*], [P, 0]]` is elliptic exactly when $`P` is.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1
  (pseudodifferential operators between sections of vector bundles, defined through their matrix
  entries in local frames).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §7
  (the operator $`d + d^*` of an elliptic complex) and §9 (the operator $`[[0, P^*], [P, 0]]` in the
  product of two elliptic operators).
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

namespace TauCeti

/-! ### Projections and inclusions -/

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The projection $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_1)` is a classical pseudodifferential
operator of order $`0`.
-/
theorem fstLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (fstLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The projection $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_2)` is a classical pseudodifferential
operator of order $`0`.
-/
theorem sndLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (sndLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The inclusion $`\Gamma(E_1) \to \Gamma(E_1 \times^b E_2)` is a classical pseudodifferential
operator of order $`0`. -/
theorem inlLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (inlLinearMap_smul_function · ·)

omit [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂] in
/-- The inclusion $`\Gamma(E_2) \to \Gamma(E_1 \times^b E_2)` is a classical pseudodifferential
operator of order $`0`. -/
theorem inrLinearMap_mem_sectionClassicalPseudodifferentialOperators :
    inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
      sectionClassicalPseudodifferentialOperators 0 :=
  mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul
    (inrLinearMap_smul_function · ·)

/-! ### Block operators -/

variable {m : ℝ}

/-- *Block operators.* The operator $`\Gamma(E_1 \times^b E_2) \to \Gamma(F_1 \times^b F_2)` with
matrix $`[[P_{11}, P_{12}], [P_{21}, P_{22}]]` is a classical pseudodifferential operator of order
{lean}`m` exactly when its four entries $`P_{ij} : \Gamma(E_j) \to \Gamma(F_i)` are. -/
theorem blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff
    {P₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {P₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {P₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
    {P₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯} :
    blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂ ∈ sectionClassicalPseudodifferentialOperators m ↔
      P₁₁ ∈ sectionClassicalPseudodifferentialOperators m ∧
        P₁₂ ∈ sectionClassicalPseudodifferentialOperators m ∧
          P₂₁ ∈ sectionClassicalPseudodifferentialOperators m ∧
            P₂₂ ∈ sectionClassicalPseudodifferentialOperators m := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ ?_⟩
  -- each entry is the block operator between a projection and an inclusion
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      fstLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      fstLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      sndLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
  · simpa using comp_comp_mem_sectionClassicalPseudodifferentialOperators
      sndLinearMap_mem_sectionClassicalPseudodifferentialOperators h
      inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
  -- the block operator is the sum of the four operators `inᵢ ∘ Pᵢⱼ ∘ prⱼ`
  rw [blockLinearMap_def, LinearMap.comp_add, LinearMap.comp_add]
  exact add_mem
    (add_mem
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inlLinearMap_mem_sectionClassicalPseudodifferentialOperators h₁₁
        fstLinearMap_mem_sectionClassicalPseudodifferentialOperators)
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inlLinearMap_mem_sectionClassicalPseudodifferentialOperators h₁₂
        sndLinearMap_mem_sectionClassicalPseudodifferentialOperators))
    (add_mem
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inrLinearMap_mem_sectionClassicalPseudodifferentialOperators h₂₁
        fstLinearMap_mem_sectionClassicalPseudodifferentialOperators)
      (comp_comp_mem_sectionClassicalPseudodifferentialOperators
        inrLinearMap_mem_sectionClassicalPseudodifferentialOperators h₂₂
        sndLinearMap_mem_sectionClassicalPseudodifferentialOperators))

/-- *Operators between direct sums.* An operator
$`P : \Gamma(E_1 \times^b E_2) \to \Gamma(F_1 \times^b F_2)` is a classical pseudodifferential
operator of order {lean}`m` exactly when its four entries $`pr_i \circ P \circ in_j` are. -/
theorem mem_sectionClassicalPseudodifferentialOperators_prod_iff
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, E₁ ×ᵇ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, F₁ ×ᵇ F₂⟯} :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔
      fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
          inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂ ∈
        sectionClassicalPseudodifferentialOperators m := by
  conv_lhs => rw [← blockLinearMap_entries P]
  exact blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff

/-- *Antidiagonal operators.* For $`P : \Gamma(E_1) \to \Gamma(F_2)` and
$`Q : \Gamma(E_2) \to \Gamma(F_1)`, the operator
$`[[0, Q], [P, 0]] : \Gamma(E_1 \times^b E_2) \to \Gamma(F_1 \times^b F_2)` is a classical
pseudodifferential operator of order {lean}`m` exactly when {lean}`P` and {lean}`Q` are. With
$`F_1 = E_1`, $`F_2 = E_2` and {lean}`Q` a formal adjoint of {lean}`P`, this is the formally
self-adjoint operator $`[[0, P^*], [P, 0]]` on $`\Gamma(E_1 \oplus E_2)`. -/
theorem blockLinearMap_zero₁₁_zero₂₂_mem_sectionClassicalPseudodifferentialOperators_iff
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯} :
    blockLinearMap 0 Q P 0 ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ sectionClassicalPseudodifferentialOperators m ∧
        Q ∈ sectionClassicalPseudodifferentialOperators m := by
  simp [blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff, zero_mem, and_comm]

/-- *Diagonal operators.* For $`P_1 : \Gamma(E_1) \to \Gamma(F_1)` and
$`P_2 : \Gamma(E_2) \to \Gamma(F_2)`, the direct sum
$`[[P_1, 0], [0, P_2]] : \Gamma(E_1 \times^b E_2) \to \Gamma(F_1 \times^b F_2)` is a classical
pseudodifferential operator of order {lean}`m` exactly when {lean}`P₁` and {lean}`P₂` are. -/
theorem blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff
    {P₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
    {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯} :
    blockLinearMap P₁ 0 0 P₂ ∈ sectionClassicalPseudodifferentialOperators m ↔
      P₁ ∈ sectionClassicalPseudodifferentialOperators m ∧
        P₂ ∈ sectionClassicalPseudodifferentialOperators m := by
  simp [blockLinearMap_mem_sectionClassicalPseudodifferentialOperators_iff, zero_mem]

/-! ### Principal symbols -/

section PrincipalSymbol

variable {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}

/-- The projection $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_1)` has principal symbol of order $`0`
the projection $`E_{1x} \times E_{2x} \to E_{1x}` at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_fstLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.fst ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (fstLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

/-- The projection $`\Gamma(E_1 \times^b E_2) \to \Gamma(E_2)` has principal symbol of order $`0`
the projection $`E_{1x} \times E_{2x} \to E_{2x}` at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_sndLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.snd ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (sndLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

/-- The inclusion $`\Gamma(E_1) \to \Gamma(E_1 \times^b E_2)` has principal symbol of order $`0` the
inclusion $`E_{1x} \to E_{1x} \times E_{2x}` at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_inlLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.inl ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (inlLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

/-- The inclusion $`\Gamma(E_2) \to \Gamma(E_1 \times^b E_2)` has principal symbol of order $`0` the
inclusion $`E_{2x} \to E_{1x} \times E_{2x}` at every nonzero covector $`\xi \in T^*_x M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_inrLinearMap (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol 0 (inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ =
      LinearMap.inr ℂ (E₁ x) (E₂ x) :=
  sectionClassicalPrincipalSymbol_eq_of_map_smul (inrLinearMap_smul_function · ·) hξ
    fun _ ↦ by simp

variable {m : ℝ}
  {P₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
  {P₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
  {P₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {P₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}

/-- *The principal symbol of a block operator* is the block matrix of the principal symbols of its
entries: for $`P_{ij} : \Gamma(E_j) \to \Gamma(F_i)` of order {lean}`m`, the operator
$`[[P_{11}, P_{12}], [P_{21}, P_{22}]] : \Gamma(E_1 \times^b E_2) \to \Gamma(F_1 \times^b F_2)` has
principal symbol

$`\sigma_m(P)(x, \xi)(v_1, v_2) = (\sigma_m(P_{11})(x, \xi)(v_1) + \sigma_m(P_{12})(x, \xi)(v_2), \sigma_m(P_{21})(x, \xi)(v_1) + \sigma_m(P_{22})(x, \xi)(v_2))`.
-/
theorem sectionClassicalPrincipalSymbol_blockLinearMap
    (h₁₁ : P₁₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₁₂ : P₁₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₁ : P₂₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂₂ : P₂₂ ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (blockLinearMap P₁₁ P₁₂ P₂₁ P₂₂) x ξ =
      ((sectionClassicalPrincipalSymbol m P₁₁ x ξ).coprod
          (sectionClassicalPrincipalSymbol m P₁₂ x ξ)).prod
        ((sectionClassicalPrincipalSymbol m P₂₁ x ξ).coprod
          (sectionClassicalPrincipalSymbol m P₂₂ x ξ)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · ext <;> simp [sectionClassicalPrincipalSymbol_zero_covector]
  -- The block operator is the sum of the four operators `inᵢ ∘ Pᵢⱼ ∘ prⱼ`.
  have hfst := fstLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := V₁) (V₂ := V₂) (E₁ := E₁) (E₂ := E₂)
  have hsnd := sndLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := V₁) (V₂ := V₂) (E₁ := E₁) (E₂ := E₂)
  have hinl := inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := W₁) (V₂ := W₂) (E₁ := F₁) (E₂ := F₂)
  have hinr := inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (n := n) (V₁ := W₁) (V₂ := W₂) (E₁ := F₁) (E₂ := F₂)
  have h₁ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinl h₁₁ hfst
  have h₂ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinl h₁₂ hsnd
  have h₃ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinr h₂₁ hfst
  have h₄ := comp_comp_mem_sectionClassicalPseudodifferentialOperators hinr h₂₂ hsnd
  rw [blockLinearMap_def, LinearMap.comp_add, LinearMap.comp_add,
    sectionClassicalPrincipalSymbol_add (add_mem h₁ h₂) (add_mem h₃ h₄),
    sectionClassicalPrincipalSymbol_add h₁ h₂, sectionClassicalPrincipalSymbol_add h₃ h₄,
    sectionClassicalPrincipalSymbol_comp_comp hinl h₁₁ hfst,
    sectionClassicalPrincipalSymbol_comp_comp hinl h₁₂ hsnd,
    sectionClassicalPrincipalSymbol_comp_comp hinr h₂₁ hfst,
    sectionClassicalPrincipalSymbol_comp_comp hinr h₂₂ hsnd]
  -- The projections and inclusions contribute their fibre maps.
  ext <;> simp [hξ]

/-- *The principal symbol of an operator between direct sums* is the block matrix of the
principal symbols of its entries $`pr_i \circ P \circ in_j`. -/
theorem sectionClassicalPrincipalSymbol_eq_prod_coprod
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, E₁ ×ᵇ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, F₁ ×ᵇ F₂⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P x ξ =
      ((sectionClassicalPrincipalSymbol m
            (fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ).coprod
          (sectionClassicalPrincipalSymbol m
            (fstLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ)).prod
        ((sectionClassicalPrincipalSymbol m
            (sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inlLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ).coprod
          (sectionClassicalPrincipalSymbol m
            (sndLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) W₁ W₂ ∞ F₁ F₂ ∘ₗ P ∘ₗ
              inrLinearMap ℂ 𝓘(ℝ, CoordinateSpace n) V₁ V₂ ∞ E₁ E₂) x ξ)) := by
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := mem_sectionClassicalPseudodifferentialOperators_prod_iff.1 hP
  conv_lhs => rw [← blockLinearMap_entries P]
  exact sectionClassicalPrincipalSymbol_blockLinearMap h₁₁ h₁₂ h₂₁ h₂₂ x ξ

/-! ### Ellipticity -/

section Ellipticity

variable {P₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}
  {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯}

/-- *Diagonal operators.* For $`P_1 : \Gamma(E_1) \to \Gamma(F_1)` and
$`P_2 : \Gamma(E_2) \to \Gamma(F_2)` of order {lean}`m`, the direct sum $`[[P_1, 0], [0, P_2]]` is
elliptic at {lean}`x` exactly when {lean}`P₁` and {lean}`P₂` are: its principal symbol is
$`\sigma_m(P_1)(x, \xi) \times \sigma_m(P_2)(x, \xi)`. -/
theorem isSectionClassicalEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff
    (h₁ : P₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m) {x : M} :
    IsSectionClassicalEllipticAt m (blockLinearMap P₁ 0 0 P₂) x ↔
      IsSectionClassicalEllipticAt m P₁ x ∧ IsSectionClassicalEllipticAt m P₂ x := by
  have hσ (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      ⇑(sectionClassicalPrincipalSymbol m (blockLinearMap P₁ 0 0 P₂) x ξ) =
        Prod.map (sectionClassicalPrincipalSymbol m P₁ x ξ)
          (sectionClassicalPrincipalSymbol m P₂ x ξ) := by
    ext v <;> simp [sectionClassicalPrincipalSymbol_blockLinearMap h₁ (zero_mem _) (zero_mem _) h₂,
      sectionClassicalPrincipalSymbol_zero]
  simp only [isSectionClassicalEllipticAt_iff, hσ, Prod.map_bijective, ← forall_and]

/-- *Antidiagonal operators.* For $`P : \Gamma(E_1) \to \Gamma(F_2)` and
$`Q : \Gamma(E_2) \to \Gamma(F_1)` of order {lean}`m`, the operator $`[[0, Q], [P, 0]]` is elliptic
at {lean}`x` exactly when {lean}`P` and {lean}`Q` are: its principal symbol sends $`(v_1, v_2)` to
$`(\sigma_m(Q)(x, \xi) v_2, \sigma_m(P)(x, \xi) v_1)`. With $`F_1 = E_1`, $`F_2 = E_2` and {lean}`Q`
a formal adjoint of {lean}`P`, this is the operator $`[[0, P^*], [P, 0]]`, elliptic exactly when
{lean}`P` and $`P^*` are. -/
theorem isSectionClassicalEllipticAt_blockLinearMap_zero₁₁_zero₂₂_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) {x : M} :
    IsSectionClassicalEllipticAt m (blockLinearMap 0 Q P 0) x ↔
      IsSectionClassicalEllipticAt m P x ∧ IsSectionClassicalEllipticAt m Q x := by
  have hσ (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      ⇑(sectionClassicalPrincipalSymbol m (blockLinearMap 0 Q P 0) x ξ) =
        Prod.map (sectionClassicalPrincipalSymbol m Q x ξ)
          (sectionClassicalPrincipalSymbol m P x ξ) ∘ Prod.swap := by
    ext v <;> simp [sectionClassicalPrincipalSymbol_blockLinearMap (zero_mem _) hQ hP (zero_mem _),
      sectionClassicalPrincipalSymbol_zero]
  simp only [isSectionClassicalEllipticAt_iff, hσ,
    Function.Bijective.of_comp_iff _ Prod.swap_bijective, Prod.map_bijective, ← forall_and]
  exact forall₂_congr fun _ _ ↦ and_comm

/-- *Diagonal operators.* The direct sum $`[[P_1, 0], [0, P_2]]` of operators of order {lean}`m` is
elliptic exactly when {lean}`P₁` and {lean}`P₂` are. -/
theorem isSectionClassicalElliptic_blockLinearMap_zero₁₂_zero₂₁_iff
    (h₁ : P₁ ∈ sectionClassicalPseudodifferentialOperators m)
    (h₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m) :
    IsSectionClassicalElliptic m (blockLinearMap P₁ 0 0 P₂) ↔
      IsSectionClassicalElliptic m P₁ ∧ IsSectionClassicalElliptic m P₂ := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_blockLinearMap_zero₁₂_zero₂₁_iff h₁ h₂, forall_and]

/-- *Antidiagonal operators.* The operator $`[[0, Q], [P, 0]]`, for {lean}`P` and {lean}`Q` of order
{lean}`m`, is elliptic exactly when {lean}`P` and {lean}`Q` are. -/
theorem isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
    IsSectionClassicalElliptic m (blockLinearMap 0 Q P 0) ↔
      IsSectionClassicalElliptic m P ∧ IsSectionClassicalElliptic m Q := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_blockLinearMap_zero₁₁_zero₂₂_iff hP hQ, forall_and]

end Ellipticity

end PrincipalSymbol

/-! ### The folded operator of an operator and its formal adjoint -/

section FormalAdjoint

open MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- *The folded operator $`[[0, P^*], [P, 0]]` is elliptic exactly when {lean}`P` is.* Let {lean}`E`
and {lean}`F` carry smooth real inner products invariant under multiplication by $`i`, and let
{lean}`μ` have a smooth positive density. If $`P : \Gamma(E) \to \Gamma(F)` has order {lean}`m` and
$`Q : \Gamma(F) \to \Gamma(E)` is a properly supported formal adjoint of {lean}`P` for {lean}`μ`,
then {lean}`Q` has order {lean}`m`
({name}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`), so the
operator $`[[0, Q], [P, 0]]` on $`\Gamma(E \times^b F)` has order {lean}`m`, and it is elliptic
exactly when {lean}`P` is. -/
theorem isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    IsSectionClassicalElliptic m (blockLinearMap 0 Q P 0) ↔ IsSectionClassicalElliptic m P := by
  rw [isSectionClassicalElliptic_blockLinearMap_zero₁₁_zero₂₂_iff hP
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hQ hPQ),
    isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP hQ hPQ, and_self]

end FormalAdjoint

end TauCeti
