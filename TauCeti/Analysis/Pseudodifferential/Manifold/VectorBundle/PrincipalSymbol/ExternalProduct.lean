/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.DirectSum
import TauCeti.Algebra.Order.Ring.WeightedSquares
import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.LinearMap
import TauCeti.LinearAlgebra.Isomorphisms
import scripts.DocRoles

set_option doc.verso true

/-!
# The cut-off external product of bundle-valued symbols

Let $`M_1` and $`M_2` be manifolds modelled on $`\mathbb{R}^{n1}` and $`\mathbb{R}^{n2}`, charted on
$`\mathbb{R}^{n1+n2}` by products of charts ({name}`TauCeti.prodEuclideanChartedSpace`), let $`E_0`,
$`E_1` be complex vector bundles over $`M_1` and $`F_0`, $`F_1` complex vector bundles over $`M_2`,
all with finite-dimensional model fibres. A covector $`\zeta` of $`M_1 \times M_2` at $`(x, y)` has
the components $`\xi` on $`T_x M_1` and $`\eta` on $`T_y M_2` ({name}`TauCeti.prodCotangentFst`,
{name}`TauCeti.prodCotangentSnd`).

For families of linear maps $`a(x, \xi) : E_0 \to E_1` and $`a'(x, \xi) : E_1 \to E_0` on the
cotangent bundle of $`M_1` and $`b(y, \eta) : F_0 \to F_1` and $`b'(y, \eta) : F_1 \to F_0` on that
of $`M_2`, for instance the principal symbols $`\sigma_P`, $`\sigma_P^*` of an operator
$`P : \Gamma(E_0) \to \Gamma(E_1)` and its adjoint and $`\sigma_Q`, $`\sigma_Q^*` of
$`Q : \Gamma(F_0) \to \Gamma(F_1)`, the *cut-off external product*
({forward}`TauCeti.sectionExternalProductCotangentSymbol`) is the block

$`A_{\chi} = [[a \otimes 1, -(1 \otimes b')], [1 \otimes b, a' \otimes 1]] : E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1 \to E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1`

over $`M_1 \times M_2`, in which the entries lifted from $`M_1` carry the conic cutoff
$`\chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta)))` and those lifted from $`M_2` the cutoff
$`\chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta)))`: its entries are the cut-off lifts
{name}`TauCeti.sectionConicCutoffFstCotangentSymbol` and
{name}`TauCeti.sectionConicCutoffSndCotangentSymbol`. Here $`q_1` and $`q_2` are smooth positively
homogeneous functions of a common degree $`k > 0`, positive at nonzero covectors, such as the
squared lengths $`|\xi|^2` and $`|\eta|^2` of covectors for Riemannian metrics. For those, and for
$`a' = a^\dagger` and $`b' = b^\dagger` (fibrewise adjoints for Hermitian metrics), $`A_{\chi}` is
the bundle form of the Euclidean cut-off external product
{name}`TauCeti.HomogeneousSymbol.externalProduct`, and the uncut block is Atiyah and Singer's
representative of the external product of the symbols of $`P` and $`Q`.

* *Symbols.* If $`a`, $`a'`, $`b` and $`b'` are smooth homogeneous symbols of degree $`m`, then so
  is $`A_{\chi}`, between the direct sums of external tensor products over $`M_1 \times M_2`
  ({forward}`TauCeti.sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`).
* *Normalized factors.* Suppose $`a' a = a a' = q_1` and $`b' b = b b' = q_2` at nonzero covectors,
  as for the normalizations $`\sigma^\dagger \sigma = \sigma \sigma^\dagger = |\xi|^2` of elliptic
  symbols of order $`1`
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PolarDecomposition")}`TauCeti.adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor`).
  The block $`A_{\chi}(a', a, -b, -b')`, which for $`a' = a^\dagger` and $`b' = b^\dagger` is the
  fibrewise adjoint of $`A_{\chi}` for the tensor product Hermitian metrics, as in
  {name}`ContinuousLinearMap.adjoint_externalProductBlock`, is an inverse of $`A_{\chi}` up to the
  scalar $`\chi(q_1 / d)^2 q_1 + \chi(q_2 / d)^2 q_2`, $`d = q_1 + q_2`
  ({forward}`TauCeti.sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol`).
  The cross terms cancel because $`a \otimes 1` and $`1 \otimes b` commute. At a nonzero covector
  one of the two cutoffs is $`1` ({name}`TauCeti.ConicCutoff.apply_div_add_eq_one_or`), so the
  scalar is positive and $`A_{\chi}` is bijective
  ({forward}`TauCeti.bijective_sectionExternalProductCotangentSymbol`).
* *Changing the cutoff and the normalization.* Let the factors be normalized by functions $`s_1`,
  $`s_2`, positive at nonzero covectors, which need not be the functions $`q_1`, $`q_2` in the
  ratios: $`a' a = a a' = s_1` and $`b' b = b b' = s_2`. For another cutoff $`\chi'` and other
  functions $`q_1'`, $`q_2'`, the segment $`S = (1 - \tau) A_{\chi} + \tau A_{\chi}'` between the
  cut-off external products of the same factors is inverted by the same segment $`S'` for
  $`(a', a, -b, -b')` up to a scalar: $`S' S = c_1^2 s_1 + c_2^2 s_2`,
  $`c_i = (1 - \tau) \chi(q_i / d) + \tau \chi'(q_i' / d')`
  ({forward}`TauCeti.smul_add_smul_comp_smul_add_smul_sectionExternalProductCotangentSymbol`). More
  generally, let $`c = r_1 a`, $`c' = r_1 a'`, $`d = r_2 b` and $`d' = r_2 b'` at nonzero covectors,
  for functions $`r_1`, $`r_2` positive there, as for the normalizations of the same two symbols for
  other Riemannian metrics on $`M_1`, $`M_2` (other covector lengths), with the bundle metrics
  fixed. For every other conic cutoff $`\chi'` and every other pair $`q_1'`, $`q_2'` to read it
  with, each point $`(1 - \tau) A_{\chi}(a, a', b, b') + \tau A_{\chi}'(c, c', d, d')`,
  $`\tau \in [0, 1]`, of the segment between the two cut-off external products is bijective at
  nonzero covectors
  ({forward}`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`). Its entries
  are $`C_1 a \otimes 1`, $`C_2 1 \otimes b'`, $`C_2 1 \otimes b` and $`C_1 a' \otimes 1` with
  nonnegative scalars $`C_1`, $`C_2`, so the same cancellation inverts it up to
  $`C_1^2 s_1 + C_2^2 s_2`. At each end one cutoff is $`1`, so one $`C_i` is positive, and this
  scalar is positive ({name}`TauCeti.sq_mul_add_sq_mul_pos`). Since the index of an elliptic
  operator only depends on its principal symbol up to such segments
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index")}`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`),
  on compact $`M_1`, $`M_2` quantizations of $`A_{\chi}` for different cutoffs and normalizations
  have the same index
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index.ExternalProduct")}`TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`).
* *Hermitian bundles.* For Hermitian $`E_0`, $`E_1`, $`F_0`, $`F_1` and the fibrewise adjoints
  $`a' = a^\dagger`, $`b' = b^\dagger` ({name}`TauCeti.sectionSymbolAdjoint`), no normalization is
  needed. $`A_{\chi}` is a smooth homogeneous symbol as soon as $`a` and $`b` are and the Hermitian
  metrics are smooth
  ({forward}`TauCeti.sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols`).
  If $`a` and $`b` are bijective at nonzero covectors, so is $`A_{\chi}`
  ({forward}`TauCeti.bijective_sectionExternalProductCotangentSymbol_adjoint`): at a nonzero
  covector one of the two ratios is at least $`1/2`, say the first, so $`c_1 = 1` and $`\xi \ne 0`,
  and $`A_{\chi}` is the external product block of the invertible $`a(x, \xi)` and of
  $`c_2 b(y, \eta)` ({forward}`TauCeti.sectionExternalProductCotangentSymbol_adjoint_of_le`, and
  {forward}`TauCeti.sectionExternalProductCotangentSymbol_adjoint_of_ge` on the other cone), which
  in finite dimensions is invertible
  ({name}`LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left`).
* *Affine in the cutoff.* For the convex combination $`\chi_s = (1 - s) \chi_0 + s \chi_1` of two
  conic cutoffs ({name}`TauCeti.ConicCutoff.lineMap`),
  $`A_{\chi_s} = (1 - s) A_{\chi_0} + s A_{\chi_1}`
  ({forward}`TauCeti.sectionExternalProductCotangentSymbol_conicCutoffLineMap`).
* *Invariance.* Let $`h_1`, $`h_2` be diffeomorphisms of $`M_1`, $`M_2`, read on each of the four
  bundles through fibre maps over $`h_1^{-1}`, respectively $`h_2^{-1}`, and its inverse direction,
  which compose to the identity. If $`q_1`, $`q_2` and the four entries are invariant, then so is
  $`A_{\chi}` under $`h = (h_1, h_2)`, with the fibre maps $`A_1 \otimes C_0 \oplus A_0 \otimes C_1`
  and $`B_0 \otimes D_0 \oplus B_1 \otimes D_1` on the direct sums
  ({forward}`TauCeti.prodMap_sectionExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean`).
  For Hermitian bundles and fibre maps adjoint to each other, as for unitary actions, the invariance
  of $`a` and $`b` suffices, since the fibrewise adjoints of invariant symbols are invariant
  ({forward}`TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`).
  For group actions this is the invariance of a principal symbol that Haar averaging needs to
  produce an equivariant operator
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Invariant")}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`).
* *Quantization.* On a compact product, $`A_{\chi}` is then the principal symbol of an elliptic
  classical pseudodifferential operator of order $`m` between the direct sums of external tensor
  products
  ({forward}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol`,
  and for Hermitian bundles and bijective factors,
  {forward}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint`
  ).

Smooth sections over $`M_1 \times M_2` need the external tensor products as real smooth vector
bundles. These structures are instance arguments here; for Hermitian bundles they come from
restricting scalars
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd")}`ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace`).

## Main definitions

* {forward_lean (ns := TauCeti)}`sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b'`: the
  cut-off external product block $`A_{\chi}`.

## Main results

* {forward}`TauCeti.sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols`:
  $`A_{\chi}` is a smooth homogeneous symbol.
* {forward}`TauCeti.sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol`:
  for normalized factors, $`A_{\chi}(a', a, -b, -b') A_{\chi}(a, a', b, b')` is a scalar.
* {forward}`TauCeti.bijective_sectionExternalProductCotangentSymbol`: for normalized factors,
  $`A_{\chi}` is bijective at nonzero covectors.
* {forward}`TauCeti.sectionExternalProductCotangentSymbol_conicCutoffLineMap`: $`A_{\chi}` is affine
  in $`\chi`.
* {forward}`TauCeti.smul_add_smul_comp_smul_add_smul_sectionExternalProductCotangentSymbol`: the
  segment between two cut-off external products of the same normalized factors is invertible up to a
  scalar.
* {forward}`TauCeti.bijective_smul_add_smul_sectionExternalProductCotangentSymbol`: the segment from
  $`A_{\chi}` to a cut-off external product with another cutoff and rescaled factors consists of
  symbols bijective at nonzero covectors.
* {forward}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol`:
  on a compact product, $`A_{\chi}` is the principal symbol of an elliptic operator.
* {forward}`TauCeti.prodMap_sectionExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean`:
  $`A_{\chi}` of invariant entries is invariant under products of diffeomorphisms.
* {forward}`TauCeti.bijective_sectionExternalProductCotangentSymbol_adjoint`: for Hermitian bundles,
  $`A_{\chi}(a, a^\dagger, b, b^\dagger)` is bijective at nonzero covectors when $`a` and $`b` are.
* {forward}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint`:
  on a compact product, $`A_{\chi}(a, a^\dagger, b, b^\dagger)` for elliptic $`a`, $`b` is the
  principal symbol of an elliptic operator.
* {forward}`TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`:
  for Hermitian bundles and fibre maps adjoint to each other,
  $`A_{\chi}(a, a^\dagger, b, b^\dagger)` is invariant under products of diffeomorphisms when $`a`
  and $`b` are.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbols) and §9, pp. 526–530 (the external product of
  elliptic operators).
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

section Module

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)] [FiberBundle W₀ F₀] [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-- A normalization $`g \circ f = q` that holds wherever a weight {lean}`C` is nonzero gives
$`C g(f(v)) = C q v` for every {lean}`v`. -/
private theorem smul_apply_apply_eq_of_ne_zero {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {f : X →ₗ[ℂ] Y} {g : Y →ₗ[ℂ] X} {C q : ℝ}
    (h : C ≠ 0 → g ∘ₗ f = (q : ℂ) • LinearMap.id) (v : X) :
    (C : ℂ) • g (f v) = ((C : ℂ) * q) • v := by
  rcases eq_or_ne C 0 with hC | hC
  · simp [hC]
  · rw [← LinearMap.comp_apply, h hC, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]

/-- A function on the fibres of a family that vanishes at $`0` and is positive elsewhere, such as
$`q_1` or $`q_2` on covectors, is nonnegative. -/
private theorem nonneg_of_apply_zero_of_pos {X : Type*} {V : X → Type*} [∀ x, Zero (V x)]
    {q : (x : X) → V x → ℝ} (hq0 : ∀ x, q x 0 = 0) (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) (x : X)
    (ξ : V x) : 0 ≤ q x ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact (hq0 x).ge
  · exact (hqpos x ξ hξ).le

/-- The *cut-off external product* of $`a : E_0 \to E_1`, $`a' : E_1 \to E_0` on the cotangent
bundle of {lean}`M₁` and $`b : F_0 \to F_1`, $`b' : F_1 \to F_0` on that of {lean}`M₂`: at a
covector {lean}`ζ` of $`M_1 \times M_2` with components $`\xi` and $`\eta`, the block

$`[[c_1 a(x, \xi) \otimes 1, -c_2 1 \otimes b'(y, \eta)], [c_2 1 \otimes b(y, \eta), c_1 a'(x, \xi) \otimes 1]]`

from $`(E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1)_{(x, y)}` to
$`(E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1)_{(x, y)}`, with the conic cutoffs
$`c_1 = \chi(q_1(x, \xi) / (q_1(x, \xi) + q_2(y, \eta)))` and
$`c_2 = \chi(q_2(y, \eta) / (q_1(x, \xi) + q_2(y, \eta)))`. -/
def sectionExternalProductCotangentSymbol
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p :=
  ((sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ).coprod
      (-sectionConicCutoffSndCotangentSymbol E₁ χ q₁ q₂ b' p ζ)).prod
    ((sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ).coprod
      (sectionConicCutoffFstCotangentSymbol F₁ χ q₁ q₂ a' p ζ))

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- The cut-off external product sends $`(w_1, w_2)` to
$`(c_1 (a \otimes 1) w_1 - c_2 (1 \otimes b') w_2, c_2 (1 \otimes b) w_1 + c_1 (a' \otimes 1) w_2)`,
in terms of the cut-off lifts of the four entries. -/
@[simp]
theorem sectionExternalProductCotangentSymbol_apply
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ w =
      (sectionConicCutoffFstCotangentSymbol F₀ χ q₁ q₂ a p ζ w.1 -
          sectionConicCutoffSndCotangentSymbol E₁ χ q₁ q₂ b' p ζ w.2,
        sectionConicCutoffSndCotangentSymbol E₀ χ q₁ q₂ b p ζ w.1 +
          sectionConicCutoffFstCotangentSymbol F₁ χ q₁ q₂ a' p ζ w.2) := by
  simp [sectionExternalProductCotangentSymbol, sub_eq_add_neg]

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *Composing two blocks, read on pure tensors.* Let {lean}`S` act on pure tensors as the block
$`[[s f \otimes 1, -t 1 \otimes g'], [t 1 \otimes g, s f' \otimes 1]]` and {lean}`N` as the block
$`[[s f' \otimes 1, -t 1 \otimes k'], [t 1 \otimes k, s f \otimes 1]]` with $`k = -g` and
$`k' = -g'`, for scalars {lean}`s`, {lean}`t`. If $`s f' f = s f f' = s q` and
$`t g' g = t g g' = t q'`, then $`N S = s^2 q + t^2 q'`: the cross terms cancel because
$`f \otimes 1` and $`1 \otimes g` commute. -/
private theorem comp_eq_smul_of_apply_tmul {p : M₁ × M₂}
    {S : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p}
    {N : (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p →ₗ[ℂ]
      (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p}
    {f : E₀ p.1 →ₗ[ℂ] E₁ p.1} {f' : E₁ p.1 →ₗ[ℂ] E₀ p.1} {g k : F₀ p.2 →ₗ[ℂ] F₁ p.2}
    {g' k' : F₁ p.2 →ₗ[ℂ] F₀ p.2} {s t q q' : ℂ}
    (hS₁ : ∀ (u : E₀ p.1) (w : F₀ p.2), S ((u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F₀ p), 0) =
      (s • (f u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₁ F₀ p), t • (u ⊗ₜ[ℂ] g w : ExternalTensor ℂ E₀ F₁ p)))
    (hS₂ : ∀ (u : E₁ p.1) (w : F₁ p.2), S (0, (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₁ F₁ p)) =
      (-(t • (u ⊗ₜ[ℂ] g' w : ExternalTensor ℂ E₁ F₀ p)),
        s • (f' u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F₁ p)))
    (hN₁ : ∀ (u : E₁ p.1) (w : F₀ p.2), N ((u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₁ F₀ p), 0) =
      (s • (f' u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F₀ p),
        t • (u ⊗ₜ[ℂ] k w : ExternalTensor ℂ E₁ F₁ p)))
    (hN₂ : ∀ (u : E₀ p.1) (w : F₁ p.2), N (0, (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F₁ p)) =
      (-(t • (u ⊗ₜ[ℂ] k' w : ExternalTensor ℂ E₀ F₀ p)),
        s • (f u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₁ F₁ p)))
    (hk : ∀ w, k w = -g w) (hk' : ∀ w, k' w = -g' w)
    (hf : ∀ u, s • f' (f u) = (s * q) • u) (hf' : ∀ u, s • f (f' u) = (s * q) • u)
    (hg : ∀ w, t • g' (g w) = (t * q') • w) (hg' : ∀ w, t • g (g' w) = (t * q') • w) :
    N ∘ₗ S = (s ^ 2 * q + t ^ 2 * q') • LinearMap.id := by
  -- `N` on a pair of multiples of pure tensors, by linearity.
  have hN (u₁ : E₁ p.1) (w₁ : F₀ p.2) (u₂ : E₀ p.1) (w₂ : F₁ p.2) (c c' : ℂ) :
      N (c • (u₁ ⊗ₜ[ℂ] w₁ : ExternalTensor ℂ E₁ F₀ p),
        c' • (u₂ ⊗ₜ[ℂ] w₂ : ExternalTensor ℂ E₀ F₁ p)) =
        c • N ((u₁ ⊗ₜ[ℂ] w₁ : ExternalTensor ℂ E₁ F₀ p), 0) +
          c' • N (0, (u₂ ⊗ₜ[ℂ] w₂ : ExternalTensor ℂ E₀ F₁ p)) := by
    rw [← map_smul, ← map_smul, ← map_add, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
      smul_zero, add_zero, zero_add]
  -- The same with the first component negated: apply `hN` to the scalar `-c`.
  have hN' (u₁ : E₁ p.1) (w₁ : F₀ p.2) (u₂ : E₀ p.1) (w₂ : F₁ p.2) (c c' : ℂ) :
      N (-(c • (u₁ ⊗ₜ[ℂ] w₁ : ExternalTensor ℂ E₁ F₀ p)),
        c' • (u₂ ⊗ₜ[ℂ] w₂ : ExternalTensor ℂ E₀ F₁ p)) =
        -(c • N ((u₁ ⊗ₜ[ℂ] w₁ : ExternalTensor ℂ E₁ F₀ p), 0)) +
          c' • N (0, (u₂ ⊗ₜ[ℂ] w₂ : ExternalTensor ℂ E₀ F₁ p)) := by
    have h := hN u₁ w₁ u₂ w₂ (-c) c'
    rwa [neg_smul c (u₁ ⊗ₜ[ℂ] w₁ : ExternalTensor ℂ E₁ F₀ p),
      neg_smul c (N ((u₁ ⊗ₜ[ℂ] w₁ : ExternalTensor ℂ E₁ F₀ p), 0))] at h
  refine LinearMap.prod_ext ?_ ?_ <;>
    refine ExternalTensor.linearMap_ext fun u w ↦ ?_ <;>
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, hS₁, hS₂]
  · rw [hN, hN₁, hN₂, hk, hk', ExternalTensor.tmul_neg, ExternalTensor.tmul_neg]
    have h₁ := congrArg (· ⊗ₜ[ℂ] w : E₀ p.1 → ExternalTensor ℂ E₀ F₀ p) (hf u)
    have h₂ := congrArg (u ⊗ₜ[ℂ] · : F₀ p.2 → ExternalTensor ℂ E₀ F₀ p) (hg w)
    simp only [← ExternalTensor.smul_tmul', ExternalTensor.tmul_smul] at h₁ h₂
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, LinearMap.smul_apply, LinearMap.id_apply]
      linear_combination (norm := module) s • h₁ + t • h₂
    · simp only [Prod.snd_add, Prod.smul_snd, LinearMap.smul_apply, LinearMap.id_apply]
      module
  · rw [hN', hN₁, hN₂, hk, hk', ExternalTensor.tmul_neg, ExternalTensor.tmul_neg]
    have h₁ := congrArg (· ⊗ₜ[ℂ] w : E₁ p.1 → ExternalTensor ℂ E₁ F₁ p) (hf' u)
    have h₂ := congrArg (u ⊗ₜ[ℂ] · : F₁ p.2 → ExternalTensor ℂ E₁ F₁ p) (hg' w)
    simp only [← ExternalTensor.smul_tmul', ExternalTensor.tmul_smul] at h₁ h₂
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, LinearMap.smul_apply,
        LinearMap.id_apply]
      module
    · simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, LinearMap.smul_apply,
        LinearMap.id_apply]
      linear_combination (norm := module) s • h₁ + t • h₂

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *The cut-off external product of normalized factors is invertible up to a scalar.* Suppose
{lean}`q₁` and {lean}`q₂` vanish at the zero covector and that $`a' a = a a' = q_1` and
$`b' b = b b' = q_2` at nonzero covectors. Then at every covector {lean}`ζ` of $`M_1 \times M_2`,
with components $`\xi` and $`\eta`,

$`A_{\chi}(a', a, -b, -b') A_{\chi}(a, a', b, b') = \chi(q_1 / d)^2 q_1 + \chi(q_2 / d)^2 q_2`,
$`d = q_1 + q_2`,

where $`q_1 = q_1(x, \xi)` and $`q_2 = q_2(y, \eta)`. Replacing $`(a, a', b, b')` by
$`(a', a, -b, -b')` gives the same identity in the other order. -/
theorem sectionExternalProductCotangentSymbol_comp_sectionExternalProductCotangentSymbol
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a' a (-b) (-b') p ζ ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ =
      ((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₁ p.1 (prodCotangentFst p ζ) +
        χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) ^ 2 *
          q₂ p.2 (prodCotangentSnd p ζ) : ℝ) : ℂ) • LinearMap.id := by
  set ξ := prodCotangentFst p ζ with hξ_def
  set η := prodCotangentSnd p ζ with hη_def
  set d := q₁ p.1 ξ + q₂ p.2 η with hd_def
  -- A cutoff is nonzero only where the covector of its factor is.
  have hξ : χ (q₁ p.1 ξ / d) ≠ 0 → ξ ≠ 0 := fun h h0 ↦ h (by simp [h0, hq₁0])
  have hη : χ (q₂ p.2 η / d) ≠ 0 → η ≠ 0 := fun h h0 ↦ h (by simp [h0, hq₂0])
  -- Both blocks on pure tensors; the second ones have `-b`, `-b'` in place of `b`, `b'`.
  refine (comp_eq_smul_of_apply_tmul (g := b p.2 η) (g' := b' p.2 η) (k := (-b) p.2 η)
    (k' := (-b') p.2 η)
    (fun u w ↦ by simp [← hξ_def, ← hη_def, ← hd_def])
    (fun u w ↦ by simp [← hξ_def, ← hη_def, ← hd_def])
    (fun u w ↦ by simp [← hξ_def, ← hη_def, ← hd_def])
    (fun u w ↦ by simp [← hξ_def, ← hη_def, ← hd_def])
    (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply])
    (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply])
    (smul_apply_apply_eq_of_ne_zero fun h ↦ ha p.1 ξ (hξ h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ ha' p.1 ξ (hξ h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ hb p.2 η (hη h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ hb' p.2 η (hη h))).trans ?_
  congr 1
  push_cast
  ring

/-! ### Changing the cutoff and rescaling the factors -/

variable (χ' : ConicCutoff)
  (q₁' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- A combination $`s A_{\chi}(a, a', b, b') + s' A_{\chi}'(c, c', d, d')` of two cut-off external
products whose entries combine to $`C_1 a`, $`C_1 a'`, $`C_2 b` and $`C_2 b'` acts on pure tensors
as the block $`[[C_1 a \otimes 1, -C_2 1 \otimes b'], [C_2 1 \otimes b, C_1 a' \otimes 1]]`. Here
{lean}`ξ`, {lean}`η` are the components of {lean}`ζ`, and {lean}`k₁`, {lean}`k₂` and {lean}`l₁`,
{lean}`l₂` are the cutoffs of $`A_{\chi}` and of $`A_{\chi}'` there. -/
private theorem smul_add_smul_sectionExternalProductCotangentSymbol_apply_tmul {s s' C₁ C₂ : ℂ}
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    {c : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {c' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {d : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {d' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) p.1 →L[ℝ] ℝ}
    {η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) p.2 →L[ℝ] ℝ} {k₁ k₂ l₁ l₂ : ℝ}
    (hξ : prodCotangentFst p ζ = ξ) (hη : prodCotangentSnd p ζ = η)
    (hk₁ : χ (q₁ p.1 ξ / (q₁ p.1 ξ + q₂ p.2 η)) = k₁)
    (hk₂ : χ (q₂ p.2 η / (q₁ p.1 ξ + q₂ p.2 η)) = k₂)
    (hl₁ : χ' (q₁' p.1 ξ / (q₁' p.1 ξ + q₂' p.2 η)) = l₁)
    (hl₂ : χ' (q₂' p.2 η / (q₁' p.1 ξ + q₂' p.2 η)) = l₂)
    (ha : ∀ u, (s * k₁) • a p.1 ξ u + (s' * l₁) • c p.1 ξ u = C₁ • a p.1 ξ u)
    (ha' : ∀ u, (s * k₁) • a' p.1 ξ u + (s' * l₁) • c' p.1 ξ u = C₁ • a' p.1 ξ u)
    (hb : ∀ w, (s * k₂) • b p.2 η w + (s' * l₂) • d p.2 η w = C₂ • b p.2 η w)
    (hb' : ∀ w, (s * k₂) • b' p.2 η w + (s' * l₂) • d' p.2 η w = C₂ • b' p.2 η w) :
    (∀ (u : E₀ p.1) (w : F₀ p.2),
      (s • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ +
          s' • sectionExternalProductCotangentSymbol χ' q₁' q₂' c c' d d' p ζ)
        ((u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F₀ p), 0) =
        (C₁ • (a p.1 ξ u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₁ F₀ p),
          C₂ • (u ⊗ₜ[ℂ] b p.2 η w : ExternalTensor ℂ E₀ F₁ p))) ∧
    ∀ (u : E₁ p.1) (w : F₁ p.2),
      (s • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ +
          s' • sectionExternalProductCotangentSymbol χ' q₁' q₂' c c' d d' p ζ)
        (0, (u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₁ F₁ p)) =
        (-(C₂ • (u ⊗ₜ[ℂ] b' p.2 η w : ExternalTensor ℂ E₁ F₀ p)),
          C₁ • (a' p.1 ξ u ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F₁ p)) := by
  subst hξ hη hk₁ hk₂ hl₁ hl₂
  refine ⟨fun u w ↦ ?_, fun u w ↦ ?_⟩
  · have h₁ := congrArg (· ⊗ₜ[ℂ] w : E₁ p.1 → ExternalTensor ℂ E₁ F₀ p) (ha u)
    have h₂ := congrArg (u ⊗ₜ[ℂ] · : F₁ p.2 → ExternalTensor ℂ E₀ F₁ p) (hb w)
    simp only [ExternalTensor.add_tmul, ExternalTensor.tmul_add, ← ExternalTensor.smul_tmul',
      ExternalTensor.tmul_smul] at h₁ h₂
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      sectionExternalProductCotangentSymbol_apply, map_zero, sub_zero, add_zero,
      sectionConicCutoffFstCotangentSymbol_tmul, sectionConicCutoffSndCotangentSymbol_tmul,
      Prod.smul_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · linear_combination (norm := module) h₁
    · linear_combination (norm := module) h₂
  · have h₁ := congrArg (· ⊗ₜ[ℂ] w : E₀ p.1 → ExternalTensor ℂ E₀ F₁ p) (ha' u)
    have h₂ := congrArg (u ⊗ₜ[ℂ] · : F₀ p.2 → ExternalTensor ℂ E₁ F₀ p) (hb' w)
    simp only [ExternalTensor.add_tmul, ExternalTensor.tmul_add, ← ExternalTensor.smul_tmul',
      ExternalTensor.tmul_smul] at h₁ h₂
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      sectionExternalProductCotangentSymbol_apply, map_zero, zero_sub, zero_add,
      sectionConicCutoffFstCotangentSymbol_tmul, sectionConicCutoffSndCotangentSymbol_tmul,
      Prod.smul_mk, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · linear_combination (norm := module) -h₂
    · linear_combination (norm := module) h₁

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- A combination $`s A_{\chi}(a, a', b, b') + s' A_{\chi}'(c, c', d, d')` whose entries combine to
$`C_1 a`, $`C_1 a'`, $`C_2 b` and $`C_2 b'` is bijective when $`C_1 a' a = C_1 a a' = C_1 q`,
$`C_2 b' b = C_2 b b' = C_2 q'` and $`C_1^2 q + C_2^2 q' \ne 0`: the same combination of the blocks
of $`(a', a, -b, -b')` and $`(c', c, -d, -d')` inverts it up to that scalar. The cutoffs {lean}`k₁`,
{lean}`k₂`, {lean}`l₁`, {lean}`l₂` are read at the components {lean}`ξ`, {lean}`η` of {lean}`ζ`, as
in {name}`smul_add_smul_sectionExternalProductCotangentSymbol_apply_tmul`. -/
private theorem bijective_smul_add_smul_of_apply_eq {s s' C₁ C₂ q q' : ℂ}
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    {c : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {c' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {d : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {d' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) p.1 →L[ℝ] ℝ}
    {η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) p.2 →L[ℝ] ℝ} {k₁ k₂ l₁ l₂ : ℝ}
    (hξ : prodCotangentFst p ζ = ξ) (hη : prodCotangentSnd p ζ = η)
    (hk₁ : χ (q₁ p.1 ξ / (q₁ p.1 ξ + q₂ p.2 η)) = k₁)
    (hk₂ : χ (q₂ p.2 η / (q₁ p.1 ξ + q₂ p.2 η)) = k₂)
    (hl₁ : χ' (q₁' p.1 ξ / (q₁' p.1 ξ + q₂' p.2 η)) = l₁)
    (hl₂ : χ' (q₂' p.2 η / (q₁' p.1 ξ + q₂' p.2 η)) = l₂)
    (ha : ∀ u, (s * k₁) • a p.1 ξ u + (s' * l₁) • c p.1 ξ u = C₁ • a p.1 ξ u)
    (ha' : ∀ u, (s * k₁) • a' p.1 ξ u + (s' * l₁) • c' p.1 ξ u = C₁ • a' p.1 ξ u)
    (hb : ∀ w, (s * k₂) • b p.2 η w + (s' * l₂) • d p.2 η w = C₂ • b p.2 η w)
    (hb' : ∀ w, (s * k₂) • b' p.2 η w + (s' * l₂) • d' p.2 η w = C₂ • b' p.2 η w)
    (hna : ∀ u, C₁ • a' p.1 ξ (a p.1 ξ u) = (C₁ * q) • u)
    (hna' : ∀ u, C₁ • a p.1 ξ (a' p.1 ξ u) = (C₁ * q) • u)
    (hnb : ∀ w, C₂ • b' p.2 η (b p.2 η w) = (C₂ * q') • w)
    (hnb' : ∀ w, C₂ • b p.2 η (b' p.2 η w) = (C₂ * q') • w)
    (hC : C₁ ^ 2 * q + C₂ ^ 2 * q' ≠ 0) :
    Function.Bijective (s • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ +
      s' • sectionExternalProductCotangentSymbol χ' q₁' q₂' c c' d d' p ζ) := by
  -- The combination `S` and its partner `N` on pure tensors.
  obtain ⟨hS₁, hS₂⟩ := smul_add_smul_sectionExternalProductCotangentSymbol_apply_tmul χ q₁ q₂ χ'
    q₁' q₂' hξ hη hk₁ hk₂ hl₁ hl₂ ha ha' hb hb'
  obtain ⟨hN₁, hN₂⟩ := smul_add_smul_sectionExternalProductCotangentSymbol_apply_tmul χ q₁ q₂ χ'
    q₁' q₂' (a := a') (a' := a) (b := -b) (b' := -b') (c := c') (c' := c) (d := -d) (d' := -d')
    hξ hη hk₁ hk₂ hl₁ hl₂ ha' ha (fun w ↦ by
      simpa only [Pi.neg_apply, LinearMap.neg_apply, smul_neg, neg_add] using congrArg (-·) (hb w))
    (fun w ↦ by
      simpa only [Pi.neg_apply, LinearMap.neg_apply, smul_neg, neg_add] using
        congrArg (-·) (hb' w))
  -- Both composites are `C₁² q + C₂² q'`.
  refine LinearMap.bijective_of_comp_eq_smul (isUnit_iff_ne_zero.2 hC)
    (comp_eq_smul_of_apply_tmul hS₁ hS₂ hN₁ hN₂
      (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply])
      (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply]) hna hna' hnb hnb')
    (comp_eq_smul_of_apply_tmul hN₁ hN₂ hS₁ hS₂
      (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply, neg_neg])
      (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply, neg_neg]) hna' hna ?_ ?_)
  · exact fun w ↦ by simpa only [Pi.neg_apply, LinearMap.neg_apply, map_neg, neg_neg] using hnb w
  · exact fun w ↦ by simpa only [Pi.neg_apply, LinearMap.neg_apply, map_neg, neg_neg] using hnb' w

/-- On the segment, an entry {lean}`g` that is a multiple {lean}`(r : ℂ) • f` of {lean}`f` wherever
its weight {lean}`l` is nonzero combines with {lean}`f` into a multiple of {lean}`f`:
$`(1 - \tau) k f + \tau l g = ((1 - \tau) k + \tau l r) f`. -/
private theorem smul_add_smul_apply_eq_of_ne_zero {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (τ k : ℝ) {l r : ℝ} {f g : X →ₗ[ℂ] Y}
    (hl : l ≠ 0 → g = (r : ℂ) • f) (v : X) :
    ((1 - τ : ℂ) * k) • f v + ((τ : ℂ) * l) • g v =
      (((1 - τ) * k + τ * (l * r) : ℝ) : ℂ) • f v := by
  rcases eq_or_ne l 0 with h | h
  · simp [h]
  · rw [hl h, LinearMap.smul_apply]
    push_cast
    module

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *The segment between two cut-off external products is invertible up to a scalar.* Suppose that
{lean}`q₁`, {lean}`q₂`, {lean}`q₁'` and {lean}`q₂'` vanish at the zero covector and that
$`a' a = a a' = s_1` and $`b' b = b b' = s_2` at nonzero covectors. Let
$`S = (1 - \tau) A_{\chi}(a, a', b, b') + \tau A_{\chi}'(a, a', b, b')`, with the ratios of
$`A_{\chi}` formed by {lean}`q₁`, {lean}`q₂` and those of $`A_{\chi}'` by {lean}`q₁'`, {lean}`q₂'`,
and let $`S'` be the same combination for $`(a', a, -b, -b')`. Then at every covector {lean}`ζ` of
$`M_1 \times M_2`, with components $`\xi` and $`\eta`,

$`S' S = c_1^2 s_1 + c_2^2 s_2`, $`c_i = (1 - \tau) \chi(q_i / d) + \tau \chi'(q_i' / d')`,

where $`d = q_1 + q_2` and $`d' = q_1' + q_2'`. Replacing $`(a, a', b, b')` by $`(a', a, -b, -b')`
gives the same identity in the other order. -/
theorem smul_add_smul_comp_smul_add_smul_sectionExternalProductCotangentSymbol
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁'0 : ∀ x, q₁' x 0 = 0) (hq₂'0 : ∀ y, q₂' y 0 = 0)
    {s₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {s₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (s₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (s₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (s₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (s₂ y η : ℂ) • LinearMap.id)
    (τ : ℝ) (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    ((1 - τ : ℂ) • sectionExternalProductCotangentSymbol χ q₁ q₂ a' a (-b) (-b') p ζ +
        (τ : ℂ) • sectionExternalProductCotangentSymbol χ' q₁' q₂' a' a (-b) (-b') p ζ) ∘ₗ
      ((1 - τ : ℂ) • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ +
        (τ : ℂ) • sectionExternalProductCotangentSymbol χ' q₁' q₂' a a' b b' p ζ) =
      ((((1 - τ) * χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) +
          τ * χ' (q₁' p.1 (prodCotangentFst p ζ) /
            (q₁' p.1 (prodCotangentFst p ζ) + q₂' p.2 (prodCotangentSnd p ζ)))) ^ 2 *
          s₁ p.1 (prodCotangentFst p ζ) +
        ((1 - τ) * χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) +
          τ * χ' (q₂' p.2 (prodCotangentSnd p ζ) /
            (q₁' p.1 (prodCotangentFst p ζ) + q₂' p.2 (prodCotangentSnd p ζ)))) ^ 2 *
          s₂ p.2 (prodCotangentSnd p ζ) : ℝ) : ℂ) • LinearMap.id := by
  set ξ := prodCotangentFst p ζ with hξ
  set η := prodCotangentSnd p ζ with hη
  -- The four cutoffs, which vanish at the zero covector of their factor.
  set k₁ := χ (q₁ p.1 ξ / (q₁ p.1 ξ + q₂ p.2 η)) with hk₁
  set k₂ := χ (q₂ p.2 η / (q₁ p.1 ξ + q₂ p.2 η)) with hk₂
  set l₁ := χ' (q₁' p.1 ξ / (q₁' p.1 ξ + q₂' p.2 η)) with hl₁
  set l₂ := χ' (q₂' p.2 η / (q₁' p.1 ξ + q₂' p.2 η)) with hl₂
  -- The entries of both segments are `c₁ a`, `c₁ a'`, `c₂ b`, `c₂ b'`, up to signs.
  set c₁ := (1 - τ) * k₁ + τ * (l₁ * 1) with hc₁
  set c₂ := (1 - τ) * k₂ + τ * (l₂ * 1) with hc₂
  have hc₁0 : c₁ ≠ 0 → ξ ≠ 0 := fun h h0 ↦ h (by simp [hc₁, hk₁, hl₁, h0, hq₁0, hq₁'0])
  have hc₂0 : c₂ ≠ 0 → η ≠ 0 := fun h h0 ↦ h (by simp [hc₂, hk₂, hl₂, h0, hq₂0, hq₂'0])
  obtain ⟨hS₁, hS₂⟩ := smul_add_smul_sectionExternalProductCotangentSymbol_apply_tmul χ q₁ q₂ χ'
    q₁' q₂' (c := a) (c' := a') (d := b) (d' := b') hξ.symm hη.symm hk₁.symm hk₂.symm hl₁.symm
    hl₂.symm
    (smul_add_smul_apply_eq_of_ne_zero τ k₁ (l := l₁) (r := 1)
      (f := a p.1 ξ) (g := a p.1 ξ) fun _ ↦ by simp)
    (smul_add_smul_apply_eq_of_ne_zero τ k₁ (l := l₁) (r := 1)
      (f := a' p.1 ξ) (g := a' p.1 ξ) fun _ ↦ by simp)
    (smul_add_smul_apply_eq_of_ne_zero τ k₂ (l := l₂) (r := 1)
      (f := b p.2 η) (g := b p.2 η) fun _ ↦ by simp)
    (smul_add_smul_apply_eq_of_ne_zero τ k₂ (l := l₂) (r := 1)
      (f := b' p.2 η) (g := b' p.2 η) fun _ ↦ by simp)
  obtain ⟨hN₁, hN₂⟩ := smul_add_smul_sectionExternalProductCotangentSymbol_apply_tmul χ q₁ q₂ χ'
    q₁' q₂' (a := a') (a' := a) (b := -b) (b' := -b') (c := a') (c' := a) (d := -b) (d' := -b')
    hξ.symm hη.symm hk₁.symm hk₂.symm hl₁.symm hl₂.symm
    (smul_add_smul_apply_eq_of_ne_zero τ k₁ (l := l₁) (r := 1)
      (f := a' p.1 ξ) (g := a' p.1 ξ) fun _ ↦ by simp)
    (smul_add_smul_apply_eq_of_ne_zero τ k₁ (l := l₁) (r := 1)
      (f := a p.1 ξ) (g := a p.1 ξ) fun _ ↦ by simp)
    (smul_add_smul_apply_eq_of_ne_zero τ k₂ (l := l₂) (r := 1)
      (f := (-b) p.2 η) (g := (-b) p.2 η) fun _ ↦ by simp)
    (smul_add_smul_apply_eq_of_ne_zero τ k₂ (l := l₂) (r := 1)
      (f := (-b') p.2 η) (g := (-b') p.2 η) fun _ ↦ by simp)
  refine (comp_eq_smul_of_apply_tmul hS₁ hS₂ hN₁ hN₂
    (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply])
    (fun _ ↦ by simp only [Pi.neg_apply, LinearMap.neg_apply])
    (smul_apply_apply_eq_of_ne_zero fun h ↦ ha p.1 ξ (hc₁0 h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ ha' p.1 ξ (hc₁0 h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ hb p.2 η (hc₂0 h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ hb' p.2 η (hc₂0 h))).trans ?_
  congr 1
  simp only [mul_one]
  push_cast
  ring

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *Changing the cutoff and the normalization of the cut-off external product.* Let {lean}`q₁`,
{lean}`q₂` and {lean}`q₁'`, {lean}`q₂'` vanish at the zero covector and be positive at nonzero
covectors, and let $`a' a = a a' = s_1` and $`b' b = b b' = s_2` at nonzero covectors, for functions
{lean}`s₁`, {lean}`s₂` positive there, which need not be {lean}`q₁`, {lean}`q₂`. Let $`c = r_1 a`,
$`c' = r_1 a'`, $`d = r_2 b` and $`d' = r_2 b'` at nonzero covectors, for functions {lean}`r₁`,
{lean}`r₂` positive there: for instance the normalizations of the same two symbols for other
Riemannian metrics on {lean}`M₁`, {lean}`M₂` (other covector lengths), with the bundle metrics
fixed. Then for every other conic cutoff {lean}`χ'` and every $`\tau \in [0, 1]`, the point

$`(1 - \tau) A_{\chi}(a, a', b, b') + \tau A_{\chi}'(c, c', d, d')`

of the segment between the two cut-off external products is bijective at every nonzero covector of
$`M_1 \times M_2`, where the cutoffs of $`A_{\chi}'` are read with {lean}`q₁'` and {lean}`q₂'`. No
normalization of {lean}`c`, {lean}`c'`, {lean}`d`, {lean}`d'` against {lean}`q₁'`, {lean}`q₂'` is
needed. So the index of an elliptic operator with principal symbol $`A_{\chi}` depends neither on
the cutoff {lean}`χ` nor on the functions {lean}`q₁`, {lean}`q₂` in its ratios
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index.ExternalProduct")}`TauCeti.index_sectionChartSobolevExtension_eq_of_sectionExternalProductCotangentSymbol`).
-/
theorem bijective_smul_add_smul_sectionExternalProductCotangentSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁'0 : ∀ x, q₁' x 0 = 0) (hq₂'0 : ∀ y, q₂' y 0 = 0)
    (hq₁'pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁' x ξ) (hq₂'pos : ∀ y η, η ≠ 0 → 0 < q₂' y η)
    {s₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {s₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hs₁ : ∀ x ξ, ξ ≠ 0 → 0 < s₁ x ξ) (hs₂ : ∀ y η, η ≠ 0 → 0 < s₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (s₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (s₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (s₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (s₂ y η : ℂ) • LinearMap.id)
    {c : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {c' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {d : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {d' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    {r₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {r₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hr₁ : ∀ x ξ, ξ ≠ 0 → 0 < r₁ x ξ) (hr₂ : ∀ y η, η ≠ 0 → 0 < r₂ y η)
    (hc : ∀ x ξ, ξ ≠ 0 → c x ξ = (r₁ x ξ : ℂ) • a x ξ)
    (hc' : ∀ x ξ, ξ ≠ 0 → c' x ξ = (r₁ x ξ : ℂ) • a' x ξ)
    (hd : ∀ y η, η ≠ 0 → d y η = (r₂ y η : ℂ) • b y η)
    (hd' : ∀ y η, η ≠ 0 → d' y η = (r₂ y η : ℂ) • b' y η)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Function.Bijective ((1 - τ : ℂ) • sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ +
      (τ : ℂ) • sectionExternalProductCotangentSymbol χ' q₁' q₂' c c' d d' p ζ) := by
  set ξ := prodCotangentFst p ζ with hξ
  set η := prodCotangentSnd p ζ with hη
  -- The four cutoffs, which vanish at the zero covector of their factor.
  set k₁ := χ (q₁ p.1 ξ / (q₁ p.1 ξ + q₂ p.2 η)) with hk₁
  set k₂ := χ (q₂ p.2 η / (q₁ p.1 ξ + q₂ p.2 η)) with hk₂
  set l₁ := χ' (q₁' p.1 ξ / (q₁' p.1 ξ + q₂' p.2 η)) with hl₁
  set l₂ := χ' (q₂' p.2 η / (q₁' p.1 ξ + q₂' p.2 η)) with hl₂
  have hk₁0 : ξ = 0 → k₁ = 0 := fun h ↦ by simp [hk₁, h, hq₁0]
  have hk₂0 : η = 0 → k₂ = 0 := fun h ↦ by simp [hk₂, h, hq₂0]
  have hl₁0 : ξ = 0 → l₁ = 0 := fun h ↦ by simp [hl₁, h, hq₁'0]
  have hl₂0 : η = 0 → l₂ = 0 := fun h ↦ by simp [hl₂, h, hq₂'0]
  -- The entries of the segment are `C₁ a`, `C₁ a'`, `C₂ b`, `C₂ b'`.
  set C₁ := (1 - τ) * k₁ + τ * (l₁ * r₁ p.1 ξ) with hC₁
  set C₂ := (1 - τ) * k₂ + τ * (l₂ * r₂ p.2 η) with hC₂
  have hC₁0 : ξ = 0 → C₁ = 0 := fun h ↦ by simp [hC₁, hk₁0 h, hl₁0 h]
  have hC₂0 : η = 0 → C₂ = 0 := fun h ↦ by simp [hC₂, hk₂0 h, hl₂0 h]
  have hsa := smul_add_smul_apply_eq_of_ne_zero τ k₁ (fun h ↦ hc p.1 ξ (mt hl₁0 h))
  have hsa' := smul_add_smul_apply_eq_of_ne_zero τ k₁ (fun h ↦ hc' p.1 ξ (mt hl₁0 h))
  have hsb := smul_add_smul_apply_eq_of_ne_zero τ k₂ (fun h ↦ hd p.2 η (mt hl₂0 h))
  have hsb' := smul_add_smul_apply_eq_of_ne_zero τ k₂ (fun h ↦ hd' p.2 η (mt hl₂0 h))
  refine bijective_smul_add_smul_of_apply_eq χ q₁ q₂ χ' q₁' q₂' hξ.symm hη.symm hk₁.symm hk₂.symm
    hl₁.symm hl₂.symm hsa hsa' hsb hsb'
    (smul_apply_apply_eq_of_ne_zero fun h ↦ ha p.1 ξ (mt hC₁0 h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ ha' p.1 ξ (mt hC₁0 h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ hb p.2 η (mt hC₂0 h))
    (smul_apply_apply_eq_of_ne_zero fun h ↦ hb' p.2 η (mt hC₂0 h)) ?_
  -- The scalar `C₁² s₁ + C₂² s₂` is positive: `sᵢ > 0` wherever `Cᵢ ≠ 0`, and at each end one
  -- cutoff is `1`, so one `Cᵢ` is positive.
  have hq₁ := nonneg_of_apply_zero_of_pos hq₁0 hq₁pos p.1 ξ
  have hq₂ := nonneg_of_apply_zero_of_pos hq₂0 hq₂pos p.2 η
  have hq₁' := nonneg_of_apply_zero_of_pos hq₁'0 hq₁'pos p.1 ξ
  have hq₂' := nonneg_of_apply_zero_of_pos hq₂'0 hq₂'pos p.2 η
  have hne : ξ ≠ 0 ∨ η ≠ 0 := by
    by_contra! h
    exact hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 h)
  have hsum : 0 < q₁ p.1 ξ + q₂ p.2 η := by
    rcases hne with h | h <;> [linarith [hq₁pos _ _ h]; linarith [hq₂pos _ _ h]]
  have hsum' : 0 < q₁' p.1 ξ + q₂' p.2 η := by
    rcases hne with h | h <;> [linarith [hq₁'pos _ _ h]; linarith [hq₂'pos _ _ h]]
  have hk₁n : 0 ≤ k₁ := χ.nonneg _
  have hk₂n : 0 ≤ k₂ := χ.nonneg _
  have he {l r : ℝ} (hl : 0 ≤ l) (h : l ≠ 0 → 0 < r) : 0 ≤ l * r := by
    rcases eq_or_ne l 0 with h' | h'
    · simp [h']
    · exact mul_nonneg hl (h h').le
  have he₁ := he (χ'.nonneg _) fun h ↦ hr₁ p.1 ξ (mt hl₁0 h)
  have he₂ := he (χ'.nonneg _) fun h ↦ hr₂ p.2 η (mt hl₂0 h)
  obtain ⟨hτ₀, hτ₁⟩ := hτ
  have hC : C₁ ≠ 0 ∨ C₂ ≠ 0 := by
    rcases le_total τ (1 / 2) with hτ' | hτ'
    · rcases χ.apply_div_add_eq_one_or hsum.ne' with h | h
      · refine .inl (ne_of_gt ?_)
        rw [hC₁, show k₁ = 1 from h]
        nlinarith [mul_nonneg hτ₀ he₁]
      · refine .inr (ne_of_gt ?_)
        rw [hC₂, show k₂ = 1 from h]
        nlinarith [mul_nonneg hτ₀ he₂]
    · rcases χ'.apply_div_add_eq_one_or hsum'.ne' with h | h
      · have hr := hr₁ p.1 ξ (mt hl₁0 (by rw [show l₁ = 1 from h]; exact one_ne_zero))
        refine .inl (ne_of_gt ?_)
        rw [hC₁, show l₁ = 1 from h, one_mul]
        nlinarith [mul_nonneg (sub_nonneg.2 hτ₁) hk₁n, mul_pos (by linarith : (0 : ℝ) < τ) hr]
      · have hr := hr₂ p.2 η (mt hl₂0 (by rw [show l₂ = 1 from h]; exact one_ne_zero))
        refine .inr (ne_of_gt ?_)
        rw [hC₂, show l₂ = 1 from h, one_mul]
        nlinarith [mul_nonneg (sub_nonneg.2 hτ₁) hk₂n, mul_pos (by linarith : (0 : ℝ) < τ) hr]
  have hpos := sq_mul_add_sq_mul_pos
    ((eq_or_ne ξ 0).imp hC₁0 fun h ↦ hs₁ p.1 ξ h) ((eq_or_ne η 0).imp hC₂0 fun h ↦ hs₂ p.2 η h) hC
  exact_mod_cast hpos.ne'

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *The cut-off external product of normalized factors is elliptic.* Suppose {lean}`q₁` and
{lean}`q₂` vanish at the zero covector and are positive at nonzero covectors, and that
$`a' a = a a' = q_1` and $`b' b = b b' = q_2` at nonzero covectors. Then $`A_{\chi}(a, a', b, b')`
is bijective at every nonzero covector of $`M_1 \times M_2`. -/
theorem bijective_sectionExternalProductCotangentSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id)
    {p : M₁ × M₂} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Function.Bijective (sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ) := by
  -- This is the end `τ = 0` of the segment from `A_χ` to itself.
  simpa using bijective_smul_add_smul_sectionExternalProductCotangentSymbol χ q₁ q₂ χ q₁ q₂ hq₁0
    hq₂0 hq₁pos hq₂pos hq₁0 hq₂0 hq₁pos hq₂pos hq₁pos hq₂pos ha ha' hb hb' (c := a) (c' := a')
    (d := b) (d' := b') (r₁ := 1) (r₂ := 1) (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (τ := 0) ⟨le_rfl, zero_le_one⟩ hζ

/-! ### Changing the cutoff -/

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *The cut-off external product is affine in the cutoff.* For the convex combination
$`\chi_s = (1 - s) \chi_0 + s \chi_1` of two conic cutoffs ({name}`TauCeti.ConicCutoff.lineMap`),
$`A_{\chi_s} = (1 - s) A_{\chi_0} + s A_{\chi_1}`, since each entry of $`A_{\chi}` is a cutoff value
times a map that does not depend on $`\chi`. -/
theorem sectionExternalProductCotangentSymbol_conicCutoffLineMap (χ₀ χ₁ : ConicCutoff)
    (s : unitInterval)
    (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
    (a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x)
    (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)
    (b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    sectionExternalProductCotangentSymbol (χ₀.lineMap χ₁ s) q₁ q₂ a a' b b' p ζ =
      (1 - ((s : ℝ) : ℂ)) • sectionExternalProductCotangentSymbol χ₀ q₁ q₂ a a' b b' p ζ +
        ((s : ℝ) : ℂ) • sectionExternalProductCotangentSymbol χ₁ q₁ q₂ a a' b b' p ζ := by
  refine LinearMap.ext fun w ↦ Prod.ext ?_ ?_ <;>
    simp only [sectionExternalProductCotangentSymbol_apply, LinearMap.add_apply,
      LinearMap.smul_apply, sectionConicCutoffFstCotangentSymbol_conicCutoffLineMap,
      sectionConicCutoffSndCotangentSymbol_conicCutoffLineMap, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] <;>
    module

/-! ### Invariance under products of diffeomorphisms -/

section Invariance

variable (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)

omit [∀ x, TopologicalSpace (E₀ x)] [∀ x, TopologicalSpace (E₁ x)] [∀ y, TopologicalSpace (F₀ y)]
  [∀ y, TopologicalSpace (F₁ y)] in
/-- *Invariance of the cut-off external product.* Let {lean}`h₁` and {lean}`h₂` be diffeomorphisms
of {lean}`M₁` and {lean}`M₂`, read on the fibres of each bundle $`X \in \{E_0, E_1\}` through linear
maps $`A_X(x) : X(h_1^{-1}(x)) \to X(x)` and $`B_X(x) : X(x) \to X(h_1^{-1}(x))` with
$`A_X x \circ B_X x = 1`, and likewise on {lean}`F₀`, {lean}`F₁` through $`C_Y y`, $`D_Y y` over
{lean}`h₂`. Suppose the four entries are invariant,

$`A_1 \circ a(h_1^{-1} x, \xi \circ dh_1) \circ B_0 = a(x, \xi)`,
$`A_0 \circ a'(h_1^{-1} x, \xi \circ dh_1) \circ B_1 = a'(x, \xi)`,
$`C_1 \circ b(h_2^{-1} y, \eta \circ dh_2) \circ D_0 = b(y, \eta)`,
$`C_0 \circ b'(h_2^{-1} y, \eta \circ dh_2) \circ D_1 = b'(y, \eta)`,

and that {lean}`q₁`, {lean}`q₂` are invariant under {lean}`h₁`, {lean}`h₂`. Then
$`A_{\chi}(a, a', b, b')` is invariant under $`h = (h_1, h_2)`, with the fibre maps
$`A_1 \otimes C_0 \oplus A_0 \otimes C_1` on $`E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1` and
$`B_0 \otimes D_0 \oplus B_1 \otimes D_1` on $`E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1`:
$`(A_1 \otimes C_0 \oplus A_0 \otimes C_1) \circ A_{\chi}(h^{-1} p, \zeta \circ dh) \circ (B_0 \otimes D_0 \oplus B_1 \otimes D_1) = A_{\chi}(p, \zeta)`.

For actions of groups $`G_1` on {lean}`M₁` and $`G_2` on {lean}`M₂`, combined by
{name}`Diffeomorph.prodCongrProdEuclideanHom`, this is the invariance under $`G_1 \times G_2` that
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Invariant")}`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`
asks of a principal symbol before quantizing it to an equivariant operator. -/
theorem prodMap_sectionExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean
    (A₀ : ∀ x, E₀ (h₁.symm x) →ₗ[ℂ] E₀ x) (B₀ : ∀ x, E₀ x →ₗ[ℂ] E₀ (h₁.symm x))
    (A₁ : ∀ x, E₁ (h₁.symm x) →ₗ[ℂ] E₁ x) (B₁ : ∀ x, E₁ x →ₗ[ℂ] E₁ (h₁.symm x))
    (C₀ : ∀ y, F₀ (h₂.symm y) →ₗ[ℂ] F₀ y) (D₀ : ∀ y, F₀ y →ₗ[ℂ] F₀ (h₂.symm y))
    (C₁ : ∀ y, F₁ (h₂.symm y) →ₗ[ℂ] F₁ y) (D₁ : ∀ y, F₁ y →ₗ[ℂ] F₁ (h₂.symm y))
    (hAB₀ : ∀ x u, A₀ x (B₀ x u) = u) (hAB₁ : ∀ x u, A₁ x (B₁ x u) = u)
    (hCD₀ : ∀ y w, C₀ y (D₀ y w) = w) (hCD₁ : ∀ y w, C₁ y (D₁ y w) = w)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₁ x (a (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B₀ x u)) = a x ξ u)
    (ha' : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₀ x (a' (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B₁ x u)) = a' x ξ u)
    (hb : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₁ y (b (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D₀ y w)) = b y η w)
    (hb' : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₀ y (b' (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D₁ y w)) = b' y η w)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    LinearMap.prodMap
        (TensorProduct.map (A₁ p.1) (C₀ p.2) :
          ExternalTensor ℂ E₁ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₁ F₀ p)
        (TensorProduct.map (A₀ p.1) (C₁ p.2) :
          ExternalTensor ℂ E₀ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₀ F₁ p)
        (sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b'
          ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (LinearMap.prodMap
            (TensorProduct.map (B₀ p.1) (D₀ p.2) : ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ]
              ExternalTensor ℂ E₀ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p))
            (TensorProduct.map (B₁ p.1) (D₁ p.2) : ExternalTensor ℂ E₁ F₁ p →ₗ[ℂ]
              ExternalTensor ℂ E₁ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p)) w)) =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' p ζ w := by
  obtain ⟨w₀, w₁⟩ := w
  simp only [sectionExternalProductCotangentSymbol_apply, LinearMap.prodMap_apply, map_sub,
    map_add]
  -- Each entry is invariant on its own. The fibres of `E ⊠ F` at `h⁻¹ p` are those of `E` and `F`
  -- at `h₁⁻¹ p.1` and `h₂⁻¹ p.2` only up to unfolding, so the entries are combined by `exact`
  -- rather than rewritten.
  exact congrArg₂ Prod.mk
    (congrArg₂ (· - ·)
      (map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₁ B₀ C₀
        D₀ hCD₀ a ha hq₁ hq₂ p ζ w₀)
      (map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₁ B₁ C₀
        D₁ hAB₁ b' hb' hq₁ hq₂ p ζ w₁))
    (congrArg₂ (· + ·)
      (map_sectionConicCutoffSndCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₀ B₀ C₁
        D₀ hAB₀ b hb hq₁ hq₂ p ζ w₀)
      (map_sectionConicCutoffFstCotangentSymbol_map_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₀ B₁ C₁
        D₁ hCD₁ a' ha' hq₁ hq₂ p ζ w₁))

end Invariance

section Symbol

variable [T2Space M₁] [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  [∀ x, Module ℝ (E₀ x)] [VectorBundle ℝ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ x, Module ℝ (E₁ x)] [VectorBundle ℝ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ y, Module ℝ (F₀ y)] [VectorBundle ℝ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ y, Module ℝ (F₁ y)] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]

/-- *The cut-off external product is a symbol.* Let {lean}`q₁` and {lean}`q₂` be smooth positively
homogeneous functions of a common degree $`k > 0` on the cotangent bundles of {lean}`M₁` and
{lean}`M₂`, positive at nonzero covectors. If {lean}`a`, {lean}`a'`, {lean}`b` and {lean}`b'` are
smooth homogeneous symbols of degree {lean}`m`, then their cut-off external product $`A_{\chi}` is a
smooth homogeneous symbol of degree {lean}`m` from $`E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1` to
$`E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1` on $`M_1 \times M_2`. -/
theorem sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols {k m : ℝ}
    (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (ha' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  exact prod_coprod_mem_sectionHomogeneousCotangentSymbols
    (sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂
      hq₁pos hq₂pos ha)
    (neg_mem (sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂
      hk hq₁ hq₂ hq₁pos hq₂pos hb'))
    (sectionConicCutoffSndCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
      hq₂ hq₁pos hq₂pos hb)
    (sectionConicCutoffFstCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂
      hq₁pos hq₂pos ha')

/-- *Quantization of the cut-off external product.* On compact {lean}`M₁` and {lean}`M₂`, let
{lean}`q₁`, {lean}`q₂` be smooth positively homogeneous functions of a common degree $`k > 0`,
positive at nonzero covectors, and let {lean}`a`, {lean}`a'`, {lean}`b`, {lean}`b'` be smooth
homogeneous symbols of degree {lean}`m` with $`a' a = a a' = q_1` and $`b' b = b b' = q_2` at
nonzero covectors. Then there is an elliptic classical pseudodifferential operator of order
{lean}`m` from $`\Gamma(E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1)` to
$`\Gamma(E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1)` over $`M_1 \times M_2` whose principal symbol
is the cut-off external product $`A_{\chi}(a, a', b, b')`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol
    [CompactSpace M₁] [CompactSpace M₂] {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {a' : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₁ x →ₗ[ℂ] E₀ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {b' : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₁ y →ₗ[ℂ] F₀ y}
    (hsa : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hsa' : a' ∈ sectionHomogeneousCotangentSymbols n₁ V₁ E₁ V₀ E₀ m)
    (hsb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hsb' : b' ∈ sectionHomogeneousCotangentSymbols n₂ W₁ F₁ W₀ F₀ m)
    (ha : ∀ x ξ, ξ ≠ 0 → a' x ξ ∘ₗ a x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (ha' : ∀ x ξ, ξ ≠ 0 → a x ξ ∘ₗ a' x ξ = (q₁ x ξ : ℂ) • LinearMap.id)
    (hb : ∀ y η, η ≠ 0 → b' y η ∘ₗ b y η = (q₂ y η : ℂ) • LinearMap.id)
    (hb' : ∀ y η, η ≠ 0 → b y η ∘ₗ b' y η = (q₂ y η : ℂ) • LinearMap.id) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
    ∃ P ∈ sectionClassicalPseudodifferentialOperators (n := n₁ + n₂)
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m,
      sectionClassicalPrincipalSymbol m P =
          sectionExternalProductCotangentSymbol χ q₁ q₂ a a' b b' ∧
        IsSectionClassicalElliptic m P := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  have hq₁0 : ∀ x, q₁ x 0 = 0 := fun x ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x)
  have hq₂0 : ∀ y, q₂ y 0 = 0 := fun y ↦
    Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y)
  obtain ⟨P, hP, hPs⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁
        hq₂ hq₁pos hq₂pos hsa hsa' hsb hsb') isCompact_univ fun p hp ↦ absurd (mem_univ p) hp
  refine ⟨P, hP, hPs, isSectionClassicalElliptic_iff.2 fun p ↦
    isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_⟩
  rw [hPs]
  exact bijective_sectionExternalProductCotangentSymbol χ q₁ q₂ hq₁0 hq₂0 hq₁pos hq₂pos ha ha' hb
    hb' hζ

end Symbol

end Module

section Hermitian

/-! ### The cut-off external product of symbols between Hermitian bundles

For Hermitian bundles, the entries $`a'` and $`b'` of $`A_{\chi}` are the fibrewise adjoints of $`a`
and $`b`, and the block is invertible at nonzero covectors as soon as $`a` and $`b` are. -/

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℂ V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℂ V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [FiberBundle W₀ F₀] [VectorBundle ℂ W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)
  (a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x)
  (b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y)

/-- On the cone $`0 \le q_2(y, \eta) \le q_1(x, \xi)` with $`q_1(x, \xi) > 0`, the first cutoff is
$`1`, and the cut-off external product $`A_{\chi}(a, a^\dagger, b, b^\dagger)` is the block of
$`a(x, \xi)` and $`c_2 b(y, \eta)`. -/
theorem sectionExternalProductCotangentSymbol_adjoint_of_le {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} [FiniteDimensional ℂ (E₀ p.1)]
    [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)] [FiniteDimensional ℂ (F₁ p.2)]
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ =
      (((a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint ((χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        ((((χ (q₂ p.2 (prodCotangentSnd p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint (a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  simp only [sectionExternalProductCotangentSymbol,
    sectionConicCutoffFstCotangentSymbol_of_le χ q₁ q₂ _ hpos hnonneg hle,
    sectionConicCutoffSndCotangentSymbol_def, sectionSymbolAdjoint_eq, map_smulₛₗ,
    Complex.conj_ofReal, LinearMap.lTensor_smul]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E F p` or
  -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
  rfl

/-- On the cone $`0 \le q_1(x, \xi) \le q_2(y, \eta)` with $`q_2(y, \eta) > 0`, the second cutoff is
$`1`, and the cut-off external product $`A_{\chi}(a, a^\dagger, b, b^\dagger)` is the block of
$`c_1 a(x, \xi)` and $`b(y, \eta)`. -/
theorem sectionExternalProductCotangentSymbol_adjoint_of_ge {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} [FiniteDimensional ℂ (E₀ p.1)]
    [FiniteDimensional ℂ (E₁ p.1)] [FiniteDimensional ℂ (F₀ p.2)] [FiniteDimensional ℂ (F₁ p.2)]
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ =
      ((((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              a p.1 (prodCotangentFst p ζ)).rTensor (F₀ p.2)).coprod
          (-(LinearMap.adjoint (b p.2 (prodCotangentSnd p ζ))).lTensor (E₁ p.1))).prod
        (((b p.2 (prodCotangentSnd p ζ)).lTensor (E₀ p.1)).coprod
          ((LinearMap.adjoint ((χ (q₁ p.1 (prodCotangentFst p ζ) /
            (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) •
              a p.1 (prodCotangentFst p ζ))).rTensor (F₁ p.2))) := by
  simp only [sectionExternalProductCotangentSymbol,
    sectionConicCutoffSndCotangentSymbol_of_le χ q₁ q₂ _ hpos hnonneg hle,
    sectionConicCutoffFstCotangentSymbol_def, sectionSymbolAdjoint_eq, map_smulₛₗ,
    Complex.conj_ofReal, LinearMap.rTensor_smul]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E F p` or
  -- `E p.1 ⊗[ℂ] F p.2`, which `rfl` unfolds.
  rfl

/-- *The cut-off external product of elliptic symbols between Hermitian bundles is elliptic.* Let
{lean}`q₁` and {lean}`q₂` vanish at the zero covector and be positive at nonzero covectors. If
$`a(x, \xi)` and $`b(y, \eta)` are bijective at nonzero covectors, then so is
$`A_{\chi}(a, a^\dagger, b, b^\dagger)` at every nonzero covector of $`M_1 \times M_2`: one of the
two cutoffs is $`1` there, and an external product block with an invertible factor is invertible. -/
theorem bijective_sectionExternalProductCotangentSymbol_adjoint
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η) (ha : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ))
    (hb : ∀ y η, η ≠ 0 → Bijective (b y η)) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    Bijective (sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
      (sectionSymbolAdjoint W₀ W₁ b) p ζ) := by
  have := VectorBundle.finiteDimensional ℂ V₀ E₀ p.1
  have := VectorBundle.finiteDimensional ℂ V₁ E₁ p.1
  have := VectorBundle.finiteDimensional ℂ W₀ F₀ p.2
  have := VectorBundle.finiteDimensional ℂ W₁ F₁ p.2
  have hq₁nonneg := nonneg_of_apply_zero_of_pos hq₁0 hq₁pos p.1 (prodCotangentFst p ζ)
  have hq₂nonneg := nonneg_of_apply_zero_of_pos hq₂0 hq₂pos p.2 (prodCotangentSnd p ζ)
  -- One of the components of `ζ` is nonzero, and the larger of `q₁` and `q₂` is positive.
  have hne : prodCotangentFst p ζ ≠ 0 ∨ prodCotangentSnd p ζ ≠ 0 := by
    by_contra! h
    exact hζ (prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff.1 h)
  rcases le_total (q₂ p.2 (prodCotangentSnd p ζ)) (q₁ p.1 (prodCotangentFst p ζ)) with hle | hle
  · have hξ : prodCotangentFst p ζ ≠ 0 := fun h ↦ by
      have hη := hq₂pos _ _ (hne.resolve_left (not_not.2 h))
      rw [h, hq₁0] at hle
      linarith
    rw [sectionExternalProductCotangentSymbol_adjoint_of_le χ q₁ q₂ a b
      (hq₁pos _ _ hξ) hq₂nonneg hle]
    exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_left (ha _ _ hξ) _
  · have hη : prodCotangentSnd p ζ ≠ 0 := fun h ↦ by
      have hξ := hq₁pos _ _ (hne.resolve_right (not_not.2 h))
      rw [h, hq₂0] at hle
      linarith
    rw [sectionExternalProductCotangentSymbol_adjoint_of_ge χ q₁ q₂ a b
      (hq₂pos _ _ hη) hq₁nonneg hle]
    exact LinearMap.bijective_prod_coprod_rTensor_lTensor_of_right _ (hb _ _ hη)

/-- *Invariance of the cut-off external product between Hermitian bundles.* Let {lean}`h₁`,
{lean}`h₂` and the fibre maps $`A_X`, $`B_X`, $`C_Y`, $`D_Y` be as in
{name}`TauCeti.prodMap_sectionExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean`, with
moreover $`A_X(x) = (B_X(x))^\dagger` and $`C_Y(y) = (D_Y(y))^\dagger`, as for an action by
fibrewise unitary maps. If {lean}`a` and {lean}`b` are invariant,
$`A_1 \circ a(h_1^{-1} x, \xi \circ dh_1) \circ B_0 = a(x, \xi)` and
$`C_1 \circ b(h_2^{-1} y, \eta \circ dh_2) \circ D_0 = b(y, \eta)`, and {lean}`q₁`, {lean}`q₂` are
invariant under {lean}`h₁`, {lean}`h₂`, then so are the fibrewise adjoints $`a^\dagger`,
$`b^\dagger` ({name}`TauCeti.apply_sectionSymbolAdjoint_apply`), and
$`A_{\chi}(a, a^\dagger, b, b^\dagger)` is invariant under $`h = (h_1, h_2)`:
$`(A_1 \otimes C_0 \oplus A_0 \otimes C_1) \circ A_{\chi}(h^{-1} p, \zeta \circ dh) \circ (B_0 \otimes D_0 \oplus B_1 \otimes D_1) = A_{\chi}(p, \zeta)`.
-/
theorem prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean
    (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)
    (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)
    (A₀ : ∀ x, E₀ (h₁.symm x) →ₗ[ℂ] E₀ x) (B₀ : ∀ x, E₀ x →ₗ[ℂ] E₀ (h₁.symm x))
    (A₁ : ∀ x, E₁ (h₁.symm x) →ₗ[ℂ] E₁ x) (B₁ : ∀ x, E₁ x →ₗ[ℂ] E₁ (h₁.symm x))
    (C₀ : ∀ y, F₀ (h₂.symm y) →ₗ[ℂ] F₀ y) (D₀ : ∀ y, F₀ y →ₗ[ℂ] F₀ (h₂.symm y))
    (C₁ : ∀ y, F₁ (h₂.symm y) →ₗ[ℂ] F₁ y) (D₁ : ∀ y, F₁ y →ₗ[ℂ] F₁ (h₂.symm y))
    (hAB₀ : ∀ x u, A₀ x (B₀ x u) = u) (hAB₁ : ∀ x u, A₁ x (B₁ x u) = u)
    (hCD₀ : ∀ y w, C₀ y (D₀ y w) = w) (hCD₁ : ∀ y w, C₁ y (D₁ y w) = w)
    (hA₀ : ∀ x u v, inner ℂ (A₀ x u) v = inner ℂ u (B₀ x v))
    (hA₁ : ∀ x u v, inner ℂ (A₁ x u) v = inner ℂ u (B₁ x v))
    (hC₀ : ∀ y u v, inner ℂ (C₀ y u) v = inner ℂ u (D₀ y v))
    (hC₁ : ∀ y u v, inner ℂ (C₁ y u) v = inner ℂ u (D₁ y v))
    (ha : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
      A₁ x (a (h₁.symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x)))
        (B₀ x u)) = a x ξ u)
    (hb : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
      C₁ y (b (h₂.symm y)
        (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y)))
        (D₀ y w)) = b y η w)
    (hq₁ : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ (h₁.symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ (h₁.symm x))) =
        q₁ x ξ)
    (hq₂ : ∀ y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ (h₂.symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ (h₂.symm y))) =
        q₂ y η)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    LinearMap.prodMap
        (TensorProduct.map (A₁ p.1) (C₀ p.2) :
          ExternalTensor ℂ E₁ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₁ F₀ p)
        (TensorProduct.map (A₀ p.1) (C₁ p.2) :
          ExternalTensor ℂ E₀ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p) →ₗ[ℂ]
            ExternalTensor ℂ E₀ F₁ p)
        (sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) ((h₁.prodCongrProdEuclidean h₂).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            (h₁.prodCongrProdEuclidean h₂) ((h₁.prodCongrProdEuclidean h₂).symm p)))
          (LinearMap.prodMap
            (TensorProduct.map (B₀ p.1) (D₀ p.2) : ExternalTensor ℂ E₀ F₀ p →ₗ[ℂ]
              ExternalTensor ℂ E₀ F₀ ((h₁.prodCongrProdEuclidean h₂).symm p))
            (TensorProduct.map (B₁ p.1) (D₁ p.2) : ExternalTensor ℂ E₁ F₁ p →ₗ[ℂ]
              ExternalTensor ℂ E₁ F₁ ((h₁.prodCongrProdEuclidean h₂).symm p)) w)) =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ w :=
  -- The adjoints are transported by `A₀ = B₀†` and `B₁ = A₁†`, respectively `C₀ = D₀†` and
  -- `D₁ = C₁†`; the second relation is the first one for `A₁`, `C₁` read through `conj`.
  prodMap_sectionExternalProductCotangentSymbol_prodMap_prodCongrProdEuclidean χ q₁ q₂ h₁ h₂ A₀ B₀
    A₁ B₁ C₀ D₀ C₁ D₁ hAB₀ hAB₁ hCD₀ hCD₁ ha
    (fun x _ u ↦ apply_sectionSymbolAdjoint_apply _ _ _ _ (hA₀ x)
      (fun w z ↦ by rw [← inner_conj_symm, ← hA₁, inner_conj_symm]) (ha x _) u)
    hb
    (fun y _ w ↦ apply_sectionSymbolAdjoint_apply _ _ _ _ (hC₀ y)
      (fun w z ↦ by rw [← inner_conj_symm, ← hC₁, inner_conj_symm]) (hb y _) w)
    hq₁ hq₂ p ζ w

section Smooth

variable [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [T2Space M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]
  [VectorBundle ℝ V₀ E₀] [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [VectorBundle ℝ W₁ F₁] [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]

/-- *The cut-off external product between Hermitian bundles is a smooth homogeneous symbol.* Let
{lean}`q₁` and {lean}`q₂` be smooth positively homogeneous functions of a common degree $`k > 0` on
the cotangent bundles of {lean}`M₁` and {lean}`M₂`, positive at nonzero covectors, and let the
Hermitian structures of {lean}`E₀`, {lean}`E₁`, {lean}`F₀`, {lean}`F₁` be smooth. If {lean}`a` and
{lean}`b` are smooth homogeneous symbols of a common degree {lean}`m`, then
$`A_{\chi}(a, a^\dagger, b, b^\dagger)` is a smooth homogeneous symbol of degree {lean}`m` from
$`E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1` to $`E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1` on
$`M_1 \times M_2`. -/
theorem sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols
    {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m :=
  sectionExternalProductCotangentSymbol_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂ hk hq₁ hq₂
    hq₁pos hq₂pos ha (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols ha hE₀ hE₁) hb
    (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hb hF₀ hF₁)

/-- *Quantizing the cut-off external product between Hermitian bundles.* Let {lean}`M₁` and
{lean}`M₂` be compact, and let the data be as in
{name}`TauCeti.sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols`.
If moreover $`a(x, \xi)` and $`b(y, \eta)` are bijective at nonzero covectors, as the principal
symbols of elliptic operators are, then there is an elliptic classical pseudodifferential operator
of order {lean}`m` from $`\Gamma(E_0 \boxtimes F_0 \oplus E_1 \boxtimes F_1)` to
$`\Gamma(E_1 \boxtimes F_0 \oplus E_0 \boxtimes F_1)` on $`M_1 \times M_2` whose principal symbol is
the cut-off external product $`A_{\chi}(a, a^\dagger, b, b^\dagger)`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_adjoint
    [CompactSpace M₁] [CompactSpace M₂] {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (ha' : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ)) (hb' : ∀ y η, η ≠ 0 → Bijective (b y η))
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁) :
    letI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
    ∃ P ∈ sectionClassicalPseudodifferentialOperators
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁) m,
      sectionClassicalPrincipalSymbol m P =
          sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
            (sectionSymbolAdjoint W₀ W₁ b) ∧
        IsSectionClassicalElliptic m P := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨P, hP, hPs⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols
        χ q₁ q₂ a b hk hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁) isCompact_univ
      fun p hp ↦ absurd (mem_univ p) hp
  refine ⟨P, hP, hPs, isSectionClassicalElliptic_iff.2 fun p ↦
    isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_⟩
  rw [hPs]
  exact bijective_sectionExternalProductCotangentSymbol_adjoint χ q₁ q₂ a b
    (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
    (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
    hq₁pos hq₂pos ha' hb' hζ

end Smooth

end Hermitian

end TauCeti
