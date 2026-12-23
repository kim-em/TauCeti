/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Folded
public import TauCeti.LinearAlgebra.Pi.Decomposition
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Exact.Pi
import TauCeti.LinearAlgebra.Pi.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of an elliptic complex of any length

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density, and consider a finite complex of classical pseudodifferential operators of
a common order $`m > 0` between smooth complex vector bundles with Hermitian metrics. Write its
terms of even degree as $`X_k` and those of odd degree as $`Y_k`, for $`k` in a finite index set
$`\iota`, so that the complex reads

$`\Gamma(X_0) --a_0-\to \Gamma(Y_0) --b_0-\to \Gamma(X_1) --a_1-\to \Gamma(Y_1) --b_1-\to \cdots`.

Here $`a_k : \Gamma(X_k) \to \Gamma(Y_k)` and $`b_k : \Gamma(Y_k) \to \Gamma(X_{\tau k})`, for a
permutation $`\tau` of $`\iota` giving the next even term. A complex
$`E_0 \to E_1 \to \cdots \to E_{2N+1}` is the case {forward_lean}`ι = Fin (N + 1)`, $`X_k = E_{2k}`,
$`Y_k = E_{2k+1}`, $`\tau = \operatorname{finRotate}(N + 1)`, with $`b_N = 0`; a complex with an odd
number of terms is padded by the zero bundle. The complex relations are $`b_k \circ a_k = 0` and
$`a_{\tau k} \circ b_k = 0`, and its smooth cohomology is
$`\ker a_{\tau k} / \operatorname{range} b_k` at $`X_{\tau k}` and
$`\ker b_k / \operatorname{range} a_k` at $`Y_k`.

Atiyah and Singer (I, §7) fold the complex into an operator from the sum of the even terms to the
sum of the odd terms. Here these sums are bundles $`E` and $`F` with smooth Hermitian metrics,
decomposed orthogonally into the $`X_k` and the $`Y_k`: there are operators of order $`0`,
$`J_k : \Gamma(X_k) \to \Gamma(E)` with formal adjoints $`p_k`, and
$`J'_k : \Gamma(Y_k) \to \Gamma(F)` with formal adjoints $`p'_k`, such that $`p_k J_k = id`,
$`p_k J_l = 0` for $`k \ne l` and $`\sum_k J_k p_k = \operatorname{id}`
({name}`LinearMap.IsPiDecomposition`), and likewise for the $`J'_k`. The model is
$`\Omega^{\mathrm{even}} = \bigoplus_k \Omega^{2k}`. The *folded operator* is

$`D = \sum_k J'_k a_k p_k + \sum_k J'_k b_k' p_{\tau k} : \Gamma(E) \to \Gamma(F)`,

that is $`d + d^*` from the even to the odd terms, where $`a_k'`, $`b_k'` are formal adjoints of
$`a_k`, $`b_k` for $`\mu` and the metrics. This file proves:

* $`D` is elliptic exactly when the symbol sequence of the complex is exact at every term and every
  nonzero covector
  ({forward}`TauCeti.isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff`);
* when $`D` is elliptic, for every real $`s` the index of $`D : H^s(M; E) \to H^{s - m}(M; F)` is
  the Euler characteristic

  $`\sum_k \dim(\ker a_{\tau k} / \operatorname{range} b_k) - \sum_k \dim(\ker b_k / \operatorname{range} a_k)`

  of the complex
  ({forward (full := TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp)}`index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`).

## The argument

The operators $`P = \sum_k J'_k a_k p_k : \Gamma(E) \to \Gamma(F)` and
$`Q = \sum_k J_{\tau k} b_k p'_k : \Gamma(F) \to \Gamma(E)` form a two-periodic complex, with formal
adjoints $`P' = \sum_k J_k a_k' p'_k` and $`Q' = \sum_k J'_k b_k' p_{\tau k}`, and $`D = P + Q'`. So
the index theorem for two-periodic complexes
({name (full := TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient)}`index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`) and its ellipticity criterion
({name}`TauCeti.isSectionClassicalElliptic_add_iff_exact`) apply. Through the identifications
$`\Gamma(E) \simeq \Pi k, \Gamma(X_k)` and $`\Gamma(F) \simeq \Pi k, \Gamma(Y_k)` given by the
decompositions ({name}`LinearEquiv.ofPiDecomposition`), $`P` and $`Q` are the componentwise maps of
the $`a_k` and of the $`b_k`, so the cohomology of the folded complex splits into that of the
original complex ({name}`LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range`). On the
fibres the principal symbols of the $`J_k` and $`p_k` decompose $`E_x` and $`F_x` in the same way,
and the symbol sequences of the folded complex are exact exactly when those of the original complex
are ({name}`LinearEquiv.symm_comp_comp_exact_iff_exact`, {name}`LinearMap.exact_piMap_iff`). The
order, principal symbol and formal adjoint of the operators $`\sum_k L_k T_k R_k` assembled from
blocks are computed by
{name}`TauCeti.sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators`,
{name}`TauCeti.sectionClassicalPrincipalSymbol_sum_comp_comp` and
{name}`ContMDiffSection.integral_inner_sum_comp_comp`, and the decomposition of the fibres by
{name}`LinearMap.IsPiDecomposition.sectionClassicalPrincipalSymbol`.

## Main results

* {forward}`TauCeti.isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff`: the folded
  operator is elliptic exactly when the complex is.
* {forward (full := TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp)}`index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: its index is the Euler characteristic
  of the complex.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the Euler characteristic as the index of the folded
  operator).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} [Fintype ι]
  {VX : ι → Type*} [∀ k, NormedAddCommGroup (VX k)] [∀ k, NormedSpace ℂ (VX k)]
  [∀ k, FiniteDimensional ℂ (VX k)] {X : ι → M → Type*}
  [∀ k, TopologicalSpace (TotalSpace (VX k) (X k))] [∀ k x, NormedAddCommGroup (X k x)]
  [∀ k x, InnerProductSpace ℂ (X k x)] [∀ k, FiberBundle (VX k) (X k)]
  [∀ k, VectorBundle ℝ (VX k) (X k)] [∀ k, VectorBundle ℂ (VX k) (X k)]
  [∀ k, ContMDiffVectorBundle ∞ (VX k) (X k) 𝓘(ℝ, CoordinateSpace n)]
  {VY : ι → Type*} [∀ k, NormedAddCommGroup (VY k)] [∀ k, NormedSpace ℂ (VY k)]
  [∀ k, FiniteDimensional ℂ (VY k)] {Y : ι → M → Type*}
  [∀ k, TopologicalSpace (TotalSpace (VY k) (Y k))] [∀ k x, NormedAddCommGroup (Y k x)]
  [∀ k x, InnerProductSpace ℂ (Y k x)] [∀ k, FiberBundle (VY k) (Y k)]
  [∀ k, VectorBundle ℝ (VY k) (Y k)] [∀ k, VectorBundle ℂ (VY k) (Y k)]
  [∀ k, ContMDiffVectorBundle ∞ (VY k) (Y k) 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-! ### The folded operator -/

variable [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] {τ : Equiv.Perm ι}
  {a : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}
  {a' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}
  {b : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX (τ k), X (τ k)⟯}
  {b' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX (τ k), X (τ k)⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}
  {J : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {p : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VX k, X k⟯}
  {J' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {p' : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); VY k, Y k⟯}

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The folded complex: $`P = \sum_k J'_k a_k p_k` and $`Q = \sum_k J_{\tau k} b_k p'_k` are
operators of order {lean}`m` with formal adjoints $`\sum_k J_k a_k' p'_k` and
$`\sum_k J'_k b_k' p_{\tau k}`, and they form a two-periodic complex, $`Q \circ P = 0` and
$`P \circ Q = 0`. -/
private theorem folded_complex
    (ha : ∀ k, a k ∈ sectionClassicalPseudodifferentialOperators m)
    (hb : ∀ k, b k ∈ sectionClassicalPseudodifferentialOperators m)
    (haa' : ∀ k u v, ∫ x, ⟪a k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, a' k v x⟫_ℂ ∂μ)
    (hbb' : ∀ k u v, ∫ x, ⟪b k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, b' k v x⟫_ℂ ∂μ)
    (hba : ∀ k, b k ∘ₗ a k = 0) (hab : ∀ k, a (τ k) ∘ₗ b k = 0)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp : ∀ k u v, ∫ x, ⟪J k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p k v x⟫_ℂ ∂μ)
    (hd : LinearMap.IsPiDecomposition J p)
    (hJ' : ∀ k, J' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp' : ∀ k, p' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp' : ∀ k u v, ∫ x, ⟪J' k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p' k v x⟫_ℂ ∂μ)
    (hd' : LinearMap.IsPiDecomposition J' p') :
    ∑ k, J' k ∘ₗ a k ∘ₗ p k ∈ sectionClassicalPseudodifferentialOperators m ∧
      ∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k ∈ sectionClassicalPseudodifferentialOperators m ∧
      (∀ u v, ∫ x, ⟪(∑ k, J' k ∘ₗ a k ∘ₗ p k) u x, v x⟫_ℂ ∂μ =
        ∫ x, ⟪u x, (∑ k, J k ∘ₗ a' k ∘ₗ p' k) v x⟫_ℂ ∂μ) ∧
      (∀ u v, ∫ x, ⟪(∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k) u x, v x⟫_ℂ ∂μ =
        ∫ x, ⟪u x, (∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k)) v x⟫_ℂ ∂μ) ∧
      (∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k) ∘ₗ (∑ k, J' k ∘ₗ a k ∘ₗ p k) = 0 ∧
      (∑ k, J' k ∘ₗ a k ∘ₗ p k) ∘ₗ (∑ k, J (τ k) ∘ₗ b k ∘ₗ p' k) = 0 := by
  -- Through the decompositions, `P` and `Q` are the componentwise maps of the `aₖ` and the `bₖ`.
  have hPe := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hd) (h' := hd') a
  have hPτ := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition_comp_equiv (h := hd) (h' := hd')
    τ a
  have hQe := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hd')
    (h' := hd.comp_equiv τ) b
  refine ⟨sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators hJ' ha hp,
    sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators (fun k ↦ hJ (τ k)) hb hp',
    ContMDiffSection.integral_inner_sum_comp_comp hJp' haa' fun k ↦
      ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq (hJp k),
    ContMDiffSection.integral_inner_sum_comp_comp (fun k ↦ hJp (τ k)) hbb' fun k ↦
      ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq (hJp' k), ?_, ?_⟩
  · rw [← hPe, ← hQe, LinearEquiv.symm_comp_piMap_comp_comp_symm_comp_piMap_comp,
      show (fun k ↦ b k ∘ₗ a k) = 0 from funext hba]
    ext u : 1
    simp
  · rw [← hPτ, ← hQe, LinearEquiv.symm_comp_piMap_comp_comp_symm_comp_piMap_comp,
      show (fun k ↦ a (τ k) ∘ₗ b k) = 0 from funext hab]
    ext u : 1
    simp

/-- *The folded operator is elliptic exactly when the complex is.* On a compact manifold, let
$`a_k : \Gamma(X_k) \to \Gamma(Y_k)` and $`b_k : \Gamma(Y_k) \to \Gamma(X_{\tau k})` be classical
pseudodifferential operators of order {lean}`m` forming a complex, $`b_k \circ a_k = 0` and
$`a_{\tau k} \circ b_k = 0`, with formal adjoints $`a_k'`, $`b_k'` for a measure with a smooth
positive density and the Hermitian metrics. Let {lean}`E` and {lean}`F` be bundles with smooth
Hermitian metrics decomposed into the $`X_k` and into the $`Y_k` by operators $`J_k`, $`J'_k` of
order $`0` with formal adjoints $`p_k`, $`p'_k`. The folded operator
$`\sum_k J'_k a_k p_k + \sum_k J'_k b_k' p_{\tau k}` from $`\Gamma(E)` to $`\Gamma(F)` is elliptic
of order {lean}`m` exactly when, at every nonzero covector $`\xi \in T^*_x M`, the symbol sequences
$`Y_k x --\sigma(b_k)-\to X_{\tau k} x --\sigma(a_{\tau k})-\to Y_{\tau k} x` and
$`X_k x --\sigma(a_k)-\to Y_k x --\sigma(b_k)-\to X_{\tau k} x` are exact for every $`k`. -/
theorem isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (ha : ∀ k, a k ∈ sectionClassicalPseudodifferentialOperators m)
    (hb : ∀ k, b k ∈ sectionClassicalPseudodifferentialOperators m)
    (haa' : ∀ k u v, ∫ x, ⟪a k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, a' k v x⟫_ℂ ∂μ)
    (hbb' : ∀ k u v, ∫ x, ⟪b k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, b' k v x⟫_ℂ ∂μ)
    (hba : ∀ k, b k ∘ₗ a k = 0) (hab : ∀ k, a (τ k) ∘ₗ b k = 0)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp : ∀ k u v, ∫ x, ⟪J k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p k v x⟫_ℂ ∂μ)
    (hd : LinearMap.IsPiDecomposition J p)
    (hJ' : ∀ k, J' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp' : ∀ k, p' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp' : ∀ k u v, ∫ x, ⟪J' k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p' k v x⟫_ℂ ∂μ)
    (hd' : LinearMap.IsPiDecomposition J' p') :
    IsSectionClassicalElliptic m
        (∑ k, J' k ∘ₗ a k ∘ₗ p k + ∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k)) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ k,
        Function.Exact (sectionClassicalPrincipalSymbol m (b k) x ξ)
            (sectionClassicalPrincipalSymbol m (a (τ k)) x ξ) ∧
          Function.Exact (sectionClassicalPrincipalSymbol m (a k) x ξ)
            (sectionClassicalPrincipalSymbol m (b k) x ξ) := by
  obtain ⟨hP, hQ, hPP', hQQ', hQP, hPQ⟩ := folded_complex ha hb haa' hbb' hba hab hJ hp hJp hd
    hJ' hp' hJp' hd'
  rw [isSectionClassicalElliptic_add_iff_exact hμ hE hF hP hQ hPP' hQQ' hQP hPQ]
  refine forall_congr' fun x ↦ forall_congr' fun ξ ↦ forall_congr' fun hξ ↦ ?_
  -- The principal symbols of the `Jₖ`, `pₖ` and of the `J'ₖ`, `p'ₖ` decompose the fibres.
  have hσd := hd.sectionClassicalPrincipalSymbol hJ hp hξ
  have hσd' := hd'.sectionClassicalPrincipalSymbol hJ' hp' hξ
  rw [sectionClassicalPrincipalSymbol_sum_comp_comp hJ' ha hp,
    sectionClassicalPrincipalSymbol_sum_comp_comp (fun k ↦ hJ (τ k)) hb hp', forall_and]
  -- Through the decompositions of the fibres, the symbols are componentwise.
  have hσP := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hσd) (h' := hσd')
    fun k ↦ sectionClassicalPrincipalSymbol m (a k) x ξ
  have hσPτ := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition_comp_equiv (h := hσd)
    (h' := hσd') τ fun k ↦ sectionClassicalPrincipalSymbol m (a k) x ξ
  have hσQ := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hσd')
    (h' := hσd.comp_equiv τ) fun k ↦ sectionClassicalPrincipalSymbol m (b k) x ξ
  refine and_congr ?_ ?_
  · rw [← hσQ, ← hσPτ, LinearEquiv.symm_comp_comp_exact_iff_exact, LinearMap.exact_piMap_iff]
  · rw [← hσP, ← hσQ, LinearEquiv.symm_comp_comp_exact_iff_exact, LinearMap.exact_piMap_iff]

variable {ιE κE : Type*} [Fintype ιE] [Fintype κE]
  {e : ιE → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ιE → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {bV : Module.Basis κE ℂ V}
  {ιF κF : Type*} [Fintype ιF] [Fintype κF]
  {e' : ιF → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ιF → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {bW : Module.Basis κF ℂ W}

namespace IsSectionClassicalElliptic

/-- *The index of the folded operator is the Euler characteristic of the complex.* On a compact
manifold, let $`a_k : \Gamma(X_k) \to \Gamma(Y_k)` and $`b_k : \Gamma(Y_k) \to \Gamma(X_{\tau k})`
be classical pseudodifferential operators of order $`m > 0` forming a complex, $`b_k \circ a_k = 0`
and $`a_{\tau k} \circ b_k = 0`, with formal adjoints $`a_k'`, $`b_k'` for a measure {lean}`μ` with
a smooth positive density and the Hermitian metrics. Let {lean}`E` and {lean}`F` be bundles with
smooth Hermitian metrics decomposed into the $`X_k` and into the $`Y_k` by operators $`J_k`, $`J'_k`
of order $`0` with formal adjoints $`p_k`, $`p'_k`. If the folded operator
$`D = \sum_k J'_k a_k p_k + \sum_k J'_k b_k' p_{\tau k}` is elliptic, then for every real {lean}`s`
the index of its extension $`H^s(M; E) \to H^{s - m}(M; F)` is the Euler characteristic

$`\sum_k \dim(\ker a_{\tau k} / \operatorname{range} b_k) - \sum_k \dim(\ker b_k / \operatorname{range} a_k)`

of the complex of smooth sections. -/
theorem index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (ha : ∀ k, a k ∈ sectionClassicalPseudodifferentialOperators m)
    (hb : ∀ k, b k ∈ sectionClassicalPseudodifferentialOperators m)
    (haa' : ∀ k u v, ∫ x, ⟪a k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, a' k v x⟫_ℂ ∂μ)
    (hbb' : ∀ k u v, ∫ x, ⟪b k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, b' k v x⟫_ℂ ∂μ)
    (hba : ∀ k, b k ∘ₗ a k = 0) (hab : ∀ k, a (τ k) ∘ₗ b k = 0)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp : ∀ k u v, ∫ x, ⟪J k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p k v x⟫_ℂ ∂μ)
    (hd : LinearMap.IsPiDecomposition J p)
    (hJ' : ∀ k, J' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp' : ∀ k, p' k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hJp' : ∀ k u v, ∫ x, ⟪J' k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, p' k v x⟫_ℂ ∂μ)
    (hd' : LinearMap.IsPiDecomposition J' p')
    (hD : IsSectionClassicalElliptic m
      (∑ k, J' k ∘ₗ a k ∘ₗ p k + ∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k))) (hm : 0 < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ bV he' φ t' χ hχ bW
        (∑ k, J' k ∘ₗ a k ∘ₗ p k + ∑ k, J' k ∘ₗ b' k ∘ₗ p (τ k)) s (s - m)).index =
      ∑ k, (Module.finrank ℂ
          (LinearMap.ker (a (τ k)) ⧸ (LinearMap.range (b k)).comap
            (LinearMap.ker (a (τ k))).subtype) : ℤ) -
        ∑ k, (Module.finrank ℂ
          (LinearMap.ker (b k) ⧸ (LinearMap.range (a k)).comap (LinearMap.ker (b k)).subtype) :
            ℤ) := by
  obtain ⟨hP, hQ, hPP', hQQ', hQP, hPQ⟩ := folded_complex ha hb haa' hbb' hba hab hJ hp hJp hd
    hJ' hp' hJp' hd'
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Both cohomology groups of the folded complex are finite dimensional.
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hF hE
    hQ hQQ'
  obtain ⟨hΔE, hΔF⟩ :=
    (isSectionClassicalElliptic_add_iff_comp_add_comp hμ hE hF hP hQ hPP' hQQ' hQP hPQ).1 hD
  have hfinE := hΔE.finiteDimensional_ker_quotient_range hμ hE hQ hQ' hP hP' hQQ' hPP' hPQ hm
  have hfinF := hΔF.finiteDimensional_ker_quotient_range hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm
  rw [hD.index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient hμ hE hF
    hP hQ hPP' hQQ' hQP hPQ hm hψ hρψ hφ hχφ s]
  -- Through the decompositions, the folded differentials are componentwise, so the cohomology
  -- of the folded complex is the sum of that of the original complex.
  have hPe := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hd) (h' := hd') a
  have hPτ := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition_comp_equiv (h := hd) (h' := hd')
    τ a
  have hQe := LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition (h := hd')
    (h' := hd.comp_equiv τ) b
  rw [← hPτ, ← hQe] at hfinE
  rw [← hPe, ← hQe] at hfinF
  have hE₀ := LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range
    (LinearEquiv.ofPiDecomposition hd') (LinearEquiv.ofPiDecomposition (hd.comp_equiv τ))
    (LinearEquiv.ofPiDecomposition (hd'.comp_equiv τ)) b fun k ↦ a (τ k)
  have hF₀ := LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range
    (LinearEquiv.ofPiDecomposition hd) (LinearEquiv.ofPiDecomposition hd')
    (LinearEquiv.ofPiDecomposition (hd.comp_equiv τ)) a b
  rw [hPτ, hQe] at hE₀
  rw [hPe, hQe] at hF₀
  -- Push the casts into the sums.
  rw [hE₀, hF₀, Nat.cast_sum, Nat.cast_sum]

end IsSectionClassicalElliptic

end TauCeti
