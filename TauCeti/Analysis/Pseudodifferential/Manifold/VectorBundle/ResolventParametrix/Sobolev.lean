/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev.Complexification
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Seeley's resolvent parametrix on the Sobolev scale of a vector bundle

Let $`P : \Gamma(V) \to \Gamma(V)` be a real differential operator of order at most $`2` on the
smooth sections of a real vector bundle $`V` over a compact manifold $`M` modelled on
$`\mathbb{R}^n`, whose geometric principal symbol is a negative scalar at every nonzero covector,
such as an operator of Laplace type $`1 + \nabla\cdot\nabla`, acting on the sections of the
complexification $`\mathbb{C} \otimes V` by complexification. Seeley's resolvent parametrix of
$`P - z` is a sum over charts $`e_i`, frames $`t_i` of $`V` and cutoffs of local parametrices,
$`G(z) u = \sum_i \left(\text{the pullback through } \theta_i \text{ of } \psi_i \cdot \operatorname{Op}(B_i(z)) (\varphi_i \cdot t_i(u \circ e_i^{-1}))\right)`,
with $`(P - z) G(z) = 1 + V(z)` on smooth sections and remainders $`V(z)` gaining $`N` orders,
uniformly in the spectral parameter $`z` down to $`z = 0`, in the namespace TauCeti:
{name (full := TauCeti.exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq)}`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`.
The symbols $`B_i(z)` take values in the matrices on $`\mathbb{C}^{\iota}`, read in the frame $`t_i`
along a basis $`b` of the model fibre $`F` and with the real and imaginary parts of a section taken
separately. This file extends these operators to the Sobolev spaces $`H^r(M; \mathbb{C} \otimes V)`,
as chart quantizations on the Sobolev scale of a complex vector bundle
({name}`TauCeti.sectionChartSobolevQuantization`): the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`
for functions.

The sections of $`\mathbb{C} \otimes V` are read in the real frames along $`b`, with real and
imaginary parts, and the Sobolev scale reads them in the complexified frames along the complexified
basis $`b_{\mathbb{C}}` ({name}`Module.Basis.complexification`). The chart quantization on the
Sobolev scale of matrix symbols transported to $`F_{\mathbb{C}}` along $`b_{\mathbb{C}}` is, on
smooth sections, the operator built from the real frames
({name}`TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`), which carries the
identity on smooth sections over to the Sobolev scale.

*The parametrix on the Sobolev scale*, in the namespace TauCeti:
{forward (full := TauCeti.exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add)}`exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`.
Read the Sobolev spaces through any chart and frame data whose cutoffs add up to $`1`, with the
basis $`b_{\mathbb{C}}`. Then Seeley's parametrix
$`G(z) : H^r(M; \mathbb{C} \otimes V) \to H^{r + 2}(M; \mathbb{C} \otimes V)` and its remainder
$`V(z) : H^r(M; \mathbb{C} \otimes V) \to H^{r + N}(M; \mathbb{C} \otimes V)` satisfy
$`(P - z) G(z) = 1 + V(z)` for every real $`r`, by density of the smooth sections. The remainders
are bounded uniformly in $`z`, and $`G(z)`, as an operator
$`H^r(M; \mathbb{C} \otimes V) \to H^{r + 1}(M; \mathbb{C} \otimes V)`, depends continuously on
$`z`. These are the hypotheses on right parametrices of Balakrishnan's formula for the negative
powers of the realization of an elliptic operator on a Hermitian bundle, in the namespace
{name}`TauCeti.IsSectionClassicalElliptic`:
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.ApproximateResolvent")}`TauCeti.IsSectionClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`.

## Main results

* Seeley's resolvent parametrix on the Sobolev scale of $`\mathbb{C} \otimes V`, in the namespace
  TauCeti:
  {forward (full := TauCeti.exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add)}`exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, in _Singular Integrals_, Proc. Sympos.
  Pure Math. *10*, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §§9–11 (the resolvent parametrix and the complex powers).
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

/-- The isomorphism `ℂ^ι ≃ F_ℂ` of the coordinates along the complexified basis `b`. -/
local notation "𝔟" => b.complexification.equivFunL.symm

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr 𝔟 𝔟 :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

namespace TauCeti

/-! ### Seeley's resolvent parametrix on the Sobolev scale -/

section Parametrix

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2} [DecidableEq ι]

omit [DecidableEq ι] in
/-- *From smooth sections to the Sobolev scale.* An identity $`P \circ G - z G = 1 + V` between
operators on the smooth sections of $`\mathbb{C} \otimes V`, with $`G` and {lean}`V` sums over
charts of pullbacks of quantizations of symbols $`Q_i` of order $`-2` and $`T_i` of order $`-N` and
{lean}`P` the complexification of a real differential operator, holds between their extensions to
$`H^r(M; \mathbb{C} \otimes V)` for every real {lean}`r`. -/
private theorem sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {N : ℕ}
    {Q : γ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2)} (hQ : ∀ i, (Q i).HasCompactSpatialSupport)
    {T : γ → Symbol n (ι → ℂ) (ι → ℂ) (-N)} (hT : ∀ i, (T i).HasCompactSpatialSupport) {z : ℂ}
    (h : ∀ u : Γℂ,
      ContMDiffSection.complexifyLinearMap P.val (∑ i, (e i).sectionComplexCutoffPullback (he i)
        (t i) (ht i) b (θ i) (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
          ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) -
        z • ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      u + ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) (r : ℝ) :
    sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification (ContMDiffSection.complexifyLinearMap P.val) (r - (0 + -2)) r ∘L
        sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
          b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q i).map Φ)
          (fun i ↦ (hQ i).map Φ) r -
      z • (sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (by norm_num) ∘L
        sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
          b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q i).map Φ)
          (fun i ↦ (hQ i).map Φ) r) =
    1 + sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (by simp) ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T i).map Φ)
        (fun i ↦ (hT i).map Φ) r := by
  -- `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)` and on `eᵢ⁻¹(supp φᵢ)`, which lie in `eᵢ⁻¹(supp θᵢ)`.
  have hρψ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (ψ i)) : ρ i ((e i).symm y) = 1 :=
    hρθ i y (subset_tsupport _ (by rw [Function.mem_support, hθψ i y hy]; exact one_ne_zero))
  have hρφ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) : ρ i ((e i).symm y) = 1 :=
    hρψ i y (subset_tsupport _ (by
      rw [Function.mem_support, (hφψ i).self_of_nhdsSet y hy]
      exact one_ne_zero))
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self]
  rw [sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ φ hρθ hρφ Q hQ,
    sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ ψ hρθ hρψ T hT,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hφ₀ hρ₀φ₀ (by norm_num)]
  simp only [LinearMap.rangeClosureMap_toRangeClosure]
  rw [← map_smul, ← map_sub, h u, map_add]

open ParameterSymbol in
/-- *Seeley's resolvent parametrix on the Sobolev scale of a vector bundle.* Let {lean}`P` be a real
differential operator of order at most $`2` on the smooth sections of {lean}`V` whose geometric
principal symbol is a negative scalar at every nonzero covector, as for an operator of Laplace type
such as $`1 + \nabla\cdot\nabla`, and let it act on the sections of $`\mathbb{C} \otimes V` by
complexification. Let $`\varphi_i` be cutoffs in charts $`e_i`, over whose sources {lean}`V` has
frames $`t_i`, whose readings on {lean}`M` add up to $`1`, $`\psi_i`, $`\theta_i` cutoffs as in the
Seeley parametrix on smooth sections (in the namespace TauCeti,
{name}`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`),
{lean}`b` a basis of the model fibre, and $`\rho_i` functions supported in the base sets of the
$`t_i` and equal to $`1` on $`e_i^{-1}(\operatorname{supp}(\theta_i))`. Read the Sobolev spaces
$`H^r(M; \mathbb{C} \otimes V)` through any chart and frame data whose cutoffs add up to $`1`, with
the complexified basis $`b_{\mathbb{C}}`. On every open set $`\Lambda` of spectral parameters in a
half plane $`\operatorname{Re} z \le r_0` as there, and for every $`N \ge 1`, let $`Q_i(z)` be the
symbols $`\psi_i B_{n,i}(z)` of the local Seeley parametrices and
$`G(z) : H^r(M; \mathbb{C} \otimes V) \to H^{r + 2}(M; \mathbb{C} \otimes V)` their chart
quantization through the $`\varphi_i`, the $`\theta_i` and the complexified frames
({name}`TauCeti.sectionChartSobolevQuantization`), the matrices on $`\mathbb{C}^{\iota}` acting on
the model fibre $`F_{\mathbb{C}}` through the coordinates along $`b_{\mathbb{C}}`. Then there are
symbols $`T_i(z)` of order $`-N` with compact spatial support such that, with
$`V(z) : H^r(M; \mathbb{C} \otimes V) \to H^{r + N}(M; \mathbb{C} \otimes V)` their chart
quantization through the $`\psi_i` and $`\theta_i`, for every real $`r`:

* $`(P - z) G(z) = 1 + V(z)` for $`z \in \Lambda`, where
  $`P : H^{r + 2}(M; \mathbb{C} \otimes V) \to H^r(M; \mathbb{C} \otimes V)` is the extension of
  {lean}`P`;
* the operators $`V(z)` are bounded uniformly in $`z \in \Lambda`;
* $`G(z)`, as an operator $`H^r(M; \mathbb{C} \otimes V) \to H^{r + 1}(M; \mathbb{C} \otimes V)`,
  depends continuously on $`z \in \Lambda`.

The local operators of Laplace type whose parametrices are used are the same for all $`N`. This is
the bundle form of the parametrix on the Sobolev scale of functions, in the namespace TauCeti:
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`.
-/
theorem exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic,
          ∀ {N : ℕ}, N ≠ 0 →
          ∃ (Q : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (0 + -2))
            (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport)
            (T : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (-N))
            (hT : ∀ z i, (T z i).HasCompactSpatialSupport),
          (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
            ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
              (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ,
            ‖sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
              b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
              (Trivialization.subset_baseSet_complexification t hρ)
              (fun i ↦ (t i).complexification) ρ
              (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T z i).map Φ)
              (fun i ↦ (hT z i).map Φ) r‖ ≤ C) ∧
          (∀ r : ℝ, ContinuousOn (fun z ↦
            sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
                (by norm_num : r - -1 ≤ r - (0 + -2)) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
                (fun i ↦ (hQ z i).map Φ) r) Λ) ∧
          ∀ r : ℝ, ∀ z ∈ Λ,
            sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
                b.complexification (ContMDiffSection.complexifyLinearMap P.val) (r - (0 + -2)) r ∘L
                sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                  hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
                  (fun i ↦ (hQ z i).map Φ) r -
              z • (sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
                  (by norm_num) ∘L
                sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                  hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ)
                  (fun i ↦ (t i).complexification) ρ
                  (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (Q z i).map Φ)
                  (fun i ↦ (hQ z i).map Φ) r) =
            1 + sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (by simp) ∘L
              sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
                hρ₀ b.complexification he θ ψ (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ)
                (fun i ↦ (t i).complexification) ρ
                (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (T z i).map Φ)
                (fun i ↦ (hT z i).map Φ) r := by
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq
      b hP he t ht hφ hφψ hθψ
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ := hR hN
  set B : γ → ParameterSymbol n Λ (ι → ℂ) (ι → ℂ) (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)
  -- The supports of the `ψᵢ` are compact, so symbols vanishing at the positions outside them have
  -- compact spatial support.
  set Kψ : γ → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hcs {k : ℝ} (i : γ) {a : Symbol n (ι → ℂ) (ι → ℂ) k}
      (ha : ∀ x ∉ tsupport (ψ i), ∀ ξ, a.coefficient (x, ξ) = 0) : a.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (Kψ i).isCompact, ha⟩
  -- The symbols of `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  have hBψ (i : γ) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : ((B i).toSymbol z).coefficient (x, ξ) = 0 := by
    rw [coefficient_toSymbol]
    exact coefficient_ofSpatial_smul_id_comp_eq_zero_of_notMem_tsupport (ψ i).contDiff _ hx ξ z
  have hQ (z : ℂ) (i : γ) : ((B i).toSymbol z).HasCompactSpatialSupport := hcs i (hBψ i z)
  -- Outside `Λ` the remainder symbols are replaced by `0`, so that they always have compact
  -- spatial support.
  classical
  set T' : ℂ → γ → Symbol n (ι → ℂ) (ι → ℂ) (-N) := fun z i ↦ if z ∈ Λ then T i z else 0
    with hT'
  have hT'ψ (i : γ) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : (T' z i).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ <;> simp [hT', hz, hTψ i z, hx]
  have hTc (z : ℂ) (i : γ) : (T' z i).HasCompactSpatialSupport := hcs i (hT'ψ i z)
  refine ⟨fun z i ↦ (B i).toSymbol z, hQ, T', hTc, fun z i ↦ rfl, fun r ↦ ?_, fun r ↦ ?_,
    fun r z hz ↦ ?_⟩
  · -- The operators `Op(Tᵢ(z))` are bounded uniformly in `z ∈ Λ`, by the seminorms of `Tᵢ(z)`.
    refine exists_forall_norm_sectionChartSobolevQuantization_map_le he₀ φ₀ t₀ ρ₀ hρ₀
      b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ ψ _ ρ _ _ ρ _ Φ hTc Kψ
      (fun z _ i ↦ hT'ψ i z) (fun i β ↦ ?_) r
    obtain ⟨C, hC⟩ := hTb i (Kψ i) β []
    exact ⟨C, by
      rintro _ ⟨z, hz, rfl⟩
      simpa only [hT', ite_eq_left (show z ∈ Λ from hz)] using hC ⟨⟨z, hz⟩, rfl⟩⟩
  · exact
      continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map_toSymbol
      he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ _ ρ _ _ ρ _ Φ B
      (by norm_num) hQ Kψ hBψ r
  · -- On smooth sections this is the parametrix identity on `M`.
    have hTz : T' z = fun i ↦ T i z := funext fun i ↦ by simp [hT', hz]
    simp only [hTz]
    exact sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add b he₀
      hρ₀ he ht hρ hφ₀ hρ₀φ₀ hφψ hθψ hρθ (hQ z) (fun i ↦ hcs i (hTψ i z hz)) (hT z hz) r

end Parametrix

end TauCeti
