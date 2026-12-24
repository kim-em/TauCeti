/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Classical approximations of $`P \otimes 1` and $`1 \otimes Q` in the Sobolev norms of
$`M \times N`

Let $`M` and $`N` be manifolds modelled on $`\mathbb{R}^n` and $`\mathbb{R}^{n'}`, charted together
on $`\mathbb{R}^{n+n'}` by the product charts $`c`, the {name}`OpenPartialHomeomorph.prodEuclidean`
of $`e` and $`e'` ({name}`TauCeti.prodEuclideanChartedSpace`). Let $`E_0`, $`E_1` be smooth complex
bundles over $`M` and $`F` one over $`N`. A chart term $`\operatorname{Op}_e(a)` of an operator
$`P : \Gamma(E_0) \to \Gamma(E_1)`, localized in a chart $`e'` of $`N` by a cutoff $`\theta`, acts
on pure tensors by $`s \boxtimes u \mapsto \operatorname{Op}_e(a) s \boxtimes \theta u`. In the
readings of the product chart $`c`, this term is $`O(\varepsilon^m)`-close to the chart quantization
$`Q_{\varepsilon}` in $`c` of the lift of $`a \otimes 1` cut off near the axis of the first factor
({name}`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`).
This file carries that comparison to the Sobolev spaces $`H^r(M \times N; E_0 \boxtimes F)` of any
chart and frame data of $`M \times N` ({name}`TauCeti.sectionChartReading`; on the source side, with
cutoffs adding up to $`1` and frame cutoffs equal to $`1` over them), and sums it over the charts of
$`P` and a partition of unity on $`N`. The same is done for the chart terms
$`s \boxtimes u \mapsto \theta s \boxtimes \operatorname{Op}_{e'}(b) u` of $`1 \otimes Q`.

* *One chart term*
  ({forward}`TauCeti.exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le`).
  For $`m \ge 0` and charts $`e`, $`e'` whose sources lie in the base sets of the frames, there is
  $`C` such that for every pure tensor $`\sigma = s \boxtimes u`,

  $`\|\operatorname{Op}_e(a) s \boxtimes \theta u - Q_{\varepsilon} \sigma\|_{H^{r - m}(M \times N)} \le C \varepsilon^m \|\sigma\|_{H^r(M \times N)}`,

  uniformly in the conic cutoff, the frequency cutoff, $`\varepsilon > 0` and
  $`R \ge \max 1 \varepsilon^{-1}`.
* *The sum over the charts*
  ({forward}`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le`).
  Let $`\operatorname{Op}_{e_i}(a_i)` be finitely many chart quantizations and $`\theta_j` cutoffs
  in charts $`e'_j` of $`N` whose pullbacks add up to $`1`. Then the classical operator
  $`Q_{\varepsilon} = \sum_i \sum_j Q_{\varepsilon,ij}` on $`M \times N` satisfies the same estimate
  against $`(\sum_i \operatorname{Op}_{e_i}(a_i)) s \boxtimes u`. On a compact $`M` every classical
  operator $`P` is such a sum up to an operator of order $`-\infty`
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization")}`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`),
  with charts whose sources lie in the base sets of the frames, so this compares $`P \otimes 1` on
  pure tensors $`s \boxtimes u`, modulo the order $`-\infty` remainder of $`P` (not treated here),
  with a classical operator on $`M \times N`.
* *The second factor*
  ({forward}`TauCeti.exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le`,
  {forward}`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le`).
  The same two estimates hold for $`\theta s \boxtimes \operatorname{Op}_{e'}(b) u` and
  $`s \boxtimes (\sum_i \operatorname{Op}_{e'_i}(b_i)) u`, with the lifts of $`1 \otimes b` cut off
  near the axis of the second factor and a partition of unity on $`M`.

For $`m = 1` and $`r = 1` this is the bound $`C \varepsilon \|s \boxtimes u\|_{H^1(M \times N)}` on
pure tensors $`s \boxtimes u` for the $`L^2(M \times N)` norm of the difference between the chart
terms of operators of order $`1`, amplified to $`M \times N`, and classical operators of order $`1`
on $`M \times N`. Extending it from pure tensors to all of $`H^1(M \times N)` is not done here.

Behind these is a transfer from one chart to the manifold
({name}`TauCeti.exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le`): a section $`D` that
lives where a cutoff $`\Xi` in a chart $`c` is $`1` is the chart cut-off section of its reading
through $`\Xi`
({name}`OpenPartialHomeomorph.eq_chartCutoffSection_sectionCutoffPushforwardSchwartz`), so a bound
on the Fourier side of that reading by the reading of a section $`\sigma` bounds the Sobolev norm of
$`D` on the manifold by that of $`\sigma`. The comparisons in the chart are on the Fourier side,
with values in projective tensor products, and are read in the $`H^s` norms by
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.FiniteDimensional")}`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier`
and
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.FiniteDimensional")}`SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators $`P \otimes 1` and $`1 \otimes Q` on a product).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp MeasureTheory
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap FourierTransform

namespace TauCeti

/-! ### Chart terms of $`P \otimes 1` in the Sobolev norms of $`M \times N` -/

section Fst

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℝ (E₀ x)] [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
  [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {F : N → Type*} [TopologicalSpace (TotalSpace G F)] [∀ y, AddCommGroup (F y)]
  [∀ y, Module ℝ (F y)] [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)]
  [FiberBundle G F] [VectorBundle ℝ G F] [VectorBundle ℂ G F]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G) (π _ (ExternalTensor ℂ E₀ F))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G) (π _ (ExternalTensor ℂ E₁ F))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G)}

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t₀ : Trivialization V₀ (π V₀ E₀)} [MemTrivializationAtlas t₀]
  {t₁ : Trivialization V₁ (π V₁ E₁)} [MemTrivializationAtlas t₁]
  {τ : Trivialization G (π G F)} [MemTrivializationAtlas τ]

/-- *One chart term of $`P \otimes 1` in the Sobolev norms of $`M \times N`.* Let
$`\operatorname{Op}_e(a)` be the chart quantization of a symbol {lean}`a` of order $`m \ge 0` in a
chart {lean}`e` of {lean}`M` and frames {lean}`t₀`, {lean}`t₁`, with cutoffs {lean}`φ`, {lean}`ψ`,
and let {lean}`θ`, {lean}`θ'` be cutoffs in a chart {lean}`e'` of {lean}`N` with $`\theta' = 1` on
the support of {lean}`θ`, where the sources of {lean}`e` and {lean}`e'` lie in the base sets of the
frames {lean}`t₀`, {lean}`t₁` and {lean}`τ`. Let $`Q_{\varepsilon}` be the chart quantization in the
product chart $`c`, the {name}`OpenPartialHomeomorph.prodEuclidean` of $`e` and $`e'`, with cutoffs
$`\varphi \boxtimes \theta` and $`\psi \boxtimes \theta'`, of the lift of $`a \otimes 1` cut off
near the axis of the first factor ({name}`TauCeti.ClassicalSymbol.conicLift`), a classical operator
$`\Gamma(E_0 \boxtimes F) \to \Gamma(E_1 \boxtimes F)` of order {lean}`m` on $`M \times N`. Read
sections of $`E_0 \boxtimes F` and of $`E_1 \boxtimes F` with any chart and frame data of
$`M \times N`, those of $`E_0 \boxtimes F` with cutoffs adding up to $`1` and frame cutoffs equal to
$`1` over them. For every real {lean}`r` there is $`C` such that, for every pure tensor
$`\sigma = s \boxtimes u` and $`\sigma' = \operatorname{Op}_e(a) s \boxtimes \theta u`,

$`\|\sigma' - Q_{\varepsilon} \sigma\|_{H^{r - m}(M \times N)} \le C \varepsilon^m \|\sigma\|_{H^r(M \times N)}`,

uniformly in the conic cutoff, the frequency cutoff, $`\varepsilon > 0` and
$`R \ge \max 1 \varepsilon^{-1}`. -/
theorem exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le
    (hm : 0 ≤ m) (hE₀ : e.source ⊆ t₀.baseSet) (hE₁ : e.source ⊆ t₁.baseSet)
    (hτ : e'.source ⊆ τ.baseSet) (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hθθ' : EqOn θ' 1 (support θ))
    (a : ClassicalSymbol n V₀ V₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (e.sectionChartQuantization he t₀ t₁ φ ψ
          ((e.symm_image_tsupport_subset_source φ).trans hE₁)
          ((e.symm_image_tsupport_subset_source ψ).trans hE₀) a s p.1 ⊗ₜ[ℂ]
          (e'.cutoffPullback he' θ 1 p.2 • u p.2) : ExternalTensor ℂ E₁ F p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' -
          (e.prodEuclidean e').sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
            (t₀.externalTensor ℂ τ) (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ)
            (e.prodEuclideanCutoff e' ψ θ')
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₁ hτ))
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₀ hτ))
            ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have hc := OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he'
  have hc₀E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₀ hτ
    (e := e) (e' := e')
  have hc₁E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₁ hτ
    (e := e) (e' := e')
  -- Cutoffs `Ξ = Ξ₁ ⊠ Ξ₂` equal to `1` on the support of `φ ⊠ θ` and `Ξ' = Ψ₁ ⊠ Θ₂` equal to `1`
  -- on that of `ψ ⊠ θ'`, through which the two sides are read in the product chart.
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, hΞ1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one φ θ
  obtain ⟨Ψ₁, Θ₂, -, -, hΞ'1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one ψ θ'
  let Ξ := e.prodEuclideanCutoff e' Ξ₁ Ξ₂
  let Ξ' := e.prodEuclideanCutoff e' Ψ₁ Θ₂
  have hΞE : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet :=
    ((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₁E
  have hΞ'E : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t₀.externalTensor ℂ τ).baseSet :=
    ((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E
  -- The comparison in the product chart, read in the Sobolev norms of `M × N`.
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le
    he he' t₀ t₁ τ hm ((e.symm_image_tsupport_subset_source φ).trans hE₁)
    ((e.symm_image_tsupport_subset_source ψ).trans hE₀)
    ((e'.symm_image_tsupport_subset_source θ').trans hτ) hθθ' hΞE hΞ1 hΞ'E hΞ'1 a r
  obtain ⟨K, hK, hKest⟩ := exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (t := T₀) (hρ := hρ₀) (b := b₀) (he' := hc₁) (φ := ψ₁) (t' := T₁) (χ := ρ₁) (hχ := hρ₁)
    (b' := b₁) hψ₀ hρψ₀ hc hc₁E Ξ Ξ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E) r (r - m)
  refine ⟨K * C, by positivity, fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  -- The difference lives where `Ξ`, read on `M × N`, is `1`.
  refine (hKest _ σ _ (by positivity)
    (cutoffPullback_prodEuclideanCutoff_eq_one_of_sub_sectionChartQuantization_apply_ne_zero he he'
      _ hΞ₁ hΞ₂ fun p h ↦ ?_) (hest χ f hε hR₁ hR hσ hσ')).trans_eq (by ring)
  rw [hσ'] at h
  exact ⟨OpenPartialHomeomorph.cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero
      he _ _ _ _ _ _ a s fun h₀ ↦ h (by rw [h₀]; exact ExternalTensor.zero_tmul _),
    fun h₀ ↦ h (by rw [h₀, zero_smul]; exact ExternalTensor.tmul_zero _)⟩

/-- *The chart terms of $`P \otimes 1` summed, in the Sobolev norms of $`M \times N`.* Let
$`\operatorname{Op}_{e_i}(a_i)` be finitely many chart quantizations of symbols $`a_i` of order
$`m \ge 0` in charts $`e_i` of {lean}`M` and frames $`t_{0i}`, $`t_{1i}`, and let $`\theta_j` be
cutoffs in charts $`e'_j` of {lean}`N` whose pullbacks add up to $`1`, with $`\theta'_j = 1` on the
support of $`\theta_j`, where the sources of the charts lie in the base sets of the frames. Let
$`Q_{\varepsilon} = \sum_i \sum_j Q_{\varepsilon,ij}` be the sum of the chart quantizations in the
product charts the {name}`OpenPartialHomeomorph.prodEuclidean` of $`e_i` and $`e'_j`, with cutoffs
$`\varphi_i \boxtimes \theta_j` and $`\psi_i \boxtimes \theta'_j`, of the lifts of $`a_i \otimes 1`
cut off near the axis of the first factor, a classical operator
$`\Gamma(E_0 \boxtimes F) \to \Gamma(E_1 \boxtimes F)` of order {lean}`m` on $`M \times N`. Read
sections of $`E_0 \boxtimes F` and of $`E_1 \boxtimes F` with any chart and frame data of
$`M \times N`, those of $`E_0 \boxtimes F` with cutoffs adding up to $`1` and frame cutoffs equal to
$`1` over them. For every real {lean}`r` there is $`C` such that, for every pure tensor
$`\sigma = s \boxtimes u` and $`\sigma' = (\sum_i \operatorname{Op}_{e_i}(a_i)) s \boxtimes u`,

$`\|\sigma' - Q_{\varepsilon} \sigma\|_{H^{r - m}(M \times N)} \le C \varepsilon^m \|\sigma\|_{H^r(M \times N)}`,

uniformly in the conic cutoff, the frequency cutoff, $`\varepsilon > 0` and
$`R \ge \max 1 \varepsilon^{-1}`. -/
theorem exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ]
          u p.2 : ExternalTensor ℂ E₁ F p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - ∑ i, ∑ j,
          ((e i).prodEuclidean (e' j)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
            ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
            ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
            ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hτ j)))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hτ j)))
            (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  choose C hC0 hC using fun ij : ι × ι' ↦
    exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le
      (he ij.1) (he' ij.2) (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀)
      (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm
      (hE₀ ij.1) (hE₁ ij.1) (hτ ij.2) (φ ij.1) (ψ ij.1) (hθθ' ij.2) (a ij.1) hψ₀ hρψ₀ r
  refine ⟨∑ ij, C ij, Finset.sum_nonneg fun ij _ ↦ hC0 ij,
    fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  -- The pieces `σ'ᵢⱼ = Op_{eᵢ}(aᵢ) s ⊠ θⱼ u` of `σ'`, as smooth sections of `E₁ ⊠ F`.
  set σ'' : ι × ι' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
      ExternalTensor ℂ E₁ F⟯ := fun ij ↦
    (((e ij.1).sectionChartQuantization (he ij.1) (t₀ ij.1) (t₁ ij.1) (φ ij.1) (ψ ij.1)
      (((e ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hE₁ ij.1))
      (((e ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hE₀ ij.1)) (a ij.1)
        s).externalTensorComplex
      ((e' ij.2).cutoffPullback (he' ij.2) (θ ij.2) 1 • u)).prodEuclideanChartedSpace
    with hσ''
  have hσ''p (ij : ι × ι') (p : M × N) : σ'' ij p = ((e ij.1).sectionChartQuantization (he ij.1)
      (t₀ ij.1) (t₁ ij.1) (φ ij.1) (ψ ij.1)
      (((e ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hE₁ ij.1))
      (((e ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hE₀ ij.1)) (a ij.1) s p.1 ⊗ₜ[ℂ]
        ((e' ij.2).cutoffPullback (he' ij.2) (θ ij.2) 1 p.2 • u p.2) :
        ExternalTensor ℂ E₁ F p) := by
    rw [hσ'', ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, ContMDiffSection.smul_apply]
  -- Since the `θⱼ` add up to `1`, `σ'` is the sum of the pieces.
  have hsum : σ' = ∑ i, ∑ j, σ'' (i, j) := by
    ext p
    rw [hσ' p, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp_rw [ContMDiffSection.coe_sum, Finset.sum_apply, hσ''p]
    conv_lhs => rw [← one_smul ℝ (u p.2), ← hθ p.2, Finset.sum_smul]
    rw [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      ExternalTensor.sum_tmul]
    simp_rw [ExternalTensor.tmul_sum]
  rw [hsum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (∑ j, (σ'' (i, j) - _))‖
      ≤ ∑ i, ∑ j, C (i, j) * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          hC (i, j) χ f hε hR₁ hR hσ (hσ''p (i, j)))
    _ = _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]

end Fst

/-! ### Chart terms of $`1 \otimes Q` in the Sobolev norms of $`M \times N` -/

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℝ (F₀ y)] [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)]
  [FiberBundle G₀ F₀] [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℝ (F₁ y)] [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)]
  [FiberBundle G₁ F₁] [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V G₀) (π _ (ExternalTensor ℂ E F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V G₁) (π _ (ExternalTensor ℂ E F₁))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V G₁)}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
  {τ₀ : Trivialization G₀ (π G₀ F₀)} [MemTrivializationAtlas τ₀]
  {τ₁ : Trivialization G₁ (π G₁ F₁)} [MemTrivializationAtlas τ₁]

/-- *One chart term of $`1 \otimes Q` in the Sobolev norms of $`M \times N`.* Let
$`\operatorname{Op}_{e'}(b)` be the chart quantization of a symbol {lean}`b` of order $`m \ge 0` in
a chart {lean}`e'` of {lean}`N` and frames {lean}`τ₀`, {lean}`τ₁`, with cutoffs {lean}`φ`,
{lean}`ψ`, and let {lean}`θ`, {lean}`θ'` be cutoffs in a chart {lean}`e` of {lean}`M` with
$`\theta' = 1` on the support of {lean}`θ`, where the sources of {lean}`e` and {lean}`e'` lie in the
base sets of the frames {lean}`t`, {lean}`τ₀` and {lean}`τ₁`. Let $`Q_{\varepsilon}` be the chart
quantization in the product chart $`c`, the {name}`OpenPartialHomeomorph.prodEuclidean` of $`e` and
$`e'`, with cutoffs $`\theta \boxtimes \varphi` and $`\theta' \boxtimes \psi`, of the lift of
$`1 \otimes b` cut off near the axis of the second factor
({name}`TauCeti.ClassicalSymbol.conicLift`), a classical operator
$`\Gamma(E \boxtimes F_0) \to \Gamma(E \boxtimes F_1)` of order {lean}`m` on $`M \times N`. Read
sections of $`E \boxtimes F_0` and of $`E \boxtimes F_1` with any chart and frame data of
$`M \times N`, those of $`E \boxtimes F_0` with cutoffs adding up to $`1` and frame cutoffs equal to
$`1` over them. For every real {lean}`r` there is $`C` such that, for every pure tensor
$`\sigma = s \boxtimes u` and $`\sigma' = \theta s \boxtimes \operatorname{Op}_{e'}(b) u`,

$`\|\sigma' - Q_{\varepsilon} \sigma\|_{H^{r - m}(M \times N)} \le C \varepsilon^m \|\sigma\|_{H^r(M \times N)}`,

uniformly in the conic cutoff, the frequency cutoff, $`\varepsilon > 0` and
$`R \ge \max 1 \varepsilon^{-1}`. -/
theorem exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le
    (hm : 0 ≤ m) (hE : e.source ⊆ t.baseSet) (hτ₀ : e'.source ⊆ τ₀.baseSet)
    (hτ₁ : e'.source ⊆ τ₁.baseSet) (φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθθ' : EqOn θ' 1 (support θ))
    (b : ClassicalSymbol n' G₀ G₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = ((e.cutoffPullback he θ 1 p.1 • s p.1) ⊗ₜ[ℂ]
          e'.sectionChartQuantization he' τ₀ τ₁ φ ψ
            ((e'.symm_image_tsupport_subset_source φ).trans hτ₁)
            ((e'.symm_image_tsupport_subset_source ψ).trans hτ₀) b u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' -
          (e.prodEuclidean e').sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
            (t.externalTensor ℂ τ₀) (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ)
            (e.prodEuclideanCutoff e' θ' ψ)
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₁))
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₀))
            ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have hc := OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he'
  have hc₀E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₀
    (e := e) (e' := e')
  have hc₁E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₁
    (e := e) (e' := e')
  -- Cutoffs `Ξ = Ξ₁ ⊠ Ξ₂` equal to `1` on the support of `θ ⊠ φ` and `Ξ' = Θ₁ ⊠ Ψ₂` equal to `1`
  -- on that of `θ' ⊠ ψ`, through which the two sides are read in the product chart.
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, hΞ1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one θ φ
  obtain ⟨Θ₁, Ψ₂, -, -, hΞ'1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one θ' ψ
  let Ξ := e.prodEuclideanCutoff e' Ξ₁ Ξ₂
  let Ξ' := e.prodEuclideanCutoff e' Θ₁ Ψ₂
  -- The comparison in the product chart, read in the Sobolev norms of `M × N`.
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_lTensor_le
    he he' t τ₀ τ₁ hm ((e'.symm_image_tsupport_subset_source φ).trans hτ₁)
    ((e'.symm_image_tsupport_subset_source ψ).trans hτ₀)
    ((e.symm_image_tsupport_subset_source θ').trans hE) hθθ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source Ξ).trans hc₁E) hΞ1
    (((e.prodEuclidean e').symm_image_tsupport_subset_source Ξ').trans hc₀E) hΞ'1 b r
  obtain ⟨K, hK, hKest⟩ := exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (t := T₀) (hρ := hρ₀) (b := b₀) (he' := hc₁) (φ := ψ₁) (t' := T₁) (χ := ρ₁) (hχ := hρ₁)
    (b' := b₁) hψ₀ hρψ₀ hc hc₁E Ξ Ξ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E) r (r - m)
  refine ⟨K * C, by positivity, fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  -- The difference lives where `Ξ`, read on `M × N`, is `1`.
  refine (hKest _ σ _ (by positivity)
    (cutoffPullback_prodEuclideanCutoff_eq_one_of_sub_sectionChartQuantization_apply_ne_zero he he'
      _ hΞ₁ hΞ₂ fun p h ↦ ?_) (hest χ f hε hR₁ hR hσ hσ')).trans_eq (by ring)
  rw [hσ'] at h
  exact ⟨fun h₀ ↦ h (by rw [h₀, zero_smul]; exact ExternalTensor.zero_tmul _),
    OpenPartialHomeomorph.cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero
      he' _ _ _ _ _ _ b u fun h₀ ↦ h (by rw [h₀]; exact ExternalTensor.tmul_zero _)⟩

/-- *The chart terms of $`1 \otimes Q` summed, in the Sobolev norms of $`M \times N`.* Let
$`\operatorname{Op}_{e'_i}(b_i)` be finitely many chart quantizations of symbols $`b_i` of order
$`m \ge 0` in charts $`e'_i` of {lean}`N` and frames $`\tau_{0i}`, $`\tau_{1i}`, and let $`\theta_j`
be cutoffs in charts $`e_j` of {lean}`M` whose pullbacks add up to $`1`, with $`\theta'_j = 1` on
the support of $`\theta_j`, where the sources of the charts lie in the base sets of the frames. Let
$`Q_{\varepsilon} = \sum_i \sum_j Q_{\varepsilon,ij}` be the sum of the chart quantizations in the
product charts the {name}`OpenPartialHomeomorph.prodEuclidean` of $`e_j` and $`e'_i`, with cutoffs
$`\theta_j \boxtimes \varphi_i` and $`\theta'_j \boxtimes \psi_i`, of the lifts of $`1 \otimes b_i`
cut off near the axis of the second factor, a classical operator
$`\Gamma(E \boxtimes F_0) \to \Gamma(E \boxtimes F_1)` of order {lean}`m` on $`M \times N`. Read
sections of $`E \boxtimes F_0` and of $`E \boxtimes F_1` with any chart and frame data of
$`M \times N`, those of $`E \boxtimes F_0` with cutoffs adding up to $`1` and frame cutoffs equal to
$`1` over them. For every real {lean}`r` there is $`C` such that, for every pure tensor
$`\sigma = s \boxtimes u` and $`\sigma' = s \boxtimes (\sum_i \operatorname{Op}_{e'_i}(b_i)) u`,

$`\|\sigma' - Q_{\varepsilon} \sigma\|_{H^{r - m}(M \times N)} \le C \varepsilon^m \|\sigma\|_{H^r(M \times N)}`,

uniformly in the conic cutoff, the frequency cutoff, $`\varepsilon > 0` and
$`R \ge \max 1 \varepsilon^{-1}`. -/
theorem exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
          (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - ∑ i, ∑ j,
          ((e j).prodEuclidean (e' i)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
            ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
            ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
            ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₁ i)))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₀ i)))
            (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  choose C hC0 hC using fun ij : ι × ι' ↦
    exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le
      (he ij.2) (he' ij.1) (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀)
      (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm
      (hE ij.2) (hτ₀ ij.1) (hτ₁ ij.1) (φ ij.1) (ψ ij.1) (hθθ' ij.2) (b ij.1) hψ₀ hρψ₀ r
  refine ⟨∑ ij, C ij, Finset.sum_nonneg fun ij _ ↦ hC0 ij,
    fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  -- The pieces `σ'ᵢⱼ = θⱼ s ⊠ Op_{e'ᵢ}(bᵢ) u` of `σ'`, as smooth sections of `E ⊠ F₁`.
  let σ'' : ι × ι' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
      ExternalTensor ℂ E F₁⟯ := fun ij ↦
    (((e ij.2).cutoffPullback (he ij.2) (θ ij.2) 1 • s).externalTensorComplex
      ((e' ij.1).sectionChartQuantization (he' ij.1) (τ₀ ij.1) (τ₁ ij.1) (φ ij.1) (ψ ij.1)
        (((e' ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hτ₁ ij.1))
        (((e' ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hτ₀ ij.1)) (b ij.1)
        u)).prodEuclideanChartedSpace
  have hσ''p (ij : ι × ι') (p : M × N) : σ'' ij p =
      (((e ij.2).cutoffPullback (he ij.2) (θ ij.2) 1 p.1 • s p.1) ⊗ₜ[ℂ]
        (e' ij.1).sectionChartQuantization (he' ij.1) (τ₀ ij.1) (τ₁ ij.1) (φ ij.1) (ψ ij.1)
        (((e' ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hτ₁ ij.1))
        (((e' ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hτ₀ ij.1)) (b ij.1) u p.2 :
        ExternalTensor ℂ E F₁ p) := by
    rw [ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, ContMDiffSection.smul_apply]
  -- Since the `θⱼ` add up to `1`, `σ'` is the sum of the pieces.
  have hsum : σ' = ∑ i, ∑ j, σ'' (i, j) := by
    ext p
    rw [hσ' p, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp_rw [ContMDiffSection.coe_sum, Finset.sum_apply, hσ''p]
    conv_lhs => rw [← one_smul ℝ (s p.1), ← hθ p.1, Finset.sum_smul]
    rw [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      ExternalTensor.tmul_sum]
    simp_rw [ExternalTensor.sum_tmul]
  rw [hsum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (∑ j, (σ'' (i, j) - _))‖
      ≤ ∑ i, ∑ j, C (i, j) * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          hC (i, j) χ f hε hR₁ hR hσ (hσ''p (i, j)))
    _ = _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]

end Snd

end TauCeti
