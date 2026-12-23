/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification.Frame
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart quantizations of matrix symbols on the Sobolev scale of a complexified bundle

Let $`V` be a real vector bundle with model fibre $`F` and $`b` a basis of $`F`. The smooth sections
of the complexification $`\mathbb{C} \otimes V` are read in a chart through a real frame $`t` along
$`b`, as functions with values in $`\mathbb{C}^{\iota}`
({name}`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`,
{name}`OpenPartialHomeomorph.sectionComplexCutoffPullback`), while the Sobolev scale of the complex
bundle $`\mathbb{C} \otimes V` reads them through the complexified frames along the complexified
basis $`b_{\mathbb{C}}` ({name}`Module.Basis.complexification`). This file compares the chart
quantizations of matrix symbols in the two readings.

A matrix symbol $`A` on $`\mathbb{C}^{\iota}` is transported to $`F_{\mathbb{C}}` by the coordinates
along $`b_{\mathbb{C}}`, and the entries of the transported symbol along $`b_{\mathbb{C}}` are those
of $`A` ({name}`TauCeti.Symbol.sum_quantizeSchwartzValue_map_entryMap_equivFunL`). Hence the chart
quantization on the Sobolev scale of the transported symbols, through the complexified frames, is on
smooth sections the operator $`u \mapsto \sum_i` (the pullback through $`\theta_i` of
$`\operatorname{Op}(A_i) (\psi_{0i} \cdot t_i(u \circ e_i^{-1}))`) built from the real frames
({forward}`TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`).

## Main results

* {forward}`TauCeti.sectionChartSobolevQuantization_map_toSectionChartSobolevSpace`: the chart
  quantization on the Sobolev scale of transported matrix symbols, on smooth sections of
  $`\mathbb{C} \otimes V`.
* {forward}`TauCeti.sectionChartSobolevQuantization_map_eq_sectionChartSobolevInclusion`: the chart
  quantization of the symbols $`\chi_i(x) \cdot id`, with $`\chi_i = 1` on the supports of the
  cutoffs, is the inclusion of Sobolev spaces.
-/

public section

noncomputable section

open Bundle Finset Set OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap TensorProduct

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

/-! ### Chart quantizations of transported symbols on smooth sections -/

section Smooth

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
  (t : γ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  (ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)

/-- *Chart quantizations of matrix symbols on the sections of $`\mathbb{C} \otimes V`.* Read
$`H^r(M; \mathbb{C} \otimes V)` through chart and frame data whose cutoffs add up to $`1`. Let
$`A_i` be symbols with values in matrices $`\mathbb{C}^{\iota} \to \mathbb{C}^{\iota}` and compact
spatial support in charts $`e_i`, over whose sources {lean}`V` has frames $`t_i`, and let $`\rho_i`
be supported in the base set of $`t_i` and equal to $`1` on
$`e_i^{-1}(\operatorname{supp}(\theta_i))` and $`e_i^{-1}(\operatorname{supp}(\psi_{0i}))`.
Transported to $`F_{\mathbb{C}}` by the coordinates along the complexified basis {lean}`b`, their
chart quantization on the Sobolev scale through $`\theta_i`, $`\psi_{0i}` and the complexified
frames sends a smooth section {lean}`u` of $`\mathbb{C} \otimes V` to the sum over $`i` of the
pullbacks through $`\theta_i` of $`\operatorname{Op}(A_i) (\psi_{0i} \cdot t_i(u \circ e_i^{-1}))`,
read with the real frames $`t_i` ({name}`OpenPartialHomeomorph.sectionComplexCutoffPullback`). -/
theorem sectionChartSobolevQuantization_map_toSectionChartSobolevSpace
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    (θ ψ₀ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ i ((e i).symm y) = 1) {m : ℝ}
    (A : γ → Symbol n (ι → ℂ) (ι → ℂ) m) (hA : ∀ i, (A i).HasCompactSpatialSupport) (r : ℝ)
    (u : Γℂ) :
    sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ ψ₀
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (A i).map Φ) (fun i ↦ (hA i).map Φ) r
        (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification r u) =
      toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (r - m)
        (∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (A i).coefficient
            ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ₀ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _))) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he₀ t₀ hρ₀ b.complexification he₀
    φ₀ t₀ ρ₀ hρ₀ b.complexification
    he θ ψ₀ _ ρ _ _ ρ _ hφ₀ hρ₀φ₀]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext x
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ (e i).source
  · rw [sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection b (he i) (t i) (ht i)
      (ρ i) (Trivialization.subset_baseSet_complexification t hρ i) (θ i) (hρθ i) _ hx]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [complexCutoffPullback_apply_of_mem _ _ _ hx, ContMDiffMap.coe_ofContDiff,
      cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification b (he i) (t i) (ht i) (ρ i)
        (Trivialization.subset_baseSet_complexification t hρ i) (ψ₀ i) (hρψ₀ i), ← Finset.sum_smul,
      ← Finset.mul_sum,
      Symbol.sum_quantizeSchwartzValue_map_entryMap_equivFunL, Complex.real_smul]
  · simp [complexCutoffPullback_apply_of_notMem _ _ _ hx,
      sectionComplexCutoffPullback_apply_of_notMem _ _ _ _ _ _ hx]

include ht in
/-- *The identity as a chart quantization on the sections of $`\mathbb{C} \otimes V`.* Let the
cutoffs $`\varphi_i` read on {lean}`M` add up to $`1`, and let $`\theta_i` and $`\chi_i` equal $`1`
on the support of $`\varphi_i`. If the matrix symbols $`A_i` of order $`m \ge 0` are
$`\chi_i(x) \cdot id`, then their chart quantization
$`H^r(M; \mathbb{C} \otimes V) \to H^{r - m}(M; \mathbb{C} \otimes V)` through the $`\theta_i`, the
$`\varphi_i` and the complexified frames is the inclusion
$`H^r(M; \mathbb{C} \otimes V) \subseteq H^{r - m}(M; \mathbb{C} \otimes V)`:
$`\operatorname{Op}(A_i)` is multiplication by $`\chi_i`, and the $`\varphi_i` add up to $`1`. This
is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic")}`TauCeti.chartSobolevQuantization_eq_chartSobolevInclusion`.
-/
theorem sectionChartSobolevQuantization_map_eq_sectionChartSobolevInclusion
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    {θ φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {χ : γ → CoordinateSpace n → ℝ}
    (hφχ : ∀ i, ∀ x ∈ tsupport (φ i), χ i x = 1) (hφθ : ∀ i, ∀ x ∈ tsupport (φ i), θ i x = 1)
    {m : ℝ} (hm : 0 ≤ m) {A : γ → Symbol n (ι → ℂ) (ι → ℂ) m}
    (hA : ∀ i, (A i).HasCompactSpatialSupport)
    (hAχ : ∀ i x ξ, (A i).coefficient (x, ξ) = χ i x • ContinuousLinearMap.id ℂ (ι → ℂ)) (r : ℝ) :
    sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ φ
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ (A i).map Φ) (fun i ↦ (hA i).map Φ) r =
      sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (sub_le_self r hm) := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
    hρ₀φ₀ θ φ hρθ (fun i y hy ↦ hρθ i y (tsupport_subset_tsupport_of_forall_eq_one (hφθ i) hy))
    A hA]
  simp only [LinearMap.rangeClosureMap_toRangeClosure]
  congr 1
  -- `Op(Aᵢ)` is multiplication by `χᵢ`, which is `1` where the reading through `φᵢ` is nonzero.
  have hQ (i : γ) : ContMDiffMap.ofContDiff (quantizeSchwartzValue (A i).coefficient
      ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
        (Symbol.contDiff_quantizeSchwartzValue _ _) =
      ContMDiffMap.ofContDiff ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b
        (φ i) u) (((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b
          (φ i) u).smooth ⊤) := by
    ext1 y
    simp only [ContMDiffMap.coe_ofContDiff]
    rw [quantizeSchwartzValue_congr_left (b := fun p ↦ χ i p.1 • ContinuousLinearMap.id ℂ (ι → ℂ))
      (fun ξ ↦ hAχ i y ξ), quantizeSchwartzValue_comp_fst (fun y ↦ χ i y • _)]
    by_cases hy : y ∈ tsupport (φ i)
    · simp [hφχ i y hy]
    · ext j
      simp [image_eq_zero_of_notMem_tsupport hy]
  ext x
  simp only [hQ, ContMDiffSection.coe_sum, Finset.sum_apply,
    sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply (he _) (t _) (ht _) b
      (hφθ _), ← Finset.sum_smul, hφ, one_smul]

end Smooth

end TauCeti
