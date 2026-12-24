/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Product cutoffs on a product of manifolds

Let $`M` and $`N` be real manifolds modelled on $`\mathbb{R}^n` and $`\mathbb{R}^m`, and chart
$`M \times N` on $`\mathbb{R}^{n+m}` by {name}`TauCeti.prodEuclideanChartedSpace`. Charts $`e` of
$`M` and $`e'` of $`N` give the product chart $`\operatorname{prodEuclidean}(e, e')` of
$`M \times N`, $`(x, y) \mapsto \Phi(e(x), e'(y))` with $`\Phi` the identification
{lean}`(EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm` of $`\mathbb{R}^n \times \mathbb{R}^m` with
$`\mathbb{R}^{n+m}`.

Cutoffs $`\psi` on the target of $`e` and $`\varphi` on the target of $`e'` give the *product
cutoff* $`\operatorname{prodEuclideanCutoff}(e, e', \psi, \varphi)`, the test function
$`z \mapsto \psi z_1 \varphi z_2` on the target of the product chart, where
$`(z_1, z_2) = \Phi^{-1} z`. Pulled back to $`M \times N` it is the product of the pullbacks of
$`\psi` and $`\varphi`
({forward}`OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_one_apply`). So families of
cutoffs whose pullbacks add up to $`1` on $`M` and on $`N` give, indexed by pairs, a family of
product cutoffs whose pullbacks add up to $`1` on $`M \times N`
({forward}`OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply`). Cutoffs
$`\Xi_1` and $`\Xi_2` equal to $`1` on the supports of $`\psi` and $`\varphi` give a product cutoff
equal to $`1` on the support of the product of $`\psi` and $`\varphi`
({forward}`OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one`), also when pulled back to
$`M \times N` ({forward}`OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_eq_one`). The
chart reading $`z \mapsto \theta(z) \cdot u(\operatorname{prodEuclidean}(e, e')^{-1}(z))` of a
product function $`u(x, y) = f(x) g(y)` through a product cutoff is the tensor product of the
readings of $`f` and $`g`, read through $`\Phi^{-1}`
({forward}`OpenPartialHomeomorph.cutoffPushforwardSchwartz_prodEuclideanCutoff_apply`). Conversely,
a function $`z \mapsto f z_1 g z_2` on $`\mathbb{R}^{n+m}` pulled back to $`M \times N` through a
product cutoff is the product of the pullbacks of $`f` through $`\psi` and of $`g` through
$`\varphi` ({forward}`OpenPartialHomeomorph.complexCutoffPullback_prodEuclideanCutoff_apply`).

These are the chart data, cutoffs and readings in which operators on $`M` and on $`N`, read in
charts of the factors, are compared with operators on $`M \times N`, such as the external products
$`P \otimes 1` and $`1 \otimes Q`.

## Main definitions

* {forward}`OpenPartialHomeomorph.prodEuclideanCutoff`: the product cutoff
  $`z \mapsto \psi z_1 \varphi z_2`.
-/

public section

noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap

namespace OpenPartialHomeomorph

section Cutoff

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  (e : OpenPartialHomeomorph M (CoordinateSpace n))
  (e' : OpenPartialHomeomorph N (CoordinateSpace m))

/-- {lean}`(EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm` maps {lean}`e.target ×ˢ e'.target` into
the target of the product chart. -/
private theorem mapsTo_finAddEquivProd_symm_prodEuclidean_target :
    MapsTo (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm
      (e.target ×ˢ e'.target) (e.prodEuclidean e').target := by
  intro p hp
  simpa [prodEuclidean_target] using hp

/-- The *product cutoff* of cutoffs {lean}`ψ` on the target of the chart {lean}`e` of {lean}`M` and
{lean}`φ` on the target of the chart {lean}`e'` of {lean}`N`: the test function
$`z \mapsto \psi z_1 \varphi z_2` on the target of the product chart {lean}`e.prodEuclidean e'`,
where $`(z_1, z_2)` the image of $`z` under {name}`EuclideanSpace.finAddEquivProd`. It is the tensor
product {name}`TestFunction.prodSMulCLM` of {lean}`ψ` and {lean}`φ`, transported along
{lean}`(EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm`. -/
def prodEuclideanCutoff (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    𝓓(⟨(e.prodEuclidean e').target, (e.prodEuclidean e').open_target⟩, ℝ) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm.transportTestFunction ℝ
    (V := ⟨e.target ×ˢ e'.target, e.open_target.prod e'.open_target⟩)
    (mapsTo_finAddEquivProd_symm_prodEuclidean_target e e')
    (TestFunction.prodSMulCLM φ subset_rfl ψ)

variable {e e'}

@[simp]
theorem prodEuclideanCutoff_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (z : CoordinateSpace (n + m)) :
    e.prodEuclideanCutoff e' ψ φ z =
      ψ (EuclideanSpace.finAddEquivProd z).1 * φ (EuclideanSpace.finAddEquivProd z).2 := by
  rw [prodEuclideanCutoff, ContinuousLinearEquiv.transportTestFunction_apply,
    TestFunction.prodSMulCLM_apply, ContinuousLinearEquiv.symm_symm, smul_eq_mul, mul_comm]

/-- The product cutoff is supported in
$`\Phi^{-1}(\operatorname{tsupport}(\psi) \times \operatorname{tsupport}(\varphi))`. -/
theorem tsupport_prodEuclideanCutoff_subset (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    tsupport (e.prodEuclideanCutoff e' ψ φ) ⊆
      EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ⁻¹' (tsupport ψ ×ˢ tsupport φ) := by
  have h : ⇑(e.prodEuclideanCutoff e' ψ φ) =
      ⇑(TestFunction.prodSMulCLM (V := ⟨e.target ×ˢ e'.target, e.open_target.prod e'.open_target⟩)
        φ subset_rfl ψ) ∘ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).toHomeomorph :=
    funext fun z ↦ by simp [prodEuclideanCutoff]
  rw [h, tsupport_comp_eq_preimage]
  exact preimage_mono (TestFunction.tsupport_prodSMulCLM_subset ψ)

/-- For cutoffs {lean}`ψ` and {lean}`φ` in the targets of {lean}`e` and {lean}`e'` there are cutoffs
$`\Xi_1` and $`\Xi_2` equal to $`1` on their supports, and the product cutoff of $`\Xi_1` and
$`\Xi_2` is then $`1` on the support of that of {lean}`ψ` and {lean}`φ`. -/
theorem exists_prodEuclideanCutoff_eqOn_one (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ (Ξ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (Ξ₂ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
      (∀ y ∈ tsupport ψ, Ξ₁ y = 1) ∧ (∀ y ∈ tsupport φ, Ξ₂ y = 1) ∧
        EqOn (e.prodEuclideanCutoff e' Ξ₁ Ξ₂) 1
          (Function.support (e.prodEuclideanCutoff e' ψ φ)) := by
  obtain ⟨Ξ₁, hΞ₁⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) fun _ : Unit ↦ ψ
  obtain ⟨Ξ₂, hΞ₂⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) fun _ : Unit ↦ φ
  refine ⟨Ξ₁ (), Ξ₂ (), hΞ₁ (), hΞ₂ (), fun z hz ↦ ?_⟩
  rw [Function.mem_support, prodEuclideanCutoff_apply] at hz
  rw [prodEuclideanCutoff_apply, Pi.one_apply,
    hΞ₁ () _ (subset_tsupport _ (left_ne_zero_of_mul hz)),
    hΞ₂ () _ (subset_tsupport _ (right_ne_zero_of_mul hz)), mul_one]

/-- If the product chart carries the support of the product cutoff into {lean}`s`, then every point
of its source at which the product cutoff is nonzero lies in {lean}`s`. -/
theorem mem_of_prodEuclideanCutoff_ne_zero {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} {s : Set (M × N)}
    (hs : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' ψ φ) ⊆ s) {p : M × N}
    (hp : p ∈ (e.prodEuclidean e').source) (h : ψ (e p.1) * φ (e' p.2) ≠ 0) : p ∈ s :=
  hs ⟨e.prodEuclidean e' p, subset_tsupport _ (by simpa [prodEuclidean_apply] using h),
    (e.prodEuclidean e').left_inv hp⟩

variable [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]

attribute [local instance] prodEuclideanChartedSpace

variable [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)

/-- *Pulled back to $`M \times N`, a product cutoff is the product of the pulled back cutoffs.* -/
theorem cutoffPullback_prodEuclideanCutoff_one_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (p : M × N) :
    (e.prodEuclidean e').cutoffPullback (prodEuclidean_mem_maximalAtlas he he')
        (e.prodEuclideanCutoff e' ψ φ) 1 p =
      e.cutoffPullback he ψ 1 p.1 * e'.cutoffPullback he' φ 1 p.2 := by
  by_cases hp : p ∈ e.source ×ˢ e'.source
  · rw [cutoffPullback_one_apply_of_mem _ _ (by simpa using hp),
      cutoffPullback_one_apply_of_mem he _ hp.1, cutoffPullback_one_apply_of_mem he' _ hp.2]
    simp
  · rw [cutoffPullback_apply_of_notMem _ _ _ (by simpa using hp)]
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · rw [cutoffPullback_apply_of_notMem he _ _ h, zero_mul]
    · rw [cutoffPullback_apply_of_notMem he' _ _ h, mul_zero]

/-- *Pulled back through a product cutoff, a tensor product of functions is the product of the
pullbacks.* If $`u (z) = f z_1 g z_2` on $`\mathbb{R}^{n+m}`, with $`(z_1, z_2)` the image of $`z`
under {name}`EuclideanSpace.finAddEquivProd`, then the function $`(\psi \boxtimes \varphi) u` read
on $`M \times N` through the product chart {lean}`e.prodEuclidean e'` is
$`(x, y) \mapsto ((\psi f) \circ e) x \cdot ((\varphi g) \circ e') y`, each factor extended by $`0`
off its chart source. -/
theorem complexCutoffPullback_prodEuclideanCutoff_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), CoordinateSpace m; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), CoordinateSpace (n + m); 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : ∀ z,
      u z = f (EuclideanSpace.finAddEquivProd z).1 * g (EuclideanSpace.finAddEquivProd z).2)
    (p : M × N) :
    (e.prodEuclidean e').complexCutoffPullback (prodEuclidean_mem_maximalAtlas he he')
        (e.prodEuclideanCutoff e' ψ φ) u p =
      e.complexCutoffPullback he ψ f p.1 * e'.complexCutoffPullback he' φ g p.2 := by
  by_cases hp : p ∈ e.source ×ˢ e'.source
  · rw [complexCutoffPullback_apply_of_mem _ _ _ (by simpa using hp),
      complexCutoffPullback_apply_of_mem he _ _ hp.1,
      complexCutoffPullback_apply_of_mem he' _ _ hp.2]
    simp only [prodEuclideanCutoff_apply, prodEuclidean_apply, hu,
      ContinuousLinearEquiv.apply_symm_apply, Complex.real_smul, Complex.ofReal_mul]
    ring
  · rw [complexCutoffPullback_apply_of_notMem _ _ _ (by simpa using hp)]
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · rw [complexCutoffPullback_apply_of_notMem he _ _ h, zero_mul]
    · rw [complexCutoffPullback_apply_of_notMem he' _ _ h, mul_zero]

/-- If cutoffs {lean}`Ξ₁` and {lean}`Ξ₂` equal $`1` on the supports of {lean}`ψ` and {lean}`φ`, then
their product cutoff, pulled back to $`M \times N`, equals $`1` wherever the pullbacks of {lean}`ψ`
and {lean}`φ` to {lean}`M` and {lean}`N` do not vanish. -/
theorem cutoffPullback_prodEuclideanCutoff_eq_one {ψ Ξ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ Ξ₂ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hΞ₁ : ∀ y ∈ tsupport ψ, Ξ₁ y = 1)
    (hΞ₂ : ∀ y ∈ tsupport φ, Ξ₂ y = 1) {p : M × N} (hψ : e.cutoffPullback he ψ 1 p.1 ≠ 0)
    (hφ : e'.cutoffPullback he' φ 1 p.2 ≠ 0) :
    (e.prodEuclidean e').cutoffPullback (prodEuclidean_mem_maximalAtlas he he')
      (e.prodEuclideanCutoff e' Ξ₁ Ξ₂) 1 p = 1 := by
  have h₁ : p.1 ∈ e.source := by
    by_contra h
    exact hψ (cutoffPullback_apply_of_notMem he _ _ h)
  have h₂ : p.2 ∈ e'.source := by
    by_contra h
    exact hφ (cutoffPullback_apply_of_notMem he' _ _ h)
  rw [cutoffPullback_one_apply_of_mem he _ h₁] at hψ
  rw [cutoffPullback_one_apply_of_mem he' _ h₂] at hφ
  rw [cutoffPullback_prodEuclideanCutoff_one_apply he he', cutoffPullback_one_apply_of_mem he _ h₁,
    cutoffPullback_one_apply_of_mem he' _ h₂, hΞ₁ _ (subset_tsupport _ hψ),
    hΞ₂ _ (subset_tsupport _ hφ), mul_one]

/-- *Products of partitions of unity.* If the pullbacks of the cutoffs $`\psi i` in charts $`e(i)`
of {lean}`M` add up to $`1`, and those of the cutoffs $`\varphi j` in charts $`e'(j)` of {lean}`N`
do too, then the pullbacks of the product cutoffs in the product charts add up to $`1` on
$`M \times N`. -/
theorem sum_cutoffPullback_prodEuclideanCutoff_one_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace m)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
    {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hφ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 y = 1) (p : M × N) :
    ∑ ij : ι × ι', ((e ij.1).prodEuclidean (e' ij.2)).cutoffPullback
        (prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        ((e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2)) 1 p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [cutoffPullback_prodEuclideanCutoff_one_apply (he _) (he' _)]
  rw [← Finset.sum_mul_sum, hψ, hφ, mul_one]

omit [T2Space M] [T2Space N] in
/-- *The chart reading of a product function.* Read through a product cutoff in a product chart, the
function $`(x, y) \mapsto f x g y` on $`M \times N` is the tensor product of the readings of
{lean}`f` through {lean}`ψ` in {lean}`e` and of {lean}`g` through {lean}`φ` in {lean}`e'`, composed
with {name}`EuclideanSpace.finAddEquivProd`. -/
theorem cutoffPushforwardSchwartz_prodEuclideanCutoff_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), M × N; 𝓘(ℝ, ℂ), ℂ⟯)
    (hu : ∀ p, u p = f p.1 * g p.2) (z : CoordinateSpace (n + m)) :
    (e.prodEuclidean e').cutoffPushforwardSchwartz (prodEuclidean_mem_maximalAtlas he he')
        (e.prodEuclideanCutoff e' ψ φ) u z =
      SchwartzMap.prodSMul (e.cutoffPushforwardSchwartz he ψ f)
        (e'.cutoffPushforwardSchwartz he' φ g) (EuclideanSpace.finAddEquivProd z) := by
  simp only [cutoffPushforwardSchwartz_apply, prodEuclideanCutoff_apply, prodEuclidean_symm_apply,
    hu, SchwartzMap.prodSMul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

end Cutoff

end OpenPartialHomeomorph

namespace ContMDiffMap

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]

attribute [local instance] prodEuclideanChartedSpace

/-- If $`f = 1` on the support of the cutoff {lean}`ψ` read through the chart {lean}`e`, and
$`g = 1` on that of {lean}`φ` read through {lean}`e'`, then $`(x, y) \mapsto f x g y` is $`1` on the
support of the product cutoff read through the product chart. -/
theorem prodEuclideanMul_prodEuclidean_symm_eq_one {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯} {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace m)} {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {φ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hfψ : ∀ y ∈ tsupport ψ, f (e.symm y) = 1)
    (hgφ : ∀ y ∈ tsupport φ, g (e'.symm y) = 1) :
    ∀ z ∈ tsupport (e.prodEuclideanCutoff e' ψ φ),
      f.prodEuclideanMul g ((e.prodEuclidean e').symm z) = 1 := fun z hz ↦ by
  have h := OpenPartialHomeomorph.tsupport_prodEuclideanCutoff_subset ψ φ hz
  rw [prodEuclideanMul_apply, OpenPartialHomeomorph.prodEuclidean_symm_apply, hfψ _ h.1,
    hgφ _ h.2, mul_one]

end ContMDiffMap
