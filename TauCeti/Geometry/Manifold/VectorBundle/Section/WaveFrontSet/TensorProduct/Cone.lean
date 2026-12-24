/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ScalarTensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# The wave front set of a tensor product of scalar distributions on manifolds in a fixed cone

Let $`M` and $`N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces $`E` and $`E'`, with $`M \times N` given the Euclidean product model
{name}`ModelWithCorners.prodWithLp` of $`I` and $`J` on {forward_lean}`WithLp 2 (E × E')`, and let
$`\Gamma_1` and $`\Gamma_2` be sets of covectors of $`M` and $`N`. A covector $`\zeta` at $`(x, y)`
restricts to the covectors $`\zeta \circ \iota_1` at $`x` and $`\zeta \circ \iota_2` at $`y`, for
the inclusions $`\iota_1 = \operatorname{inlL2}(\mathbb{R}, E, E')` and
$`\iota_2 = \operatorname{inrL2}(\mathbb{R}, E, E')`. The tensor cone

$`\Gamma_1 \boxtimes \Gamma_2 = \{((x, y), \zeta) \mid \zeta \neq 0,\ \zeta \circ \iota_1 = 0 \text{ or } (x, \zeta \circ \iota_1) \in \Gamma_1,\ \zeta \circ \iota_2 = 0 \text{ or } (y, \zeta \circ \iota_2) \in \Gamma_2\}`
({forward}`TauCeti.BundleDistribution.tensorCone`)

contains the wave front set of the tensor product $`S \otimes T` of scalar distributions
({name}`TauCeti.BundleDistribution.tensorProduct`) whenever
$`\operatorname{WF}(S) \subseteq \Gamma_1` and $`\operatorname{WF}(T) \subseteq \Gamma_2`
({forward}`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`, Hörmander I,
Theorem 8.2.9). Unlike the bound
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct")}`TauCeti.BundleTest.waveFrontSet_tensorProductWithLp_subset`
for distribution densities, it does not involve the supports of $`S` and $`T`: it depends only on
$`\Gamma_1` and $`\Gamma_2`, so it is the fixed target cone of the tensor product on Hörmander's
spaces $`\mathcal{D}'_{\Gamma}`.

The preferred chart of $`M \times N` at $`\alpha` agrees on its source with the product of the
preferred charts at the first component of $`\alpha` and the second component of $`\alpha`
({name}`TauCeti.scalarDensityChart_prodWithLp_eqOnSource`), so it reads a covector $`\zeta` as the
pair of the readings of $`\zeta \circ \iota_1` and $`\zeta \circ \iota_2`
({forward}`TauCeti.BundleDistribution.readCovector_prodWithLp`). Hence the reading of
$`\Gamma_1 \boxtimes \Gamma_2` in that chart is the part over the chart target of the Euclidean
tensor cone ({name}`TauCeti.tensorCone`) of the readings of $`\Gamma_1` and $`\Gamma_2`
({forward}`TauCeti.BundleDistribution.chartCone_tensorCone`). The reading of $`S \otimes T` is a
nonzero multiple of the Euclidean tensor product of the readings of $`S` and $`T`
({name}`TauCeti.BundleDistribution.chartReading_tensorProduct`), so the wave front set bound is the
Euclidean bound {name}`Distribution.waveFrontSet_transportCLM_tensorProduct_subset_tensorCone` read
in charts.

If $`\Gamma_1` and $`\Gamma_2` are closed in the complements of the zero sections, so is
$`\Gamma_1 \boxtimes \Gamma_2` ({forward}`TauCeti.BundleDistribution.isOpen_diff_tensorCone`), read
in a chart from the Euclidean statement {name}`TauCeti.isOpen_diff_tensorCone`. So the space
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)` is of the same kind as
$`\mathcal{D}'_{\Gamma_1}(M)` and $`\mathcal{D}'_{\Gamma_2}(N)`.

## Main declarations

* {forward}`TauCeti.BundleDistribution.tensorCone`: the cone $`\Gamma_1 \boxtimes \Gamma_2`, with
  {forward (full := TauCeti.BundleDistribution.mem_tensorCone)}`mem_tensorCone`,
  {forward (full := TauCeti.BundleDistribution.tensorCone_mono)}`tensorCone_mono`, and the cone
  properties
  {forward (full := TauCeti.BundleDistribution.ne_zero_of_mem_tensorCone)}`ne_zero_of_mem_tensorCone`
  and {forward (full := TauCeti.BundleDistribution.smul_mem_tensorCone)}`smul_mem_tensorCone`.
* {forward}`TauCeti.BundleDistribution.comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone`: the
  tensor cone of two sets of covectors with no opposite covectors misses the normal set of the
  diagonal.
* {forward}`TauCeti.BundleDistribution.readCovector_prodWithLp`: covectors read in a preferred chart
  of $`M \times N`.
* {forward}`TauCeti.BundleDistribution.chartCone_tensorCone`: the reading of
  $`\Gamma_1 \boxtimes \Gamma_2` in a chart is the Euclidean tensor cone of the readings.
* {forward}`TauCeti.BundleDistribution.isOpen_diff_tensorCone`: closedness of
  $`\Gamma_1 \boxtimes \Gamma_2`.
* {forward}`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`: Hörmander's
  bound for the wave front set of the tensor product, with the fixed cone
  $`\Gamma_1 \boxtimes \Gamma_2`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 after
  Theorem 8.2.4 (wave front sets on a manifold).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 4.6.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace WithLp InnerProductSpace OpenPartialHomeomorph
open scoped Manifold ContDiff Distributions

namespace TauCeti.BundleDistribution

/-! ### The tensor cone -/

section Cone

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The cone $`\Gamma_1 \boxtimes \Gamma_2` of the nonzero covectors $`\zeta` at points $`(x, y)` of
$`M \times N`, for the Euclidean product model, whose restriction $`\zeta \circ \iota_1` to $`T_x M`
is $`0` or a covector of {lean}`Γ₁` at $`x`, and whose restriction $`\zeta \circ \iota_2` to
$`T_y N` is $`0` or a covector of {lean}`Γ₂` at $`y`. When {lean}`Γ₁` and {lean}`Γ₂` contain the
wave front sets of $`S` and $`T`, it contains that of the tensor product $`S \otimes T`
({forward}`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`), and it depends
only on {lean}`Γ₁` and {lean}`Γ₂`. This is the manifold version of {name}`TauCeti.tensorCone`. -/
def tensorCone (Γ₁ : Set (CotangentBundle I M)) (Γ₂ : Set (CotangentBundle J N)) :
    Set (CotangentBundle (I.prodWithLp J) (M × N)) :=
  {p | p.snd ≠ 0 ∧
    (p.snd ∘L inlL2 ℝ E E' = 0 ∨ TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ Γ₁) ∧
    (p.snd ∘L inrL2 ℝ E E' = 0 ∨ TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ Γ₂)}

variable {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}

@[simp]
theorem mem_tensorCone {p : CotangentBundle (I.prodWithLp J) (M × N)} :
    p ∈ tensorCone Γ₁ Γ₂ ↔ p.snd ≠ 0 ∧
      (p.snd ∘L inlL2 ℝ E E' = 0 ∨ TotalSpace.mk p.proj.1 (p.snd ∘L inlL2 ℝ E E') ∈ Γ₁) ∧
      (p.snd ∘L inrL2 ℝ E E' = 0 ∨ TotalSpace.mk p.proj.2 (p.snd ∘L inrL2 ℝ E E') ∈ Γ₂) :=
  Iff.rfl

/-- {lean}`tensorCone Γ₁ Γ₂` is monotone in {lean}`Γ₁` and in {lean}`Γ₂`. -/
theorem tensorCone_mono {Γ₁' : Set (CotangentBundle I M)} {Γ₂' : Set (CotangentBundle J N)}
    (h₁ : Γ₁ ⊆ Γ₁') (h₂ : Γ₂ ⊆ Γ₂') : tensorCone Γ₁ Γ₂ ⊆ tensorCone Γ₁' Γ₂' :=
  fun _ ⟨h0, hξ, hη⟩ ↦ ⟨h0, hξ.imp_right (@h₁ _), hη.imp_right (@h₂ _)⟩

/-- The covectors of {lean}`tensorCone Γ₁ Γ₂` are nonzero. -/
theorem ne_zero_of_mem_tensorCone {p : CotangentBundle (I.prodWithLp J) (M × N)}
    (hp : p ∈ tensorCone Γ₁ Γ₂) : p.snd ≠ 0 :=
  hp.1

/-- {lean}`tensorCone Γ₁ Γ₂` is a cone when {lean}`Γ₁` and {lean}`Γ₂` are. -/
theorem smul_mem_tensorCone
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
    {p : CotangentBundle (I.prodWithLp J) (M × N)} (hp : p ∈ tensorCone Γ₁ Γ₂) {t : ℝ}
    (ht : 0 < t) : TotalSpace.mk p.proj (t • p.snd) ∈ tensorCone Γ₁ Γ₂ := by
  obtain ⟨h0, hξ, hη⟩ := hp
  -- Restricting to a factor commutes with scaling.
  have h₁ : ((t • p.snd) ∘L inlL2 ℝ E E' : E →L[ℝ] ℝ) = t • (p.snd ∘L inlL2 ℝ E E') :=
    ContinuousLinearMap.smul_comp _ _ _
  have h₂ : ((t • p.snd) ∘L inrL2 ℝ E E' : E' →L[ℝ] ℝ) = t • (p.snd ∘L inrL2 ℝ E E') :=
    ContinuousLinearMap.smul_comp _ _ _
  exact ⟨smul_ne_zero ht.ne' h0, h₁ ▸ smul_eq_zero_or_mem hcone₁ hξ ht,
    h₂ ▸ smul_eq_zero_or_mem hcone₂ hη ht⟩

end Cone

/-! ### The tensor cone over the diagonal -/

section Diagonal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Γ₁ Γ₂ : Set (CotangentBundle I M)}

/-- *The tensor cone meets the normal set of the diagonal only at opposite covectors.* Let
{lean}`Γ₁` and {lean}`Γ₂` be sets of covectors of {lean}`M` with no opposite covectors: if
$`(x, \xi) \in \Gamma_1` then $`(x, -\xi) \notin \Gamma_2`. Then no covector $`\zeta` of the tensor
cone $`\Gamma_1 \boxtimes \Gamma_2` at a point $`(x, x)` of the diagonal satisfies
$`\zeta \circ D \Delta(x) = 0`. Indeed $`\zeta \circ D \Delta(x)` is the sum
$`\zeta \circ \iota_1 + \zeta \circ \iota_2` of the restrictions of $`\zeta` to the two factors, so
it vanishes only if $`\zeta \circ \iota_2 = -(\zeta \circ \iota_1)`, and then both restrictions are
nonzero since $`\zeta` is. -/
theorem comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone
    (h : ∀ x (ξ : TangentSpace I x →L[ℝ] ℝ), TotalSpace.mk x ξ ∈ Γ₁ →
      TotalSpace.mk x (-ξ) ∉ Γ₂) :
    ∀ p ∈ tensorCone Γ₁ Γ₂, ∀ x, diagonalWithLp I M x = p.proj →
      p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 := by
  rintro ⟨q, ζ⟩ hp x rfl hζ
  obtain ⟨hζ0, h₁, h₂⟩ := mem_tensorCone.1 hp
  -- `ζ` is a linear form on `WithLp 2 (E × E)`, the tangent space at `(x, x)` for the Euclidean
  -- product model; `ζ'` is `ζ` with this domain.
  let ζ' : WithLp 2 (E × E) →L[ℝ] ℝ := ζ
  have hsplit (a b : E) : ζ' (toLp 2 (a, b)) = ζ' (inlL2 ℝ E E a) + ζ' (inrL2 ℝ E E b) := by
    simp [← map_add, ← toLp_add]
  -- `ζ ∘ D Δ(x)` is the sum of the restrictions of `ζ` to the two factors.
  have hdiag (v : E) : ζ' (inlL2 ℝ E E v) + ζ' (inrL2 ℝ E E v) = 0 :=
    (hsplit v v).symm.trans ((congrArg ζ' (mfderiv_diagonalWithLp_apply (I := I) x v)).symm.trans
      (DFunLike.congr_fun hζ v))
  have hsum : ζ ∘L inrL2 ℝ E E = -(ζ ∘L inlL2 ℝ E E) :=
    ContinuousLinearMap.ext fun v ↦ eq_neg_of_add_eq_zero_right (hdiag v)
  -- Both restrictions are nonzero, since `ζ` is.
  have hl : ζ ∘L inlL2 ℝ E E ≠ 0 := fun hl ↦ hζ0 (ContinuousLinearMap.ext_inlL2_inrL2 (f := ζ')
    (g := 0) (hl.trans (ContinuousLinearMap.zero_comp _).symm)
    ((hsum.trans (neg_eq_zero.2 hl)).trans (ContinuousLinearMap.zero_comp _).symm))
  have hr : ζ ∘L inrL2 ℝ E E ≠ 0 := by
    rw [hsum]
    exact neg_ne_zero.2 hl
  exact h x _ (h₁.resolve_left hl) (hsum ▸ h₂.resolve_left hr)

end Diagonal

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}

/-! ### The tensor cone in charts -/

section Chart

/-- *Covectors read in a preferred chart of a product.* In the preferred chart of $`M \times N` at
{lean}`α`, a covector {lean}`ζ` at {lean}`q` is read as the pair of the readings, in the preferred
charts at {lean}`α.1` and {lean}`α.2`, of its restrictions $`\zeta \circ \iota_1` to $`T_{q_1} M`
and $`\zeta \circ \iota_2` to $`T_{q_2} N`. -/
theorem readCovector_prodWithLp {α q : M × N}
    (hq : q ∈ (scalarDensityChart (I.prodWithLp J) α).source)
    (ζ : TangentSpace (I.prodWithLp J) q →L[ℝ] ℝ) :
    readCovector (I.prodWithLp J) α q ζ =
      toLp 2 (readCovector I α.1 q.1 (ζ ∘L inlL2 ℝ E E'),
        readCovector J α.2 q.2 (ζ ∘L inrL2 ℝ E E')) := by
  have heq := scalarDensityChart_prodWithLp_eqOnSource (I := I) (J := J) α
  set c := (scalarDensityChart I α.1).prodWithLp (scalarDensityChart J α.2)
  have hqc : q ∈ c.source := heq.source_eq ▸ hq
  have hval : scalarDensityChart (I.prodWithLp J) α q = c q := heq.eqOn hq
  -- The inverses of the two charts agree on the common target, a neighbourhood of `c q`.
  have hsymm : mfderiv 𝓘(ℝ, WithLp 2 (E × E')) (I.prodWithLp J)
      (scalarDensityChart (I.prodWithLp J) α).symm (scalarDensityChart (I.prodWithLp J) α q) =
      mfderiv 𝓘(ℝ, WithLp 2 (E × E')) (I.prodWithLp J) c.symm (c q) := by
    rw [hval]
    refine Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem
      (c.open_target.mem_nhds (c.map_source hqc)) fun z hz ↦ ?_)
    exact heq.symm_eqOn_target (heq.target_eq ▸ hz)
  rw [readCovector_def, hsymm, toDual_symm_comp_mfderiv_prodWithLp_symm
    (c := scalarDensityChart I α.1) (d := scalarDensityChart J α.2)
    (contMDiffOn_baseSetChart_symm _ α.1) (contMDiffOn_baseSetChart_symm _ α.2) hqc ζ,
    readCovector_def, readCovector_def]
  -- The two sides agree up to unfolding of implicit arguments, which the reducible `rfl` closing
  -- `rw` does not perform.
  rfl

/-- *The tensor cone in charts.* The reading of $`\Gamma_1 \boxtimes \Gamma_2` in the preferred
chart of $`M \times N` at {lean}`α` is the part over the chart target of the Euclidean tensor cone
of the readings of {lean}`Γ₁` at {lean}`α.1` and of {lean}`Γ₂` at {lean}`α.2`. -/
@[simp]
theorem chartCone_tensorCone (α : M × N) :
    chartCone (I.prodWithLp J) (tensorCone Γ₁ Γ₂) α =
      TauCeti.tensorCone (chartCone I Γ₁ α.1) (chartCone J Γ₂ α.2) ∩
        (scalarDensityChart (I.prodWithLp J) α).target ×ˢ univ := by
  ext ⟨z, ζ⟩
  constructor
  · intro hz
    obtain ⟨⟨q, ζ'⟩, ⟨hζ0, hξ, hη⟩, hq, hqz⟩ := mem_chartCone_iff.1 hz
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hqz
    have hq' := hq
    rw [(scalarDensityChart_prodWithLp_eqOnSource α).source_eq, prodWithLp_source] at hq'
    refine ⟨TauCeti.mem_tensorCone.2 ⟨mt (readCovector_eq_zero_iff hq).1 hζ0, ?_, ?_⟩,
      (scalarDensityChart (I.prodWithLp J) α).map_source hq, mem_univ _⟩
    · rw [readCovector_prodWithLp hq, scalarDensityChart_prodWithLp_apply]
      exact (eq_zero_or_mem_chartCone_iff hq'.1).2 hξ
    · rw [readCovector_prodWithLp hq, scalarDensityChart_prodWithLp_apply]
      exact (eq_zero_or_mem_chartCone_iff hq'.2).2 hη
  · rintro ⟨hζ, hz, -⟩
    obtain ⟨hζ0, hξ, hη⟩ := TauCeti.mem_tensorCone.1 hζ
    -- Write `z = c_α q` and `ζ` as the reading of a covector `ζ'` at `q`.
    set c := scalarDensityChart (I.prodWithLp J) α
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ c.source, c q = z := ⟨_, c.map_target hz, c.right_inv hz⟩
    obtain ⟨ζ', rfl⟩ := readCovector_surjective hq ζ
    have hq' := hq
    rw [(scalarDensityChart_prodWithLp_eqOnSource α).source_eq, prodWithLp_source] at hq'
    rw [readCovector_prodWithLp hq] at hζ0 hξ hη
    simp only [c, scalarDensityChart_prodWithLp_apply, toLp_fst, toLp_snd] at hξ hη
    refine mem_chartCone_iff.2 ⟨⟨q, ζ'⟩, ⟨mt (readCovector_eq_zero_iff hq).2 ?_,
      (eq_zero_or_mem_chartCone_iff hq'.1).1 hξ, (eq_zero_or_mem_chartCone_iff hq'.2).1 hη⟩, hq,
      rfl⟩
    rwa [readCovector_prodWithLp hq]

/-- *The tensor cone is closed.* If {lean}`Γ₁` and {lean}`Γ₂` are closed in the complements of the
zero sections of {lean}`M` and {lean}`N`, then {lean}`tensorCone Γ₁ Γ₂` is closed in the complement
of the zero section of $`M \times N`. -/
theorem isOpen_diff_tensorCone
    (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
    (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂)) :
    IsOpen (zeroSectionCompl (WithLp 2 (E × E') →L[ℝ] ℝ)
      (fun q : M × N ↦ TangentSpace (I.prodWithLp J) q →L[ℝ] ℝ) \ tensorCone Γ₁ Γ₂) :=
  -- In the preferred chart at `α`, the tensor cone is the part over the chart target of the
  -- Euclidean tensor cone of the readings, which is closed.
  isOpen_diff_of_isOpen_diff_chartCone fun α ↦ by
    have h := TauCeti.isOpen_diff_tensorCone (scalarDensityChart (I.prodWithLp J) α).open_target
      (fun z hz ↦ by
        rw [scalarDensityChart_prodWithLp_target] at hz
        exact hz) (isOpen_diff_chartCone hΓ₁ α.1) (isOpen_diff_chartCone hΓ₂ α.2)
    rw [chartCone_tensorCone]
    convert h using 1
    ext ⟨z, ζ⟩
    simp only [mem_sdiff, mem_prod, mem_inter_iff, mem_univ, and_true]
    tauto

end Chart

/-! ### The wave front set of a tensor product -/

variable [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E']

/-- *The wave front set of a tensor product in a fixed cone* (Hörmander I, Theorem 8.2.9). If
$`\operatorname{WF}(S) \subseteq \Gamma_1` and $`\operatorname{WF}(T) \subseteq \Gamma_2`, then the
wave front set of the tensor product $`S \otimes T` of scalar distributions lies in the cone
{lean}`tensorCone Γ₁ Γ₂`, which does not depend on {lean}`S` and {lean}`T`. -/
theorem waveFrontSet_tensorProduct_subset_tensorCone {S : BundleDistribution I M ℝ (Trivial M ℝ)}
    {T : BundleDistribution J N ℝ (Trivial N ℝ)} (hS : BundleTest.waveFrontSet I S ⊆ Γ₁)
    (hT : BundleTest.waveFrontSet J T ⊆ Γ₂) :
    BundleTest.waveFrontSet (I.prodWithLp J) (S.tensorProduct T) ⊆ tensorCone Γ₁ Γ₂ := by
  rintro ⟨q, ζ⟩ hp
  obtain ⟨hζ0, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  have hq : q ∈ (scalarDensityChart (I.prodWithLp J) q).source := mem_baseSetChart_source _ q
  -- Read `ζ` in the preferred chart at `q`: it is a covector of the wave front set of the reading
  -- of `S ⊗ T`, a nonzero multiple of the Euclidean tensor product of the readings of `S` and `T`.
  have hmem : (scalarDensityChart (I.prodWithLp J) q q, readCovector (I.prodWithLp J) q q ζ) ∈
      ((S.tensorProduct T).chartReading q).waveFrontSet :=
    Distribution.mem_waveFrontSet_iff.2 ⟨(scalarDensityChart (I.prodWithLp J) q).map_source hq,
      mt (readCovector_eq_zero_iff hq).1 hζ0, fun hsm ↦ hns
        ((isMicrolocallySmoothAt_iff_chartReading _ q hq ζ).2 (by rwa [readCovector_def] at hsm))⟩
  rw [chartReading_tensorProduct, ← Complex.coe_smul (E := 𝓓'(_, ℂ)), Distribution.waveFrontSet_smul
    (Complex.ofReal_ne_zero.2 (tensorProductScale_ne_zero E E'))] at hmem
  have hE := Distribution.waveFrontSet_transportCLM_tensorProduct_subset_tensorCone _ _
    (Opens.coe_prod _ _) _ ((waveFrontSet_chartReading_subset_chartCone S q.1).trans
      (chartCone_mono hS q.1)) ((waveFrontSet_chartReading_subset_chartCone T q.2).trans
      (chartCone_mono hT q.2)) hmem
  have hC : (scalarDensityChart (I.prodWithLp J) q q, readCovector (I.prodWithLp J) q q ζ) ∈
      chartCone (I.prodWithLp J) (tensorCone Γ₁ Γ₂) q := by
    rw [chartCone_tensorCone]
    exact ⟨hE, (scalarDensityChart (I.prodWithLp J) q).map_source hq, mem_univ _⟩
  obtain ⟨ζ', hζ', hread⟩ := exists_of_mem_chartCone_of_mem_source hq hC
  rwa [readCovector_injective hq hread] at hζ'

end TauCeti.BundleDistribution
