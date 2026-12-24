/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# Reading functions on a manifold in a chart as Schwartz functions

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, $`e` a chart of its maximal smooth atlas and
$`\psi` a cutoff with compact support in the chart target. A complex-valued smooth function $`u` on
$`M` is read in the chart as the compactly supported smooth function $`\psi \cdot (u \circ e^{-1})`
on $`\mathbb{R}^n`, which is a Schwartz function
({forward}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). Two cutoffs in different charts are
combined on the chart overlap by the cutoff $`\varphi' \cdot (\varphi \circ e \circ e'^{-1})`
({forward}`OpenPartialHomeomorph.overlapCutoff`).

## Main definitions

* {forward}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`: a function $`u` on $`M` read in the
  chart $`e` through a cutoff $`\psi`, as the Schwartz function $`\psi \cdot (u \circ e^{-1})` on
  $`\mathbb{R}^n`.
* {forward}`OpenPartialHomeomorph.overlapCutoff`: the product
  $`\varphi' \cdot (\varphi \circ e \circ e'^{-1})` of cutoffs in two charts, read in the chart
  $`e'`.
* {forward}`OpenPartialHomeomorph.overlapTestFunction`: the overlap cutoff as a test function on the
  target of $`e'`.

## Main results

* {forward}`OpenPartialHomeomorph.overlapCutoff_spec`: the overlap cutoff is smooth with compact
  support in the source of the transition map.
* {forward}`OpenPartialHomeomorph.exists_symm_image_tsupport_subset_eq_one_overlapCutoff`: a cutoff
  in $`e'` supported over the chart overlap and equal to $`1` on the support of an overlap cutoff.
* {forward}`OpenPartialHomeomorph.tsupport_overlapCutoff_subset`: the overlap cutoff is supported
  where both cutoffs are, read through the charts.
* {forward}`OpenPartialHomeomorph.cutoffPushforwardSchwartz_mul_apply`: the reading of a product is
  the product of two readings, through cutoffs $`\psi` and $`\chi` with $`\chi = 1` on the support
  of $`\psi`.
* {forward}`OpenPartialHomeomorph.contDiff_cutoffPushforwardSchwartz_of_contMDiff`: the readings in
  a chart of a family of functions jointly smooth in a parameter and the point of $`M` are jointly
  smooth in the parameter and the position.
* {forward (full := OpenPartialHomeomorph.mulLeft_ofReal_cutoffPullback_one_complexCutoffPullback_eq_complexCutoffPullback)}`mulLeft_ofReal_cutoffPullback_one_complexCutoffPullback_eq_complexCutoffPullback`
  (in the {name}`OpenPartialHomeomorph` namespace): a cutoff $`\tau` read on $`M` absorbs a pullback
  through a cutoff equal to $`1` on the support of $`\tau`.
* {forward}`OpenPartialHomeomorph.mulLeft_ofReal_cutoffPullback_one_eq_complexCutoffPullback`:
  multiplying a function by a cutoff $`\tau` read on $`M` is pushing it forward to the chart by
  $`\tau` and pulling it back by a cutoff equal to $`1` on the support of $`\tau`.
* {forward}`OpenPartialHomeomorph.cutoffPushforwardSchwartz_complexCutoffPullback_apply_of_eq_one`:
  reading through $`\tau` the pullback of $`G` by a cutoff equal to $`1` on the support of $`\tau`
  gives $`\tau \cdot G`.
* {forward}`OpenPartialHomeomorph.complexCutoffPullback_ofContDiff_smulLeftCLM_of_eq_one`:
  multiplying a Schwartz function by a function equal to $`1` on the support of $`\chi` does not
  change its pullback through $`\chi`.
* {forward}`OpenPartialHomeomorph.smul_complexChartCompression_smulLeftCLM`: cutting a chart
  compression down by a cutoff $`\varphi`, on both sides, gives the chart compression by $`\varphi`
  and $`\varphi`.
* {forward}`OpenPartialHomeomorph.eq_zero_of_forall_cutoffPushforwardSchwartz_eq_zero`: a function
  is determined by its readings through cutoffs whose readings on $`M` add up to $`1`.
* {forward}`OpenPartialHomeomorph.sum_indicator_cutoffPushforwardSchwartz_apply`: such a function is
  recovered by gluing its readings back along the charts.
-/

public section

noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he

/-- *Reading a function in a chart.* The compactly supported smooth function
$`\psi \cdot (u \circ e^{-1})` on $`\mathbb{R}^n`, as a Schwartz function, complex-linear in the
function $`u` on {lean}`M`. -/
def cutoffPushforwardSchwartz (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ) where
  toFun u := HasCompactSupport.toSchwartzMap (f := e.complexCutoffPushforward he ψ u)
    (by
      have h : ⇑(e.complexCutoffPushforward he ψ u) = fun y ↦ ψ y • u (e.symm y) :=
        funext (e.complexCutoffPushforward_apply he ψ u)
      rw [h]
      exact ψ.hasCompactSupport.smul_right)
    (contMDiff_iff_contDiff.1 (e.complexCutoffPushforward he ψ u).contMDiff)
  map_add' u v := by
    ext y
    simp
  map_smul' c u := by
    ext y
    simp

omit [T2Space M] in
@[simp]
theorem cutoffPushforwardSchwartz_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) :
    cutoffPushforwardSchwartz he ψ u y = ψ y • u (e.symm y) :=
  e.complexCutoffPushforward_apply he ψ u y

omit [T2Space M] in
/-- *Changing the chart of a reading.* If two charts have the same inverse on the support of the
cutoff {lean}`ψ`, read as a test function on both chart targets, then reading a function through
either chart gives the same Schwartz function. -/
theorem cutoffPushforwardSchwartz_congr {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hψ : (ψ : CoordinateSpace n → ℝ) = ψ') (h : EqOn e.symm e'.symm (tsupport ψ)) :
    e.cutoffPushforwardSchwartz he ψ = e'.cutoffPushforwardSchwartz he' ψ' := by
  ext u y
  rw [cutoffPushforwardSchwartz_apply, cutoffPushforwardSchwartz_apply,
    ← complexCutoffPushforward_apply he, ← complexCutoffPushforward_apply he',
    complexCutoffPushforward_congr he he' hψ h]

/-- On the chart source, the reading $`\psi \cdot (u \circ e^{-1})` composed with the chart is
$`(\psi \circ e) u`. -/
theorem cutoffPushforwardSchwartz_apply_eq_of_mem (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {x : M} (hx : x ∈ e.source) :
    e.cutoffPushforwardSchwartz he ψ u (e x) = (e.cutoffPullback he ψ 1 x : ℂ) * u x := by
  rw [cutoffPushforwardSchwartz_apply, e.left_inv hx, cutoffPullback_one_apply_of_mem he _ hx,
    Complex.real_smul]

omit [T2Space M] in
/-- The reading $`\psi \cdot (u \circ e^{-1})` is supported in the support of {lean}`ψ`. -/
theorem support_cutoffPushforwardSchwartz_subset (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Function.support (e.cutoffPushforwardSchwartz he ψ u) ⊆ tsupport ψ := fun y hy ↦
  subset_tsupport _ fun h ↦ hy (by rw [cutoffPushforwardSchwartz_apply, h, zero_smul])

omit [T2Space M] in
/-- *Reading a product in a chart.* If the cutoff {lean}`χ` equals $`1` on the support of the cutoff
{lean}`ψ`, the reading $`\psi \cdot ((u v) \circ e^{-1})` of a product is the product of the
readings $`\psi \cdot (u \circ e^{-1})` and $`\chi \cdot (v \circ e^{-1})`. -/
theorem cutoffPushforwardSchwartz_mul_apply {ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ : ∀ y ∈ tsupport ψ, χ y = 1) (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (y : CoordinateSpace n) :
    e.cutoffPushforwardSchwartz he ψ (u * v) y =
      e.cutoffPushforwardSchwartz he ψ u y * e.cutoffPushforwardSchwartz he χ v y := by
  simp only [cutoffPushforwardSchwartz_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    Complex.real_smul]
  by_cases hy : y ∈ tsupport ψ
  · rw [hχ y hy, Complex.ofReal_one, one_mul, mul_assoc]
  · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]

omit [T2Space M] in
/-- For a family $`g(p)` of complex-valued smooth functions on {lean}`M`, jointly smooth in a
parameter $`p` of a real normed space and the point of {lean}`M`, the readings
$`(p, y) \mapsto \psi(y) g_p(e^{-1} y)` in a chart are jointly smooth on the parameter space times
$`\mathbb{R}^n`. -/
theorem contDiff_cutoffPushforwardSchwartz_of_contMDiff {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2) :
    ContDiff ℝ ∞ fun q : P × CoordinateSpace n ↦ e.cutoffPushforwardSchwartz he ψ (g q.1) q.2 := by
  simp_rw [cutoffPushforwardSchwartz_apply]
  -- On the parameter space times the chart target, `(p, y) ↦ g_p(e⁻¹ y)` is smooth.
  have hG : ContDiffOn ℝ ∞ (fun q : P × CoordinateSpace n ↦ g q.1 (e.symm q.2))
      (univ ×ˢ e.target) := by
    have h := hg.comp_contMDiffOn ((contMDiffOn_id (s := univ)).prodMap
      (contMDiffOn_symm_of_mem_maximalAtlas he))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  refine contDiff_iff_contDiffAt.2 fun q ↦ ?_
  by_cases hq : q.2 ∈ tsupport ψ
  · have hU : univ ×ˢ e.target ∈ 𝓝 q :=
      prod_mem_nhds Filter.univ_mem (e.open_target.mem_nhds (ψ.tsupport_subset hq))
    exact (ψ.contDiff.comp contDiff_snd).contDiffAt.smul (hG.contDiffAt hU)
  · -- Near `q` the cutoff `ψ` vanishes.
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (notMem_tsupport_iff_eventuallyEq.1 hq)] with q' hq'
    -- `hq'` is the membership of `q'.2` in the zero set of `ψ`.
    have hψq' : ψ q'.2 = 0 := hq'
    simp [hψq']

/-- *Absorbing a cutoff into a pullback.* Multiplying the pullback $`(\chi_1 f) \circ e` by a cutoff
{lean}`τ` read on {lean}`M` through the chart, where {lean}`χ₁` equals $`1` on the support of
{lean}`τ`, gives the pullback $`(\tau f) \circ e`. -/
theorem mulLeft_ofReal_cutoffPullback_one_complexCutoffPullback_eq_complexCutoffPullback
    {τ χ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ₁ : ∀ y ∈ tsupport τ, χ₁ y = 1)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e.cutoffPullback he τ 1))
      (e.complexCutoffPullback he χ₁ f) = e.complexCutoffPullback he τ f := by
  rw [← complexCutoffPullback_one_mul_complexCutoffPullback_of_tsupport_subset he hχ₁ f]
  ext p
  simp [complexCutoffPullback_one_apply]

/-- *Multiplying by a cutoff read through a chart.* Multiplying a function {lean}`g` on {lean}`M` by
a cutoff {lean}`τ` in the chart {lean}`e`, read on {lean}`M` as $`\tau \circ e` extended by $`0`, is
pushing {lean}`g` forward to the chart as the Schwartz function $`\tau \cdot (g \circ e^{-1})` and
pulling it back to {lean}`M` through a cutoff {lean}`χ` equal to $`1` on the support of {lean}`τ`.
-/
theorem mulLeft_ofReal_cutoffPullback_one_eq_complexCutoffPullback
    {τ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : ∀ y ∈ tsupport τ, χ y = 1)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e.cutoffPullback he τ 1)) g =
      e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff (e.cutoffPushforwardSchwartz he τ g)
        ((e.cutoffPushforwardSchwartz he τ g).smooth ⊤)) := by
  ext p
  by_cases hp : p ∈ e.source
  · rw [complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff,
      cutoffPushforwardSchwartz_apply, e.left_inv hp]
    simp only [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.ofReal_apply, cutoffPullback_one_apply_of_mem he _ hp]
    by_cases hτ : τ (e p) = 0
    · simp [hτ]
    · rw [hχ _ (subset_tsupport _ hτ), one_smul, Complex.real_smul]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hp,
      cutoffPullback_apply_of_notMem he _ _ hp]

/-- *Reading a pullback in its own chart.* The reading through a cutoff {lean}`τ` of the pullback of
a function {lean}`G` on $`\mathbb{R}^n` through a cutoff {lean}`χ` in the same chart, equal to $`1`
on the support of {lean}`τ`, is $`\tau \cdot G`. -/
theorem cutoffPushforwardSchwartz_complexCutoffPullback_apply_of_eq_one
    {τ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : ∀ y ∈ tsupport τ, χ y = 1)
    (G : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) :
    e.cutoffPushforwardSchwartz he τ (e.complexCutoffPullback he χ G) y = τ y • G y := by
  rw [cutoffPushforwardSchwartz_apply]
  by_cases hτ : τ y = 0
  · simp [hτ]
  have hy : y ∈ e.target := τ.tsupport_subset (subset_tsupport _ hτ)
  rw [complexCutoffPullback_apply_of_mem he _ _ (e.map_target hy), e.right_inv hy,
    hχ _ (subset_tsupport _ hτ), one_smul]

/-- *Reading a cut-off Schwartz function on {lean}`M`.* If $`\chi = 1` on the support of {lean}`φ`,
the Schwartz function $`\varphi u` read on {lean}`M` through {lean}`χ` is {lean}`u` read on
{lean}`M` through {lean}`φ`. -/
theorem complexCutoffPullback_ofContDiff_smulLeftCLM {φ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ : ∀ y ∈ tsupport φ, χ y = 1) (u : 𝓢(CoordinateSpace n, ℂ)) :
    e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff (SchwartzMap.smulLeftCLM ℂ ⇑φ u)
        (SchwartzMap.smooth _ ⊤)) =
      e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) := by
  have hφt : (⇑φ : CoordinateSpace n → ℝ).HasTemperateGrowth :=
    φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
  ext q
  by_cases hq : q ∈ e.source
  · simp only [complexCutoffPullback_apply_of_mem he _ _ hq, ContMDiffMap.coe_ofContDiff,
      SchwartzMap.smulLeftCLM_apply_apply hφt]
    by_cases hφq : φ (e q) = 0
    · simp [hφq]
    · rw [hχ _ (subset_tsupport _ hφq), one_smul]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hq]

/-- *A multiplier equal to $`1` near the cutoff is invisible.* If a function {lean}`θ` of temperate
growth equals $`1` on the support of {lean}`χ`, then reading the Schwartz function $`\theta u` on
{lean}`M` through {lean}`χ` is reading {lean}`u` on {lean}`M` through {lean}`χ`. -/
theorem complexCutoffPullback_ofContDiff_smulLeftCLM_of_eq_one
    {χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {θ : CoordinateSpace n → ℝ}
    (hθ : θ.HasTemperateGrowth) (hθχ : ∀ y ∈ tsupport χ, θ y = 1)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff (SchwartzMap.smulLeftCLM ℂ θ u)
        (SchwartzMap.smooth _ ⊤)) =
      e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) := by
  ext q
  by_cases hq : q ∈ e.source
  · simp only [complexCutoffPullback_apply_of_mem he _ _ hq, ContMDiffMap.coe_ofContDiff,
      SchwartzMap.smulLeftCLM_apply_apply hθ]
    by_cases hχq : χ (e q) = 0
    · simp [hχq]
    · rw [hθχ _ (subset_tsupport _ hχq), one_smul]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hq]

/-- *Compressing a chart compression.* If {lean}`χ` and {lean}`χ₂` equal $`1` on the support of
{lean}`φ`, then $`\varphi \cdot C_{\chi,\chi_2}(D)(\varphi u)` is the chart compression of {lean}`D`
by {lean}`φ` and {lean}`φ`, where $`C_{\chi,\chi_2}(D)` is the compression of {lean}`D` by {lean}`χ`
and {lean}`χ₂`. -/
theorem smul_complexChartCompression_smulLeftCLM {φ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχ : ∀ y ∈ tsupport φ, χ y = 1) (hχ₂ : ∀ y ∈ tsupport φ, χ₂ y = 1)
    (D : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n) :
    φ y • e.complexChartCompression he χ χ₂ D (ContMDiffMap.ofContDiff
        (SchwartzMap.smulLeftCLM ℂ ⇑φ u) (SchwartzMap.smooth _ ⊤)) y =
      e.complexChartCompression he φ φ D (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y := by
  rw [complexChartCompression_apply, complexChartCompression_apply,
    complexCutoffPullback_ofContDiff_smulLeftCLM he hχ₂]
  by_cases hφy : φ y = 0
  · simp [hφy]
  rw [hχ _ (subset_tsupport _ hφy), one_smul]

omit he in
/-- *A function is recovered from its readings.* If the readings $`\psi_i \circ e_i` on {lean}`M` of
finitely many cutoffs $`\psi_i` in charts $`e_i` add up to $`1`, then gluing the readings
$`\psi_i \cdot (u \circ e_i^{-1})` of a function {lean}`u` back along the charts, each extended by
$`0` outside the chart source, gives {lean}`u`. -/
theorem sum_indicator_cutoffPushforwardSchwartz_apply {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∑ i, (e i).source.indicator
      (fun p ↦ (e i).cutoffPushforwardSchwartz (he i) (ψ i) u (e i p)) x = u x := by
  calc _ = ∑ i, ((e i).cutoffPullback (he i) (ψ i) 1 x) • u x := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hx : x ∈ (e i).source
          · rw [indicator_of_mem hx, cutoffPushforwardSchwartz_apply,
              cutoffPullback_one_apply_of_mem (he i) _ hx, (e i).left_inv hx]
          · rw [indicator_of_notMem hx, cutoffPullback_apply_of_notMem (he i) _ _ hx, zero_smul]
    _ = u x := by rw [← Finset.sum_smul, hψ x, one_smul]

omit he in
/-- *A function is determined by its readings.* If the readings $`\psi_i \circ e_i` on {lean}`M` of
finitely many cutoffs $`\psi_i` in charts $`e_i` add up to $`1`, a smooth function {lean}`u` on
{lean}`M` all of whose readings $`\psi_i \cdot (u \circ e_i^{-1})` vanish is zero, since
$`u = \sum_i (\psi_i \circ e_i) u`. -/
theorem eq_zero_of_forall_cutoffPushforwardSchwartz_eq_zero {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : ∀ i, (e i).cutoffPushforwardSchwartz (he i) (ψ i) u = 0) : u = 0 := by
  ext x
  rw [← sum_indicator_cutoffPushforwardSchwartz_apply he ψ hψ u x]
  simp [hu]

section Overlap

variable {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he'

/-- The cutoff $`\varphi' \cdot (\varphi \circ e \circ e'^{-1})` on $`\mathbb{R}^n`, extended by
$`0` off the overlap of the charts: the product of a cutoff {lean}`φ'` in the chart {lean}`e'` with
a cutoff {lean}`φ` in the chart {lean}`e` read through {lean}`e'`. -/
def overlapCutoff (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : CoordinateSpace n → ℝ :=
  e'.cutoffPushforward he' φ' (e.cutoffPullback he φ 1)

/-- The overlap cutoff is the coercion of a smooth function on $`\mathbb{R}^n`. -/
theorem overlapCutoff_eq (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    overlapCutoff he he' φ' φ = ⇑(e'.cutoffPushforward he' φ' (e.cutoffPullback he φ 1)) :=
  (rfl)

theorem overlapCutoff_apply (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (x : CoordinateSpace n) :
    overlapCutoff he he' φ' φ x = φ' x * e.cutoffPullback he φ 1 (e'.symm x) := by
  rw [overlapCutoff_eq, cutoffPushforward_apply]

theorem overlapCutoff_apply_of_mem (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {x : CoordinateSpace n}
    (hx : e'.symm x ∈ e.source) :
    overlapCutoff he he' φ' φ x = φ' x * φ (e (e'.symm x)) := by
  rw [overlapCutoff_apply, cutoffPullback_one_apply_of_mem he _ hx]

theorem overlapCutoff_apply_of_notMem (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {x : CoordinateSpace n}
    (hx : x ∉ (e'.symm.trans e).source) : overlapCutoff he he' φ' φ x = 0 := by
  rw [overlapCutoff_apply]
  by_cases hx' : x ∈ e'.target
  · rw [cutoffPullback_apply_of_notMem he _ _ (x := e'.symm x) fun h ↦ hx ⟨hx', h⟩, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx' (φ'.tsupport_subset h), zero_mul]

/-- The overlap cutoff is supported in the set of points of the support of {lean}`φ'` read through
{lean}`e'` in the support of {lean}`φ` read through {lean}`e`. -/
theorem tsupport_overlapCutoff_subset (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    tsupport (overlapCutoff he he' φ' φ) ⊆ tsupport φ' ∩ e'.symm ⁻¹' (e.symm '' tsupport φ) := by
  -- This set is closed, since `e⁻¹(supp φ)` is compact.
  have hS : IsClosed (tsupport φ' ∩ e'.symm ⁻¹' (e.symm '' tsupport φ)) :=
    (e'.continuousOn_symm.mono φ'.tsupport_subset).preimage_isClosed_of_isClosed
      (isClosed_tsupport _) (e.isCompact_symm_image_tsupport φ).isClosed
  refine closure_minimal (fun x hx ↦ ?_) hS
  rw [Function.mem_support, overlapCutoff_apply, ne_eq, mul_eq_zero, not_or] at hx
  exact ⟨subset_tsupport _ hx.1, tsupport_cutoffPullback_subset he φ 1 (subset_tsupport _ hx.2)⟩

/-- The overlap cutoff is smooth, compactly supported, and supported in the source of the
transition map $`e \circ e'^{-1}`. -/
theorem overlapCutoff_spec (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ContDiff ℝ ∞ (overlapCutoff he he' φ' φ) ∧ HasCompactSupport (overlapCutoff he he' φ' φ) ∧
      tsupport (overlapCutoff he he' φ' φ) ⊆ (e'.symm.trans e).source := by
  refine ⟨overlapCutoff_eq he he' φ' φ ▸ e'.contDiff_cutoffPushforward he' φ' _,
    overlapCutoff_eq he he' φ' φ ▸ e'.hasCompactSupport_cutoffPushforward he' φ' _,
    (tsupport_overlapCutoff_subset he he' φ' φ).trans fun x ⟨hx', y, hy, hyx⟩ ↦ ?_⟩
  rw [trans_source, symm_source]
  exact ⟨φ'.tsupport_subset hx', mem_preimage.2 (hyx ▸ e.map_target (φ.tsupport_subset hy))⟩

/-- The overlap cutoff $`\varphi' \cdot (\varphi \circ e \circ e'^{-1})`
({name}`OpenPartialHomeomorph.overlapCutoff`) as a test function on the target of {lean}`e'`. -/
def overlapTestFunction (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : 𝓓(⟨e'.target, e'.open_target⟩, ℝ) where
  toFun := overlapCutoff he he' φ' φ
  contDiff' := (overlapCutoff_spec he he' φ' φ).1
  hasCompactSupport' := (overlapCutoff_spec he he' φ' φ).2.1
  tsupport_subset' := (tsupport_overlapCutoff_subset he he' φ' φ).trans fun _ hx ↦
    φ'.tsupport_subset hx.1

@[simp]
theorem coe_overlapTestFunction (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ⇑(overlapTestFunction he he' φ' φ) = overlapCutoff he he' φ' φ :=
  (rfl)

/-- Read on {lean}`M` through {lean}`e'`, the overlap test function is supported in the support of
{lean}`φ` read through {lean}`e`. -/
theorem symm_image_tsupport_overlapTestFunction_subset (φ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    e'.symm '' tsupport (overlapTestFunction he he' φ' φ) ⊆ e.symm '' tsupport φ := by
  rw [coe_overlapTestFunction]
  rintro _ ⟨x, hx, rfl⟩
  exact (tsupport_overlapCutoff_subset he he' φ' φ hx).2

/-- *Cutoffs over the chart overlap.* For cutoffs {lean}`φ` in {lean}`e` and {lean}`ρ` in
{lean}`e'`, there is a cutoff $`\chi` in {lean}`e'` with $`e'^{-1}(\operatorname{supp}(\chi))` in
the source of {lean}`e`, equal to $`1` on the support of the overlap cutoff
$`\rho \cdot (\varphi \circ e \circ e'^{-1})`. -/
theorem exists_symm_image_tsupport_subset_eq_one_overlapCutoff
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ χ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ), e'.symm '' tsupport χ ⊆ e.source ∧
      ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1 := by
  obtain ⟨-, -, hΦs⟩ := overlapCutoff_spec he he' ρ φ
  rw [← coe_overlapTestFunction he he' ρ φ] at hΦs
  obtain ⟨χ, -, hχ1, hχs⟩ :=
    (overlapTestFunction he he' ρ φ).exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
      ((e'.symm.trans e).open_source.mem_nhdsSet.2 hΦs)
  rw [coe_overlapTestFunction] at hχ1
  exact ⟨χ, image_subset_iff.2 fun _ hy ↦ (subset_of_mem_nhdsSet hχs hy).2, hχ1.self_of_nhdsSet⟩

end Overlap

end OpenPartialHomeomorph
