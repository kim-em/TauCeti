/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Extension
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
import TauCeti.Analysis.Holder.OpenSet.Comp.Left
import TauCeti.Analysis.Holder.OpenSet.Cutoff
import TauCeti.Analysis.Holder.Zygmund.Schwartz
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder estimates for pseudodifferential operators between bundles

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector
bundles over $`M` with finite-dimensional model fibres, and let $`P : \Gamma(E) \to \Gamma(F)` be a
classical pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`). Measure the regularity of sections in
the Hölder spaces $`C^{k,\alpha}(E)` of finite bundle atlases ({name}`TauCeti.HolderSection`), whose
norm is the maximum over the charts of the $`C^{k,\alpha}` norms of the readings of a section. For
natural numbers $`a`, $`b` and exponents $`0 < \alpha, \alpha' < 1` with
$`b + \alpha' + m \le a + \alpha` this file proves the *Hölder estimate*

$`\|P(u)\|_{C^{b,\alpha'}(F)} \le C \|u\|_{C^{a,\alpha}(E)}`

for smooth sections $`u` of $`E`
({forward}`TauCeti.exists_norm_holderSection_ofContMDiffSection_apply_le`). The little Hölder space
$`h^{a,\alpha}(E)` ({name}`TauCeti.HolderSection.littleHolder`) is the closure of the smooth
sections in $`C^{a,\alpha}(E)`, so $`P` extends to a bounded operator
$`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)`
({forward}`TauCeti.littleHolderSectionPseudodifferentialCLM`), the unique continuous operator
agreeing with $`P` on smooth sections
({forward}`TauCeti.littleHolderSectionPseudodifferentialCLM_ofContMDiffSection`,
{forward}`TauCeti.littleHolderSectionPseudodifferentialCLM_unique`), with the same estimate
({forward}`TauCeti.norm_littleHolderSectionPseudodifferentialCLM_apply_le`). Only the action of $`P`
on smooth sections enters.

The smooth sections are not dense in the full Hölder space $`C^{a,\alpha}(E)`, so on it $`P` acts
through its action on distributional sections
({name}`ContinuousLinearMap.extendBundleDistributionCLM`). This action sends the distributional
section of every $`w \in C^{a,\alpha}(E)` to that of an element of $`C^{b,\alpha'}(F)`
({name (full := TauCeti.FiniteBundleAtlas.MemHolderSection.exists_memHolderSection_ofSection_eq_extendBundleDistributionCLM)}`MemHolderSection.exists_memHolderSection_ofSection_eq_extendBundleDistributionCLM`,
in the namespace {name}`TauCeti.FiniteBundleAtlas`), which is unique since continuous sections are
determined by their distributional sections. This defines a linear map
$`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)`, bounded by the closed graph theorem: tested on each
dual-density test, the distributional sections of $`w` and of its image depend continuously on $`w`.
It is the bounded operator $`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` of $`P`
({forward}`TauCeti.holderSectionPseudodifferentialCLM`,
{forward}`TauCeti.toBundleDistribution_holderSectionPseudodifferentialCLM`), which is $`P` on smooth
sections ({forward}`TauCeti.holderSectionPseudodifferentialCLM_ofContMDiffSection`) and restricts on
$`h^{a,\alpha}(E)` to the operator $`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)`
({forward}`TauCeti.coe_littleHolderSectionPseudodifferentialCLM_apply`).

## The argument

The estimate is the Hölder–Zygmund estimate of $`P` between chart readings
({name}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`),
for $`p = \infty` and the order $`s = a + \alpha`: it bounds the $`\mathcal{C}^{s - m}` norms of
arbitrary chart readings $`\varphi \cdot (\chi\, \ell(t'(P(u))) \circ e^{-1})` of $`P(u)` by the
$`\mathcal{C}^s` norms of the readings $`\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})` of
$`u` for cutoffs $`\psi_i` adding up to $`1`. For $`0 < \alpha < 1` and Schwartz functions, the
$`\mathcal{C}^{k+\alpha}` norm is equivalent to the $`C_b^{k,\alpha}` norm
({name}`TauCeti.BesovSpace.ckHolderSpaceEquiv`, read on Schwartz functions through
{name}`TauCeti.BesovSpace.coe_toCkHolderSpace_toBesovSpaceCLM` and
{name}`TauCeti.BesovSpace.norm_toBesovSpaceCLM_le_norm`), so it remains to compare both families of
readings with the Hölder norms of the atlases.

* For $`u`, read in the charts of the atlas $`A` of $`E` with cutoffs $`\psi_i` coming from a
  partition of unity subordinate to $`A`: each reading is the cutoff $`\psi_i` times a coordinate of
  the reading of $`u` in chart $`i`, a bounded operation from $`C^{a,\alpha}` of the chart image to
  $`C^{a,\alpha}(\mathbb{R}^n)` ({name}`TauCeti.CkHolderSpaceOn.cutoffSMulL`).
* For $`P(u)`, read in the charts of the atlas $`B` of $`F` with cutoffs $`\varphi_j` equal to $`1`
  on the chart images and the coordinate functionals $`\mathcal{l}_l` of a basis $`(c_l)` of the
  model fibre: on the image of chart $`j` the reading of $`P(u)` is
  $`\sum_l (\varphi_j \cdot \ell_l(t'_j(P(u))) \circ e_j^{-1})\, c_l`, so its $`C^{b,\alpha'}` norm
  there is controlled by the $`C_b^{b,\alpha'}` norms of the readings, and these by the
  $`\mathcal{C}^{s - m}` norms since $`b + \alpha' \le s - m`.

## Main results

* {forward}`TauCeti.exists_norm_holderSection_ofContMDiffSection_apply_le`: the Hölder estimate
  $`\|P(u)\|_{C^{b,\alpha'}} \le C \|u\|_{C^{a,\alpha}}` on smooth sections, for
  $`b + \alpha' + m \le a + \alpha`.
* {forward}`TauCeti.littleHolderSectionPseudodifferentialCLM`: the bounded operator
  $`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` extending $`P`, with
  {forward}`TauCeti.littleHolderSectionPseudodifferentialCLM_ofContMDiffSection`,
  {forward}`TauCeti.norm_littleHolderSectionPseudodifferentialCLM_apply_le` and
  {forward}`TauCeti.littleHolderSectionPseudodifferentialCLM_unique`.
* {forward}`TauCeti.holderSectionPseudodifferentialCLM`: the bounded operator
  $`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` of $`P`, with
  {forward}`TauCeti.toBundleDistribution_holderSectionPseudodifferentialCLM`,
  {forward}`TauCeti.holderSectionPseudodifferentialCLM_apply_eq_iff` and
  {forward}`TauCeti.holderSectionPseudodifferentialCLM_ofContMDiffSection`.
* {forward}`TauCeti.coe_littleHolderSectionPseudodifferentialCLM_apply`: on the little Hölder spaces
  it is the operator $`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` of $`P`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces).
* A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
-/

public section

noncomputable section

open Bundle Set Metric TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal NNReal

namespace TauCeti

open OpenPartialHomeomorph HolderSection

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {a b : ℕ} {α α' : ℝ≥0}

/-! ### Comparing chart readings with Hölder norms -/

omit [T2Space M] [FiniteDimensional ℂ V] in
/-- *A chart reading of a section is controlled by its Hölder norm.* Let {lean}`ψ` be a cutoff with
support in the image of chart {lean}`i` of a finite bundle atlas {lean}`A` of {lean}`E`, {lean}`ρ` a
smooth function supported in the base set of the trivialization of chart {lean}`i` and equal to $`1`
on the chart domain, and {lean}`ℓ` a functional on the model fibre. For $`0 < \alpha < 1` the
$`\mathcal{C}^{a+\alpha}` norm of the reading $`\psi \cdot (\rho \mathcal{l}(t_i u) \circ e_i^{-1})`
of a smooth section $`u` is at most $`C \|u\|_{C^{a,\alpha}}`. -/
private theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_le
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E) (hα0 : 0 < α) (hα1 : α < 1) (i : Fin A.n)
    (ψ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ)) (hψ : tsupport ψ ⊆ A.image i)
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ (A.triv i).baseSet)
    (hρ1 : ∀ x ∈ A.dom i, ρ x = 1) (ℓ : V →L[ℂ] ℂ) (β : ContDiffBump (0 : CoordinateSpace n)) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α) ∞ ∞
          ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
            ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u))‖ ≤
        C * ‖ofContMDiffSection A (k := a) (by simp) hα1.le u‖ := by
  -- Multiplication by `ψ` is bounded from `C^{a,α}` of the chart image to `C^{a,α}(ℝⁿ)`.
  have hn : ((a : ℕ) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have hψk : ContDiff ℝ (a + 1) ψ := ψ.contDiff.of_le hn
  obtain ⟨N, -, hN⟩ := ψ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (n := a + 1) hψk
  have hψb : ∀ j ≤ a + 1, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ N.toNNReal :=
    fun j hj y ↦ (hN j hj y).trans (Real.le_coe_toNNReal N)
  obtain ⟨δ, hδ, hδK⟩ :=
    ψ.hasCompactSupport.isCompact.exists_thickening_subset_open (A.image i).isOpen hψ
  have hψΩ : thickening (δ.toNNReal : ℝ) (tsupport ψ) ⊆ A.image i := by
    rwa [Real.coe_toNNReal _ hδ.le]
  set χ := CkHolderSpaceOn.cutoffSMulL (F := ℂ) hψk (Real.toNNReal_pos.2 hδ) hψΩ hα1.le hψb
  set L := CkHolderSpaceOn.compLeftL (k := a) (α := α) (Ω := A.image i) (ℓ.restrictScalars ℝ)
  refine ⟨‖BesovSpace.ofCkHolderSpace ℂ β a α‖ * (‖χ‖ * ‖L‖), by positivity, fun u ↦ ?_⟩
  set w := ofContMDiffSection A (k := a) (by simp) hα1.le u
  -- The reading is `ψ` times the coordinate `ℓ` of the reading of `u` in chart `i`.
  have hf : ⇑(χ (L ((w : ∀ i : Fin A.n, CkHolderSpaceOn a α (A.image i) V) i))) =
      ⇑((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
        ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u)) := by
    funext y
    rw [CkHolderSpaceOn.cutoffSMulL_apply]
    by_cases hy : y ∈ A.image i
    · rw [A.cutoffPushforwardSchwartz_cutoffFrameCoeff_apply i ψ hρ ℓ u
          (hρ1 _ (A.symm_mem_dom hy)), CkHolderSpaceOn.extend_apply_of_mem _ hy,
        CkHolderSpaceOn.compLeftL_apply, ofContMDiffSection_apply,
        ContinuousLinearMap.coe_restrictScalars']
    · rw [cutoffPushforwardSchwartz_apply, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hψ h),
        zero_smul, zero_smul]
  calc _ ≤ ‖BesovSpace.ofCkHolderSpace ℂ β a α‖ * ‖χ (L _)‖ :=
        BesovSpace.norm_toBesovSpaceCLM_le_norm β hα0 hα1 hf
    _ ≤ ‖BesovSpace.ofCkHolderSpace ℂ β a α‖ * (‖χ‖ * (‖L‖ * ‖w‖)) := by
        gcongr
        exact (χ.le_opNorm _).trans (by
          gcongr
          exact (L.le_opNorm _).trans (by gcongr; exact norm_component_le w i))
    _ = _ := by ring

omit [T2Space M] in
/-- *The Hölder norm of a section is controlled by its chart readings.* Let {lean}`φ` be a cutoff in
the target of chart {lean}`j` of a finite bundle atlas {lean}`B` of {lean}`F`, equal to $`1` on the
chart image, {lean}`χ` a smooth function supported in the base set of the trivialization of chart
{lean}`j` and equal to $`1` on the chart domain, and $`(c_l)` a basis of the model fibre. For
$`0 < \alpha < 1` the $`C^{b,\alpha}` norm of the reading in chart {lean}`j` of a smooth section
$`v` is at most
$`C \sum_l \|\varphi \cdot (\chi\, c_l^*(t_j(v)) \circ e_j^{-1})\|_{\mathcal{C}^{b+\alpha}}`.
-/
private theorem exists_norm_component_le_sum_norm_toBesovSpaceCLM
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1) (j : Fin B.n)
    (φ : 𝓓(⟨(B.chart j).target, (B.chart j).open_target⟩, ℝ)) (hφ : ∀ y ∈ B.image j, φ y = 1)
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ (B.triv j).baseSet)
    (hχ1 : ∀ x ∈ B.dom j, χ x = 1) {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
    (β : ContDiffBump (0 : CoordinateSpace n)) :
    ∃ C, 0 ≤ C ∧ ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ‖(ofContMDiffSection B (k := b) (by simp) hα1.le v :
          ∀ j : Fin B.n, CkHolderSpaceOn b α (B.image j) W) j‖ ≤
        C * ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞
          ((B.chart j).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) φ
            ((B.triv j).cutoffFrameCoeff χ hχ (c.coord l).toContinuousLinearMap v))‖ := by
  set T := BesovSpace.toCkHolderSpace ℂ β b hα0 hα1
  set R := CkHolderSpace.restrictOnL (k := b) (α := α) (F := ℂ) (B.image j)
  set L : ι → CkHolderSpaceOn b α (B.image j) ℂ →L[ℝ] CkHolderSpaceOn b α (B.image j) W :=
    fun l ↦ CkHolderSpaceOn.compLeftL
      ((ContinuousLinearMap.toSpanSingleton ℂ (c l)).restrictScalars ℝ)
  refine ⟨(∑ l, ‖L l‖) * ‖R‖ * ‖T‖, by positivity, fun v ↦ ?_⟩
  set g : ι → 𝓢(CoordinateSpace n, ℂ) := fun l ↦
    (B.chart j).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) φ
      ((B.triv j).cutoffFrameCoeff χ hχ (c.coord l).toContinuousLinearMap v)
  -- On the chart image the reading of `v` is `∑ₗ gₗ cₗ`.
  have hv : (ofContMDiffSection B (k := b) (by simp) hα1.le v :
      ∀ j : Fin B.n, CkHolderSpaceOn b α (B.image j) W) j =
        ∑ l, L l (R (T (SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (g l)))) := by
    refine CkHolderSpaceOn.ext fun y ↦ ?_
    simp only [CkHolderSpaceOn.sum_apply, L, R, CkHolderSpaceOn.compLeftL_apply,
      CkHolderSpace.restrictOnL_apply, T, BesovSpace.coe_toCkHolderSpace_toBesovSpaceCLM, g,
      B.cutoffPushforwardSchwartz_cutoffFrameCoeff_apply j φ hχ _ v
        (hχ1 _ (B.symm_mem_dom y.property)),
      hφ _ y.property, one_smul, ofContMDiffSection_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, c.sum_repr]
  rw [hv, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  calc ‖L l (R (T _))‖ ≤ ‖L l‖ * (‖R‖ * (‖T‖ * ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (g l)‖))
        := ((L l).le_opNorm _).trans (by
          gcongr
          exact (R.le_opNorm _).trans (by gcongr; exact T.le_opNorm _))
    _ ≤ (∑ l, ‖L l‖) * ‖R‖ * ‖T‖ * ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α) ∞ ∞ (g l)‖ := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        exact Finset.single_le_sum (f := fun l ↦ ‖L l‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ l)

/-! ### The Hölder estimate -/

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- *The Hölder estimate for pseudodifferential operators between bundles.* Let {lean}`P` be a
classical pseudodifferential operator of order {lean}`m` between bundles over a compact manifold,
with finite bundle atlases {lean}`A` of {lean}`E` and {lean}`B` of {lean}`F`. For exponents
$`0 < \alpha, \alpha' < 1` and natural numbers {lean}`a`, {lean}`b` with
$`b + \alpha' + m \le a + \alpha` there is $`C` such that
$`\|P(u)\|_{C^{b,\alpha'}(F)} \le C \|u\|_{C^{a,\alpha}(E)}` for every smooth section $`u` of
{lean}`E`. -/
theorem exists_norm_holderSection_ofContMDiffSection_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖ofContMDiffSection B (k := b) (by simp) hα1'.le (P u)‖ ≤
        C * ‖ofContMDiffSection A (k := a) (by simp) hα1.le u‖ := by
  let β : ContDiffBump (0 : CoordinateSpace n) := default
  -- Readings of `u` in the charts of `A`, and of `P u` in the charts of `B`.
  obtain ⟨ψ, ρ, hψ, hψ1, hρ, hρ1⟩ := A.exists_cutoffs
  choose φ χ hφ hχ hχ1 using B.exists_cutoff_eq_one
  let bV := Module.finBasis ℂ V
  let cW := Module.finBasis ℂ W
  -- The Hölder–Zygmund estimate of `P` between these readings, of order `a + α`.
  obtain ⟨C₀, hC₀⟩ :=
    exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
      (fun j ↦ IsManifold.chart_mem_maximalAtlas (B.center j)) φ B.triv χ hχ
      (fun l ↦ (cW.coord l).toContinuousLinearMap)
      (fun i ↦ IsManifold.chart_mem_maximalAtlas (A.center i)) ψ hψ1 A.triv ρ hρ
      (fun i y hy ↦ hρ1 i _ (A.symm_mem_dom (hψ i hy))) bV β (a + α) ∞
  -- The Hölder norms control the readings of `u` and are controlled by those of `P u`.
  choose Cs hCs0 hCs using fun i k ↦ exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_le
    (a := a) A hα0 hα1 i (ψ i) (hψ i) (ρ i) (hρ i) (hρ1 i) (bV.coord k).toContinuousLinearMap β
  choose Ct hCt0 hCt using fun j ↦ exists_norm_component_le_sum_norm_toBesovSpaceCLM
    (b := b) B hα0' hα1' j (φ j) (hφ j) (χ j) (hχ j) (hχ1 j) cW β
  have hCs' : 0 ≤ ∑ i, ∑ k, Cs i k := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
    hCs0 i k
  have hCt' : 0 ≤ ∑ j, Ct j := Finset.sum_nonneg fun j _ ↦ hCt0 j
  have hle : ((b : ℝ) + α') ≤ (a + α) - m := by linarith
  refine ⟨(∑ j, Ct j) * (max C₀ 0 * ((∑ i, ∑ k, Cs i k))), fun u ↦ ?_⟩
  set w := ofContMDiffSection A (k := a) (by simp) hα1.le u
  set r : Fin B.n → Fin (Module.finrank ℂ W) → 𝓢(CoordinateSpace n, ℂ) := fun j l ↦
    (B.chart j).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (φ j)
      ((B.triv j).cutoffFrameCoeff (χ j) (hχ j) (cW.coord l).toContinuousLinearMap (P u))
  have hS : ∑ j, ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α - m) ∞ ∞ (r j l)‖ ≤
      max C₀ 0 * ((∑ i, ∑ k, Cs i k) * ‖w‖) :=
    calc _ ≤ C₀ * _ := hC₀ u
      _ ≤ max C₀ 0 * ∑ i, ∑ k, Cs i k * ‖w‖ := by
          gcongr with i _ k _
          · exact le_max_left _ _
          · exact hCs i k u
      _ = _ := by simp_rw [← Finset.sum_mul]
  refine norm_le_of_forall_norm_component_le _
    (mul_nonneg (mul_nonneg hCt' (mul_nonneg (le_max_right _ _) hCs')) (norm_nonneg _)) fun j ↦ ?_
  calc _ ≤ Ct j * ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (b + α') ∞ ∞ (r j l)‖ := hCt j (P u)
    _ ≤ Ct j * ∑ j', ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α - m) ∞ ∞ (r j' l)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (hCt0 j)
        -- The Hölder–Zygmund norms decrease with the order.
        refine (Finset.sum_le_sum fun l _ ↦ ?_).trans (Finset.single_le_sum
          (f := fun j' ↦ ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (a + α - m) ∞ ∞ (r j' l)‖)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j))
        rw [← SchwartzMap.inclusion_toBesovSpaceCLM hle le_rfl]
        exact BesovSpace.norm_inclusion_le _ _ _
    _ ≤ (∑ j, Ct j) * (max C₀ 0 * ((∑ i, ∑ k, Cs i k) * ‖w‖)) :=
        mul_le_mul (Finset.single_le_sum (fun j _ ↦ hCt0 j) (Finset.mem_univ j)) hS
          (by positivity) hCt'
    _ = _ := by ring

/-! ### Pseudodifferential operators on the little Hölder spaces -/

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)]

/-- *Pseudodifferential operators on the little Hölder spaces.* A classical pseudodifferential
operator {lean}`P` of order {lean}`m` between bundles over a compact manifold, as a bounded operator
$`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` between the little Hölder spaces of finite bundle atlases,
for exponents $`0 < \alpha, \alpha' < 1` and natural numbers {lean}`a`, {lean}`b` with
$`b + \alpha' + m \le a + \alpha`: the extension by continuity of {lean}`P` from the smooth
sections, which are dense in $`h^{a,\alpha}(E)`, given by the Hölder estimate
{name}`TauCeti.exists_norm_holderSection_ofContMDiffSection_apply_le`. -/
def littleHolderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (a b : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    littleHolder A a α →L[ℝ] littleHolder B b α' :=
  littleHolderExtension A B a b hα1.le hα1'.le (P.restrictScalars ℝ)
    (exists_norm_holderSection_ofContMDiffSection_apply_le hP A B hα0 hα1 hα0' hα1' hm)

/-- On smooth sections, the operator $`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` of {lean}`P` is
{lean}`P`. -/
@[simp]
theorem littleHolderSectionPseudodifferentialCLM_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm
        ⟨_, ofContMDiffSection_mem_littleHolder hα1.le u⟩ : HolderSection B b α') =
      ofContMDiffSection B (by simp) hα1'.le (P u) :=
  littleHolderExtension_ofContMDiffSection hα1.le hα1'.le _ u

/-- *The operator of {lean}`P` satisfies the Hölder estimate of {lean}`P`.* If
$`\|P(u)\|_{C^{b,\alpha'}(F)} \le C \|u\|_{C^{a,\alpha}(E)}` for every smooth section $`u` of
{lean}`E`, the operator $`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` of {lean}`P` satisfies the same
bound. -/
theorem norm_littleHolderSectionPseudodifferentialCLM_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) {C : ℝ}
    (hC : ∀ u, ‖ofContMDiffSection B (k := b) (by simp) hα1'.le (P u)‖ ≤
      C * ‖ofContMDiffSection A (k := a) (by simp) hα1.le u‖) (w : littleHolder A a α) :
    ‖littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w‖ ≤ C * ‖w‖ :=
  norm_littleHolderExtension_apply_le (T := P.restrictScalars ℝ) hα1.le hα1'.le hC w

/-- *Uniqueness.* A continuous operator $`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` agreeing with
{lean}`P` on smooth sections is the operator of {lean}`P`. -/
theorem littleHolderSectionPseudodifferentialCLM_unique
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (L : littleHolder A a α →L[ℝ] littleHolder B b α')
    (hL : ∀ u, (L ⟨_, ofContMDiffSection_mem_littleHolder hα1.le u⟩ : HolderSection B b α') =
      ofContMDiffSection B (by simp) hα1'.le (P u)) :
    littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm = L :=
  littleHolderExtension_unique hα1.le hα1'.le _ L hL

/-! ### Pseudodifferential operators on the Hölder spaces -/

section HolderSpace

variable [NeZero n] [SigmaCompactSpace M] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

open BundleTest

/-- The image under {lean}`P` of an element {lean}`w` of $`C^{a,\alpha}(E)`: the element of
$`C^{b,\alpha'}(F)` whose distributional section is the image under {lean}`P` of that of {lean}`w`.
-/
private def holderSectionPseudodifferentialFun
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (a b : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) (w : HolderSection A a α) :
    HolderSection B b α' :=
  ofSection _ (FiniteBundleAtlas.memHolderSection_toSection w
    |>.exists_memHolderSection_ofSection_eq_extendBundleDistributionCLM B hP hm hα0 hα1 hα0' hα1'
    |>.choose_spec.1)

private theorem toBundleDistribution_holderSectionPseudodifferentialFun
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) (w : HolderSection A a α) :
    toBundleDistribution B b α'
        (holderSectionPseudodifferentialFun hP A B a b hα0 hα1 hα0' hα1' hm w) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (toBundleDistribution A a α w) := by
  rw [toBundleDistribution_apply, holderSectionPseudodifferentialFun, toSection_ofSection,
    (FiniteBundleAtlas.memHolderSection_toSection w
      |>.exists_memHolderSection_ofSection_eq_extendBundleDistributionCLM B hP hm hα0 hα1 hα0' hα1'
      |>.choose_spec.2), toBundleDistribution_apply]

/-- The image under {lean}`P` of an element of $`C^{a,\alpha}(E)`, as a linear map to
$`C^{b,\alpha'}(F)`. -/
private def holderSectionPseudodifferentialLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (a b : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    HolderSection A a α →ₗ[ℝ] HolderSection B b α' where
  toFun := holderSectionPseudodifferentialFun hP A B a b hα0 hα1 hα0' hα1' hm
  map_add' w w' := toBundleDistribution_injective (by
    simp only [map_add, toBundleDistribution_holderSectionPseudodifferentialFun])
  map_smul' c w := toBundleDistribution_injective (by
    simp only [map_smul, toBundleDistribution_holderSectionPseudodifferentialFun,
      RingHom.id_apply])

/-- *Pseudodifferential operators on the Hölder spaces.* A classical pseudodifferential operator
{lean}`P` of order {lean}`m` between bundles over a compact manifold, as a bounded operator
$`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` between the Hölder spaces of finite bundle atlases, for
exponents $`0 < \alpha, \alpha' < 1` and natural numbers {lean}`a`, {lean}`b` with
$`b + \alpha' + m \le a + \alpha`. It sends $`w` to the element of $`C^{b,\alpha'}(F)` whose
distributional section is the image under {lean}`P` of that of $`w`
({forward}`TauCeti.toBundleDistribution_holderSectionPseudodifferentialCLM`), and it is {lean}`P` on
smooth sections ({forward}`TauCeti.holderSectionPseudodifferentialCLM_ofContMDiffSection`). On the
little Hölder spaces it is the extension by continuity of {lean}`P` from the smooth sections
({forward}`TauCeti.coe_littleHolderSectionPseudodifferentialCLM_apply`). -/
def holderSectionPseudodifferentialCLM (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (a b : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    HolderSection A a α →L[ℝ] HolderSection B b α' :=
  -- Tested on each dual-density test, the distributional sections of `w` and of its image depend
  -- continuously on `w`, and they determine the image, so the graph is closed.
  ⟨holderSectionPseudodifferentialLinearMap hP A B a b hα0 hα1 hα0' hα1' hm,
    (holderSectionPseudodifferentialLinearMap hP A B a b hα0 hα1 hα0' hα1' hm
      ).continuous_of_injective_comp_eq
      (continuous_pi fun ψ ↦ continuous_toBundleDistribution_apply
        ((sectionPseudodifferentialCLM P hP).densityTranspose ψ))
      (continuous_pi continuous_toBundleDistribution_apply)
      (DFunLike.coe_injective.comp toBundleDistribution_injective) fun w ↦ by
        ext ψ
        simp [holderSectionPseudodifferentialLinearMap,
          toBundleDistribution_holderSectionPseudodifferentialFun]⟩

/-- The distributional section of the image of {lean}`w` under the operator
$`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` of {lean}`P` is the image under {lean}`P` of the
distributional section of {lean}`w`. -/
@[simp]
theorem toBundleDistribution_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) (w : HolderSection A a α) :
    toBundleDistribution B b α'
        (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (toBundleDistribution A a α w) :=
  toBundleDistribution_holderSectionPseudodifferentialFun hP A B hα0 hα1 hα0' hα1' hm w

/-- *Characterization.* The operator $`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` of {lean}`P` sends
{lean}`w` to {lean}`w'` exactly when the distributional section of {lean}`w'` is the image under
{lean}`P` of that of {lean}`w`. -/
theorem holderSectionPseudodifferentialCLM_apply_eq_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) {w : HolderSection A a α}
    {w' : HolderSection B b α'} :
    holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w = w' ↔
      toBundleDistribution B b α' w' =
        (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
          (toBundleDistribution A a α w) := by
  rw [← toBundleDistribution_holderSectionPseudodifferentialCLM, eq_comm,
    toBundleDistribution_injective.eq_iff]

/-- On smooth sections, the operator $`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` of {lean}`P` is
{lean}`P`. -/
@[simp]
theorem holderSectionPseudodifferentialCLM_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm
        (ofContMDiffSection A (by simp) hα1.le u) =
      ofContMDiffSection B (by simp) hα1'.le (P u) := by
  rw [holderSectionPseudodifferentialCLM_apply_eq_iff, toBundleDistribution_apply,
    toBundleDistribution_apply, toSection_ofContMDiffSection, toSection_ofContMDiffSection]
  exact (extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection hP u).symm

/-- *Restriction to the little Hölder spaces.* On the little Hölder space $`h^{a,\alpha}(E)`, the
operator $`C^{a,\alpha}(E) \to C^{b,\alpha'}(F)` of {lean}`P` is the operator
$`h^{a,\alpha}(E) \to h^{b,\alpha'}(F)` of {lean}`P`, the extension by continuity of {lean}`P` from
the smooth sections. In particular it maps $`h^{a,\alpha}(E)` into $`h^{b,\alpha'}(F)`. -/
@[simp]
theorem coe_littleHolderSectionPseudodifferentialCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) (w : littleHolder A a α) :
    (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w :
        HolderSection B b α') =
      holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w := by
  -- Both sides are continuous in `w` and agree with `P` on the smooth sections, which are dense.
  refine congrFun ((denseRange_ofContMDiffSection_codRestrict_littleHolder (A := A) (k := a)
    hα1.le).equalizer ((littleHolder B b α').subtypeL.comp
      (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm)).continuous
    ((holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm).comp
      (littleHolder A a α).subtypeL).continuous (funext fun u ↦ ?_)) w
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    LinearMap.codRestrict_apply, holderSectionPseudodifferentialCLM_ofContMDiffSection]
  exact littleHolderSectionPseudodifferentialCLM_ofContMDiffSection hP A B hα0 hα1 hα0' hα1' hm u

end HolderSpace

end TauCeti
