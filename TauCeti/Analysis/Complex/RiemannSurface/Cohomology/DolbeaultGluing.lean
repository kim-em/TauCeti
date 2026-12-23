/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.CechSplitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth data with holomorphic differences on a chart disc of a Riemann surface

Let $`X` be a Riemann surface, and let $`g k` be smooth functions on open sets $`V k \subseteq X`
whose pairwise differences are holomorphic. On the preimage $`B` of a disc under a holomorphic chart
of $`X` (any member of the maximal atlas), covered by the $`V k`, there is one smooth $`f` with
every $`f - g k` holomorphic on $`B \cap V k`. In the chart this is
{name}`IsOpen.exists_contDiffOn_differentiableOn_sub` on the disc, the Dolbeault lemma applied to
the glued conjugate Wirtinger derivatives.

Applied on each disc of a cover, this gives Forster, _Lectures on Riemann Surfaces_, 14.7: let
$`V i \subseteq U i` be open, the $`V i` covering $`X` and each $`U i` a chart disc. Cocycles are
taken in the frames of a line bundle, with holomorphic overlap scalars $`\psi i j` satisfying
$`\psi i i = 1` and $`\psi(i, j) \cdot \psi(j, k) = \psi(i, k)`; the structure sheaf is $`\psi = 1`.
A holomorphic Čech $`1`-cocycle $`\xi` on the $`V i`, $`\xi i j + \psi i j \cdot \xi j k = \xi i k`,
splits smoothly, $`\xi i j = \psi i j \cdot g j - g i` (a partition of unity); the lemma above on
$`U i`, applied to the $`\psi i k \cdot g k`, gives $`f i` with $`f i - \psi i k \cdot g k`
holomorphic, and then $`\zeta i j = \psi i j \cdot f j - f i` is a holomorphic cocycle on the $`U i`
with $`\zeta = \xi + \delta\eta` on the $`V i`, where $`\eta i = f i - g i`. When
$`\operatorname{closure}(V(i))` is compact in $`U i` and the $`\xi i k` are bounded, $`\eta i` is
bounded on $`V i`, with no bound on $`\psi`: this is the estimate that lets the lifting be used on
spaces of bounded or square-integrable cochains, such as the Bergman cochains of the chart Bergman
module, in the proof that $`H^1` of the structure sheaf of a compact Riemann surface is finite
dimensional (Forster §14.9).

## Main results

* {forward}`TauCeti.exists_contMDiffOn_mdifferentiableOn_sub_of_chart_eball`: the gluing on one
  chart disc.
* {forward}`TauCeti.exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball`: Forster §14.7
  in the frames of a line bundle, every holomorphic $`1`-cocycle on the $`V i` extends, up to a
  holomorphic coboundary, to a holomorphic $`1`-cocycle on the chart discs $`U i`.
* {forward}`TauCeti.exists_mdifferentiableOn_cocycle_eq_add_sub_of_chart_eball`: its case
  $`\psi = 1`, for the structure sheaf.

Smoothness is for the underlying real manifold, modelled on $`\mathcal{I}(\mathbb{R}, \mathbb{C})`
(see {name}`IsManifold.restrictScalars_of_ne_zero`); holomorphy is for the model
$`\mathcal{I}(\mathbb{C})`.
-/

public section

open Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- *Smooth data with holomorphic differences glue on a chart disc.* Let {lean}`e` be a holomorphic
chart of {lean}`X` whose target contains the disc {lean}`eball c R`, $`R \le \infty`, and write $`B`
= {lean}`e.source ∩ e ⁻¹' eball c R` for its preimage in the chart source. If $`g k` is smooth on
the open set $`V k`, the $`g k - g l` are holomorphic on $`V k \cap V l`, and the $`V k` cover $`B`,
then some $`f`, smooth on $`B`, has $`f - g k` holomorphic on $`B \cap V k` for every $`k`. -/
theorem exists_contMDiffOn_mdifferentiableOn_sub_of_chart_eball {ι : Type*} {V : ι → Set X}
    {g : ι → X → W} {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ≥0∞}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hV : ∀ k, IsOpen (V k))
    (hg : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ (g k) (V k))
    (hgg : ∀ k l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (g k - g l) (V k ∩ V l))
    (hR : eball c R ⊆ e.target) (hcov : e.source ∩ e ⁻¹' eball c R ⊆ ⋃ k, V k) :
    ∃ f : X → W, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ f (e.source ∩ e ⁻¹' eball c R) ∧
      ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (f - g k) (e.source ∩ e ⁻¹' eball c R ∩ V k) := by
  -- The chart is also a chart of the underlying real smooth surface.
  have heR : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero ∞ one_ne_zero he
  -- The data read in the chart.
  set Ω : ι → Set ℂ := fun k ↦ e.target ∩ e.symm ⁻¹' V k
  have hΩ (k : ι) : IsOpen (Ω k) := e.isOpen_inter_preimage_symm (hV k)
  have hg' (k : ι) : ContDiffOn ℝ ∞ (g k ∘ e.symm) (Ω k) :=
    ((hg k).comp ((contMDiffOn_symm_of_mem_maximalAtlas heR).mono inter_subset_left)
      fun _ hz ↦ hz.2).contDiffOn
  have hgg' (k l : ι) : DifferentiableOn ℂ (g k ∘ e.symm - g l ∘ e.symm) (Ω k ∩ Ω l) := by
    have := ((hgg k l).comp (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn
      one_ne_zero).mono inter_subset_left) fun _ hz ↦ hz.2).differentiableOn
    exact this.mono fun z hz ↦ ⟨hz.1.1, hz.1.2, hz.2.2⟩
  have hcov' : eball c R ⊆ ⋃ k, Ω k := fun z hz ↦ by
    have hzt := hR hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 <| hcov
      ⟨e.map_target hzt, by simpa only [mem_preimage, e.right_inv hzt] using hz⟩
    exact mem_iUnion.2 ⟨k, hzt, hk⟩
  obtain ⟨F, hF, hFg⟩ := isOpen_eball.exists_contDiffOn_differentiableOn_sub hΩ hg' hgg' hcov'
  refine ⟨F ∘ e, hF.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas heR).mono
    inter_subset_left) fun _ hy ↦ hy.2, fun k ↦ ?_⟩
  have hmaps : MapsTo e (e.source ∩ e ⁻¹' eball c R ∩ V k) (eball c R ∩ Ω k) :=
    fun y hy ↦ ⟨hy.1.2, e.map_source hy.1.1, by simpa [e.left_inv hy.1.1] using hy.2⟩
  refine ((hFg k).mdifferentiableOn.comp (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn
    one_ne_zero).mono fun y (hy : y ∈ e.source ∩ e ⁻¹' eball c R ∩ V k) ↦ hy.1.1) hmaps).congr
    fun y hy ↦ ?_
  simp [e.left_inv hy.1.1]

/-- *Holomorphic cocycles extend to larger chart discs up to a coboundary* (Forster §14.7), in the
frames of a line bundle. Let {lean}`X` be a Hausdorff σ-compact Riemann surface,
{lean}`∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i)` the preimage of a disc
$`\operatorname{eball}(c(i), R(i))`, $`R i \le \infty`, lying in the target of a holomorphic chart
$`e i`, and $`V i \subseteq U i` open sets covering {lean}`X`. Let $`\psi i j`, holomorphic on
$`U i \cap U j`, be overlap scalars with $`\psi i i = 1` on $`V i` and
$`\psi(i, j) \cdot \psi(j, k) = \psi(i, k)` on $`U i \cap U j \cap U k`. Every holomorphic Čech
$`1`-cocycle {lean}`ξ` on the $`V i` for {lean}`ψ`, that is
$`\xi i j + \psi i j \cdot \xi j k = \xi i k`, is $`\zeta i j - (\psi i j \cdot \eta j - \eta i)`
there, for a holomorphic $`1`-cocycle $`\zeta` on the $`U i` for {lean}`ψ` and holomorphic $`\eta i`
on $`V i`. Moreover $`\eta i` is bounded on $`V i` when $`\operatorname{closure}(V(i))` is compact
and contained in $`U i` and all $`\xi i k` are bounded on $`V i \cap V k` by one constant; no bound
on {lean}`ψ` is needed. -/
theorem exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [SigmaCompactSpace X] {ι : Type*} {e : ι → OpenPartialHomeomorph X ℂ}
    {c : ι → ℂ} {R : ι → ℝ≥0∞} {U V : ι → Set X}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hU : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hV : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ U i) (hVcov : ⋃ i, V i = univ)
    {ψ : ι → ι → X → ℂ} (hψ : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ i j) (U i ∩ U j))
    (hψ_one : ∀ i, ∀ y ∈ V i, ψ i i y = 1)
    (hψ_mul : ∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, ψ i j y * ψ j k y = ψ i k y)
    {ξ : ι → ι → X → W} (hξ : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (ξ i j) (V i ∩ V j))
    (hcocycle : ∀ i j k, ∀ y ∈ V i ∩ V j ∩ V k, ξ i j y + ψ i j y • ξ j k y = ξ i k y) :
    ∃ ζ : ι → ι → X → W, ∃ η : ι → X → W,
      (∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (ζ i j) (U i ∩ U j)) ∧
      (∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, ζ i j y + ψ i j y • ζ j k y = ζ i k y) ∧
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (η i) (V i)) ∧
      (∀ i j, ∀ y ∈ V i ∩ V j, ζ i j y = ξ i j y + ψ i j y • η j y - η i y) ∧
      ∀ i (C : ℝ), (∀ k, ∀ y ∈ V i ∩ V k, ‖ξ i k y‖ ≤ C) → IsCompact (closure (V i)) →
        closure (V i) ⊆ U i → ∃ C', ∀ y ∈ V i, ‖η i y‖ ≤ C' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  have hUo (l : ι) : IsOpen (U l) := hU l ▸ (e l).isOpen_inter_preimage isOpen_eball
  -- A smooth splitting `ξ i j = ψ i j • g j - g i` of the cocycle.
  obtain ⟨g, hg, hξg, hgC⟩ := exists_contMDiffOn_eq_smul_sub_of_cocycle (n := ⊤) hV hVcov
    (fun i j ↦ by simpa only [modelWithCornersSelf_restrictScalars] using
      ((hξ i j).contMDiffOn ((hV i).inter (hV j)) (n := ∞)).restrictScalars ℝ) hcocycle
  -- On each disc `U i`, one smooth `f i` with every `f i - ψ i k • g k` holomorphic, as the
  -- differences `ψ i k • g k - ψ i l • g l = -ψ i k • ξ k l` are holomorphic.
  have hgψ (i k : ι) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ (fun y ↦ ψ i k y • g k y) (U i ∩ V k) := by
    have hψs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (ψ i k) (U i ∩ V k) := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (((hψ i k).mono (inter_subset_inter_right _ (hVU k))).contMDiffOn
          ((hUo i).inter (hV k)) (n := ∞)).restrictScalars ℝ
    exact (isBoundedBilinearMap_smul (𝕜 := ℝ)).contDiff.contMDiff.comp_contMDiffOn
      (hψs.prodMk_space ((hg k).mono inter_subset_right))
  have hggψ (i k l : ι) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W)
      ((fun y ↦ ψ i k y • g k y) - fun y ↦ ψ i l y • g l y) (U i ∩ V k ∩ (U i ∩ V l)) := by
    refine (MDifferentiableOn.smul ((hψ i k).mono
      (inter_subset_left.trans (inter_subset_inter_right _ (hVU k))))
      ((hξ k l).mono (inter_subset_inter inter_subset_right inter_subset_right))).neg.congr
        fun y hy ↦ ?_
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply', hξg k l y ⟨hy.1.2, hy.2.2⟩,
      smul_sub, smul_smul, hψ_mul i k l y ⟨⟨hy.1.1, hVU k hy.1.2⟩, hVU l hy.2.2⟩, neg_sub]
  have hf (i : ι) := exists_contMDiffOn_mdifferentiableOn_sub_of_chart_eball (he i)
    (fun k ↦ (hUo i).inter (hV k)) (hgψ i) (hggψ i) (hR i)
    (fun y hy ↦ mem_iUnion.2 <| (mem_iUnion.1 (hVcov.ge (mem_univ y))).imp
      fun _ hk ↦ ⟨hU i ▸ hy, hk⟩)
  choose f hfs hfg using hf
  simp only [← hU] at hfs hfg
  refine ⟨fun i j y ↦ ψ i j y • f j y - f i y, fun i ↦ f i - g i, fun i j y hy ↦ ?_,
    fun i j k y hy ↦ ?_, fun i ↦ ((hfg i i).mono fun y hy ↦ ⟨hVU i hy, hVU i hy, hy⟩).congr
      fun y hy ↦ by simp [hψ_one i y hy], fun i j y hy ↦ ?_, fun i C hC hVc hVU' ↦ ?_⟩
  · -- Near `y ∈ V k`, `ψ i j • f j - f i = ψ i j • (f j - ψ j k • g k) - (f i - ψ i k • g k)`.
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hVcov.ge (mem_univ y))
    have hd := (MDifferentiableOn.smul ((hψ i j).mono fun z (hz : z ∈ U i ∩ U j ∩ V k) ↦ hz.1)
      ((hfg j k).mono fun z (hz : z ∈ U i ∩ U j ∩ V k) ↦ ⟨hz.1.2, hz.1.2, hz.2⟩)).sub
      ((hfg i k).mono fun z (hz : z ∈ U i ∩ U j ∩ V k) ↦ ⟨hz.1.1, hz.1.1, hz.2⟩)
    refine ((hd.congr fun z hz ↦ ?_).mdifferentiableAt ((((hUo i).inter (hUo j)).inter
      (hV k)).mem_nhds ⟨hy, hk⟩)).mdifferentiableWithinAt
    simp only [Pi.sub_apply, Pi.smul_apply', smul_sub, smul_smul,
      hψ_mul i j k z ⟨hz.1, hVU k hz.2⟩]
    abel
  · simp only [smul_sub, smul_smul, hψ_mul i j k y hy]
    abel
  · simp only [Pi.sub_apply, hξg i j y hy, smul_sub]
    abel
  · -- `η i = f i - g i`, with `f i` continuous on `U i ⊇ closure (V i)` and `‖g i‖ ≤ C`.
    obtain ⟨C', hC'⟩ := hVc.exists_bound_of_continuousOn ((hfs i).continuousOn.mono hVU')
    exact ⟨C' + C, fun y hy ↦ (norm_sub_le (f i y) (g i y)).trans
      (add_le_add (hC' y (subset_closure hy)) (hgC i C hC y hy))⟩

/-- *Holomorphic cocycles extend to larger chart discs up to a coboundary* (Forster §14.7), for the
structure sheaf: the case $`\psi = 1` of
{name}`TauCeti.exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball`. Every holomorphic
Čech $`1`-cocycle {lean}`ξ` on the $`V i` is $`\zeta + \delta(-\eta)` there, for a holomorphic
$`1`-cocycle $`\zeta` on the chart discs $`U i` and holomorphic $`\eta i` on $`V i`, with $`\eta i`
bounded on $`V i` when $`\operatorname{closure}(V(i))` is a compact subset of $`U i` and the
$`\xi i k` are bounded on $`V i \cap V k`. -/
theorem exists_mdifferentiableOn_cocycle_eq_add_sub_of_chart_eball [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [SigmaCompactSpace X] {ι : Type*} {e : ι → OpenPartialHomeomorph X ℂ}
    {c : ι → ℂ} {R : ι → ℝ≥0∞} {U V : ι → Set X}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hU : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hV : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ U i) (hVcov : ⋃ i, V i = univ)
    {ξ : ι → ι → X → W} (hξ : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (ξ i j) (V i ∩ V j))
    (hcocycle : ∀ i j k, ∀ y ∈ V i ∩ V j ∩ V k, ξ i j y + ξ j k y = ξ i k y) :
    ∃ ζ : ι → ι → X → W, ∃ η : ι → X → W,
      (∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (ζ i j) (U i ∩ U j)) ∧
      (∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, ζ i j y + ζ j k y = ζ i k y) ∧
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, W) (η i) (V i)) ∧
      (∀ i j, ∀ y ∈ V i ∩ V j, ζ i j y = ξ i j y + η j y - η i y) ∧
      ∀ i (C : ℝ), (∀ k, ∀ y ∈ V i ∩ V k, ‖ξ i k y‖ ≤ C) → IsCompact (closure (V i)) →
        closure (V i) ⊆ U i → ∃ C', ∀ y ∈ V i, ‖η i y‖ ≤ C' := by
  simpa only [one_smul] using exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball
    he hR hU hV hVU hVcov (ψ := fun _ _ _ ↦ 1) (fun _ _ ↦ mdifferentiableOn_const)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ one_mul 1) hξ (by simpa only [one_smul] using hcocycle)

end TauCeti
