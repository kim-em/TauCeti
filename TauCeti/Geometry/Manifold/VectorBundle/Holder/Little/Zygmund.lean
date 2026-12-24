/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Zygmund
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Characterization
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov.OfSection
import scripts.DocRoles

set_option doc.verso true

/-!
# The little Hölder–Zygmund spaces of sections are the little Hölder spaces

Let $`V \to M` be a smooth real vector bundle with finite-dimensional model fibre $`F` over a smooth
manifold without boundary modelled on a finite-dimensional real inner product space $`E`, and let
$`A` be a finite bundle atlas of $`V`, so that $`M` is compact. Let $`0 < \alpha < 1`. A section of
$`V` of class $`C^{k,\alpha}` has two kinds of _little_ fractional regularity, each the closure of
the smooth objects in the corresponding full space:

* it lies in the little Hölder space $`h^{k,\alpha}(V)`
  ({name}`TauCeti.HolderSection.littleHolder`), the closure of the smooth sections in
  $`C^{k,\alpha}(V)`; equivalently, the $`k`-th derivatives of its chart readings have
  $`\alpha`-Hölder quotients tending to zero at small scales
  ({name}`TauCeti.HolderSection.mem_littleHolder_iff_forall_mem_littleHolder_component`);
* its distributional section {name}`TauCeti.BundleDistribution.ofSection` lies in the little
  Hölder–Zygmund space $`c^{k+\alpha} = b^{k+\alpha}_{\infty,\infty}` with respect to a square chart
  partition $`B` of the dual-density bundle $`V \to L |\Lambda|`
  ({name}`TauCeti.SquareChartPartition.MemLittleBesov`): its localizations lie in the closure of the
  Schwartz functions in $`\mathcal{C}^{k+\alpha}`.

These agree
({forward}`TauCeti.HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder`), and a
continuous section is $`c^{k+\alpha}` exactly when it is the section of an element of
$`h^{k,\alpha}(V)`
({forward}`TauCeti.FiniteBundleAtlas.memLittleBesov_ofSection_iff_exists_mem_littleHolder`). This is
the little counterpart of {name}`TauCeti.FiniteBundleAtlas.memBesov_ofSection_iff_memHolderSection`,
which identifies the full spaces $`\mathcal{C}^{k+\alpha}` and $`C^{k,\alpha}(V)`. It turns
statements about the little Hölder–Zygmund scale of a compact manifold, such as the order shift
$`c^s \to c^{s - m}` of the transposes of pseudodifferential operators
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov")}`TauCeti.SquareChartPartition.MemLittleBesov.sectionPseudodifferentialDualCLM`),
into statements about the little Hölder spaces of sections.

The Banach space isomorphism $`C^{k,\alpha}(V) \simeq B^{k+\alpha}_{\infty,\infty}`
({name}`TauCeti.FiniteBundleAtlas.holderSectionEquivBesovSpace`) therefore maps $`h^{k,\alpha}(V)`
onto the little Hölder–Zygmund space $`b^{k+\alpha}_{\infty,\infty}` of $`B`
({forward}`TauCeti.FiniteBundleAtlas.map_littleHolder_holderSectionEquivBesovSpace`), and restricts
to an isomorphism of Banach spaces $`h^{k,\alpha}(V) \simeq c^{k+\alpha}`
({forward}`TauCeti.FiniteBundleAtlas.littleHolderEquivLittleBesovSpace`), so that the little Hölder
norm and the little Hölder–Zygmund norm are equivalent.

## The argument

Both sides are local. Being $`c^{k+\alpha}` with respect to $`B` is being $`c^{k+\alpha}` near every
point ({name}`TauCeti.SquareChartPartition.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt`),
whatever the chart in which this is read. Read in the chart
{name (full := TauCeti.baseSetChart)}`baseSetChart` at the centre of chart $`i` of $`A`, which is
the chart of $`A` and is defined on the closure of its domain, it says that the reading of a
continuous section $`s` is $`C^k` on a neighbourhood of the point on which its $`k`-th derivative is
little $`\alpha`-Hölder
({name}`TauCeti.BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn`, read in the
chart of $`A` by
{forward}`TauCeti.FiniteBundleAtlas.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn`), by the
Euclidean statement
{name (scope := "TauCeti.Analysis.Holder.Little.Distribution")}`Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff`.
Near every point of the compact closure of the chart image these small-scale bounds glue into one on
the chart image ({name}`IsCompact.memLittleHolder_domRestrict`), which is the chart condition for
$`h^{k,\alpha}(V)`. Conversely, the chart condition is such a small-scale bound on the open chart
image, a neighbourhood of each of its points.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_, Birkhäuser
  (1995), Chapter 0 (little Hölder spaces as closures of smooth functions).
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Bundle Set Filter MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology

universe u

/-! ### Little Hölder sections and the little Hölder–Zygmund space -/

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (φ : ContDiffBump (0 : E)) {k : ℕ} {α : ℝ≥0}

namespace FiniteBundleAtlas

variable (A) in
/-- *Reading $`c^{k+\alpha}` near a point in a chart of a finite bundle atlas.* For
$`0 < \alpha < 1` and a point {lean}`x` of the closure of the domain of chart {lean}`i` of
{lean}`A`, the distributional section of a continuous section {lean}`s` is $`c^{k+\alpha}` near
{lean}`x` exactly when the chart-{lean}`i` reading {lean}`A.coord i s` is $`C^k` on a neighbourhood
of {lean}`A.chart i x` on which its {lean}`k`-th derivative is little {lean}`α`-Hölder. -/
theorem isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn (hα0 : 0 < α) (hα1 : α < 1)
    {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (i : Fin A.n) {x : M}
    (hx : x ∈ closure (A.dom i)) :
    BundleTest.IsLocallyMemLittleBesovAt φ (k + α) ∞
        (BundleDistribution.ofSection 𝓘(ℝ, E) F s) x ↔
      ∃ N ∈ 𝓝 (A.chart i x), ContDiffOn ℝ k (A.coord i s) N ∧
        MemLittleHolder α (N.domRestrict (iteratedFDeriv ℝ k (A.coord i s))) := by
  have hcx : baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i) x = A.chart i x := by
    rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
  rw [BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn
    (contMDiffOn_baseSetChart _ _) (contMDiffOn_baseSetChart_symm _ _)
    (baseSetChart_source_subset _ _) (fun y _ ↦ by rw [coe_baseSetChart]) hα0 hα1 hs
    (A.closure_dom_subset_dualDensityCenterChart_source i hx), hcx, A.localRep_center]

end FiniteBundleAtlas

namespace HolderSection

/-- *The little Hölder–Zygmund space of sections is the little Hölder space.* For $`0 < \alpha < 1`,
an element {lean}`w` of $`C^{k,\alpha}(V)` lies in the little Hölder space $`h^{k,\alpha}(V)`, the
closure of the smooth sections, exactly when the distributional section of its section is
$`b^{k+\alpha}_{\infty,\infty}`, that is in the little Hölder–Zygmund space $`c^{k+\alpha}`, with
respect to a square chart partition {lean}`B` of the dual-density bundle. -/
theorem memLittleBesov_ofSection_toSection_iff_mem_littleHolder (hα0 : 0 < α) (hα1 : α < 1)
    (w : HolderSection A k α) :
    B.MemLittleBesov φ (k + α) ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F (toSection w)) ↔
      w ∈ littleHolder A k α := by
  have hs := continuous_toSection w
  -- The derivative field of order `k` of the chart-`i` component of `w` is the `k`-th derivative
  -- of the chart-`i` reading of its section, on the chart image.
  have hfield (i : Fin A.n) :
      (((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i).iteratedFDeriv (Fin.last k) :
        A.image i → E [×k]→L[ℝ] F) =
        (A.image i : Set E).domRestrict (iteratedFDeriv ℝ k (A.coord i (toSection w))) := by
    ext1 y
    exact (CkHolderSpaceOn.iteratedFDeriv_eq _ (coord_toSection w i) (Fin.last k) y).symm
  rw [B.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt,
    mem_littleHolder_iff_forall_mem_littleHolder_component hα1]
  refine ⟨fun h i ↦ ?_, fun hw x ↦ ?_⟩
  · rw [CkHolderSpaceOn.mem_littleHolder_iff, hfield]
    -- Near every point of the closure of the image of chart `i`, the reading has little
    -- `α`-Hölder `k`-th derivative; these small-scale bounds glue on the chart image.
    refine (A.isCompact_closure_image i).memLittleHolder_domRestrict subset_closure
      fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
    obtain ⟨N, hN, -, hl⟩ :=
      (A.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn φ hα0 hα1 hs i hx).1 (h x)
    exact ⟨N, hN, hl⟩
  · obtain ⟨i, hi⟩ := A.exists_mem_dom x
    refine (A.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn φ hα0 hα1 hs i
      (subset_closure hi)).2 ?_
    -- The reading of `w` in chart `i` is `C^k` on the open chart image, with little
    -- `α`-Hölder `k`-th derivative there.
    refine ⟨A.image i, (A.image i).isOpen.mem_nhds (A.mem_image.2 ⟨x, hi, rfl⟩),
      ((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i).contDiffOn (coord_toSection w i),
      ?_⟩
    rw [← hfield]
    exact CkHolderSpaceOn.mem_littleHolder_iff.1 (hw i)

end HolderSection

namespace FiniteBundleAtlas

/-- *Little Hölder–Zygmund sections are little Hölder sections.* For $`0 < \alpha < 1`, the
distributional section of a continuous section {lean}`s` is $`b^{k+\alpha}_{\infty,\infty}`, that is
in the little Hölder–Zygmund space $`c^{k+\alpha}`, with respect to a square chart partition
{lean}`B` of the dual-density bundle exactly when {lean}`s` is the section of an element of the
little Hölder space $`h^{k,\alpha}(V)` of the finite bundle atlas {lean}`A`. -/
theorem memLittleBesov_ofSection_iff_exists_mem_littleHolder (hα0 : 0 < α) (hα1 : α < 1)
    {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    B.MemLittleBesov φ (k + α) ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F s) ↔
      ∃ w ∈ HolderSection.littleHolder A k α, HolderSection.toSection w = s := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hws⟩ ↦ ?_⟩
  · obtain ⟨w, hws⟩ := memHolderSection_iff_exists_toSection_eq.1
      ((memBesov_ofSection_iff_memHolderSection B φ hα0 hα1 hs).1 h.memBesov)
    rw [← hws] at h
    exact ⟨w, (HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B φ hα0 hα1
      w).1 h, hws⟩
  · rw [← hws]
    exact (HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B φ hα0 hα1 w).2 hw

/-- For $`0 < \alpha < 1`, the isomorphism $`C^{k,\alpha}(V) \simeq B^{k+\alpha}_{\infty,\infty}`
sends an element of $`C^{k,\alpha}(V)` into the little Hölder–Zygmund space
$`b^{k+\alpha}_{\infty,\infty}` exactly when it lies in the little Hölder space $`h^{k,\alpha}(V)`.
-/
theorem holderSectionEquivBesovSpace_mem_littleBesovSpace_iff (hα0 : 0 < α) (hα1 : α < 1)
    (w : HolderSection A k α) :
    A.holderSectionEquivBesovSpace B φ hα0 hα1 w ∈ B.littleBesovSpace φ (k + α) ∞ ↔
      w ∈ HolderSection.littleHolder A k α := by
  rw [SquareChartPartition.mem_littleBesovSpace_iff_memLittleBesov,
    besovToDistribution_holderSectionEquivBesovSpace_apply,
    HolderSection.toBundleDistribution_apply]
  exact HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B φ hα0 hα1 w

/-- For $`0 < \alpha < 1`, the isomorphism $`C^{k,\alpha}(V) \simeq B^{k+\alpha}_{\infty,\infty}`
maps the little Hölder space $`h^{k,\alpha}(V)` onto the little Hölder–Zygmund space
$`b^{k+\alpha}_{\infty,\infty}`. -/
theorem map_littleHolder_holderSectionEquivBesovSpace (hα0 : 0 < α) (hα1 : α < 1) :
    (HolderSection.littleHolder A k α).map
        (A.holderSectionEquivBesovSpace (k := k) B φ hα0 hα1 :
          HolderSection A k α →ₗ[ℝ] B.besovSpace φ (k + α) ∞ ∞) =
      B.littleBesovSpace φ (k + α) ∞ := by
  ext u
  refine ⟨fun ⟨w, hw, hwu⟩ ↦ hwu ▸
    (holderSectionEquivBesovSpace_mem_littleBesovSpace_iff B φ hα0 hα1 w).2 hw, fun hu ↦ ?_⟩
  refine ⟨(A.holderSectionEquivBesovSpace B φ hα0 hα1).symm u, ?_,
    (A.holderSectionEquivBesovSpace B φ hα0 hα1).apply_symm_apply u⟩
  rwa [SetLike.mem_coe, ← holderSectionEquivBesovSpace_mem_littleBesovSpace_iff B φ hα0 hα1,
    ContinuousLinearEquiv.apply_symm_apply]

variable (A) in
/-- *$`h^{k,\alpha}(V) = c^{k+\alpha}` with equivalent norms.* For $`0 < \alpha < 1`, the
isomorphism $`C^{k,\alpha}(V) \simeq B^{k+\alpha}_{\infty,\infty}` of
{name}`TauCeti.FiniteBundleAtlas.holderSectionEquivBesovSpace` restricts to an isomorphism of Banach
spaces between the little Hölder space $`h^{k,\alpha}(V)` of the finite bundle atlas {lean}`A`, the
closure of the smooth sections, and the little Hölder–Zygmund space $`b^{k+\alpha}_{\infty,\infty}`
of a square chart partition {lean}`B` of the dual-density bundle. -/
def littleHolderEquivLittleBesovSpace (hα0 : 0 < α) (hα1 : α < 1) :
    HolderSection.littleHolder A k α ≃L[ℝ] B.littleBesovSpace φ (k + α) ∞ :=
  ContinuousLinearEquiv.ofSubmodules (A.holderSectionEquivBesovSpace (k := k) B φ hα0 hα1) _ _
    (map_littleHolder_holderSectionEquivBesovSpace B φ hα0 hα1)

@[simp]
theorem coe_littleHolderEquivLittleBesovSpace_apply (hα0 : 0 < α) (hα1 : α < 1)
    (w : HolderSection.littleHolder A k α) :
    (A.littleHolderEquivLittleBesovSpace B φ hα0 hα1 w : B.besovSpace φ (k + α) ∞ ∞) =
      A.holderSectionEquivBesovSpace B φ hα0 hα1 w := by
  rw [littleHolderEquivLittleBesovSpace, ContinuousLinearEquiv.ofSubmodules_apply]

@[simp]
theorem coe_littleHolderEquivLittleBesovSpace_symm_apply (hα0 : 0 < α) (hα1 : α < 1)
    (u : B.littleBesovSpace φ (k + α) ∞) :
    ((A.littleHolderEquivLittleBesovSpace B φ hα0 hα1).symm u : HolderSection A k α) =
      (A.holderSectionEquivBesovSpace B φ hα0 hα1).symm u := by
  rw [littleHolderEquivLittleBesovSpace, ContinuousLinearEquiv.ofSubmodules_symm_apply]

end FiniteBundleAtlas

end TauCeti
