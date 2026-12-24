/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Density.PreferredFrames
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.CoordChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of chart for the components of distributional sections

Let $`W \to M` be a smooth vector bundle with finite-dimensional model fibre $`G`, and $`T` a
distributional section of $`W` ({name}`TauCeti.BundleDistribution`), a functional on the tests of
the dual-density bundle $`W^* \otimes |\Lambda|`. In a restriction $`c` of the preferred chart at
$`\alpha` and the preferred frame of the dual-density bundle at $`\alpha`, $`T` has components
$`S_v` ({name}`Bundle.Trivialization.chartComponent`), distributions on the chart target indexed by
the covectors $`v`, the continuous $`\mathbb{R}`-linear maps from $`G` to $`\mathbb{R}`.

For a general bundle of tests the components change under a change of chart
$`\kappa = c \circ c'^{-1}` with the Jacobian $`|\det D\kappa|`
({name}`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`): a test function read in $`c'` is
pushed forward along $`\kappa` as a density. For the dual-density bundle the change of preferred
frame is itself the density transition, which multiplies by the inverse Jacobian
({name}`TauCeti.coordChangeL_trivializationAt_dualDensity`, from
{name}`TauCeti.DensityBundle.coordChangeL_trivializationAt`):

$`G'(x) v = |\det D(\kappa^{-1})(\kappa y)| \cdot v \circ G_W(x)` at $`x = c'^{-1} y`,

where $`G_W` is the change of the preferred frames of $`W`. The two factors cancel
({name}`TauCeti.abs_det_fderiv_mul_abs_det_tangentCoordChange`), so the components
of a distributional section transform like functions, with no Jacobian
({forward}`TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_sum`):

$`S'_v = \sum_j g_j \kappa^* S_{b_j}`, with $`g_j = b_j\cdot(v \circ G_W(c'^{-1} \cdot))`

over the basis $`(b_j)` of $`G \to_L[\mathbb{R}] \mathbb{R}` given by {name}`Module.finBasis`.
When the frames of $`W` at $`\alpha` and $`\alpha'` agree over the overlap, for instance
for the trivial line bundle, whose distributional sections are the scalar distributions on
$`M`, this is $`S'_v = \kappa^* S_v`
({forward}`TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_of_coordChangeL_eq_id`,
{forward}`TauCeti.BundleDistribution.restrictCLM_chartComponent_trivial`). This is the
transformation law in Hörmander's description of distributions on a manifold as families of
distributions on the chart images related by pullback along the chart transitions. It is the
comparison of chart readings needed to show that operations on distributions defined chart by chart,
such as the pullback along a smooth map, do not depend on the charts.

## Main results

* {forward}`TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_sum`: the change of chart for
  the components of a distributional section.
* {forward}`TauCeti.BundleDistribution.restrictCLM_chartComponent_eq_of_coordChangeL_eq_id`,
  {forward}`TauCeti.BundleDistribution.restrictCLM_chartComponent_trivial`: the components pull back
  along the chart transition when the frames of $`W` agree, in particular for scalar distributions.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions on a manifold, Definition 6.3.3).
* J. J. Duistermaat, J. A. C. Kolk, _Distributions: Theory and Applications_, Birkhäuser, 2010,
  §§16, 19 (densities and distributional sections).
-/

public section

noncomputable section

open Bundle Set Distribution TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti

/-! ### The change of chart for the components of a distributional section -/

namespace BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {α α' : M} {c c' : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source}
  {hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source}
  {hct' : c'.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α').baseSet}

/-- *Change of chart for the components of a distributional section.* Let {lean}`c` and {lean}`c'`
be restrictions of the preferred charts at {lean}`α` and at {lean}`α'`, read with the preferred
frames of the dual-density bundle, and $`\kappa = c \circ c'^{-1}` the change of charts. Let
{lean}`B` be an open set in the source of $`\kappa`, and $`g_j` smooth functions equal on {lean}`B`
to $`b_j\cdot(v \circ G_W(c'^{-1} \cdot))`, where $`G_W` is the change of preferred frame of
{lean}`W` from {lean}`α` to {lean}`α'` and $`(b_j)` the basis {lean}`Module.finBasis ℝ (G →L[ℝ] ℝ)`.
Then on {lean}`B` the component of {lean}`T` along {lean}`v` in {lean}`c'` is
$`\sum_j g_j \kappa^* S_{b_j}`, where $`S_{b_j}` are the components of {lean}`T` in {lean}`c`.
Unlike for general bundle tests ({name}`Bundle.Trivialization.restrictCLM_chartComponent_eq_sum`),
no Jacobian of $`\kappa` appears: it is absorbed by the density factor of the tests. -/
theorem restrictCLM_chartComponent_eq_sum (T : BundleDistribution I M G W) (v : G →L[ℝ] ℝ)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    {g : Fin (Module.finrank ℝ (G →L[ℝ] ℝ)) → E → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgB : ∀ j, ∀ y ∈ B, g j y = (Module.finBasis ℝ (G →L[ℝ] ℝ)).coord j
      (v.comp ((trivializationAt G W α).coordChangeL ℝ (trivializationAt G W α') (c'.symm y) :
        G →L[ℝ] G))) :
    (restrictCLM ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)
        α').chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      ∑ j, smulLeftCLM B ℂ ⊤ (g j) (compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).chartComponent
          c hc hct T (Module.finBasis ℝ (G →L[ℝ] ℝ) j))) := by
  refine Bundle.Trivialization.restrictCLM_chartComponent_eq_sum T v he he' hB hBc hg
    fun j y hy ↦ ?_
  have hy' := hB hy
  have hx' : c'.symm y ∈ c'.source := c'.map_target hy'.1
  have hsub : ∀ {β : M} {d : OpenPartialHomeomorph M E}, d.source ⊆
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) β).baseSet →
      d.source ⊆ (extChartAt I β).source := fun hd x hx ↦ by
    rw [extChartAt_source]
    rw [baseSet_trivializationAt_dualDensity] at hd
    exact (hd hx).1
  rw [hgB j y hy, coordChangeL_trivializationAt_dualDensity ⟨hct' hx', hct hy'.2⟩, map_smul,
    smul_eq_mul, ← mul_assoc, abs_det_fderiv_mul_abs_det_tangentCoordChange (hsub hct)
      (hsub hct') hcα hcα' hy', one_mul]

/-- *Change of chart when the frames agree.* If the preferred frames of {lean}`W` at {lean}`α` and
at {lean}`α'` agree over $`c'^{-1} B`, then on {lean}`B` the component of a distributional section
{lean}`T` along {lean}`v` in {lean}`c'` is the pullback $`\kappa^* S_v` of its component along
{lean}`v` in {lean}`c`, along the change of charts $`\kappa = c \circ c'^{-1}`. -/
theorem restrictCLM_chartComponent_eq_of_coordChangeL_eq_id (T : BundleDistribution I M G W)
    (v : G →L[ℝ] ℝ) (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E))
    (hW : ∀ y ∈ B, ((trivializationAt G W α).coordChangeL ℝ (trivializationAt G W α') (c'.symm y) :
      G →L[ℝ] G) = ContinuousLinearMap.id ℝ G) :
    (restrictCLM ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x)
        α').chartComponent c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        ((trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).chartComponent
          c hc hct T v) := by
  set b := Module.finBasis ℝ (G →L[ℝ] ℝ)
  rw [restrictCLM_chartComponent_eq_sum (hc := hc) (hct := hct) T v hcα hcα' he he' hB hBc
      (g := fun j _ ↦ b.coord j v)
      (fun _ ↦ contDiff_const) fun j y hy ↦ by rw [hW y hy, ContinuousLinearMap.comp_id],
    Bundle.Trivialization.chartComponent_eq_sum _ c hc hct b T v, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smulLeftCLM_const, Module.Basis.coord_apply, ← map_smul]
  ext φ
  simp [b]

end BundleDistribution

/-! ### Scalar distributions -/

namespace BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {α α' : M} {c c' : OpenPartialHomeomorph M E}
  {hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source}
  {hct : c.source ⊆ (trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).baseSet}
  {hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c' c'.source}
  {hct' : c'.source ⊆ (trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α').baseSet}

/-- *Scalar distributions transform like functions.* The distributional sections of the trivial line
bundle are the scalar distributions on {lean}`M`, paired with densities. Read in restrictions
{lean}`c` and {lean}`c'` of the preferred charts at {lean}`α` and at {lean}`α'`, their components
are related on every open set {lean}`B` of the source of the change of charts
$`\kappa = c \circ c'^{-1}` by the pullback along $`\kappa`, with no Jacobian factor:
$`S'_v = \kappa^* S_v`. -/
theorem restrictCLM_chartComponent_trivial (T : BundleDistribution I M ℝ (Bundle.Trivial M ℝ))
    (v : ℝ →L[ℝ] ℝ) (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hcα' : ∀ x ∈ c'.source, c' x = extChartAt I α' x)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c) (c'.symm.trans c).source)
    (he' : ContDiffOn ℝ (⊤ : ℕ∞) (c'.symm.trans c).symm (c'.symm.trans c).target)
    {B : Opens E} (hB : (B : Set E) ⊆ (c'.symm.trans c).source)
    (hBc : MapsTo (c'.symm.trans c) B (⟨c.target, c.open_target⟩ : Opens E)) :
    (restrictCLM ((trivializationAt (ℝ →L[ℝ] ℝ)
        (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α').chartComponent
          c' hc' hct' T v) : 𝓓'(B, ℂ)) =
      compCLMOfOpenPartialHomeomorph (c'.symm.trans c) he he' hB hBc
        ((trivializationAt (ℝ →L[ℝ] ℝ)
          (fun x ↦ Bundle.Trivial M ℝ x →L[ℝ] DensityBundle I M x) α).chartComponent
            c hc hct T v) :=
  restrictCLM_chartComponent_eq_of_coordChangeL_eq_id T v hcα hcα' he he' hB hBc fun y _ ↦ by
    simp only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization.coordChangeL, ContinuousLinearEquiv.coe_refl]

end BundleDistribution

end TauCeti
