/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Slice charts at the points of the graph of a smooth map

Let $`\varphi : M \to M'` be a $`C^n` map, $`n \ne 0`, between boundaryless manifolds modelled on
complete spaces $`E` and $`E'` over $`\mathbb{R}` or $`\mathbb{C}`. At each point $`(x, \varphi x)`
of its graph, a chart of the maximal atlas of $`M \times M'`, for the product charts with values in
$`E \times E'` ({name}`TauCeti.chartedSpaceProd`, a local instance), flattens a set of points of the
graph containing $`(x, \varphi x)` onto a linear subspace, and the tangent space of that set at
$`(x, \varphi x)` is the graph of the differential of $`\varphi` at $`x`
({forward}`ContMDiff.exists_isSliceChart_graph`). That set contains all the points of the graph near
$`(x, \varphi x)`.

In the preferred charts at $`x` and at $`\varphi x`, the graph is the zero set of
$`(u, u') \mapsto u' - g u`, where $`g` is the coordinate expression of $`\varphi`. The differential
$`(v, v') \mapsto v' - d\varphi(v)` of this map is onto, and its kernel is the graph of $`d\varphi`,
complemented by the second axis, so the regular level set theorem in a chart
({name}`TauCeti.exists_isSliceChart_chart_inter_preimage_zero`) applies.

A submanifold $`S \times S'` of $`M \times M'` is transverse to the graph at $`(x, \varphi x)`
exactly when $`d\varphi` carries the tangent space of $`S` at $`x` onto a subspace which together
with that of $`S'` spans the tangent space of $`M'`
({name (scope := "TauCeti.LinearAlgebra.Prod.Graph")}`LinearMap.codisjoint_graph_prod_iff`):
transversality of the restriction of $`\varphi` to $`S` to the submanifold $`S'` is transversality
of the graph of $`\varphi` to $`S \times S'`.

## Main results

* {forward}`ContMDiff.exists_isSliceChart_graph`: at each point of the graph of a $`C^n` map, a
  chart of the maximal atlas flattens a set of points of the graph containing it, whose tangent
  space there is the graph of the differential.
-/

public section

open Set Topology
open scoped ContDiff Manifold

variable {𝕜 E E' M M' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M'] {n : ℕ∞ω}
  [IsManifold 𝓘(𝕜, E) n M] [IsManifold 𝓘(𝕜, E') n M'] {φ : M → M'}

attribute [local instance low] TauCeti.chartedSpaceProd

attribute [local instance] TauCeti.isManifold_chartedSpaceProd

omit [CompleteSpace E] [CompleteSpace E'] in
/-- *The graph is a regular zero set in the product chart.* For a $`C^n` map {lean}`φ`, $`n \ne 0`,
read in the preferred chart $`\chi_0` of $`M \times M'` at {lean}`(x, φ x)`: on an open set $`V` of
coordinates, a $`C^n` map $`G` vanishes at the image of {lean}`(x, φ x)`, its derivative $`T` there
is onto with complemented kernel the graph of the differential of {lean}`φ` at {lean}`x`, and the
points of the chart domain where $`G \circ \chi_0` vanishes are exactly the points of the graph of
{lean}`φ` there. -/
private theorem exists_contDiffOn_hasFDerivAt_graph (hφ : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n φ)
    (hn : n ≠ 0) (x : M) :
    ∃ (V : Set (E × E')) (G : E × E' → E') (T : E × E' →L[𝕜] E'), IsOpen V ∧
      extChartAt 𝓘(𝕜, E × E') (x, φ x) (x, φ x) ∈ V ∧ ContDiffOn 𝕜 n G V ∧
      HasFDerivAt G T (extChartAt 𝓘(𝕜, E × E') (x, φ x) (x, φ x)) ∧
      G (extChartAt 𝓘(𝕜, E × E') (x, φ x) (x, φ x)) = 0 ∧ T.range = ⊤ ∧
      T.ker.ClosedComplemented ∧
      T.ker = LinearMap.graph ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') φ x).toLinearMap : E →ₗ[𝕜] E') ∧
      (∀ w ∈ ((extChartAt 𝓘(𝕜, E × E') (x, φ x)).source ∩
          extChartAt 𝓘(𝕜, E × E') (x, φ x) ⁻¹' V) ∩
        (G ∘ extChartAt 𝓘(𝕜, E × E') (x, φ x)) ⁻¹' {0}, w.2 = φ w.1) ∧
      ∀ w ∈ (extChartAt 𝓘(𝕜, E × E') (x, φ x)).source ∩
          extChartAt 𝓘(𝕜, E × E') (x, φ x) ⁻¹' V,
        w.2 = φ w.1 → G (extChartAt 𝓘(𝕜, E × E') (x, φ x) w) = 0 := by
  set e := extChartAt 𝓘(𝕜, E) x
  set e' := extChartAt 𝓘(𝕜, E') (φ x)
  set D : E →L[𝕜] E' := mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') φ x
  -- In the charts at `x` and `φ x`, the graph is the zero set of `(u, u') ↦ u' - g u`.
  set g : E → E' := e' ∘ φ ∘ e.symm
  set V₁ : Set E := e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source)
  have hex : e.symm (e x) = x := extChartAt_to_inv x
  have hχ₀ : extChartAt 𝓘(𝕜, E × E') (x, φ x) = e.prod e' :=
    TauCeti.extChartAt_chartedSpaceProd _
  have hpt : extChartAt 𝓘(𝕜, E × E') (x, φ x) (x, φ x) = (e x, e' (φ x)) := by
    rw [hχ₀, PartialEquiv.prod_coe]
  -- The derivative of `g` at the image of `x` is the differential of `φ`: unfolded,
  -- `writtenInExtChartAt` is `g` by the definitions of `e` and `e'`, and the tangent spaces of `M`
  -- and `M'` are the model spaces `E` and `E'`, so `hd` is the goal.
  have hgd : HasFDerivAt g D (e x) := by
    have hd := (hφ.mdifferentiableAt (x := x) hn).hasMFDerivAt.2
    rwa [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ, writtenInExtChartAt] at hd
  set T : E × E' →L[𝕜] E' :=
    ContinuousLinearMap.snd 𝕜 E E' - D.comp (ContinuousLinearMap.fst 𝕜 E E')
  have hker : T.ker = LinearMap.graph (D : E →ₗ[𝕜] E') := by
    ext v
    simp [T, LinearMap.mem_graph_iff, sub_eq_zero]
  have hxV : extChartAt 𝓘(𝕜, E × E') (x, φ x) (x, φ x) ∈ V₁ ×ˢ univ := by
    rw [hpt]
    refine ⟨⟨mem_extChartAt_target x, ?_⟩, mem_univ _⟩
    simp only [mem_preimage, hex]
    exact mem_extChartAt_source _
  refine ⟨V₁ ×ˢ univ, fun u ↦ u.2 - g u.1, T,
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source (φ x)).preimage hφ.continuous)).prod isOpen_univ,
    hxV,
    contDiffOn_snd.sub (((contMDiff_iff.1 hφ).2 x (φ x)).comp contDiffOn_fst fun _ hu ↦ hu.1),
    hpt ▸ hasFDerivAt_snd.sub (hgd.comp (e x, e' (φ x)) hasFDerivAt_fst),
    by simp only [hpt, g, Function.comp_apply, hex, sub_self],
    LinearMap.range_eq_top.2 fun v ↦ ⟨(0, v), by simp [T]⟩,
    -- The second axis splits `T`, so its kernel is complemented.
    T.closedComplemented_ker_of_rightInverse (ContinuousLinearMap.inr 𝕜 E E') fun v ↦ by
      simp [T],
    hker, ?_, ?_⟩
  -- A point of the zero set lies on the graph, since the chart at `φ x` is injective.
  · rintro ⟨w, w'⟩ ⟨⟨hws, hwV⟩, hw0⟩
    rw [hχ₀, PartialEquiv.prod_source] at hws
    rw [mem_preimage, hχ₀] at hwV
    have hφw : φ w ∈ e'.source := by
      have h₂ := hwV.1.2
      rwa [mem_preimage, PartialEquiv.prod_coe, mem_preimage, e.left_inv hws.1] at h₂
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, hχ₀, PartialEquiv.prod_coe,
      sub_eq_zero, g, e.left_inv hws.1] at hw0
    exact e'.injOn hws.2 hφw hw0
  -- Conversely, `G` vanishes on the points of the graph in the chart domain.
  · rintro ⟨w, w'⟩ ⟨hws, -⟩ (rfl : w' = φ w)
    rw [hχ₀, PartialEquiv.prod_source] at hws
    simp only [hχ₀, PartialEquiv.prod_coe, g, Function.comp_apply, e.left_inv hws.1, sub_self]

/-- *The graph of a $`C^n` map is flattened near each of its points.* For a $`C^n` map
$`\varphi : M \to M'`, $`n \ne 0`, and a point {lean}`x` of {lean}`M`, a chart of the maximal atlas
of $`M \times M'` flattens a set $`Z` of points of the graph of {lean}`φ` containing
{lean}`(x, φ x)` onto a subspace $`L`, and the tangent space of $`Z` at {lean}`(x, φ x)` is the
graph of the differential of {lean}`φ` at {lean}`x`. The set $`Z` contains every point of the graph
near {lean}`(x, φ x)`. -/
theorem ContMDiff.exists_isSliceChart_graph (hφ : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') n φ) (hn : n ≠ 0)
    (x : M) :
    ∃ (Z : Set (M × M')) (L : Submodule 𝕜 (E × E'))
      (χ : OpenPartialHomeomorph (M × M') (E × E')),
      χ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E × E') n (M × M') ∧
      TauCeti.IsSliceChart χ (L : Set (E × E')) Z ∧
      (x, φ x) ∈ χ.source ∧ (x, φ x) ∈ Z ∧ (∀ w ∈ Z, w.2 = φ w.1) ∧
      Z ∈ 𝓝[{w | w.2 = φ w.1}] (x, φ x) ∧
      Submodule.span 𝕜 (TauCeti.mtangentConeAt 𝓘(𝕜, E × E') Z (x, φ x)) =
        LinearMap.graph ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') φ x).toLinearMap : E →ₗ[𝕜] E') := by
  obtain ⟨V, G, T, hV, hxV, hG, hT, hG0, hTr, hkerc, hker, hgraph, hgraph'⟩ :=
    exists_contDiffOn_hasFDerivAt_graph hφ hn x
  obtain ⟨χ, hχ, hxχ, hslice, hspan⟩ := TauCeti.exists_isSliceChart_chart_inter_preimage_zero
    (M := M × M') hn hV hxV hG hT hG0 hTr hkerc
  refine ⟨_, _, χ, hχ, hslice, hxχ, ⟨⟨mem_extChartAt_source _, hxV⟩, hG0⟩, hgraph,
    mem_nhdsWithin.2 ⟨_, (continuousOn_extChartAt _).isOpen_inter_preimage
      (isOpen_extChartAt_source _) hV, ⟨mem_extChartAt_source _, hxV⟩,
      fun w hw ↦ ⟨hw.1, hgraph' w hw.1 hw.2⟩⟩, hspan.trans hker⟩
