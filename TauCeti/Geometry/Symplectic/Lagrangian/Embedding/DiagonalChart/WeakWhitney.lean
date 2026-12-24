/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Diffeomorphism.Open
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weinstein chart of the diagonal on maps near the identity

Let $`M` be a compact manifold and let $`\varphi : U \simeq V` be a chart from an open neighbourhood
$`U` of the diagonal of $`M \times M` to an open neighbourhood $`V` of the zero section of
$`T\cdot M`, sending each diagonal point $`(x, x)` to the zero covector at $`x`, such as the
Weinstein chart of the diagonal of a compact symplectic manifold
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`).

{module}`TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart` reads the graphs of the
maps of a _smooth family_ $`k_p` through the identity as graphs of one-forms. This file does the
same for all maps $`k : M \to M` close to the identity in the weak Whitney ($`C^{\infty}`) topology
on $`C^{\infty}\langle I, M; I, M \rangle`, with no family, and shows that the resulting chart and
its inverse are continuous.

*The chart.* For a map $`k` near the identity, the graph $`\{(x, k(x))\}` lies in $`U`, and
$`x \mapsto \pi(\varphi(x, k x))` is a diffeomorphism of $`M`, with inverse $`f`. The covectors
$`\theta_k(y) = \varphi(f(y), k(f(y)))` form the graph of a one-form $`\theta_k`, whose image under
$`\varphi^{-1}` is the graph of $`k`:

$`\varphi^{-1}(\theta_k(y)) = (f(y), k(f(y)))`

({forward}`Diffeomorph.diagonalChart`,
{forward}`Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph`). The chart
$`k \mapsto \theta_k`, with values in the $`C^{\infty}` maps $`M \to T\cdot M`, sends the identity
to the zero section ({forward}`Diffeomorph.diagonalChart_id`) and is continuous at every map close
enough to the identity ({forward}`Diffeomorph.eventually_continuousAt_diagonalChart`). The one-form
is unique ({name}`Diffeomorph.eq_of_symm_section_mem_graph`), and when $`k` is a diffeomorphism and
$`\varphi` pulls $`\omega = -d\lambda` back to
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, it is closed exactly when $`k`
preserves $`\sigma` ({name}`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`).

*The inverse chart.* For a map $`S : M \to T\cdot M` near the zero section, $`S` has values in $`V`,
and both components $`f_1, f_2` of $`\varphi^{-1} \circ S` are diffeomorphisms. So the image of $`S`
under $`\varphi^{-1}` is the graph $`\{(f_1(x), h(f_1(x)))\}` of the diffeomorphism
$`h = f_2 \circ f_1^{-1}` ({forward}`Diffeomorph.diagonalChartSymm`,
{forward}`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm`). The inverse chart
$`S \mapsto h`, with values in the diffeomorphisms with their weak Whitney topology, sends the zero
section to the identity ({forward}`Diffeomorph.diagonalChartSymm_zero`) and is continuous at every
map close enough to the zero section
({forward}`Diffeomorph.eventually_continuousAt_diagonalChartSymm`). The two charts are inverse to
each other near the identity and near the zero section, among the maps lying over the identity of
$`M` ({forward}`Diffeomorph.eventually_diagonalChartSymm_diagonalChart`,
{forward}`Diffeomorph.eventually_diagonalChart_diagonalChartSymm`).

Both charts are built from continuous operations of the weak Whitney topologies: graphs, pairs and
composites of maps, composition with $`\varphi` or $`\varphi^{-1}` on maps with values in their open
domains ({name}`ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney`), and inversion of
diffeomorphisms ({name}`Diffeomorph.continuous_symm`). Maps close to a diffeomorphism of the compact
manifold $`M` are diffeomorphisms ({name}`Diffeomorph.isOpen_range_toContMDiffMap`), and the
diffeomorphisms carry the topology induced from the maps, so a map near a diffeomorphism is read
continuously as one ({name}`ContMDiffMap.continuousOn_toDiffeomorph`).

*Consequences.* For every $`C^{\infty}` map $`k` close to the identity, the graph of $`k` is the
image of the graph of a one-form lying in any prescribed neighbourhood of the zero section
({forward}`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`). For a compact
set $`K` of scalars and a one-form $`\alpha` close to zero, the image of the graph of $`s \alpha`
under $`\varphi^{-1}` is the graph of a diffeomorphism for every $`s \in K`
({forward}`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`).

{module -checked}`TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.LocallyContractible`
uses the two charts to show that the symplectomorphism group of a compact symplectic manifold is
strongly locally contractible.

## Main results

* {forward}`Diffeomorph.eventually_continuousAt_diagonalChart`,
  {forward}`Diffeomorph.eventually_continuousAt_diagonalChartSymm`: the chart and its inverse are
  continuous near the identity and near the zero section.
* {forward}`Diffeomorph.eventually_diagonalChartSymm_diagonalChart`,
  {forward}`Diffeomorph.eventually_diagonalChart_diagonalChartSymm`: they are inverse to each other
  there.
* {forward}`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`: for $`k` close
  to the identity in the weak Whitney topology, the graph of $`k` is the image under $`\varphi^{-1}`
  of the graph of a one-form whose graph lies in any prescribed weak Whitney neighbourhood of the
  zero section.
* {forward}`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`: for a one-form
  $`\alpha` close to the zero section in the weak Whitney topology and $`s` in a compact set, the
  image of the graph of $`s \alpha` under $`\varphi^{-1}` is the graph of a diffeomorphism.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* M. Hirsch, _Differential Topology_, GTM 33, Chapter 2, §1 (the weak topology).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}

/-! ### One-forms read from maps near the identity -/

variable (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-- The image under {lean}`φ` of a point of {lean}`U`, as a $`C^{\infty}` map into $`T\cdot M`. -/
private def imageMap : C^∞⟮I.prod I, U; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ⟨fun u ↦ φ u, contMDiff_subtypeVal.comp φ.contMDiff⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem imageMap_apply (u : U) : imageMap φ u = φ u :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The diagonal $`x \mapsto (x, x)` has values in {lean}`U`. -/
private theorem diagonal_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) (x : M) :
    (ContMDiffMap.id.prodMk ContMDiffMap.id : C^∞⟮I, M; I.prod I, M × M⟯) x ∈ U := by
  rw [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]
  exact (hφ₀ x).1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- {lean}`φ` sends the diagonal to the zero section, the graph of the zero one-form. -/
private theorem compOpens_imageMap_diagonal
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    (imageMap φ).compOpens (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
        (ContMDiffMap.id.prodMk ContMDiffMap.id) =
      (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap :=
  ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.compOpens_apply _ _ (diagonal_mem φ hφ₀), imageMap_apply, map_zero,
      ContMDiffSection.toContMDiffMap_zero_apply, ← (hφ₀ x).2]
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

/-! ### Graphs of one-forms near the zero section -/

/-- The image under $`\varphi^{-1}` of a point of {lean}`V`, followed by a $`C^{\infty}` map
$`pr : M \times M \to M`. -/
private def symmImageMap (pr : C^∞⟮I.prod I, M × M; I, M⟯) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), V; I, M⟯ :=
  pr.comp ⟨fun v ↦ φ.symm v, contMDiff_subtypeVal.comp φ.symm.contMDiff⟩

/-! ### Continuity of the chart and of its inverse -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The graph of the zero one-form is the zero section, in its simp-normal form. -/
private theorem degreeOneEquiv_zero_toContMDiffMap :
    (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap =
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap :=
  congrArg _ (map_zero _)

/-- The projection to {lean}`M` of the image under {lean}`φ` of the graph $`x \mapsto (x, k x)` of
{lean}`k`. -/
private def projGraph (k : C^∞⟮I, M; I, M⟯) : C^∞⟮I, M; I, M⟯ :=
  ContMDiffMap.totalSpaceProj.comp ((imageMap φ).compOpens
    (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
    (ContMDiffMap.id.prodMk k))

/-- *The Weinstein chart of the diagonal on maps.* For a map $`k : M \to M` near the identity, the
graph $`y \mapsto \theta_y` of the one-form $`\theta` whose graph $`\varphi^{-1}` carries onto the
graph of {lean}`k`: its value at $`y` is $`\varphi(f(y), k(f(y)))`, where $`f` is the inverse of the
diffeomorphism $`x \mapsto \pi(\varphi(x, k x))`. Only its values at maps near the identity are
meaningful ({forward}`Diffeomorph.eventually_exists_symm_diagonalChart_eq_graph`). -/
def diagonalChart (k : C^∞⟮I, M; I, M⟯) :
    C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  (imageMap φ).compOpens (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap
    (((projGraph φ k).toDiffeomorph).symm.toContMDiffMap.prodMk
      (k.comp ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap))

/-- The maps near which {name}`Diffeomorph.diagonalChart` is defined: their graphs lie in {lean}`U`,
and the projection of the image of the graph under {lean}`φ` is a diffeomorphism. -/
private def chartDomain : Set C^∞⟮I, M; I, M⟯ :=
  {k | ∀ x, (x, k x) ∈ U} ∩
    projGraph φ ⁻¹' range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)

omit [I.Boundaryless] [T2Space M] in
private theorem continuousOn_projGraph : ContinuousOn (projGraph φ) {k | ∀ x, (x, k x) ∈ U} :=
  fun k hk ↦ ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney
    ContMDiffMap.totalSpaceProj).continuousAt.comp
    ((ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney (imageMap φ) _
      (f := ContMDiffMap.id.prodMk k) hk).comp
      (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
        (continuous_const.prodMk continuous_id)).continuousAt)).continuousWithinAt

private theorem isOpen_chartDomain : IsOpen (chartDomain φ) := by
  refine (continuousOn_projGraph φ).isOpen_inter_preimage ?_
    (isOpen_range_toContMDiffMap (by simp))
  have h := (ContMDiffMap.isOpen_setOf_forall_mem (I := I) (M := M) (n := ∞) (J := I.prod I)
    U).preimage (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
      ((continuous_const (y := (ContMDiffMap.id : C^∞⟮I, M; I, M⟯))).prodMk continuous_id))
  convert h using 1
  ext k
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, ContMDiffMap.prodMk_apply,
    ContMDiffMap.id_apply, id_eq]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On its domain, the chart is the image under {lean}`φ` of the points $`(f(y), k(f(y)))`, where
$`f` is the inverse of the projection of the image of the graph of {lean}`k`. -/
private theorem diagonalChart_spec {k : C^∞⟮I, M; I, M⟯} (hk : k ∈ chartDomain φ) :
    ∃ (hU : ∀ y, (((projGraph φ k).toDiffeomorph).symm y,
        k (((projGraph φ k).toDiffeomorph).symm y)) ∈ U),
      (∀ y, φ.diagonalChart k y = φ ⟨_, hU y⟩) ∧
      ∀ x, (projGraph φ k).toDiffeomorph x = (φ ⟨(x, k x), hk.1 x⟩ : CotangentBundle I M).proj :=
  by
  have hU (y : M) : (((projGraph φ k).toDiffeomorph).symm y,
      k (((projGraph φ k).toDiffeomorph).symm y)) ∈ U := hk.1 _
  refine ⟨hU, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [diagonalChart, ContMDiffMap.compOpens_apply _ _ fun y ↦ hU y, imageMap_apply]
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply, coe_toContMDiffMap]
  · rw [← coe_toContMDiffMap, ContMDiffMap.toContMDiffMap_toDiffeomorph hk.2, projGraph,
      ContMDiffMap.comp_apply, ContMDiffMap.compOpens_apply _ _ fun x ↦ hk.1 x, imageMap_apply]
    simp only [ContMDiffMap.totalSpaceProj_apply, ContMDiffMap.prodMk_apply, ContMDiffMap.id_apply]

omit [I.Boundaryless] in
/-- The chart is continuous on its domain. -/
private theorem continuousOn_diagonalChart : ContinuousOn φ.diagonalChart (chartDomain φ) := by
  -- The inverse `f` of the projection of the image of the graph depends continuously on `k`.
  have hf : ContinuousOn (fun k ↦ ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap)
      (chartDomain φ) :=
    (continuous_toContMDiffMap.comp continuous_symm).comp_continuousOn
      (ContMDiffMap.continuousOn_toDiffeomorph.comp
        ((continuousOn_projGraph φ).mono fun _ hk ↦ hk.1) fun _ hk ↦ hk.2)
  have hF : ContinuousOn (fun k ↦ ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap.prodMk
      (k.comp ((projGraph φ k).toDiffeomorph).symm.toContMDiffMap)) (chartDomain φ) :=
    ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp_continuousOn (hf.prodMk
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp_continuousOn
        (continuousOn_id.prodMk hf)))
  intro k hk
  obtain ⟨hU, -, -⟩ := φ.diagonalChart_spec hk
  exact (ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney (imageMap φ) _ fun y ↦ by
    simp only [ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply]
    exact hU y).comp_continuousWithinAt (hF k hk)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem projGraph_id
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    projGraph φ ContMDiffMap.id = ContMDiffMap.id :=
  ContMDiffMap.ext fun x ↦ by
    rw [projGraph, ContMDiffMap.comp_apply, compOpens_imageMap_diagonal φ hφ₀, map_zero,
      ContMDiffSection.toContMDiffMap_zero_apply]
    simp only [ContMDiffMap.totalSpaceProj_apply, zeroSection_proj, ContMDiffMap.id_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem id_mem_chartDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ContMDiffMap.id ∈ chartDomain φ :=
  ⟨fun x ↦ (hφ₀ x).1, by
    rw [mem_preimage, projGraph_id φ hφ₀]
    exact ⟨_, toContMDiffMap_refl⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The chart sends the identity to the zero section. -/
@[simp]
theorem diagonalChart_id
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    φ.diagonalChart ContMDiffMap.id =
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap :=
  by
  rw [← degreeOneEquiv_zero_toContMDiffMap, ← compOpens_imageMap_diagonal φ hφ₀, diagonalChart,
    projGraph_id φ hφ₀, ContMDiffMap.toDiffeomorph_id, symm_refl, toContMDiffMap_refl]
  -- Mathlib has no `ContMDiffMap.id_comp`, so collapse `id.comp id` by extensionality.
  have hid : (ContMDiffMap.id : C^∞⟮I, M; I, M⟯).comp ContMDiffMap.id = ContMDiffMap.id :=
    ContMDiffMap.ext fun x ↦ by simp only [ContMDiffMap.comp_apply, ContMDiffMap.id_apply]
  rw [hid]

/-- *The Weinstein chart of the diagonal is continuous near the identity.* Let {lean}`M` be compact
and let $`\varphi : U \simeq V` be a chart from an open neighbourhood of the diagonal of
$`M \times M` to an open neighbourhood of the zero section of $`T\cdot M`, sending $`(x, x)` to the
zero covector at $`x`. Then the chart $`k \mapsto \theta_k` ({name}`Diffeomorph.diagonalChart`),
read in the weak Whitney topologies of the $`C^{\infty}` maps $`M \to M` and $`M \to T\cdot M`, is
continuous at every map close enough to the identity. -/
theorem eventually_continuousAt_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id, ContinuousAt φ.diagonalChart k := by
  filter_upwards [(isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀)] with k hk
  exact (φ.continuousOn_diagonalChart k hk).continuousAt ((isOpen_chartDomain φ).mem_nhds hk)

/-- *The chart reads maps near the identity as graphs of one-forms.* For every map $`k` close enough
to the identity, the value of {name}`Diffeomorph.diagonalChart` at $`k` lies over the identity of
{lean}`M` and in {lean}`V`, and there is a diffeomorphism $`f` of {lean}`M` with
$`\varphi^{-1}(\theta_k(y)) = (f(y), k(f(y)))`: the image under $`\varphi^{-1}` of the graph of
$`\theta_k` is the graph of $`k`. -/
theorem eventually_exists_symm_diagonalChart_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id, ∃ (hV : ∀ y, φ.diagonalChart k y ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ y, (φ.diagonalChart k y).proj = y ∧ (φ.symm ⟨_, hV y⟩ : M × M) = (f y, k (f y)) := by
  filter_upwards [(isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀)] with k hk
  obtain ⟨hU, hθ, hproj⟩ := φ.diagonalChart_spec hk
  refine ⟨fun y ↦ hθ y ▸ (φ _).property, ((projGraph φ k).toDiffeomorph).symm, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [hθ, ← hproj, apply_symm_apply]
  · have hpt : (⟨_, hθ y ▸ (φ _).property⟩ : V) = φ ⟨_, hU y⟩ := Subtype.ext (hθ y)
    rw [hpt, φ.symm_apply_apply]

/-- The image under $`\varphi^{-1}`, followed by $`pr : M \times M \to M`, of a map into $`T\cdot M`
with values in {lean}`V`. -/
private def symmComp (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) : C^∞⟮I, M; I, M⟯ :=
  (symmImageMap φ pr).compOpens ContMDiffMap.id S

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem symmComp_apply (pr : C^∞⟮I.prod I, M × M; I, M⟯)
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : ∀ x, S x ∈ V) (x : M) :
    symmComp φ pr S x = pr (φ.symm ⟨S x, hS x⟩) :=
  ContMDiffMap.compOpens_apply _ _ hS x

/-- *The inverse of the Weinstein chart of the diagonal.* For a map $`S : M \to T\cdot M` near the
zero section, such as the graph of a small one-form, the diffeomorphism $`h = f_2 \circ f_1^{-1}`
whose graph is the image of {lean}`S` under $`\varphi^{-1}`, where $`f_1` and $`f_2` are the two
components of $`\varphi^{-1} \circ S`. Only its values at maps near the zero section are meaningful
({forward}`Diffeomorph.eventually_exists_symm_eq_graph_diagonalChartSymm`). -/
def diagonalChartSymm (S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯) :
    M ≃ₘ⟮I, I⟯ M :=
  ((symmComp φ ContMDiffMap.fst S).toDiffeomorph).symm.trans
    ((symmComp φ ContMDiffMap.snd S).toDiffeomorph)

/-- The maps near which {name}`Diffeomorph.diagonalChartSymm` is defined: they have values in
{lean}`V`, and both components of their images under $`\varphi^{-1}` are diffeomorphisms. -/
private def chartSymmDomain : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  ({S | ∀ x, S x ∈ V} ∩ symmComp φ ContMDiffMap.fst ⁻¹'
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯)) ∩
    ({S | ∀ x, S x ∈ V} ∩ symmComp φ ContMDiffMap.snd ⁻¹'
      range (toContMDiffMap : (M ≃ₘ⟮I, I⟯ M) → C^∞⟮I, M; I, M⟯))

omit [I.Boundaryless] [T2Space M] in
private theorem continuousOn_symmComp (pr : C^∞⟮I.prod I, M × M; I, M⟯) :
    ContinuousOn (symmComp φ pr) {S | ∀ x, S x ∈ V} := fun _ hS ↦
  (ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney (symmImageMap φ pr) _
    hS).continuousWithinAt

private theorem isOpen_chartSymmDomain : IsOpen (chartSymmDomain φ) := by
  have hV := ContMDiffMap.isOpen_setOf_forall_mem (I := I) (M := M) (n := ∞)
    (J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) V
  exact ((continuousOn_symmComp φ _).isOpen_inter_preimage hV
    (isOpen_range_toContMDiffMap (by simp))).inter
    ((continuousOn_symmComp φ _).isOpen_inter_preimage hV (isOpen_range_toContMDiffMap (by simp)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On its domain, the inverse chart reads the image of {lean}`S` under $`\varphi^{-1}` as the graph
of a diffeomorphism, parametrized by the first component. -/
private theorem diagonalChartSymm_spec
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hS : S ∈ chartSymmDomain φ)
    (x : M) : (φ.symm ⟨S x, hS.1.1 x⟩ : M × M) =
      ((symmComp φ ContMDiffMap.fst S).toDiffeomorph x,
        φ.diagonalChartSymm S ((symmComp φ ContMDiffMap.fst S).toDiffeomorph x)) := by
  rw [diagonalChartSymm, coe_trans, Function.comp_apply, symm_apply_apply,
    ContMDiffMap.toDiffeomorph_apply hS.1.2, ContMDiffMap.toDiffeomorph_apply hS.2.2,
    symmComp_apply φ _ hS.1.1, symmComp_apply φ _ hS.1.1, ContMDiffMap.fst_apply,
    ContMDiffMap.snd_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A point of {lean}`V` whose image under $`\varphi^{-1}` is {lean}`u` is the image of {lean}`u`
under {lean}`φ`. -/
private theorem eq_apply_of_symm_eq {v : CotangentBundle I M} (hv : v ∈ V) {u : M × M}
    (hu : u ∈ U) (h : (φ.symm ⟨v, hv⟩ : M × M) = u) : v = φ ⟨u, hu⟩ := by
  have h' : φ.symm ⟨v, hv⟩ = ⟨u, hu⟩ := Subtype.ext h
  rw [← h', φ.apply_symm_apply]

omit [I.Boundaryless] in
/-- The inverse chart is continuous on its domain. -/
private theorem continuousOn_diagonalChartSymm :
    ContinuousOn φ.diagonalChartSymm (chartSymmDomain φ) := by
  have hV : chartSymmDomain φ ⊆ {S | ∀ x, S x ∈ V} := fun _ hS ↦ hS.1.1
  exact continuous_trans.comp_continuousOn ((continuous_symm.comp_continuousOn
    (ContMDiffMap.continuousOn_toDiffeomorph.comp ((continuousOn_symmComp φ _).mono hV)
      fun _ hS ↦ hS.1.2)).prodMk
    (ContMDiffMap.continuousOn_toDiffeomorph.comp ((continuousOn_symmComp φ _).mono hV)
      fun _ hS ↦ hS.2.2))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The chart carries the zero section to the diagonal, so $`\varphi^{-1}` followed by a map which
is the identity on the diagonal is the identity on the zero section. -/
private theorem symmComp_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (pr : C^∞⟮I.prod I, M × M; I, M⟯) (hpr : ∀ x, pr (x, x) = x) :
    (∀ x, (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x ∈ V) ∧
      symmComp φ pr (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap =
        ContMDiffMap.id := by
  obtain ⟨hV₀, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
  have hZ (x : M) : (SmoothForm.degreeOneEquiv (0 : SmoothForm I M ℝ 1)).toContMDiffMap x ∈ V := by
    rw [ContMDiffSection.toContMDiffMap_apply]
    exact hV₀ x
  refine ⟨hZ, ContMDiffMap.ext fun x ↦ ?_⟩
  rw [symmComp_apply φ pr hZ, ContMDiffMap.id_apply]
  refine (congrArg pr ?_).trans (hpr x)
  exact (congrArg (fun v : V ↦ (φ.symm v : M × M)) (Subtype.ext
    (ContMDiffSection.toContMDiffMap_apply _ x))).trans (hsymm₀ x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem zero_mem_chartSymmDomain
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap ∈
      chartSymmDomain φ := by
  rw [← degreeOneEquiv_zero_toContMDiffMap]
  obtain ⟨hZ, h₁⟩ := φ.symmComp_zero hφ₀ ContMDiffMap.fst fun _ ↦ rfl
  obtain ⟨-, h₂⟩ := φ.symmComp_zero hφ₀ ContMDiffMap.snd fun _ ↦ rfl
  exact ⟨⟨hZ, by rw [mem_preimage, h₁]; exact ⟨_, toContMDiffMap_refl⟩⟩,
    ⟨hZ, by rw [mem_preimage, h₂]; exact ⟨_, toContMDiffMap_refl⟩⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The inverse chart sends the zero section to the identity. -/
@[simp]
theorem diagonalChartSymm_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    φ.diagonalChartSymm
        (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap =
      Diffeomorph.refl I M ∞ := by
  rw [← degreeOneEquiv_zero_toContMDiffMap, diagonalChartSymm,
    (φ.symmComp_zero hφ₀ ContMDiffMap.fst fun _ ↦ rfl).2,
    (φ.symmComp_zero hφ₀ ContMDiffMap.snd fun _ ↦ rfl).2, ContMDiffMap.toDiffeomorph_id, symm_refl,
    refl_trans]

/-- *The inverse of the Weinstein chart of the diagonal is continuous near the zero section.* Let
{lean}`M` be compact and let $`\varphi : U \simeq V` be a chart from an open neighbourhood of the
diagonal of $`M \times M` to an open neighbourhood of the zero section of $`T\cdot M`, sending
$`(x, x)` to the zero covector at $`x`. Then {name}`Diffeomorph.diagonalChartSymm`, from the
$`C^{\infty}` maps $`M \to T\cdot M` to the diffeomorphisms of {lean}`M`, both with their weak
Whitney topologies, is continuous at every map close enough to the zero section. -/
theorem eventually_continuousAt_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ContinuousAt φ.diagonalChartSymm S := by
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀)] with S hS
  exact (φ.continuousOn_diagonalChartSymm S hS).continuousAt
    ((isOpen_chartSymmDomain φ).mem_nhds hS)

/-- *The inverse chart reads maps near the zero section as graphs of diffeomorphisms.* For every map
$`S : M \to T\cdot M` close enough to the zero section, $`S` has values in {lean}`V`, and there is a
diffeomorphism $`f` of {lean}`M` with $`\varphi^{-1}(S(x)) = (f(x), h(f(x)))` for
$`h = \operatorname{diagonalChartSymm}(\varphi, S)`: the image of $`S` under $`\varphi^{-1}` is the
graph of $`h`. -/
theorem eventually_exists_symm_eq_graph_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x)) := by
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀)] with S hS
  exact ⟨hS.1.1, _, φ.diagonalChartSymm_spec hS⟩

/-- *The inverse chart inverts the chart near the identity.* For every diffeomorphism $`k` of
{lean}`M` close enough to the identity, {name}`Diffeomorph.diagonalChartSymm` recovers $`k` from the
graph {name}`Diffeomorph.diagonalChart` applied to {lean}`φ` and $`k` of its one-form. -/
theorem eventually_diagonalChartSymm_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k : M ≃ₘ⟮I, I⟯ M in 𝓝 (Diffeomorph.refl I M ∞),
      φ.diagonalChartSymm (φ.diagonalChart k.toContMDiffMap) = k := by
  have hk := (continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)).eventually
    (φ.eventually_exists_symm_diagonalChart_eq_graph hφ₀)
  have hS := (continuous_toContMDiffMap.tendsto (Diffeomorph.refl I M ∞)).eventually
    ((φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto.eventually
      ((isOpen_chartSymmDomain φ).mem_nhds (φ.diagonalChart_id hφ₀ ▸
        φ.zero_mem_chartSymmDomain hφ₀)))
  filter_upwards [hk, hS] with k ⟨hV, f, hf⟩ hS
  -- Both charts read the image under `φ⁻¹` of the same map, so they have the same graph.
  have hgraph (y : M) := (hf y).2.symm.trans (φ.diagonalChartSymm_spec hS y)
  refine Diffeomorph.ext fun z ↦ ?_
  have h₁ := congrArg Prod.fst (hgraph (f.symm z))
  have h₂ := congrArg Prod.snd (hgraph (f.symm z))
  simp only [apply_symm_apply] at h₁ h₂
  rw [← h₁] at h₂
  exact h₂.symm

/-- *The chart inverts the inverse chart near the zero section.* For every map $`S : M \to T\cdot M`
lying over the identity of {lean}`M` and close enough to the zero section, for instance the graph of
a small one-form, the chart {name}`Diffeomorph.diagonalChart` recovers $`S` from the diffeomorphism
{name}`Diffeomorph.diagonalChartSymm` applied to {lean}`φ` and $`S`. -/
theorem eventually_diagonalChart_diagonalChartSymm
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      (∀ y, (S y).proj = y) → φ.diagonalChart (φ.diagonalChartSymm S).toContMDiffMap = S := by
  have hh : Tendsto (fun S ↦ (φ.diagonalChartSymm S).toContMDiffMap)
      (𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap)
      (𝓝 ContMDiffMap.id) := by
    rw [← toContMDiffMap_refl, ← φ.diagonalChartSymm_zero hφ₀]
    exact (continuous_toContMDiffMap.tendsto _).comp
      (φ.eventually_continuousAt_diagonalChartSymm hφ₀).self_of_nhds.tendsto
  filter_upwards [(isOpen_chartSymmDomain φ).mem_nhds (φ.zero_mem_chartSymmDomain hφ₀),
    hh.eventually ((isOpen_chartDomain φ).mem_nhds (φ.id_mem_chartDomain hφ₀))] with S hS hh
    hproj
  set h := φ.diagonalChartSymm S
  set f₁ := (symmComp φ ContMDiffMap.fst S).toDiffeomorph
  obtain ⟨hU, hθ, hD⟩ := φ.diagonalChart_spec hh
  -- `S x` is the image under `φ` of the point `(f₁ x, h (f₁ x))` of the graph of `h`.
  have hU' (x : M) : (f₁ x, h (f₁ x)) ∈ U := by
    rw [← φ.diagonalChartSymm_spec hS x]
    exact (φ.symm _).property
  have hS' (x : M) : S x = φ ⟨_, hU' x⟩ :=
    φ.eq_apply_of_symm_eq (hS.1.1 x) (hU' x) (φ.diagonalChartSymm_spec hS x)
  -- So the projection of the image of the graph of `h` inverts `f₁`.
  have hf (y : M) : ((projGraph φ h.toContMDiffMap).toDiffeomorph).symm y = f₁ y := by
    have hD' : (projGraph φ h.toContMDiffMap).toDiffeomorph (f₁ y) = y := by
      rw [hD]
      simp only [coe_toContMDiffMap]
      rw [← hS', hproj]
    rw [← symm_apply_apply ((projGraph φ h.toContMDiffMap).toDiffeomorph) (f₁ y), hD']
  refine ContMDiffMap.ext fun y ↦ ?_
  rw [hθ y, hS' y]
  simp only [coe_toContMDiffMap, hf]


/-! ### Reading maps and one-forms through the chart -/

/-- *The chart is the graph of a one-form near the identity.* For every map $`k` close enough to the
identity, the value of {name}`Diffeomorph.diagonalChart` at $`k` is the graph of a one-form
$`\theta` with values in {lean}`V`, and there is a diffeomorphism $`f` of {lean}`M` with
$`\varphi^{-1}(\theta_x) = (f(x), k(f(x)))`: the image of the graph of $`\theta` under
$`\varphi^{-1}` is the graph of $`k`. -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ k in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap = φ.diagonalChart k := by
  filter_upwards [φ.eventually_exists_symm_diagonalChart_eq_graph hφ₀] with k ⟨hV, f, hf⟩
  have hU (y : M) : (f y, k (f y)) ∈ U := by
    rw [← (hf y).2]
    exact (φ.symm _).property
  obtain ⟨θ, hθV, hgraph, hθ⟩ := φ.exists_smoothForm_of_proj_eq (φ.diagonalChart k).contMDiff
    (fun y ↦ (hf y).1) hU fun y ↦ φ.eq_apply_of_symm_eq (hV y) (hU y) (hf y).2
  exact ⟨θ, hθV, f, hgraph, ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffSection.toContMDiffMap_apply, hθ]⟩

/-- *Maps near the identity are read in the Weinstein chart of the diagonal as small one-forms.* Let
{lean}`M` be a compact boundaryless manifold and let $`\varphi : U \simeq V` be a chart from an open
neighbourhood of the diagonal of $`M \times M` to an open neighbourhood of the zero section of
$`T\cdot M`, sending $`(x, x)` to the zero covector at $`x`. Let {lean}`N` be a neighbourhood of the
zero section, the graph of the zero one-form, in the weak Whitney topology on the $`C^{\infty}` maps
$`M \to T\cdot M`. Then for every $`C^{\infty}` map $`k : M \to M` close enough to the identity in
the weak Whitney topology there are a one-form $`\theta`, whose graph lies in {lean}`V` and, as a
map $`M \to T\cdot M`, in {lean}`N`, and a diffeomorphism $`f` of {lean}`M` such that
$`\varphi^{-1}(\theta_x) = (f(x), k(f(x)))`: the image of the graph of $`\theta` is the whole graph
of $`k`. Each $`\theta` is determined by this property
({name}`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem eventually_exists_smoothForm_symm_section_eq_graph_and_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {N : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN : N ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ k : C^∞⟮I, M; I, M⟯ in 𝓝 ContMDiffMap.id,
      ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k (f x))) ∧
        (SmoothForm.degreeOneEquiv θ).toContMDiffMap ∈ N := by
  have hN' := (φ.eventually_continuousAt_diagonalChart hφ₀).self_of_nhds.tendsto
  rw [φ.diagonalChart_id hφ₀] at hN'
  filter_upwards [φ.eventually_exists_smoothForm_symm_section_eq_graph_and_eq_diagonalChart hφ₀,
    hN' hN]
    with k ⟨θ, hV, f, hgraph, hθ⟩ hkN
  exact ⟨θ, hV, f, hgraph, hθ ▸ hkN⟩

/-- *Graphs of one-forms near the zero section are graphs of diffeomorphisms.* Let {lean}`M` be a
compact manifold and let $`\varphi : U \simeq V` be a chart from an open neighbourhood of the
diagonal of $`M \times M` to an open neighbourhood of the zero section of $`T\cdot M`, sending
$`(x, x)` to the zero covector at $`x`. Let {lean}`K` be a compact set of scalars. For every
one-form $`\alpha` whose graph $`x \mapsto \alpha_x`, as a $`C^{\infty}` map $`M \to T\cdot M`, is
close enough to the zero section in the weak Whitney topology, and for every $`s \in K`, the graph
of $`s \cdot \alpha` lies in {lean}`V`, and there are diffeomorphisms $`f` and $`h` of {lean}`M`
such that $`\varphi^{-1}(s \alpha_x) = (f(x), h(f(x)))`: the image of the graph of $`s \cdot \alpha`
is the graph of $`h`. -/
theorem eventually_forall_smul_exists_symm_section_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∀ α : SmoothForm I M ℝ 1, (SmoothForm.degreeOneEquiv α).toContMDiffMap = S → ∀ s ∈ K,
        ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (s • α) x) ∈ V)
          (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) := by
  set Z :=
    (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap
  let Good : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ → Prop := fun S ↦
    ∃ (hS : ∀ x, S x ∈ V) (f h : M ≃ₘ⟮I, I⟯ M), ∀ x, (φ.symm ⟨S x, hS x⟩ : M × M) = (f x, h (f x))
  have hgood : ∀ᶠ S in 𝓝 Z, Good S :=
    (φ.eventually_exists_symm_eq_graph_diagonalChartSymm hφ₀).mono fun _ ⟨hS, f, hf⟩ ↦
      ⟨hS, f, _, hf⟩
  -- Near `Z` the multiples by `s ∈ K` stay near `s • Z = Z`, by compactness of `K`.
  have h₀ (s : ℝ) : ∀ᶠ T in 𝓝 ((vectorBundleFiberSMul s).comp Z), Good T := by
    rw [vectorBundleFiberSMul_comp_toContMDiffMap, smul_zero]
    exact hgood
  have hev : ∀ᶠ S in 𝓝 Z, ∀ s ∈ K, Good ((vectorBundleFiberSMul s).comp S) :=
    hK.eventually_forall_of_forall_eventually fun s _ ↦
      (continuous_vectorBundleFiberSMul_comp.tendsto (Z, s)).eventually (h₀ s)
  filter_upwards [hev] with S hS α hα s hs
  subst hα
  have hs' := hS s hs
  rw [vectorBundleFiberSMul_comp_toContMDiffMap, ← map_smul] at hs'
  obtain ⟨hS', f, h, hgr⟩ := hs'
  refine ⟨fun x ↦ ContMDiffSection.toContMDiffMap_apply (SmoothForm.degreeOneEquiv (s • α)) x ▸
    hS' x, f, h, fun x ↦ ?_⟩
  exact (congrArg (fun v : V ↦ (φ.symm v : M × M))
    (Subtype.ext (ContMDiffSection.toContMDiffMap_apply _ x).symm)).trans (hgr x)

end Diffeomorph
