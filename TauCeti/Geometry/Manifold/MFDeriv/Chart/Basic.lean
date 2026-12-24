/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Manifold derivatives and regularity read in charts

A map $`f : M \to M'` with manifold derivative $`f'` at $`x'` becomes, in the extended charts
centred at any $`x` and $`y` whose sources contain $`x'` and $`f(x')`, a map between model vector
spaces. Its Fréchet derivative within $`\operatorname{range}(I)` is $`f'` conjugated by the
derivatives of the two charts. Mathlib's {name}`mdifferentiableAt_iff_of_mem_source` records
differentiability in such charts, but not the value of the derivative. Change-of-variables arguments
on a manifold need that value, because they integrate the absolute Jacobian determinant of $`f` read
in fixed charts.

The preferred-chart identifications used here are in
{module}`TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred`.

## Main results

* *Arbitrary charts on $`C^1` and $`C^n` manifolds*:
  - {forward}`TauCeti.hasFDerivWithinAt_extChartAt_coordChange`,
    {forward}`TauCeti.mfderivWithin_extChartAt_symm_of_subset`, and
    {forward}`TauCeti.tangentCoordChange_tangentCoordChange`: derivatives of coordinate changes,
    inverse charts on subsets, and inverse tangent coordinate changes.
  - {forward}`TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt`,
    {forward}`TauCeti.fderiv_comp_extChartAt_symm_injective`,
    {forward}`TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    {forward}`TauCeti.mvfderiv_eq_iff_fderiv_comp_extChartAt_symm_eq`, and
    {forward}`TauCeti.eventually_mfderiv_eq_zero_iff_extChartAt_symm`: compare differentials, zeros,
    injectivity, and critical points across arbitrary charts for maps into a normed space.
  - {forward}`TauCeti.fderivWithin_comp_extChartAt_symm`,
    {forward}`TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source`,
    {forward}`ContMDiffOn.exists_forall_norm_mvfderiv_le_mul_norm`,
    {forward}`HasMFDerivAt.hasFDerivAt_extChartAt_comp`,
    {forward}`ContinuousAt.fderiv_extChartAt_comp_apply`,
    {forward}`ContinuousAt.symmL_fderiv_extChartAt_comp_apply`, and
    {forward}`ContinuousAt.eventually_trivializationAt_symm_fderiv_extChartAt_comp_eq_mfderiv`:
    chart-coordinate derivatives, variations of families of maps in tangent coordinates, and
    compact-set bounds for maps out of or into a manifold.
  - {forward}`TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`: convergence
    of {name}`mfderiv` in the tangent bundle, at fixed or moving points, follows from convergence of
    the coordinate derivatives in one chart.
  - {forward}`HasMFDerivAt.hasFDerivWithinAt_of_mem_source`,
    {forward}`ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`,
    {forward}`MDifferentiableAt.fderivWithin_extChartAt_target_apply`,
    {forward}`ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff`, and
    {forward}`MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero`:
    coordinate derivatives within $`\operatorname{range}(I)` and zero-differential transfer for maps
    between $`C^1` manifolds.
  - {forward}`ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm`,
    {forward}`ContMDiffOn.contDiffOn_extChartAt_comp`,
    {forward}`ContMDiff.contDiffOn_extChartAt_comp`, {forward}`TauCeti.contDiffAt_ext_coord_change`,
    {forward}`TauCeti.contDiffAt_ext_coord_change_extChartAt`, and
    {forward}`TauCeti.isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt`: $`C^n` regularity of maps,
    coordinate changes, and open coordinate domains on $`C^n` manifolds.
* *Self-model, composite, and $`M \times \mathbb{k}` charts*:
  - {forward}`ContMDiffAt.contDiffAt_comp_chartAt_symm`,
    {forward}`MDifferentiableAt.differentiableAt_chartAt_comp`,
    {forward}`ContinuousAt.fderiv_chartAt_comp`, {forward}`TauCeti.mfderiv_chartAt_symm_self`,
    {forward}`TauCeti.fderiv_comp_chartAt_symm`,
    {forward}`TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm`,
    {forward}`TauCeti.ker_mvfderiv_eq_ker_fderiv_comp_chartAt_symm`,
    {forward}`TauCeti.eventually_differentiableAt_chart_comp_of_eventually_mdifferentiableAt`, and
    {forward}`TauCeti.eventually_mdifferentiableAt_chart_symm_comp_of_eventually_differentiableAt`:
    regularity, derivatives, kernels, and product-chart differentiability for manifolds modelled on
    their model space.
  - {forward}`TauCeti.writtenInExtChartAt_chartAt_comp_eventuallyEq`,
    {forward}`TauCeti.hasMFDerivAt_chartAt_comp`, and {forward}`TauCeti.contMDiffAt_chartAt_comp`:
    preferred charts of a composite charted space read as the identity near their centre within
    $`\operatorname{range}(I)`.
  - {forward}`TauCeti.fderiv_comp_extChartAt_symm_apply_zero_one`,
    {forward}`TauCeti.deriv_prodMk_eventuallyEq_fderiv`,
    {forward}`ContMDiff.contMDiff_deriv_prodMk`, and {forward}`ContMDiff.continuous_deriv_prodMk`:
    derivatives along the scalar factor of $`M \times \mathbb{k}` in coordinates and their $`C^n` /
    continuity regularity.
* *Strict differentiability over $`\mathbb{R}` or $`\mathbb{C}`*:
  {forward}`ContMDiffAt.hasStrictFDerivAt_extChartAt_conj` gives strict differentiability of the
  preferred coordinate expression of a $`C^1` map on a boundaryless manifold over an {name}`RCLike`
  field.
-/

public section

open Set
open scoped Manifold Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Derivatives in arbitrary charts of a $`C^1` manifold -/

section C1Manifold

variable [IsManifold I 1 M]

namespace TauCeti

/-- On a subset of a chart overlap, the derivative of the extended coordinate change is its
Fréchet derivative within the full model range, including at boundary and corner points. -/
theorem hasFDerivWithinAt_extChartAt_coordChange (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    ∀ y ∈ (extChartAt I α) '' s,
      HasFDerivWithinAt ((extChartAt I α).symm ≫ extChartAt I β)
        (fderivWithin 𝕜 (extChartAt I β ∘ (extChartAt I α).symm) (Set.range I) y)
        ((extChartAt I α) '' s) y := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hasFDerivWithinAt_tangentCoordChange (I := I) (hsub hx)).mono
    fun _ ⟨_, _, hz⟩ ↦ hz ▸ mem_range_self _

/-- On a subset of the chart target, at a point where it has unique derivatives, the derivative of
the inverse chart within the subset is its derivative within the model range. -/
theorem mfderivWithin_extChartAt_symm_of_subset (x₀ : M) {s : Set E}
    (hs : s ⊆ (extChartAt I x₀).target) {y : E} (hy : y ∈ s) (hsu : UniqueDiffWithinAt 𝕜 s y) :
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm s y =
      mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) y :=
  mfderivWithin_subset (fun _ hz ↦ extChartAt_target_subset_range x₀ (hs hz))
    hsu.uniqueMDiffWithinAt (mdifferentiableWithinAt_extChartAt_symm (hs hy))

/-- Changing tangent coordinates from the chart at {lean}`x` to the chart at {lean}`y` and back is
the identity at every point of both chart sources. -/
theorem tangentCoordChange_tangentCoordChange {x y z : M} (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) (v : E) :
    tangentCoordChange I y x z (tangentCoordChange I x y z v) = v := by
  rw [tangentCoordChange_comp ⟨⟨hx, hy⟩, hx⟩, tangentCoordChange_self hx]

end TauCeti

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

section SourceCharts

variable {f : M → F} {x y : M}

/-- At a point {lean}`y` of the source of the extended chart at {lean}`x`, the manifold derivative
of a map into a normed space is the Fréchet derivative of its coordinate expression
{lean}`f ∘ (extChartAt I x).symm` at the chart image of {lean}`y`, composed with the manifold
derivative of the chart, provided the coordinate expression is Fréchet differentiable there. The
chart need not be centred at {lean}`y`. -/
theorem mfderiv_eq_fderiv_comp_mfderiv_extChartAt (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, F) f y = (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)).comp
      (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y) := by
  have he : HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) y (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y) :=
    (mdifferentiableAt_extChartAt (by simpa using hy)).hasMFDerivAt
  have hfeq : f =ᶠ[𝓝 y] (f ∘ (extChartAt I x).symm) ∘ extChartAt I x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  exact ((hg.hasFDerivAt.hasMFDerivAt.comp y he).congr_of_eventuallyEq_abuse hfeq).mfderiv

/-- Read in a chart, a map into a normed space whose manifold derivative at {lean}`y` is injective
has injective Fréchet derivative at the chart image of {lean}`y`, provided the coordinate expression
is Fréchet differentiable there. -/
theorem fderiv_comp_extChartAt_symm_injective (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y))
    (hf : Function.Injective (mfderiv I 𝓘(𝕜, F) f y)) :
    Function.Injective (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy hg, ← hL] at hf
  exact Function.Injective.of_comp_right (g := L) hf L.surjective

/-- Read in a chart whose source contains {lean}`y`, a map into a normed space with differentiable
coordinate expression has zero manifold derivative at {lean}`y` exactly when that coordinate
expression has zero Fréchet derivative at the chart image of {lean}`y`. -/
theorem mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
    (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, F) f y = 0 ↔
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy hg, ← hL]
  -- `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` and `F`.
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ L

/-- Read in a chart whose source contains {lean}`y`, two maps into a normed space have the same
differential at {lean}`y` exactly when, near the chart image of {lean}`y`, their coordinate
expressions agree with maps {lean}`f'` and {lean}`g'` that are differentiable there with the same
Fréchet derivative. Taking {lean}`f' = f ∘ (extChartAt I x).symm` and
{lean}`g' = g ∘ (extChartAt I x).symm` compares the coordinate expressions themselves. -/
theorem mvfderiv_eq_iff_fderiv_comp_extChartAt_symm_eq {g : M → F} {f' g' : E → F}
    (hy : y ∈ (extChartAt I x).source)
    (hf : f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x y)] f')
    (hg : g ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x y)] g')
    (hf' : DifferentiableAt 𝕜 f' (extChartAt I x y))
    (hg' : DifferentiableAt 𝕜 g' (extChartAt I x y)) :
    mvfderiv I f y = mvfderiv I g y ↔
      fderiv 𝕜 f' (extChartAt I x y) = fderiv 𝕜 g' (extChartAt I x y) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mvfderiv, mvfderiv,
    mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy (hf'.congr_of_eventuallyEq hf),
    mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy (hg'.congr_of_eventuallyEq hg),
    hf.fderiv_eq, hg.fderiv_eq, ← hL]
  -- The model tangent spaces reduce to the model vector spaces on both sides.
  simp only [← ContinuousLinearMap.coe_inj]
  exact LinearMap.cancel_right (g := L.toLinearEquiv.toLinearMap) L.surjective

open Filter in
/-- Transfer of local uniqueness of critical points to the manifold. Suppose that $`\eta(q_1)` lies
in the target of the extended chart at {lean}`x` for $`q_1` near {lean}`p`, and that near
{lean}`(p, extChartAt I x x)` the coordinate expression
$`v \mapsto f(q_1, (\operatorname{extChartAt}(I, x))^{-1}(v))` is differentiable in $`v` and its
Fréchet derivative at $`q_2` vanishes exactly when $`\eta(q_1) = q_2`. Then near $`(p, x)` the
manifold derivative of $`y \mapsto f(q_1, y)` at $`q_2` vanishes exactly when
$`(\operatorname{extChartAt}(I, x))^{-1}(\eta(q_1)) = q_2`. This transfers the equivalence only: it
does not assert that a critical point exists. -/
theorem eventually_mfderiv_eq_zero_iff_extChartAt_symm {P : Type*} [TopologicalSpace P]
    {f : P × M → F} {p : P} {x : M} {η : P → E}
    (hslice : ∀ᶠ q in 𝓝 (p, extChartAt I x x),
      DifferentiableAt 𝕜 (fun v ↦ f (q.1, (extChartAt I x).symm v)) q.2)
    (htarget : ∀ᶠ q in 𝓝 p, η q ∈ (extChartAt I x).target)
    (huniq : ∀ᶠ q in 𝓝 (p, extChartAt I x x),
      fderiv 𝕜 (fun v ↦ f (q.1, (extChartAt I x).symm v)) q.2 = 0 ↔ η q.1 = q.2) :
    ∀ᶠ q in 𝓝 (p, x), mfderiv I 𝓘(𝕜, F) (fun y ↦ f (q.1, y)) q.2 = 0 ↔
      (extChartAt I x).symm (η q.1) = q.2 := by
  let φ := extChartAt I x
  have hmap : ContinuousAt (fun q : P × M ↦ (q.1, φ q.2)) (p, x) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x).comp continuousAt_snd)
  have hsnear : ∀ᶠ q : P × M in 𝓝 (p, x), q.2 ∈ φ.source :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds x)
  filter_upwards [hmap.eventually huniq, hmap.eventually hslice, hsnear,
    continuousAt_fst.preimage_mem_nhds htarget] with q hu hg hs ht
  have hg' : DifferentiableAt 𝕜 ((fun y ↦ f (q.1, y)) ∘ φ.symm) (φ q.2) := hg
  rw [mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hs hg']
  exact hu.trans (φ.symm_apply_eq hs ht).symm

end SourceCharts

/-- The derivative of a model-valued map in an arbitrary preferred chart is its actual
manifold derivative composed with the inverse tangent chart. Both sides vanish when the map is not
differentiable at the point. -/
theorem fderivWithin_comp_extChartAt_symm {f : M → F} {x : M} (α : M)
    (hx : x ∈ (extChartAt I α).source) :
    fderivWithin 𝕜 (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) =
      -- `TangentSpace I x` and `TangentSpace 𝓘(𝕜, F) (f x)` unfold to `E` and `F`.
      (mfderiv I 𝓘(𝕜, F) f x ∘L tangentCoordChange I α x x : E →L[𝕜] F) := by
  have hx' : x ∈ (chartAt H α).source := by simpa only [extChartAt_source] using hx
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · have ht := (extChartAt I α).map_source hx
    have h := mfderiv_comp_mfderivWithin (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
      (extChartAt I α x) (by simpa only [(extChartAt I α).left_inv hx] using hf)
      (mdifferentiableWithinAt_extChartAt_symm ht)
      (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range α ht)
        |>.uniqueMDiffWithinAt)
    -- The tangent spaces `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` / `F`.
    rwa [(extChartAt I α).left_inv hx, ← TangentBundle.symmL_trivializationAt hx',
      TangentBundle.symmL_trivializationAt_eq_core hx', mfderivWithin_eq_fderivWithin] at h
  · -- Off the differentiable locus both sides are `0`.
    have hiff : MDifferentiableAt I 𝓘(𝕜, F) f x ↔ DifferentiableWithinAt 𝕜
        (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) :=
      (mdifferentiableAt_iff_source_of_mem_source hx').trans
        mdifferentiableWithinAt_iff_differentiableWithinAt
    rw [fderivWithin_zero_of_not_differentiableWithinAt (mt hiff.mpr hf),
      mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (ContinuousLinearMap.zero_comp _).symm

/-- On a boundaryless $`C^1` manifold, the range of the differential of $`f : M \to F` at {lean}`x`
is the range of the Fréchet derivative of {lean}`f` read in any extended chart whose source contains
{lean}`x`; the chart need not be centred at {lean}`x`, and {lean}`f` need not be differentiable. For
the preferred chart at {lean}`x` this is
{name}`TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, which needs no smoothness of
the atlas. -/
theorem range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source [I.Boundaryless]
    {f : M → F} {a x : M} (hx : x ∈ (extChartAt I a).source) :
    (mvfderiv I f x).range = (fderiv 𝕜 (f ∘ (extChartAt I a).symm) (extChartAt I a x)).range := by
  -- Both chart readings are `mfderiv` after a tangent coordinate change, and the change from the
  -- chart at `x` to itself is the identity at `x`.
  have hd : fderiv 𝕜 (f ∘ (extChartAt I a).symm) (extChartAt I a x) =
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) ∘L tangentCoordChange I a x x := by
    have hid : tangentCoordChange I x x x = ContinuousLinearMap.id 𝕜 E :=
      ContinuousLinearMap.ext fun v ↦ tangentCoordChange_self (mem_extChartAt_source x)
    simp only [← fderivWithin_univ, ← ModelWithCorners.Boundaryless.range_eq_univ (I := I),
      fderivWithin_comp_extChartAt_symm a hx,
      fderivWithin_comp_extChartAt_symm x (mem_extChartAt_source x)]
    rw [hid]
    -- `rw [ContinuousLinearMap.comp_id]` fails: the goal composes maps on `TangentSpace` with
    -- maps on `E`, so `comp_id` is applied as a term instead.
    exact congrArg (ContinuousLinearMap.comp · (tangentCoordChange I a x x))
      (ContinuousLinearMap.comp_id (mfderiv I 𝓘(𝕜, F) f x)).symm
  -- The tangent coordinate change from the chart at `a` to the chart at `x` is onto, with right
  -- inverse the change in the other direction.
  have hT : (tangentCoordChange I a x x : E →ₗ[𝕜] E).range = ⊤ :=
    LinearMap.range_eq_top.2 fun v ↦ ⟨tangentCoordChange I x a x v,
      tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx v⟩
  rw [hd, range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp_of_range_eq_top _ hT]

end TauCeti

/-- *The differential in chart coordinates is bounded on compact sets.* For a $`C^1` map into a
normed space and a compact set {lean}`L` of coordinates in the target of the extended chart at
{lean}`x`, there is a constant $`B` with $`\|d f_y v\| \le B \|a\|` for every point $`y` of the
chart source with coordinate in {lean}`L` and every tangent vector $`v` at $`y` with coordinates
$`a` in the chart at {lean}`x`. -/
theorem ContMDiffOn.exists_forall_norm_mvfderiv_le_mul_norm {f : M → F} {x : M}
    (hf : ContMDiffOn I 𝓘(𝕜, F) 1 f (extChartAt I x).source) {L : Set E}
    (hL : IsCompact L) (hLt : L ⊆ (extChartAt I x).target) :
    ∃ B, ∀ y ∈ (extChartAt I x).source, extChartAt I x y ∈ L → ∀ v : TangentSpace I y,
      ‖mvfderiv I f y v‖ ≤
        B * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y v‖ := by
  -- The derivative of the coordinate expression is continuous on the chart target.
  set g := f ∘ (extChartAt I x).symm
  have hg : ContDiffOn 𝕜 1 g (extChartAt I x).target :=
    contMDiffOn_iff_contDiffOn.1
      (hf.comp (contMDiffOn_extChartAt_symm x) fun _ hz ↦ (extChartAt I x).map_target hz)
  have hdg : ContinuousOn (fderivWithin 𝕜 g (range I)) (extChartAt I x).target :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target x) le_rfl).congr fun z hz ↦
      fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz)
        (I.uniqueDiffOn _ (extChartAt_target_subset_range x hz))
        ((hg.differentiableOn one_ne_zero) z hz)
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hdg.mono hLt)
  refine ⟨B, fun y hy hyL v ↦ ?_⟩
  have hyc : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  have hyT : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  -- Read `v` through its coordinates in the chart at `x`, then use the chart-derivative formula.
  have hv : mvfderiv I f y v = fderivWithin 𝕜 g (range I) (extChartAt I x y)
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y v) := by
    conv_lhs => rw [← Bundle.Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ hyT v,
      TangentBundle.symmL_trivializationAt_eq_core hyc]
    rw [TauCeti.fderivWithin_comp_extChartAt_symm x hy, mvfderiv]
    -- `NormedSpace.fromTangentSpace` is the identity on vectors, and `tangentCoordChange` is an
    -- abbreviation of the core coordinate change.
    rfl
  exact hv ▸ (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hB _ hyL)

/-- In a preferred chart, a manifold derivative from a normed source gives the ordinary
coordinate derivative by composing with the tangent chart. -/
theorem HasMFDerivAt.hasFDerivAt_extChartAt_comp {Q : F → M} {z : F} {α : M}
    {e : F →L[𝕜] TangentSpace I (Q z)}
    (hQ : HasMFDerivAt 𝓘(𝕜, F) I Q z
      (e.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap))
    (hx : Q z ∈ (chartAt H α).source) :
    HasFDerivAt (extChartAt I α ∘ Q)
      (((trivializationAt E (TangentSpace I) α).continuousLinearMapAt 𝕜 (Q z)).comp e) z := by
  refine ((hasMFDerivAt_extChartAt (I := I) hx).comp z hQ).hasFDerivAt.congr_fderiv ?_
  have hη : (trivializationAt E (TangentSpace I) α).continuousLinearMapAt 𝕜 (Q z) =
      mfderiv I I (chartAt H α) (Q z) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  -- Cancel the canonical source tangent identification `NormedSpace.fromTangentSpace z`.
  ext v
  exact congrArg (· (e v)) hη.symm

/-- Read in a preferred chart, the derivative of a map from a normed space is its manifold
derivative followed by the manifold derivative of the chart. Both sides are $`0` when the map is not
differentiable at the point, so continuity at the point suffices. -/
theorem ContinuousAt.fderiv_extChartAt_comp_apply {Q : F → M} {z : F} {α : M}
    (hQc : ContinuousAt Q z) (hz : Q z ∈ (extChartAt I α).source) (v : F) :
    fderiv 𝕜 (extChartAt I α ∘ Q) z v =
      mfderiv I 𝓘(𝕜, E) (extChartAt I α) (Q z) (mfderiv 𝓘(𝕜, F) I Q z v) := by
  have hz' : Q z ∈ (chartAt H α).source := by rwa [← extChartAt_source I]
  by_cases hQ : MDifferentiableAt 𝓘(𝕜, F) I Q z
  · have h := congr($(mfderiv_comp z (mdifferentiableAt_extChartAt hz') hQ) v)
    -- `mfderiv_eq_fderiv` only inserts the identifications of tangent spaces of `F` and `E`.
    rwa [mfderiv_eq_fderiv] at h
  · have hd : ¬ DifferentiableAt 𝕜 (extChartAt I α ∘ Q) z := fun hd ↦ hQ
      ((mdifferentiableAt_iff_target_of_mem_source hz').2 ⟨hQc, hd.mdifferentiableAt⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hQ, fderiv_zero_of_not_differentiableAt hd]
    exact (map_zero _).symm

/-- In the tangent coordinates of a preferred chart, the derivative of the coordinate expression of
a map from a normed space is its manifold derivative: the inverse tangent coordinates
{name}`Bundle.Trivialization.symmL` recover {name}`mfderiv` from the coordinate derivative. -/
theorem ContinuousAt.symmL_fderiv_extChartAt_comp_apply {Q : F → M} {z : F} {α : M}
    (hQc : ContinuousAt Q z) (hz : Q z ∈ (extChartAt I α).source) (v : F) :
    (trivializationAt E (TangentSpace I) α).symmL 𝕜 (Q z)
        (fderiv 𝕜 (extChartAt I α ∘ Q) z v) = mfderiv 𝓘(𝕜, F) I Q z v := by
  have hb : Q z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [hQc.fderiv_extChartAt_comp_apply hz,
    ← TangentBundle.continuousLinearMapAt_trivializationAt (by rwa [← extChartAt_source I])]
  exact Bundle.Trivialization.symmL_continuousLinearMapAt _ hb _

/-- *Variations of a family of maps in tangent coordinates.* Let $`\Phi t`, $`t \in F`, be maps
$`M' \to M` such that {lean}`Φ t₀` is continuous at {lean}`x` and, for $`y` near {lean}`x`,
$`t \mapsto \Phi t y` is continuous at {lean}`t₀`. Near {lean}`x`, the variation
$`\partial_t \Phi(t)(y)` at $`t = t_0` in the direction {lean}`v` is the tangent vector at
$`\Phi t_0 y` whose coordinates in the tangent trivialization at {lean}`Φ t₀ x` are the
$`t`-derivative of the family read in the chart at {lean}`Φ t₀ x`. Both sides are $`0` where
$`t \mapsto \Phi t y` is not differentiable, so no differentiability is assumed. -/
theorem ContinuousAt.eventually_trivializationAt_symm_fderiv_extChartAt_comp_eq_mfderiv
    {Φ : F → M' → M} {t₀ : F} {x : M'} (hg : ContinuousAt (Φ t₀) x)
    (hΦ : ∀ᶠ y in 𝓝 x, ContinuousAt (fun t ↦ Φ t y) t₀) (v : F) :
    ∀ᶠ y in 𝓝 x, (trivializationAt E (TangentSpace I) (Φ t₀ x)).symm (Φ t₀ y)
      (fderiv 𝕜 (extChartAt I (Φ t₀ x) ∘ fun t ↦ Φ t y) t₀ v) =
      mfderiv 𝓘(𝕜, F) I (fun t ↦ Φ t y) t₀ v := by
  filter_upwards [hΦ, hg.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (Φ t₀ x))]
    with y hy hys
  rw [← hy.symmL_fderiv_extChartAt_comp_apply hys v, Bundle.Trivialization.symmL_apply]
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

namespace TauCeti

open Filter in
/-- *Convergence of derivatives in the tangent bundle from their coordinate expressions.* Let maps
$`Q(i)` from a normed space, evaluated at points $`z(i)`, converge to {lean}`Q₀ z₀`, where
{lean}`Q₀` is continuous at {lean}`z₀` with {lean}`Q₀ z₀` in the source of the chart at {lean}`α`,
and each $`Q(i)` is eventually continuous at $`z(i)`. If the derivatives at $`z(i)` of the
coordinate expressions $`\operatorname{extChartAt}(I, \alpha) \circ Q(i)`, applied to {lean}`v`,
converge to that of {lean}`extChartAt I α ∘ Q₀` at {lean}`z₀`, then the tangent vectors
$`\operatorname{mfderiv}(Q(i), z(i), v)` converge to $`\operatorname{mfderiv}(Q_0, z_0, v)` in the
tangent bundle. The evaluation point may be fixed, $`z i = z_0`, or move with the index. -/
theorem tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp {ι : Type*}
    {l : Filter ι} {Q : ι → F → M} {Q₀ : F → M} {z : ι → F} {z₀ : F} {α : M}
    (hQ₀ : ContinuousAt Q₀ z₀) (hz : Q₀ z₀ ∈ (extChartAt I α).source)
    (hQ : ∀ᶠ i in l, ContinuousAt (Q i) (z i))
    (hpt : Tendsto (fun i ↦ Q i (z i)) l (𝓝 (Q₀ z₀))) (v : F)
    (hd : Tendsto (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i) (z i) v) l
      (𝓝 (fderiv 𝕜 (extChartAt I α ∘ Q₀) z₀ v))) :
    Tendsto (fun i ↦ (⟨Q i (z i), mfderiv 𝓘(𝕜, F) I (Q i) (z i) v⟩ : TangentBundle I M)) l
      (𝓝 ⟨Q₀ z₀, mfderiv 𝓘(𝕜, F) I Q₀ z₀ v⟩) := by
  set T := trivializationAt E (TangentSpace I) α
  have hT {x : M} (hx : x ∈ (extChartAt I α).source) : x ∈ T.baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  -- In the tangent coordinates of the chart at `α`, `mfderiv` is the coordinate derivative.
  have hcoord {P : F → M} {w : F} (hP : ContinuousAt P w) (hPw : P w ∈ (extChartAt I α).source) :
      T.continuousLinearMapAt 𝕜 (P w) (mfderiv 𝓘(𝕜, F) I P w v) =
        fderiv 𝕜 (extChartAt I α ∘ P) w v := by
    rw [← hP.symmL_fderiv_extChartAt_comp_apply hPw,
      Bundle.Trivialization.continuousLinearMapAt_symmL _ (hT hPw)]
  have hsrc : ∀ᶠ i in l, Q i (z i) ∈ (extChartAt I α).source :=
    hpt (extChartAt_source_mem_nhds' hz)
  refine (T.tendsto_mk_nhds_mk_iff 𝕜 (hT hz)).2 ⟨hpt, ?_⟩
  rw [hcoord hQ₀ hz]
  exact hd.congr' ((hQ.and hsrc).mono fun i hi ↦ (hcoord hi.1 hi.2).symm)

end TauCeti

end NormedSpace

section BetweenManifolds

variable [IsManifold I' 1 M']

/-- Read in the extended charts at {lean}`x` and {lean}`y`, a map with manifold derivative
{lean}`f'` at {lean}`x'` has Fréchet derivative within {lean}`range I` equal to {lean}`f'` pre- and
post-composed with the derivatives of the inverse chart at {lean}`x` and of the chart at {lean}`y`.
The charts need only contain {lean}`x'` and {lean}`f x'` in their sources; they need not be centred
there. -/
theorem HasMFDerivAt.hasFDerivWithinAt_of_mem_source {f : M → M'} {x x' : M} {y : M'}
    {f' : TangentSpace I x' →L[𝕜] TangentSpace I' (f x')} (hf : HasMFDerivAt I I' f x' f')
    (hx : x' ∈ (chartAt H x).source) (hy : f x' ∈ (chartAt H' y).source) :
    HasFDerivWithinAt (extChartAt I' y ∘ f ∘ (extChartAt I x).symm)
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' y) (f x') ∘L f' ∘L
        mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x x') :
          E →L[𝕜] E')
      (range I) (extChartAt I x x') := by
  have hx' : x' ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hsymm := (mdifferentiableWithinAt_extChartAt_symm
    ((extChartAt I x).map_source hx')).hasMFDerivWithinAt
  -- Both remaining derivatives are taken at `(extChartAt I x).symm (extChartAt I x x') = x'`.
  have hf' : HasMFDerivAt I I' f ((extChartAt I x).symm (extChartAt I x x')) f' := by
    rwa [(extChartAt I x).left_inv hx']
  have hchart : HasMFDerivAt I' 𝓘(𝕜, E') (extChartAt I' y)
      (f ((extChartAt I x).symm (extChartAt I x x')))
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' y) (f x')) := by
    rw [(extChartAt I x).left_inv hx']
    exact (mdifferentiableAt_extChartAt hy).hasMFDerivAt
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((hchart.comp _ hf').comp_hasMFDerivWithinAt _ hsymm)

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at {lean}`β`
and {lean}`α` has, as its derivative within the model range, the manifold derivative composed with
the tangent coordinate changes of the two charts. Both sides are $`0` when the map is not
differentiable at the point, so continuity at the point suffices. -/
theorem ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm {f : M → M'}
    {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x) =
      (tangentCoordChange I' (f x) α (f x) ∘L mfderiv I I' f x ∘L
        tangentCoordChange I β x x : E →L[𝕜] E') := by
  have hfx' : f x ∈ (chartAt H' α).source := by simpa only [extChartAt_source] using hfx
  by_cases hf : MDifferentiableAt I I' f x
  · have hα : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' α) (f x) :=
      mdifferentiableAt_extChartAt hfx'
    have h := TauCeti.fderivWithin_comp_extChartAt_symm (f := extChartAt I' α ∘ f) β hx
    rw [mfderiv_comp x hα hf, (hasMFDerivAt_extChartAt hfx').mfderiv,
      mfderiv_chartAt_eq_tangentCoordChange hfx'] at h
    exact h
  · have hx' : x ∈ (chartAt H β).source := by rwa [← extChartAt_source I]
    have hd : ¬ DifferentiableWithinAt 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I)
        (extChartAt I β x) :=
      fun hd ↦ hf ((mdifferentiableAt_iff_of_mem_source hx' hfx').2 ⟨hc, hd⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      fderivWithin_zero_of_not_differentiableWithinAt hd]
    ext _
    exact (map_zero (tangentCoordChange I' (f x) α (f x))).symm

/-- Read in the extended chart of {lean}`M` at {lean}`x` and the chart of {lean}`M'` at {lean}`y`,
the derivative within the chart target at {lean}`x` of a map {lean}`f` differentiable at {lean}`x`,
with {lean}`f x` in the preferred trivialization of the tangent bundle at {lean}`y`, is the manifold
derivative of {lean}`f` at {lean}`x` followed by that trivialization. -/
theorem MDifferentiableAt.fderivWithin_extChartAt_target_apply {f : M → M'} {x : M} {y : M'}
    (hf : MDifferentiableAt I I' f x)
    (hy : f x ∈ (trivializationAt E' (TangentSpace I') y).baseSet) (v : E) :
    fderivWithin 𝕜 (extChartAt I' y ∘ f ∘ (extChartAt I x).symm) (extChartAt I x).target
        (extChartAt I x x) v =
      (trivializationAt E' (TangentSpace I') y).continuousLinearEquivAt 𝕜 (f x) hy
        (mfderiv I I' f x v) := by
  have hy' : f x ∈ (chartAt H' y).source := by rwa [TangentBundle.trivializationAt_baseSet] at hy
  -- The derivative within the chart target is the derivative within `range I`, which is the
  -- manifold derivative read through the tangent coordinate changes.
  rw [fderivWithin_of_mem_nhdsWithin
      (nhdsWithin_mono _ (extChartAt_target_subset_range x) self_mem_nhdsWithin)
      ((uniqueDiffOn_extChartAt_target x) _ (mem_extChartAt_target x))
      ((mdifferentiableAt_iff_of_mem_source (mem_chart_source H x) hy').1 hf).2,
    hf.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm
      (mem_extChartAt_source x) (by simpa only [extChartAt_source] using hy'),
    Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy']
  -- The coordinate change of the chart at `x` to itself is the identity at `x`, and the tangent
  -- coordinate change at `f x` is the coordinate change of the tangent bundle core.
  have h : tangentCoordChange I x x x v = v := tangentCoordChange_self (mem_extChartAt_source x)
  exact congrArg (tangentCoordChange I' (f x) y (f x)) (congrArg (mfderiv I I' f x) h)

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at {lean}`β`
and {lean}`α` has vanishing derivative within the model range at the chart image of {lean}`x`
exactly when the map has vanishing manifold derivative at {lean}`x`: the tangent coordinate changes
are invertible. -/
theorem ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
    {f : M → M'} {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x) = 0 ↔
      mfderiv I I' f x = 0 := by
  rw [hc.fderivWithin_extChartAt_comp_extChartAt_symm hx hfx]
  refine ⟨fun h0 ↦ ContinuousLinearMap.ext fun (v : E) ↦ ?_,
    fun h0 ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · -- Evaluate at the preimage of `v` under the source coordinate change; the tangent spaces are
    -- the model spaces by definition, so the composite applies pointwise.
    have hv : tangentCoordChange I' (f x) α (f x) (mfderiv I I' f x
        (tangentCoordChange I β x x (tangentCoordChange I x β x v))) = 0 :=
      congr($h0 (tangentCoordChange I x β x v))
    rw [TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx] at hv
    -- Undo the target coordinate change.
    have hm := TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source (f x)) hfx
      (mfderiv I I' f x v)
    rw [hv, map_zero] at hm
    exact hm.symm
  · -- With `df = 0` the composite sends `w` to the image of `0` under the target coordinate change.
    rw [h0]
    exact map_zero (tangentCoordChange I' (f x) α (f x))

/-- The chain rule transfers a vanishing manifold differential to the coordinate expression
{lean}`extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm`, computed within the model range: at a point
{lean}`u` of the chart target whose image {lean}`(extChartAt I x).symm u` is a point of
differentiability of {lean}`f` with zero differential, mapped into the source of the target chart,
the expression is differentiable within the range with zero derivative. -/
theorem MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero
    {f : M → M'} {x : M} {u : E} (hu1 : u ∈ (extChartAt I x).target)
    (hfu : MDifferentiableAt I I' f ((extChartAt I x).symm u))
    (hzero : mfderiv I I' f ((extChartAt I x).symm u) = 0)
    (hu3 : f ((extChartAt I x).symm u) ∈ (extChartAt I' (f x)).source) :
    DifferentiableWithinAt 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) u ∧
      fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) u = 0 := by
  have hd : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' (f x)) (f ((extChartAt I x).symm u)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I'])
  refine ⟨((hd.comp _ hfu).comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm hu1)).differentiableWithinAt, ?_⟩
  simpa only [(extChartAt I x).right_inv hu1] using
    (hfu.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
      ((extChartAt I x).map_target hu1) hu3).2 hzero

end BetweenManifolds

end C1Manifold

/-! ### Higher regularity in arbitrary charts of a $`C^n` manifold -/

section CnManifold

variable {n : WithTop ℕ∞} [IsManifold I n M]

/-- A map between manifolds which is $`C^n` at the point with coordinate {lean}`y` in the preferred
chart at {lean}`β`, and sends it into the source of the preferred chart at {lean}`α`, is $`C^n` at
{lean}`y` when read in these charts, provided {lean}`y` lies in the interior of the chart target. -/
theorem ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm [IsManifold I' n M']
    {f : M → M'} {β : M} {α : M'} {y : E} (hf : ContMDiffAt I I' n f ((extChartAt I β).symm y))
    (hy : y ∈ interior (extChartAt I β).target)
    (hfy : f ((extChartAt I β).symm y) ∈ (extChartAt I' α).source) :
    ContDiffAt 𝕜 n (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) y := by
  have hfs : f ((extChartAt I β).symm y) ∈ (chartAt H' α).source := by
    rwa [← extChartAt_source (I := I')]
  have hβs : (extChartAt I β).symm y ∈ (chartAt H β).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I β).map_target (interior_subset hy)
  have h := ((contMDiffAt_iff_of_mem_source hβs hfs).1 hf).2
  rw [(extChartAt I β).right_inv (interior_subset hy)] at h
  exact h.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hy)
    (interior_subset.trans (extChartAt_target_subset_range β)))

/-- *The coordinate expression of a map $`C^n` on a set is $`C^n` there.* If a map {lean}`f` from a
normed space is $`C^n` on {lean}`s` and maps {lean}`s` into the source of the chart at {lean}`α`,
its coordinate expression in that chart is $`C^n` on {lean}`s`. -/
theorem ContMDiffOn.contDiffOn_extChartAt_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : F → M} {s : Set F} {α : M} (hf : ContMDiffOn 𝓘(𝕜, F) I n f s)
    (hs : MapsTo f s (extChartAt I α).source) :
    ContDiffOn 𝕜 n (extChartAt I α ∘ f) s :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := n)).comp hf
    fun y hy ↦ by rw [mem_preimage, ← extChartAt_source I]; exact hs hy

/-- *The coordinate expression of a $`C^n` map is $`C^n` on the preimage of the chart source.* -/
theorem ContMDiff.contDiffOn_extChartAt_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : F → M} (hf : ContMDiff 𝓘(𝕜, F) I n f) (α : M) :
    ContDiffOn 𝕜 n (extChartAt I α ∘ f) (f ⁻¹' (extChartAt I α).source) :=
  hf.contMDiffOn.contDiffOn_extChartAt_comp (mapsTo_preimage _ _)

namespace TauCeti

/-- On a boundaryless manifold, the change of extended charts from {lean}`x'` to {lean}`x` is $`C^n`
at every point of its domain. This is Mathlib's {name}`contDiffWithinAt_ext_coord_change` with the
model range the whole space. -/
theorem contDiffAt_ext_coord_change [I.Boundaryless] (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm ≫ extChartAt I x).source) :
    ContDiffAt 𝕜 n (extChartAt I x ∘ (extChartAt I x').symm) y := by
  have h := contDiffWithinAt_ext_coord_change (n := n) x x' hy
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

/-- On a boundaryless manifold, the change of extended charts from {lean}`x'` to {lean}`x` is $`C^n`
at the image under the chart at {lean}`x'` of every point of both chart domains. -/
theorem contDiffAt_ext_coord_change_extChartAt [I.Boundaryless] {x x' y : M}
    (hx : y ∈ (chartAt H x).source) (hx' : y ∈ (chartAt H x').source) :
    ContDiffAt 𝕜 n (extChartAt I x ∘ (extChartAt I x').symm) (extChartAt I x' y) :=
  contDiffAt_ext_coord_change x x' (PartialEquiv.mem_symm_trans_source _
    (by rwa [extChartAt_source]) (by rwa [extChartAt_source]))

/-- *The coordinate domain of a map read in charts.* For a $`C^n` map {lean}`ι` out of a
boundaryless manifold and the extended charts $`\varphi` at {lean}`x₀` and $`\chi` at {lean}`ι x₀`,
the chart points $`z` with $`\varphi^{-1}(z) \in \iota^{-1}(\operatorname{source}(\chi))` form an
open neighbourhood of $`\varphi x_0` on which $`\chi \circ \iota \circ \varphi^{-1}` is $`C^n` with
values in the target of $`\chi`. -/
theorem isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt [I.Boundaryless] [IsManifold I' n M']
    {ι : M → M'} (hι : ContMDiff I I' n ι) (x₀ : M) :
    IsOpen ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source)) ∧
      extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source) ∧
      ContDiffOn 𝕜 n (writtenInExtChartAt I I' x₀ ι) ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source)) ∧
      MapsTo (writtenInExtChartAt I I' x₀ ι) ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source))
        (extChartAt I' (ι x₀)).target := by
  refine ⟨(continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      ((isOpen_extChartAt_source (ι x₀)).preimage hι.continuous),
    ⟨mem_extChartAt_target x₀, ?_⟩, (contMDiff_iff.1 hι).2 x₀ (ι x₀), writtenInExtChartAt_mapsTo⟩
  rw [mem_preimage, mem_preimage, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  exact mem_extChartAt_source (ι x₀)

end TauCeti

end CnManifold

/-! ### Manifolds modelled on their own model space -/

section SelfModel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

/-- On a manifold modelled on its model space, the preferred-chart coordinate expression of a
$`C^n` map into a normed space is $`C^n` at the chart image of the point. -/
theorem ContMDiffAt.contDiffAt_comp_chartAt_symm {g : N → F} {z : N} {n : WithTop ℕ∞}
    (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g z) :
    ContDiffAt 𝕜 n (g ∘ (chartAt E z).symm) (chartAt E z z) := by
  simpa only [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using
    hg.contDiffAt_comp_extChartAt_symm

/-- A map from a normed space into a manifold modelled on a normed space, differentiable at
{lean}`x`, read in the preferred chart at its image, is differentiable at {lean}`x`. -/
theorem MDifferentiableAt.differentiableAt_chartAt_comp {g : F → N} {x : F}
    (hg : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) g x) :
    DifferentiableAt 𝕜 (chartAt E (g x) ∘ g) x := by
  have h := hg.hasMFDerivAt.2.differentiableWithinAt
  simpa [writtenInExtChartAt, differentiableWithinAt_univ] using h

/-- For a normed source and a manifold modelled on a normed space, the derivative in the preferred
chart at the image is the manifold derivative, using the canonical tangent-space identifications.
Both sides are $`0` when the map is not differentiable at {lean}`x`, so continuity at {lean}`x`
suffices. -/
theorem ContinuousAt.fderiv_chartAt_comp {g : F → N} {x : F} (hc : ContinuousAt g x) :
    fderiv 𝕜 (chartAt E (g x) ∘ g) x =
      (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) g x).comp
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm.toContinuousLinearMap := by
  by_cases hg : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) g x
  · -- For the self model, the extended chart is the chart itself, and tangent spaces of normed
    -- spaces have the canonical identity equivalence with their underlying spaces.
    rw [hg.mfderiv]
    ext v
    simp [writtenInExtChartAt, fderivWithin_univ]
    rfl
  · have hd : ¬ DifferentiableAt 𝕜 (chartAt E (g x) ∘ g) x := fun hd ↦ hg
      ((mdifferentiableAt_iff g x).2 ⟨hc, by
        simpa [writtenInExtChartAt, differentiableWithinAt_univ] using hd⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, fderiv_zero_of_not_differentiableAt hd]
    exact (ContinuousLinearMap.zero_comp _).symm

namespace TauCeti

/-- On a manifold modelled on its model space, the inverse of the preferred chart at {lean}`z` has
the identity as its manifold derivative at the chart image of {lean}`z`. -/
theorem mfderiv_chartAt_symm_self (z : N) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (chartAt E z).symm (chartAt E z z) = ContinuousLinearMap.id 𝕜 E := by
  rw [← extChartAt_model_symm_eq_chartAt_symm (𝕜 := 𝕜),
    ← extChartAt_model_apply_eq_chartAt_apply (𝕜 := 𝕜)]
  exact (hasMFDerivAt_extChartAt_symm_self z).mfderiv

/-- On a manifold modelled on its model space, the derivative of the preferred-chart coordinate
expression is the vector-valued manifold derivative. Both sides are $`0` when the map is not
differentiable at the point. -/
theorem fderiv_comp_chartAt_symm {g : N → F} {z : N} :
    fderiv 𝕜 (g ∘ (chartAt E z).symm) (chartAt E z z) = mvfderiv 𝓘(𝕜, E) g z := by
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm,
    extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply]

/-- On a manifold modelled on its model space, the kernel of the vector-valued manifold derivative
is the kernel of the derivative of the preferred-chart coordinate expression, a subspace of the
model space. -/
theorem ker_mvfderiv_eq_ker_fderiv_comp_chartAt_symm {g : N → F} {z : N} :
    (mvfderiv 𝓘(𝕜, E) g z).ker = (fderiv 𝕜 (g ∘ (chartAt E z).symm) (chartAt E z z)).ker := by
  rw [fderiv_comp_chartAt_symm]
  -- The two sides are the kernel of the same map, viewed as a subspace of the tangent space
  -- `TangentSpace 𝓘(𝕜, E) z` and of `E`; these are the same space by definition.
  rfl

/-- On a manifold modelled on its model space, a map into a normed space whose coordinate
expression in a chart of the $`C^1` maximal atlas is differentiable at a coordinate is manifold
differentiable at the corresponding point. -/
theorem mdifferentiableAt_of_differentiableAt_comp_symm {g : N → F} {e : OpenPartialHomeomorph N E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N) {w : E} (hw : w ∈ e.target)
    (hg : DifferentiableAt 𝕜 (g ∘ e.symm) w) :
    MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) g (e.symm w) := by
  rw [← e.right_inv hw] at hg
  refine (hg.mdifferentiableAt.comp _
    (mdifferentiableAt_of_mem_maximalAtlas he (e.map_target hw))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (e.map_target hw)] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

section ProductCharts

open Filter

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace F N']
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P]

/-- The representative of a map differentiable near a point in maximal-atlas product charts is
Fréchet differentiable near the corresponding model-space point. -/
theorem eventually_differentiableAt_chart_comp_of_eventually_mdifferentiableAt
    {G : N × N' → P} {u : N × N'}
    {e : OpenPartialHomeomorph N E} {d : OpenPartialHomeomorph N' F}
    {c : OpenPartialHomeomorph P K}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(𝕜, F) 1 N')
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, K) 1 P)
    (hu : u.1 ∈ e.source) (hv : u.2 ∈ d.source) (hw : G u ∈ c.source)
    (hG : ∀ᶠ q in 𝓝 u, MDifferentiableAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, K) G q) :
    ∀ᶠ q in 𝓝 (e u.1, d u.2),
      DifferentiableAt 𝕜 (fun q : E × F ↦ c (G (e.symm q.1, d.symm q.2))) q := by
  have hback : Tendsto (fun q : E × F ↦ (e.symm q.1, d.symm q.2))
      (𝓝 (e u.1, d u.2)) (𝓝 u) :=
    (e.tendsto_symm hu).prodMap_nhds (d.tendsto_symm hv)
  have hgc : ContinuousAt G u := hG.self_of_nhds.continuousAt
  filter_upwards [(continuous_fst.tendsto (e u.1, d u.2)).eventually
    (e.open_target.mem_nhds (e.map_source hu)),
    (continuous_snd.tendsto (e u.1, d u.2)).eventually
      (d.open_target.mem_nhds (d.map_source hv)),
    hback.eventually hG,
    (hgc.tendsto.comp hback).eventually (c.open_source.mem_nhds hw)] with q hqe hqd hqG hqc
  have hq := (mdifferentiableAt_of_mem_maximalAtlas hc hqc).comp q
    (hqG.comp q
      (((mdifferentiableAt_symm_of_mem_maximalAtlas he hqe).comp q mdifferentiableAt_fst).prodMk
        ((mdifferentiableAt_symm_of_mem_maximalAtlas hd hqd).comp q mdifferentiableAt_snd)))
  apply mdifferentiableAt_iff_differentiableAt.1
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hq

/-- Pulling a map differentiable near a model-space point back through maximal-atlas product
charts gives a map differentiable near the original point, provided its value lies in the target
of the output chart. -/
theorem eventually_mdifferentiableAt_chart_symm_comp_of_eventually_differentiableAt
    {φ : E × K → F} {u : N × P}
    {e : OpenPartialHomeomorph N E} {d : OpenPartialHomeomorph N' F}
    {c : OpenPartialHomeomorph P K}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(𝕜, F) 1 N')
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, K) 1 P)
    (hu : u.1 ∈ e.source) (hw : u.2 ∈ c.source)
    (hφ : ∀ᶠ q in 𝓝 (e u.1, c u.2), DifferentiableAt 𝕜 φ q)
    (ht : φ (e u.1, c u.2) ∈ d.target) :
    ∀ᶠ p in 𝓝 u, MDifferentiableAt (𝓘(𝕜, E).prod 𝓘(𝕜, K)) 𝓘(𝕜, F)
      (fun p : N × P ↦ d.symm (φ (e p.1, c p.2))) p := by
  have hfront : Tendsto (fun p : N × P ↦ (e p.1, c p.2))
      (𝓝 u) (𝓝 (e u.1, c u.2)) :=
    (e.continuousAt hu).prodMap_nhds (c.continuousAt hw)
  have htarget := (hφ.self_of_nhds.continuousAt.tendsto.comp hfront).eventually
    (d.open_target.mem_nhds ht)
  filter_upwards [hfront.eventually hφ, htarget,
    (continuous_fst.tendsto u).eventually (e.open_source.mem_nhds hu),
    (continuous_snd.tendsto u).eventually (c.open_source.mem_nhds hw)]
    with p hp hpt hpe hpc
  exact (mdifferentiableAt_symm_of_mem_maximalAtlas hd hpt).comp p
    (hp.mdifferentiableAt.comp p
      ((mdifferentiableAt_prod_module_iff _).2
        ⟨(mdifferentiableAt_of_mem_maximalAtlas he hpe).comp p mdifferentiableAt_fst,
          (mdifferentiableAt_of_mem_maximalAtlas hc hpc).comp p mdifferentiableAt_snd⟩))

end ProductCharts

end TauCeti

end SelfModel

/-! ### Preferred charts of a composite charted space -/

section CompositeCharts

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

/-- For the composite charts {lean}`ChartedSpace.comp H X N` of a space charted over a charted space
{lean}`X`, the preferred {lean}`X`-valued chart at {lean}`x`, read in the composite chart at
{lean}`x` and the chart of {lean}`X` at its image, is eventually the identity near
$`\operatorname{extChartAt}(I, x, x)` within the model range {lean}`range I`. -/
theorem writtenInExtChartAt_chartAt_comp_eventuallyEq (x : N) :
    letI := ChartedSpace.comp H X N
    writtenInExtChartAt I I x (chartAt X x) =ᶠ[𝓝[range I] extChartAt I x x] id := by
  let := ChartedSpace.comp H X N
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
  exact writtenInExtChartAt_chartAt_comp x hy

/-- For the composite charts {lean}`ChartedSpace.comp H X N`, the preferred {lean}`X`-valued chart
at {lean}`x` has the identity as its manifold derivative at {lean}`x`. -/
theorem hasMFDerivAt_chartAt_comp (x : N) :
    letI := ChartedSpace.comp H X N
    HasMFDerivAt I I (chartAt X x) x (ContinuousLinearMap.id 𝕜 (TangentSpace I x)) := by
  let := ChartedSpace.comp H X N
  exact ⟨(chartAt X x).continuousAt (mem_chart_source X x),
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
      (writtenInExtChartAt_chartAt_comp_eventuallyEq x)
      (writtenInExtChartAt_chartAt_comp x (mem_extChartAt_target x))⟩

/-- For the composite charts {lean}`ChartedSpace.comp H X N`, the preferred {lean}`X`-valued chart
at {lean}`x` is $`C^n` at {lean}`x`, for every {lean}`n`. -/
theorem contMDiffAt_chartAt_comp {n : WithTop ℕ∞} (x : N) :
    letI := ChartedSpace.comp H X N
    ContMDiffAt I I n (chartAt X x) x := by
  let := ChartedSpace.comp H X N
  exact contMDiffAt_iff.2 ⟨(chartAt X x).continuousAt (mem_chart_source X x),
    contDiffWithinAt_id.congr_of_eventuallyEq (writtenInExtChartAt_chartAt_comp_eventuallyEq x)
      (writtenInExtChartAt_chartAt_comp x (mem_extChartAt_target x))⟩

end TauCeti

end CompositeCharts

/-! ### The derivative along the scalar factor of $`M \times \mathbb{k}` -/

section TimeDerivative

open Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M × 𝕜 → F}

namespace TauCeti

/-- *The derivative along {lean}`𝕜` in coordinates.* At the chart image of a point $`(x, s)` with
{lean}`x` in the source of {lean}`extChartAt I z.1`, if the preferred-chart coordinate expression of
$`f : M \times \mathbb{k} \to F` at {lean}`z` is Fréchet differentiable at
{lean}`(extChartAt I z.1 x, s)`, then its Fréchet derivative there in the direction $`(0, 1)` is the
derivative of the slice $`s' \mapsto f (x, s')` at {lean}`s`. -/
theorem fderiv_comp_extChartAt_symm_apply_zero_one {z : M × 𝕜} {x : M} {s : 𝕜}
    (hx : x ∈ (extChartAt I z.1).source)
    (hf : DifferentiableAt 𝕜 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z).symm) (extChartAt I z.1 x, s)) :
    fderiv 𝕜 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z).symm) (extChartAt I z.1 x, s) (0, 1) =
      deriv (fun s' ↦ f (x, s')) s := by
  have h : HasDerivAt (fun s' : 𝕜 ↦ (extChartAt I z.1 x, s')) ((0 : E), (1 : 𝕜)) s :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
  rw [← comp_extChartAt_symm_prodMk_left z hx]
  exact ((hf.hasFDerivAt.comp_hasDerivAt s h).deriv).symm

/-- *The derivative along {lean}`𝕜` near a point, in coordinates.* If the preferred-chart coordinate
expression of $`f : M \times \mathbb{k} \to F` at {lean}`z₀` is $`C^1` ({name}`ContDiffAt` over
{lean}`𝕜` with order $`1`) on the ambient model space at {lean}`(extChartAt I z₀.1 z₀.1, z₀.2)`,
then near {lean}`z₀` the derivative of {lean}`f` along {lean}`𝕜` at $`(x, t)` is the Fréchet
derivative of that coordinate expression in the direction $`(0, 1)` at the chart image
$`(\operatorname{extChartAt}(I, z_{0,1})(x), t)`. -/
theorem deriv_prodMk_eventuallyEq_fderiv {z₀ : M × 𝕜}
    (hf : ContDiffAt 𝕜 1 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z₀).symm)
      (extChartAt I z₀.1 z₀.1, z₀.2)) :
    (fun z : M × 𝕜 ↦ deriv (fun s ↦ f (z.1, s)) z.2) =ᶠ[𝓝 z₀]
      fun z ↦ fderiv 𝕜 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z₀).symm)
        (extChartAt I z₀.1 z.1, z.2) (0, 1) := by
  have hφ : ContinuousAt (fun z : M × 𝕜 ↦ (extChartAt I z₀.1 z.1, z.2)) z₀ :=
    ((continuousAt_extChartAt z₀.1).comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) z₀.1),
    hφ.eventually (hf.eventually (by simp))] with z hz hzG
  exact (fderiv_comp_extChartAt_symm_apply_zero_one hz (hzG.differentiableAt one_ne_zero)).symm

end TauCeti

variable [I.Boundaryless]

/-- *The derivative along {lean}`𝕜` of a $`C^{n + 1}` function on $`M \times \mathbb{k}` is $`C^n`.*
On a boundaryless manifold {lean}`M`, the map $`(x, t) \mapsto \partial_t f(x, t)` is $`C^n`; near
each point it is the derivative of the coordinate expression of {lean}`f` in the direction of the
last factor, which is unchanged by the charts.
-/
theorem ContMDiff.contMDiff_deriv_prodMk {n : WithTop ℕ∞}
    (hf : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) (n + 1) f) :
    ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) n fun z : M × 𝕜 ↦ deriv (fun s ↦ f (z.1, s)) z.2 := by
  intro z₀
  set G := f ∘ (extChartAt (I.prod 𝓘(𝕜)) z₀).symm with hG
  have hG₀ : ContDiffAt 𝕜 (n + 1) G (extChartAt I z₀.1 z₀.1, z₀.2) := by
    simpa [hG, TauCeti.extChartAt_prod_modelSpace_apply] using
      TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1 (hf z₀)
  -- The chart image `(φ x, t)` of `(x, t)` depends smoothly on `(x, t)` near `z₀`.
  have hφ : ContMDiffAt (I.prod 𝓘(𝕜)) 𝓘(𝕜, E × 𝕜) n
      (fun z : M × 𝕜 ↦ (extChartAt I z₀.1 z.1, z.2)) z₀ :=
    (contMDiffAt_extChartAt.comp z₀ contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (TauCeti.deriv_prodMk_eventuallyEq_fderiv (hG₀.of_le le_add_self))
  exact ((hG₀.fderiv_right le_rfl).clm_apply contDiffAt_const).contMDiffAt.comp z₀ hφ

/-- *The derivative along {lean}`𝕜` of a $`C^1` function on $`M \times \mathbb{k}` is continuous.*
On a boundaryless manifold {lean}`M`, the map $`(x, t) \mapsto \partial_t f(x, t)` is continuous;
near each point it is the derivative of the coordinate expression of {lean}`f` in the direction of
the last factor, which is unchanged by the charts. -/
theorem ContMDiff.continuous_deriv_prodMk (hf : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) 1 f) :
    Continuous fun z : M × 𝕜 ↦ deriv (fun s ↦ f (z.1, s)) z.2 :=
  (hf.contMDiff_deriv_prodMk (n := 0)).continuous

end TimeDerivative

end NontriviallyNormedField

/-! ### Strict differentiability over $`\mathbb{R}` or $`\mathbb{C}` -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map out of a manifold without boundary that is $`C^1` at {lean}`y`, read in the extended
charts at {lean}`y` and at {lean}`f y`, has a strict derivative at the image of {lean}`y`. -/
theorem ContMDiffAt.hasStrictFDerivAt_extChartAt_conj {f : M → M'} {y : M}
    (hf : ContMDiffAt I I' 1 f y) :
    HasStrictFDerivAt (extChartAt I' (f y) ∘ f ∘ (extChartAt I y).symm)
      (fderiv 𝕜 (extChartAt I' (f y) ∘ f ∘ (extChartAt I y).symm) (extChartAt I y y))
      (extChartAt I y y) := hf.contDiffAt_writtenInExtChartAt.hasStrictFDerivAt_fderiv one_ne_zero

end RCLike
