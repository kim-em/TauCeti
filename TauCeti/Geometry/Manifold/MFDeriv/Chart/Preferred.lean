/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiability in preferred charts and charts of the maximal atlas

For a map into a normed space on a boundaryless manifold, the coordinate expression in the preferred
extended chart at $`x` is an honest function on the model space, $`C^n` or differentiable whenever
$`f` is, and its Fréchet derivative at the chart image of $`x` is the vector-valued manifold
derivative $`\operatorname{mvfderiv}(I, f, x)`. This is how critical points defined through the
preferred chart, as in Morse theory, are identified with the zeros of {name}`mvfderiv`.

## Main results

* *Preferred charts without atlas smoothness*:
  - {forward}`ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq` and
    {forward}`TauCeti.Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target`: infer
    {name}`HasMFDerivAt` from local linearity or a Fréchet derivative on the chart target (including
    corners).
  - {forward}`ContDiffAt.contMDiffAt_extChartAt_symm_comp_extChartAt` and
    {forward}`ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint`: transfer $`C^n`
    regularity between model spaces and manifolds (into a boundaryless target, or at an interior
    point).
  - {forward}`TauCeti.Manifold.mdifferentiableAt_iff_of_chartAt_eq` and
    {forward}`TauCeti.Manifold.mfderiv_eq_of_chartAt_eq`: differentiability and {name}`mfderiv` at a
    point depend only on its preferred chart.
  - {forward}`TauCeti.hasMFDerivAt_extChartAt_self`, {forward}`TauCeti.mfderiv_extChartAt_eq_id`,
    and {forward}`TauCeti.hasMFDerivAt_extChartAt_symm_self`: the preferred extended chart (and,
    without boundary, its inverse) has the identity as its derivative at its centre.
  - {forward}`TauCeti.mvfderiv_extChartAt_comp_apply_self`: hence a map read in the preferred chart
    at the image of $`x` has derivative {name}`mfderiv` at $`x`.
  - {forward}`HasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq`: a map from a normed space, read in
    the extended chart centred at its value, has its manifold derivative as ordinary derivative.
  - {forward}`TauCeti.writtenInExtChartAt_self_eq` and
    {forward}`MDifferentiableAt.mfderiv_eq_fderivWithin_self`: a map of model spaces reads in charts
    as $`I' \circ g \circ I^{-1}`, with {name}`mfderiv` its derivative on
    $`\operatorname{range}(I)`.
  - {forward}`MDifferentiableAt.mfderiv_eq_mfderivWithin_comp_extChartAt_symm`: {name}`mfderiv` at
    $`x` is the derivative on $`\operatorname{range}(I)` of the map read through the inverse
    extended chart at $`x`.
* *Charts of the maximal atlas*:
  - {forward}`TauCeti.mdifferentiable_of_mem_maximalAtlas` and
    {forward}`TauCeti.isInvertible_mvfderiv_extend`: differentiability and invertibility of the
    differential for charts of the $`C^1` maximal atlas.
  - {forward}`ModelWithCorners.det_fderiv_extendCoordChange_ne_zero`,
    {forward}`OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior`,
    {forward}`OpenPartialHomeomorph.mfderivWithin_extend_symm_of_mem_interior`, and
    {forward}`OpenPartialHomeomorph.contDiffOn_extend_comp`: nonvanishing Jacobian determinant,
    interior differentiability, and $`C^n` coordinate-expression regularity on chart overlaps.
  - {forward}`OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add`: composing the inverse chart
    with an affine map of derivative $`d\psi \circ P` through the chart of $`x` recovers derivative
    $`P`.
* *Boundaryless manifolds*:
  - {forward}`ContMDiffAt.contDiffAt_writtenInExtChartAt`,
    {forward}`MDifferentiableAt.differentiableAt_writtenInExtChartAt`,
    {forward}`MDifferentiableAt.mfderiv_eq_fderiv_extChartAt_conj`,
    {forward}`MDifferentiableAt.fderiv_writtenInExtChartAt`, and
    {forward}`MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply`: regularity and derivative
    formulas for maps between manifolds in preferred extended charts, with product-chart forms
    {forward}`ContMDiffAt.contDiffAt_comp_prod_extChartAt_symm`,
    {forward}`ContMDiffAt.contDiffAt_extChartAt_comp_prod_extChartAt_symm` and
    {forward}`MDifferentiableAt.differentiableAt_comp_prod_extChartAt_symm`.
  - {forward}`ContinuousAt.writtenInExtChartAt_comp`: near the chart coordinate of $`x`, the
    coordinate expression of a composite is the composite of the coordinate expressions.
  - {forward}`TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm`,
    {forward}`TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm`,
    {forward}`ContMDiffAt.contDiffAt_comp_extChartAt_symm`,
    {forward}`ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target`,
    {forward}`MDifferentiableAt.differentiableAt_comp_extChartAt_symm`, and
    {forward}`TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm`: $`C^n` and
    differentiability equivalences for maps into a normed space in preferred or maximal-atlas
    charts.
  - {forward}`TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm`,
    {forward}`TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm`,
    {forward}`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`,
    {forward}`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    {forward}`TauCeti.mvfderiv_comp_tangentSpaceCastModel_symm`,
    {forward}`TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm`,
    {forward}`TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, and
    {forward}`TauCeti.injective_fderiv_comp_extChartAt_symm_iff`: identify {name}`mvfderiv` with the
    Fréchet derivative of the coordinate expression and transfer zeros, range, and injectivity.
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

/-! ### Preferred charts without atlas smoothness assumptions -/

/-- A continuous map whose preferred coordinate expression agrees locally with a continuous
linear map has that manifold derivative. The equality is only required within the source model. -/
theorem ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    {f : M → M'} {x : M} (hf : ContinuousAt f x) (L : E →L[𝕜] E')
    (hL : writtenInExtChartAt I I' x f =ᶠ[𝓝[range I] (extChartAt I x x)] L) :
    HasMFDerivAt I I' f x L := by
  refine ⟨hf, ?_⟩
  have hd := L.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hL
    (hL.eq_of_nhdsWithin ⟨chartAt H x x, rfl⟩)
  -- `HasMFDerivAt` conjugates by the tangent-to-model casts, which are the identity on model
  -- vectors, so identify the continuous linear maps pointwise once.
  convert hd using 1
  ext v
  rfl

/-- A map {lean}`g` between model spaces which is $`C^n` at the chart image of {lean}`x` and sends
it to the chart image of {lean}`y` gives, read back through the extended charts at {lean}`x` and
{lean}`y`, a map $`M \to M'` which is $`C^n` at {lean}`x`. The target model must be boundaryless, so
that {lean}`g` stays in the chart target near the chart image of {lean}`x`. -/
theorem ContDiffAt.contMDiffAt_extChartAt_symm_comp_extChartAt [I'.Boundaryless]
    {n : WithTop ℕ∞} {g : E → E'} {x : M} {y : M'} (hg : ContDiffAt 𝕜 n g (extChartAt I x x))
    (hgx : g (extChartAt I x x) = extChartAt I' y y) :
    ContMDiffAt I I' n (fun z ↦ (extChartAt I' y).symm (g (extChartAt I x z))) x := by
  have hy : (extChartAt I' y).symm (g (extChartAt I x x)) = y := by rw [hgx, extChartAt_to_inv]
  have htarget : ∀ᶠ w in 𝓝 (extChartAt I x x), g w ∈ (extChartAt I' y).target :=
    hg.continuousAt.preimage_mem_nhds (hgx ▸ extChartAt_target_mem_nhds y)
  rw [contMDiffAt_iff, hy]
  refine ⟨ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm y)
    (hg.continuousAt.comp (continuousAt_extChartAt x)) hgx, ?_⟩
  refine hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  filter_upwards [nhdsWithin_le_nhds htarget, extChartAt_target_mem_nhdsWithin x] with w hw hw'
  simp only [Function.comp_apply, (extChartAt I x).right_inv hw', (extChartAt I' y).right_inv hw]

/-- At an interior point {lean}`x`, a map into a normed space which is $`C^n` at {lean}`x` has a
$`C^n` coordinate expression in the preferred extended chart at {lean}`x`. This is the
interior-point counterpart of {forward}`ContMDiffAt.contDiffAt_comp_extChartAt_symm`, which assumes
a boundaryless manifold. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M} {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) (hx : I.IsInteriorPoint x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  -- At an interior point the range of `I` is a neighbourhood of the chart image of `x`.
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_iff_source.mp hf).contMDiffAt (mem_interior_iff_mem_nhds.mp hx))

namespace TauCeti.Manifold

omit [ChartedSpace H M] in
/-- The preferred chart at a point determines manifold differentiability there, independently of
the rest of the atlas. -/
theorem mdifferentiableAt_iff_of_chartAt_eq {c c' : ChartedSpace H M} (f : M → M') (x : M)
    (h : c.chartAt x = c'.chartAt x) :
    (letI := c; MDifferentiableAt I I' f x) ↔ (letI := c'; MDifferentiableAt I I' f x) := by
  simp only [mdifferentiableAt_iff, writtenInExtChartAt, extChartAt, chartAt, h]

omit [ChartedSpace H M] in
/-- Changing the source atlas while retaining its preferred chart at a point preserves the manifold
derivative there for maps to any charted target. -/
theorem mfderiv_eq_of_chartAt_eq {c c' : ChartedSpace H M} (f : M → M') (x : M)
    (h : c.chartAt x = c'.chartAt x) :
    (letI := c; mfderiv I I' f x) = (letI := c'; mfderiv I I' f x) := by
  have hd := mdifferentiableAt_iff_of_chartAt_eq (I := I) (I' := I') f x h
  let _ : ChartedSpace H M := c
  by_cases hf : (letI := c; MDifferentiableAt I I' f x)
  · have hleft : (letI := c; mfderiv I I' f x) = _ := hf.mfderiv
    let _ : ChartedSpace H M := c'
    have hright : (letI := c'; mfderiv I I' f x) = _ := (hd.mp hf).mfderiv
    apply hleft.trans
    apply Eq.trans ?_ hright.symm
    simp only [writtenInExtChartAt, extChartAt, chartAt, h]
    -- The tangent-space implementation casts are independent of the chosen atlas.
    rfl
  · have hleft : (letI := c; mfderiv I I' f x) = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
    let _ : ChartedSpace H M := c'
    exact hleft.trans (mfderiv_zero_of_not_mdifferentiableAt (hd.not.mp hf)).symm

/-- *Manifold derivatives from derivatives on the chart target.* If the expression of {lean}`f` in
the extended charts at {lean}`x` and {lean}`f x` agrees on the chart target with a map {lean}`φ`
between the model spaces that has derivative {lean}`f'` within that target at the chart image
{lean}`p` of {lean}`x`, and {lean}`f` is continuous at {lean}`x`, then {lean}`f'` is the manifold
derivative of {lean}`f` at {lean}`x`. The chart target is a neighbourhood of {lean}`p` within the
range of the model, so no boundaryless hypothesis is needed. -/
theorem hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target {f : M → M'} {x : M}
    {φ : E → E'} {f' : E →L[𝕜] E'} {p : E} (hp : extChartAt I x x = p) (hf : ContinuousAt f x)
    (hφ : HasFDerivWithinAt φ f' (extChartAt I x).target p)
    (heq : EqOn (writtenInExtChartAt I I' x f) φ (extChartAt I x).target) :
    HasMFDerivAt I I' f x f' := by
  subst hp
  exact ⟨hf, (hasFDerivWithinAt_inter' (extChartAt_target_mem_nhdsWithin x)).1
    ((hφ.mono inter_subset_right).congr (fun _ hw ↦ heq hw.2) (heq (mem_extChartAt_target x)))⟩

end TauCeti.Manifold

namespace TauCeti

/-- The preferred extended chart at {lean}`x` has the identity as its manifold derivative at
{lean}`x`. This is {name}`mfderiv_extChartAt_self` without any smoothness hypothesis on the atlas,
in the form of a {name}`HasMFDerivAt` statement. -/
theorem hasMFDerivAt_extChartAt_self (x : M) :
    HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) x (ContinuousLinearMap.id 𝕜 E) :=
  ⟨continuousAt_extChartAt x,
    (hasFDerivWithinAt_id (extChartAt I x x) (range I)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin x)
        fun _ h ↦ writtenInExtChartAt_extChartAt h)
      (writtenInExtChartAt_extChartAt (mem_extChartAt_target x))⟩

/-- The manifold derivative of the preferred extended chart at its centre is the identity, with no
smoothness hypothesis on the atlas. -/
theorem mfderiv_extChartAt_eq_id (x : M) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_extChartAt_self x).mfderiv

/-- At the centre {lean}`x`, the coordinate expression {lean}`extChartAt I' (f x) ∘ f` of a map
{lean}`f` differentiable at {lean}`x` has derivative {lean}`mfderiv I I' f x`: the chart at
{lean}`f x` has derivative {name}`id`. -/
theorem mvfderiv_extChartAt_comp_apply_self {f : M → M'} {x : M}
    (hf : MDifferentiableAt I I' f x) (v : TangentSpace I x) :
    mvfderiv I (extChartAt I' (f x) ∘ f) x v = mfderiv I I' f x v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply,
    mfderiv_comp x (hasMFDerivAt_extChartAt_self (f x)).mdifferentiableAt hf,
    ContinuousLinearMap.comp_apply, mfderiv_extChartAt_eq_id]
  -- `NormedSpace.fromTangentSpace` and `ContinuousLinearMap.id` act as the identity on `E'`.
  rfl

/-- Read in the extended chart centred at its value {lean}`α = Q z`, a manifold derivative {lean}`L`
at {lean}`z` of a map {lean}`Q` from a normed space is its ordinary derivative: that chart has
derivative the identity at its centre. There is no smoothness hypothesis on the atlas. -/
theorem _root_.HasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {Q : F → M} {z : F} {α : M} {L : F →L[𝕜] TangentSpace I (Q z)}
    (hQ : HasMFDerivAt 𝓘(𝕜, F) I Q z L) (hα : Q z = α) :
    HasFDerivAt (extChartAt I α ∘ Q) (L : F →L[𝕜] E) z := by
  subst hα
  exact (hasMFDerivAt_iff_hasFDerivAt.1
    ((hasMFDerivAt_extChartAt_self (Q z)).comp z hQ)).congr_fderiv (ContinuousLinearMap.id_comp _)

/-- On a boundaryless manifold, the inverse of the preferred extended chart at {lean}`x` has the
identity as its manifold derivative at the chart image {lean}`extChartAt I x x` of its centre. There
is no smoothness hypothesis on the atlas. -/
theorem hasMFDerivAt_extChartAt_symm_self [I.Boundaryless] (x : M) :
    HasMFDerivAt 𝓘(𝕜, E) I (extChartAt I x).symm (extChartAt I x x)
      (ContinuousLinearMap.id 𝕜 E) := by
  -- Read in the chart at `x`, the inverse chart is the identity on the chart target.
  refine ⟨(continuousOn_extChartAt_symm x).continuousAt (extChartAt_target_mem_nhds x), ?_⟩
  rw [writtenInExtChartAt, extChartAt_to_inv, extChartAt_model_space_eq_id]
  exact (hasFDerivWithinAt_id (extChartAt I x x) _).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (extChartAt_target_mem_nhds x))
      fun _ h ↦ (extChartAt I x).right_inv h)
    ((extChartAt I x).right_inv (mem_extChartAt_target x))

/-- A map between model spaces, read in their preferred extended charts at {lean}`z` and at
{lean}`g z`, is the map read through the models, {lean}`I' ∘ g ∘ I.symm`. -/
theorem writtenInExtChartAt_self_eq (g : H → H') (z : H) :
    writtenInExtChartAt I I' z g = I' ∘ g ∘ I.symm := rfl

/-! ### Charts of the maximal atlas -/

/-- {name}`mdifferentiable_of_mem_atlas` for the maximal atlas: a chart of the $`C^1` maximal atlas
is differentiable on its source, and its inverse on its target. -/
theorem mdifferentiable_of_mem_maximalAtlas {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) : e.MDifferentiable I I :=
  ⟨fun _ hy ↦ (mdifferentiableAt_of_mem_maximalAtlas he hy).mdifferentiableWithinAt,
    fun _ hz ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas he hz).mdifferentiableWithinAt⟩

/-- The derivative of an extended chart of the $`C^1` maximal atlas, read as a map into the model
space, is invertible at every point of the chart source. -/
theorem isInvertible_mvfderiv_extend {x : M} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    (mvfderiv I (e.extend I) x).IsInvertible := by
  -- `mvfderiv` is `mfderiv` followed by `fromTangentSpace`; both factors are invertible.
  unfold mvfderiv
  exact ContinuousLinearMap.IsInvertible.comp ⟨NormedSpace.fromTangentSpace (e.extend I x), rfl⟩
    (isInvertible_mfderiv_extend he hx)

end TauCeti

/-- The manifold derivative at {lean}`z` of a map between model spaces, differentiable at {lean}`z`,
is the Fréchet derivative at {lean}`I z` within {lean}`range I` of {lean}`I' ∘ g ∘ I.symm`, the map
read in the models. -/
theorem MDifferentiableAt.mfderiv_eq_fderivWithin_self {g : H → H'} {z : H}
    (hg : MDifferentiableAt I I' g z) :
    mfderiv I I' g z = fderivWithin 𝕜 (I' ∘ g ∘ I.symm) (range I) (I z) := by
  -- The tangent-space casts `tangentSpaceCastModel` are the identity maps of the model spaces.
  rw [hg.mfderiv, TauCeti.writtenInExtChartAt_self_eq, extChartAt_self_apply]; rfl

/-- The manifold derivative of $`g : M \to M'` at {lean}`x` is the manifold derivative, within
{lean}`range I`, of {lean}`g` read through the inverse of the extended chart at {lean}`x`. At a
boundary point of {lean}`M` this reads the derivative on the model half-space. -/
theorem MDifferentiableAt.mfderiv_eq_mfderivWithin_comp_extChartAt_symm [IsManifold I 1 M]
    {g : M → M'} {x : M} (hg : MDifferentiableAt I I' g x) :
    mfderiv I I' g x =
      mfderivWithin 𝓘(𝕜, E) I' (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
  have hg' : MDifferentiableWithinAt 𝓘(𝕜, E) I' (g ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) :=
    MDifferentiableAt.comp_mdifferentiableWithinAt _ (by rwa [extChartAt_to_inv])
      (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x))
  rw [hg.mfderiv, hg'.mfderivWithin, writtenInExtChartAt, writtenInExtChartAt,
    extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id_eq, id_eq,
    modelWithCornersSelf_coe, range_id, inter_univ, Function.comp_apply, extChartAt_to_inv,
    CompTriple.comp_eq]
  -- The two sides differ only in the tangent-space casts `tangentSpaceCastModel` at the equal
  -- points `x` and `(extChartAt I x).symm (extChartAt I x x)`, which are identities by definition.
  rfl

section MaximalAtlasExtend

open scoped ContDiff

/-- Nonvanishing Jacobian $`\det` of {lean}`φ.extend I ∘ (φ'.extend I).symm` on the overlap
interior. -/
theorem ModelWithCorners.det_fderiv_extendCoordChange_ne_zero (I : ModelWithCorners 𝕜 E H)
    {n : ℕ∞ω} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w).det ≠ 0 := by
  obtain ⟨L, hL⟩ := I.isInvertible_fderiv_extend_comp_extend_symm hn hφ' hφ hw
  rw [← hL]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

/-- Differentiability of {lean}`(φ.extend I).symm` on {lean}`interior (φ.extend I).target` for
$`C^n` {lean}`φ` ($`n \ne 0`). -/
theorem OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior {n : ℕ∞ω} (hn : n ≠ 0)
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I n M) {z : E}
    (hz : z ∈ interior (φ.extend I).target) :
    MDifferentiableAt 𝓘(𝕜, E) I (φ.extend I).symm z :=
  (((φ.extend_target' (I := I) ▸ contMDiffOn_extend_symm hφ) z (interior_subset hz)).contMDiffAt
    (mem_interior_iff_mem_nhds.1 hz)).mdifferentiableAt hn

/-- On {lean}`interior (φ.extend I).target`, {name}`mfderivWithin` of {lean}`(φ.extend I).symm`
equals {name}`mfderiv`. -/
theorem OpenPartialHomeomorph.mfderivWithin_extend_symm_of_mem_interior
    (φ : OpenPartialHomeomorph M H) {z : E} (hz : z ∈ interior (φ.extend I).target) :
    mfderivWithin 𝓘(𝕜, E) I (φ.extend I).symm (range I) z =
      mfderiv 𝓘(𝕜, E) I (φ.extend I).symm z :=
  mfderivWithin_of_mem_nhds
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hz) φ.extend_target_subset_range)

/-- In a boundaryless model, the inverse of an extended chart cancels its derivative in
an affine parametrization centered at the chart of {lean}`x`. -/
theorem OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add
    {𝕜 E H M C : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {x : M} (hx : x ∈ e.source) (P : C →L[𝕜] E) :
    HasMFDerivAt 𝓘(𝕜, C) I
      ((e.extend I).symm ∘ fun v ↦
        -- Addition is in the model space, not in the tangent-space type alias.
        e.extend I x + (show E from mfderiv I 𝓘(𝕜, E) (e.extend I) x (P v)))
      0 P := by
  let A : E →L[𝕜] E := mfderiv I 𝓘(𝕜, E) (e.extend I) x
  let a := A.comp P
  let g : C → E := fun v ↦ e.extend I x + a v
  have hg0 : g 0 = e.extend I x := by simp [g]
  have hg : HasMFDerivAt 𝓘(𝕜, C) 𝓘(𝕜, E) g 0 a :=
    (a.hasFDerivAt.const_add (e.extend I x) : HasFDerivAt g a 0).hasMFDerivAt
  have ht : e.extend I x ∈ (e.extend I).target := (e.extend I).map_source (by simpa using hx)
  have hd : MDifferentiableAt 𝓘(𝕜, E) I (e.extend I).symm (g 0) := by
    simpa only [hg0, I.range_eq_univ, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extend_symm he ht
  -- The tangent spaces in the inverse-chart identity are the model spaces.
  let D (z : E) : E →L[𝕜] E := mfderiv 𝓘(𝕜, E) I (e.extend I).symm z
  have hcomp : (D (e.extend I x)).comp A = ContinuousLinearMap.id 𝕜 E := by
    have h := mfderivWithin_extend_symm_comp_mfderiv_extend' he hx
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    convert h using 1
    rfl
  have hda : (D (g 0)).comp a = P := by
    simp only [hg0, a, ← ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.id_comp]
  have hderiv : HasMFDerivAt 𝓘(𝕜, C) I ((e.extend I).symm ∘ g) 0 ((D (g 0)).comp a) :=
    hd.hasMFDerivAt.comp 0 hg
  have hP : HasMFDerivAt 𝓘(𝕜, C) I ((e.extend I).symm ∘ g) 0 P := hda ▸ hderiv
  exact hP

/-- $`C^n` regularity of {lean}`ψ'.extend I' ∘ f ∘ (ψ.extend I).symm` on the chart overlap domain.
-/
theorem OpenPartialHomeomorph.contDiffOn_extend_comp {n : ℕ∞ω}
    {ψ : OpenPartialHomeomorph M H} (hψ : ψ ∈ IsManifold.maximalAtlas I n M)
    {ψ' : OpenPartialHomeomorph M' H'} (hψ' : ψ' ∈ IsManifold.maximalAtlas I' n M')
    {f : M → M'} {t : Set M} (hf : ContMDiffOn I I' n f t) :
    ContDiffOn 𝕜 n (ψ'.extend I' ∘ f ∘ (ψ.extend I).symm)
      ((ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' (t ∩ f ⁻¹' ψ'.source)) :=
  contMDiffOn_iff_contDiffOn.1 ((ψ'.contMDiffOn_extend hψ').comp
    (hf.comp ((ψ.extend_target' (I := I) ▸ contMDiffOn_extend_symm hψ).mono inter_subset_left)
      fun _ hw ↦ hw.2.1) fun _ hw ↦ hw.2.2)

end MaximalAtlasExtend

/-! ### Maps on a boundaryless manifold -/

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless source, a map between manifolds which is $`C^n` at {lean}`x` has a $`C^n`
coordinate expression in the extended charts at {lean}`x` and at {lean}`g x`. -/
theorem ContMDiffAt.contDiffAt_writtenInExtChartAt {n : WithTop ℕ∞} {g : M → M'} {x : M}
    (hg : ContMDiffAt I I' n g x) :
    ContDiffAt 𝕜 n (writtenInExtChartAt I I' x g) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
    (contMDiffAt_iff.1 hg).2

/-- On a boundaryless source, a map between manifolds which is differentiable at {lean}`x` has a
differentiable coordinate expression in the extended charts at {lean}`x` and at {lean}`g x`. -/
theorem MDifferentiableAt.differentiableAt_writtenInExtChartAt {g : M → M'} {x : M}
    (hg : MDifferentiableAt I I' g x) :
    DifferentiableAt 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, I.range_eq_univ, differentiableWithinAt_univ] using
    ((mdifferentiableAt_iff _ _).1 hg).2

/-- On a product of boundaryless manifolds, a map into a manifold which is differentiable at
$`(x, x')` has a differentiable coordinate expression in the preferred extended charts at {lean}`x`
and {lean}`x'` and at the image of $`(x, x')`, at the pair of chart images. -/
theorem MDifferentiableAt.differentiableAt_comp_prod_extChartAt_symm [I'.Boundaryless]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace H'' M''] {g : M × M' → M''} {x : M} {x' : M'}
    (hg : MDifferentiableAt (I.prod I') I'' g (x, x')) :
    DifferentiableAt 𝕜
      (fun z : E × E' ↦ extChartAt I'' (g (x, x'))
        (g ((extChartAt I x).symm z.1, (extChartAt I' x').symm z.2)))
      (extChartAt I x x, extChartAt I' x' x') := by
  simpa only [writtenInExtChartAt, extChartAt_prod, PartialEquiv.prod_coe_symm,
    PartialEquiv.prod_coe, Function.comp_def] using hg.differentiableAt_writtenInExtChartAt

/-- On a product of boundaryless manifolds, a map into a manifold which is $`C^n` at $`(x, x')` has
a $`C^n` coordinate expression in the preferred extended charts at {lean}`x` and {lean}`x'` and at
the image of $`(x, x')`, at the pair of chart images. For a family of maps parametrized by the first
factor, this reads the family in fixed charts as a jointly $`C^n` family of maps between model
spaces. -/
theorem ContMDiffAt.contDiffAt_extChartAt_comp_prod_extChartAt_symm [I'.Boundaryless]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace H'' M''] {n : WithTop ℕ∞} {g : M × M' → M''} {x : M} {x' : M'}
    (hg : ContMDiffAt (I.prod I') I'' n g (x, x')) :
    ContDiffAt 𝕜 n
      (fun z : E × E' ↦ extChartAt I'' (g (x, x'))
        (g ((extChartAt I x).symm z.1, (extChartAt I' x').symm z.2)))
      (extChartAt I x x, extChartAt I' x' x') := by
  simpa only [writtenInExtChartAt, extChartAt_prod, PartialEquiv.prod_coe_symm,
    PartialEquiv.prod_coe, Function.comp_def] using hg.contDiffAt_writtenInExtChartAt

/-- On a boundaryless source, the coordinate expression of $`g \circ f` is the composite of the
coordinate expressions of {lean}`g` and {lean}`f` near the chart coordinate of {lean}`x`, when
{lean}`f` is continuous at {lean}`x`. -/
theorem ContinuousAt.writtenInExtChartAt_comp {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] {f : M → M'} {g : M' → M''}
    {x : M} (hf : ContinuousAt f x) :
    writtenInExtChartAt I I'' x (g ∘ f) =ᶠ[𝓝 (extChartAt I x x)]
      writtenInExtChartAt I' I'' (f x) g ∘ writtenInExtChartAt I I' x f := by
  simpa only [preimage_univ, univ_inter, I.range_eq_univ, nhdsWithin_univ] using
    _root_.writtenInExtChartAt_comp (I := I) (I' := I') (I'' := I'') (s := univ) (g := g)
      hf.continuousWithinAt

/-- On a boundaryless manifold, the manifold derivative of $`g : M \to M'` at {lean}`x` is the
Fréchet derivative of {lean}`g` read in the extended charts at {lean}`x` and at {lean}`y = g x`,
with the tangent spaces at {lean}`x` and {lean}`g x` identified with the model spaces. Naming the
image point {lean}`y` allows a self-map fixing {lean}`x` to be read in the single chart at
{lean}`x`. -/
theorem MDifferentiableAt.mfderiv_eq_fderiv_extChartAt_conj {g : M → M'} {x : M} {y : M'}
    (hg : MDifferentiableAt I I' g x) (hy : g x = y) :
    mfderiv I I' g x =
      fderiv 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  subst hy
  rw [hg.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  -- The tangent-space casts `tangentSpaceCastModel` are the identity maps of the model spaces.
  rfl

/-- On a boundaryless manifold, the Fréchet derivative at the chart centre of the coordinate
expression of {lean}`g` in the extended charts at {lean}`x` and at {lean}`g x` is the manifold
derivative of {lean}`g` at {lean}`x`. -/
theorem MDifferentiableAt.fderiv_writtenInExtChartAt {g : M → M'} {x : M}
    (hg : MDifferentiableAt I I' g x) :
    fderiv 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x) = mfderiv I I' g x :=
  (hg.mfderiv_eq_fderiv_extChartAt_conj rfl).symm

/-- On a boundaryless source, the manifold derivative, transported to the model spaces by the
canonical tangent casts, is the Fréchet derivative of the preferred coordinate expression. -/
theorem MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply {g : M → M'} {x : M}
    (hg : MDifferentiableAt I I' g x) (v : TangentSpace I x) :
    tangentSpaceCastModel I' (g x) (mfderiv I I' g x v) =
      fderiv 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x)
        (tangentSpaceCastModel I x v) := by
  rw [hg.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M}

namespace TauCeti

/-- On a boundaryless manifold, a map into a normed space is $`C^n` at {lean}`x` exactly when its
coordinate expression in the preferred extended chart at {lean}`x` is $`C^n` at the chart image of
{lean}`x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞} :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔
      ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless manifold, a map into a normed space is $`C^n` at {lean}`x` exactly when its
coordinate expression in a chart of the $`C^n` maximal atlas containing {lean}`x` is $`C^n` at the
chart image of {lean}`x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extend_symm {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔ ContDiffAt 𝕜 n (f ∘ (e.extend I).symm) (e.extend I x) := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas he hx,
    preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless manifold, the differential of a map into a normed space vanishes exactly when
the derivative of its coordinate expression in a chart of the $`C^1` maximal atlas containing
{lean}`x` vanishes at the chart image of {lean}`x`. Both sides are $`0` when the map is not
differentiable at {lean}`x`. -/
theorem mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    mvfderiv I f x = 0 ↔ fderiv 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) = 0 := by
  have hiff : MDifferentiableAt I 𝓘(𝕜, F) f x ↔
      DifferentiableAt 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) := by
    have h := mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas (s := univ) (f := f)
      (I' := 𝓘(𝕜, F)) he hx
    rwa [preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
      mdifferentiableWithinAt_univ, mdifferentiableWithinAt_univ,
      mdifferentiableAt_iff_differentiableAt] at h
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  swap
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt (mt hiff.mpr hf), ContinuousLinearMap.comp_zero]
    exact iff_of_true rfl rfl
  have hg := hiff.mp hf
  have hfg : f =ᶠ[𝓝 x] (f ∘ (e.extend I).symm) ∘ e.extend I := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, (e.extend I).left_inv (by rwa [e.extend_source])]
  have hcomp : mvfderiv I f x = mvfderiv I ((f ∘ (e.extend I).symm) ∘ e.extend I) x := by
    simp only [mvfderiv, hfg.mfderiv_eq]
    -- The two sides differ only in the point indexing the tangent space of `F`, which is `F`.
    rfl
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extend he hx
  rw [hcomp, mvfderiv_comp_of_eq hg.mdifferentiableAt
    ((e.contMDiffAt_extend he hx).mdifferentiableAt one_ne_zero) rfl, mvfderiv_eq_fderiv, ← hL]
  -- `NormedSpace.fromTangentSpace` is definitionally the identity on `E`, and
  -- `TangentSpace 𝓘(𝕜, E) _` unfolds to `E`.
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ L

/-- On a boundaryless $`C^1` manifold, the differential of a map into a normed space vanishes at a
point {lean}`y` of the source of the preferred extended chart at {lean}`x` exactly when the
derivative of the coordinate expression in that chart vanishes at the chart image of {lean}`y`. -/
theorem mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero [IsManifold I 1 M] {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    mvfderiv I f y = 0 ↔ fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 :=
  -- `extChartAt I x` is by definition `(chartAt H x).extend I`.
  mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero (IsManifold.chart_mem_maximalAtlas x)
    (by rwa [extChartAt_source] at hy)

end TauCeti

/-- On a boundaryless manifold, a map into a normed space which is $`C^n` at {lean}`x` has a $`C^n`
coordinate expression in the preferred extended chart at {lean}`x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hf

/-- On a boundaryless $`C^n` manifold, a map into a normed space which is $`C^n` at the preimage
{lean}`(extChartAt I x).symm w` of a point {lean}`w` of the chart target, read in the extended chart
at {lean}`x`, is $`C^n` at {lean}`w`, not only at the chart image of {lean}`x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target {n : WithTop ℕ∞}
    [IsManifold I n M] {w : E} (hf : ContMDiffAt I 𝓘(𝕜, F) n f ((extChartAt I x).symm w))
    (hw : w ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) w := by
  have hsrc := extChartAt_source I x ▸ (extChartAt I x).map_target hw
  have h := (TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas x) hsrc).1 hf
  rwa [← extChartAt, (extChartAt I x).right_inv hw] at h

/-- On a product of boundaryless manifolds, a map into a normed space which is $`C^n` at $`(x, x')`
has a $`C^n` coordinate expression in the preferred extended charts at {lean}`x` and {lean}`x'`, at
the pair of chart images. -/
theorem ContMDiffAt.contDiffAt_comp_prod_extChartAt_symm [I'.Boundaryless]
    {n : WithTop ℕ∞} {g : M × M' → F} {x' : M'}
    (hg : ContMDiffAt (I.prod I') 𝓘(𝕜, F) n g (x, x')) :
    ContDiffAt 𝕜 n (fun z : E × E' ↦ g ((extChartAt I x).symm z.1, (extChartAt I' x').symm z.2))
      (extChartAt I x x, extChartAt I' x' x') := by
  simpa only [extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe,
    Function.comp_def] using hg.contDiffAt_comp_extChartAt_symm

/-- On a boundaryless manifold, a map into a normed space which is differentiable at {lean}`x` has a
differentiable coordinate expression in the preferred extended chart at {lean}`x`. -/
theorem MDifferentiableAt.differentiableAt_comp_extChartAt_symm
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) :
    DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  simpa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] using
    hf.mdifferentiableWithinAt.differentiableWithinAt_comp_extChartAt_symm (s := Set.univ)

namespace TauCeti

/-- On a boundaryless manifold, a map into a normed space is differentiable at {lean}`x` exactly
when its coordinate expression in the preferred extended chart is differentiable at the chart image
of {lean}`x`. -/
theorem mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm :
    MDifferentiableAt I 𝓘(𝕜, F) f x ↔
      DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  refine ⟨MDifferentiableAt.differentiableAt_comp_extChartAt_symm, fun h ↦ ?_⟩
  refine (mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩
  · -- Near `x`, the map is its coordinate expression composed with the chart.
    exact (h.continuousAt.comp (continuousAt_extChartAt x)).congr
      (comp_extChartAt_symm_comp_extChartAt_eventuallyEq f x)
  · rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]

/-- On a boundaryless manifold, the vector-valued manifold derivative of a map into a normed space
is the Fréchet derivative of its coordinate expression in the preferred extended chart. Both sides
are $`0` when the map is not differentiable at the point. -/
theorem mvfderiv_eq_fderiv_comp_extChartAt_symm :
    mvfderiv I f x = fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · rw [hf.mvfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt
      (mt mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr hf)]
    rfl

/-- On a boundaryless manifold, the differential of a map into a normed space vanishes at {lean}`x`
if and only if the Fréchet derivative of its coordinate expression in the preferred extended chart
vanishes at {lean}`extChartAt I x x`. Both sides are $`0` when the map is not differentiable at the
point. -/
theorem mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm :
    mfderiv I 𝓘(𝕜, F) f x = 0 ↔
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm, mvfderiv]
  -- The tangent-space identification for the normed target acts by the identity.
  rfl

/-- On a boundaryless manifold, {lean}`mvfderiv I f x`, read on the model space {lean}`E`, agrees
with the Fréchet derivative of the preferred coordinate expression at {lean}`extChartAt I x x`, even
without a differentiability hypothesis (both vanish when {lean}`f` is not differentiable at
{lean}`x`). -/
theorem mvfderiv_comp_tangentSpaceCastModel_symm (f : M → F) (x : M) :
    (mvfderiv I f x).comp ((tangentSpaceCastModel I x).symm : E →L[𝕜] TangentSpace I x) =
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  ext v
  -- `TangentSpace I x` is definitionally `E`, and `(tangentSpaceCastModel I x).symm` acts as
  -- the identity on `E`.
  exact DFunLike.congr_fun (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I)) v

/-- On a boundaryless manifold, {lean}`mvfderiv I f x` evaluated on {lean}`v` equals the Fréchet
derivative of the preferred coordinate expression evaluated on {lean}`tangentSpaceCastModel I x v`,
without any differentiability assumption. -/
theorem mvfderiv_apply_eq_fderiv_comp_extChartAt_symm (f : M → F) (x : M)
    (v : TangentSpace I x) :
    mvfderiv I f x v =
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) (tangentSpaceCastModel I x v) := by
  rw [← mvfderiv_comp_tangentSpaceCastModel_symm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- On a boundaryless manifold, the range of {lean}`mvfderiv I f x` equals the range of the Fréchet
derivative of the preferred coordinate expression at {lean}`extChartAt I x x`. -/
theorem range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm (f : M → F) (x : M) :
    (mvfderiv I f x).range = (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x)).range := by
  rw [← mvfderiv_comp_tangentSpaceCastModel_symm, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (tangentSpaceCastModel I x).symm.surjective

/-- On a boundaryless manifold, injectivity of {lean}`mvfderiv I f x` is equivalent to injectivity
of the Fréchet derivative of the preferred coordinate expression at {lean}`extChartAt I x x`. -/
theorem injective_fderiv_comp_extChartAt_symm_iff :
    Function.Injective (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) ↔
      Function.Injective (mvfderiv I f x) := by
  rw [← mvfderiv_comp_tangentSpaceCastModel_symm, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe]
  refine ⟨fun h u w huw ↦ ?_, fun h ↦ h.comp (tangentSpaceCastModel I x).symm.injective⟩
  exact (tangentSpaceCastModel I x).injective (h (by simpa using huw))

end TauCeti

end NormedTarget

end Boundaryless

end NontriviallyNormedField
