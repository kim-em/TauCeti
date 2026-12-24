/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Immersion.Diffeomorph
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The second fundamental form of a map from a manifold into an inner product space

Let $`i : M \to F` be a map from a manifold modelled on a finite-dimensional normed space $`E` over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` into an inner product space $`F` over $`\mathbb{k}`. Its
*second fundamental form* {forward}`TauCeti.manifoldSecondFundamentalForm` applied to $`I`, $`i` and
$`x` at $`x : M` is the second fundamental form {name}`TauCeti.secondFundamentalForm` over 𝕜 of the
coordinate expression $`i \circ (\operatorname{extChartAt}(I, x))^{-1}` at
$`\operatorname{extChartAt}(I, x, x)`, regarded as a continuous bilinear map on {name}`TangentSpace`
of $`I` at $`x` with values in $`F`.

Like {name (scope := "TauCeti.Geometry.Manifold.Morse.Hessian")}`TauCeti.criticalHessian`, the
definition is total and carries no regularity or boundaryless hypotheses. When $`I` is boundaryless:

* the coordinate normal space
  $`(\operatorname{range} D(i \circ (\operatorname{extChartAt}(I, x))^{-1})(\operatorname{extChartAt}(I, x, x)))^{\perp}`
  coincides with the orthogonal complement
  $`(\operatorname{range} \operatorname{mvfderiv}(I, i, x))^{\perp}` of the image of the manifold
  differential, and over $`\mathbb{R}` with {name}`TauCeti.normalSubspace` of $`I`, $`i` at $`x`;
* for $`i` of class $`C^2` at $`x`, {forward}`TauCeti.manifoldSecondFundamentalForm` applied to
  $`I`, $`i` and $`x` is symmetric, may be computed in any chart of the $`C^2` maximal atlas
  containing $`x`, and pulls back along any $`C^2` map whose differential at the base point is
  surjective (in particular, along any local diffeomorphism or diffeomorphism): the second-order
  term of a coordinate transition is tangent to the image of $`Di` and is killed by the orthogonal
  projection onto the normal space.

## Main definitions

* {forward}`TauCeti.manifoldSecondFundamentalForm` applied to $`I`, $`i` and $`x`: the normal
  component of the coordinate second derivative of $`i : M \to F` at $`x : M`.

## Main results

* {forward}`TauCeti.manifoldSecondFundamentalForm_modelSpace`: on a normed space with its
  self-model,
  {forward (full := TauCeti.manifoldSecondFundamentalForm)}`manifoldSecondFundamentalForm` reduces
  to {name}`TauCeti.secondFundamentalForm`.
* {forward}`TauCeti.manifoldSecondFundamentalForm_apply_mem_orthogonal` and
  {forward}`TauCeti.manifoldSecondFundamentalForm_apply_mem_normalSubspace`: on a boundaryless
  manifold, the second fundamental form takes values in
  $`(\operatorname{range} \operatorname{mvfderiv}(I, i, x))^{\perp}` (and over $`\mathbb{R}` in
  {name}`TauCeti.normalSubspace` of $`I`, $`i` at $`x`).
* {forward}`TauCeti.inner_manifoldSecondFundamentalForm_apply_of_mem_orthogonal` and
  {forward}`TauCeti.inner_manifoldSecondFundamentalForm_apply_of_mem_normalSubspace`: against a
  normal vector,
  {forward (full := TauCeti.manifoldSecondFundamentalForm)}`manifoldSecondFundamentalForm` pairs
  like the coordinate second derivative.
* {forward}`ContMDiffAt.manifoldSecondFundamentalForm_apply_comm`: symmetry for $`C^2` maps.
* {forward}`ContMDiffAt.manifoldSecondFundamentalForm_apply_eq_of_mem_maximalAtlas`: chart
  independence in any chart of the $`C^2` maximal atlas.
* {forward}`ContMDiffAt.manifoldSecondFundamentalForm_comp` and
  {forward}`Diffeomorph.manifoldSecondFundamentalForm_comp`: invariance under reparametrisation of
  the source.

## References

* J. Milnor, _Morse Theory_, Princeton University Press, 1963, §§6–7.
* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. II, Chapter IX.
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer, 2018, Chapter 8.
-/

public section

open Filter Function Set Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti

section General

variable {𝕜 E H M F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {i j : M → F} {x : M}

/-- The *second fundamental form* of a map $`i : M \to F` from a manifold into an inner product
space at $`x : M`: the second fundamental form of the preferred coordinate expression
{lean}`i ∘ (extChartAt I x).symm` at {lean}`extChartAt I x x`, as a continuous bilinear map on
{lean}`TangentSpace I x` with values in {lean}`F`.

Like {name (scope := "TauCeti.Geometry.Manifold.Morse.Hessian")}`TauCeti.criticalHessian`, the
definition carries no regularity hypotheses. On a boundaryless manifold,
{forward}`ContMDiffAt.manifoldSecondFundamentalForm_apply_eq_of_mem_maximalAtlas` shows that for a
map which is $`C^2` at {lean}`x` it is independent of the choice of $`C^2` chart. -/
def manifoldSecondFundamentalForm (I : ModelWithCorners 𝕜 E H) (i : M → F) (x : M) :
    TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F :=
  (tangentSpaceCastModel I x).symm.arrowCongrEquiv
    ((tangentSpaceCastModel I x).symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F))
    (secondFundamentalForm 𝕜 (i ∘ (extChartAt I x).symm) (extChartAt I x x))

/-- Evaluating {name}`manifoldSecondFundamentalForm` evaluates {name}`secondFundamentalForm` of the
preferred coordinate expression on the model-space casts of the tangent vectors. -/
theorem manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm
    (v w : TangentSpace I x) :
    manifoldSecondFundamentalForm I i x v w =
      secondFundamentalForm 𝕜 (i ∘ (extChartAt I x).symm) (extChartAt I x x)
        (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w) :=
  (rfl)

/-- On a manifold modelled on its model vector space, the {name}`secondFundamentalForm` in the
preferred chart is {name}`manifoldSecondFundamentalForm`. -/
theorem secondFundamentalForm_comp_chartAt_symm {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    {g : N → F} {y : N} (v w : E) :
    secondFundamentalForm 𝕜 (g ∘ (chartAt E y).symm) (chartAt E y y) v w =
      manifoldSecondFundamentalForm 𝓘(𝕜, E) g y
        ((tangentSpaceCastModel 𝓘(𝕜, E) y).symm v) ((tangentSpaceCastModel 𝓘(𝕜, E) y).symm w) := by
  have hext : ((extChartAt 𝓘(𝕜, E) y).symm : E → N) = (chartAt E y).symm := by ext; simp
  have hext' : extChartAt 𝓘(𝕜, E) y y = chartAt E y y := by simp
  rw [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hext, hext']

/-- On a normed space with its self-model, {name}`manifoldSecondFundamentalForm` is
{name}`secondFundamentalForm`. -/
@[simp]
theorem manifoldSecondFundamentalForm_modelSpace {g : E → F} {v : E} :
    manifoldSecondFundamentalForm 𝓘(𝕜, E) g v = secondFundamentalForm 𝕜 g v := by
  ext u w
  simp only [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, comp_id, id_eq]
  -- `tangentSpaceCastModel 𝓘(𝕜, E) v` is the identity on `E`.
  rfl

/-- {name}`manifoldSecondFundamentalForm` depends only on the germ of the map at the base point. -/
theorem manifoldSecondFundamentalForm_congr_of_eventuallyEq (hij : i =ᶠ[𝓝 x] j) :
    manifoldSecondFundamentalForm I i x = manifoldSecondFundamentalForm I j x := by
  have hchart : (extChartAt I x).symm (extChartAt I x x) = x := by simp
  have hij' : i ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] j ∘ (extChartAt I x).symm :=
    (hchart ▸ hij).comp_tendsto (continuousAt_extChartAt_symm (I := I) x)
  ext v w
  rw [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    secondFundamentalForm_apply, secondFundamentalForm_apply, hij'.fderiv.fderiv_eq]
  simp only [hij'.fderiv_eq]

/-! ### Boundaryless manifolds: normal projection, symmetry, and chart independence -/

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless manifold, {name}`manifoldSecondFundamentalForm` is the orthogonal projection
onto {lean}`(mvfderiv I i x).rangeᗮ` of the second derivative of the preferred coordinate
expression. -/
theorem manifoldSecondFundamentalForm_apply (i : M → F) (x : M) (v w : TangentSpace I x) :
    manifoldSecondFundamentalForm I i x v w =
      (mvfderiv I i x).rangeᗮ.starProjection
        (fderiv 𝕜 (fderiv 𝕜 (i ∘ (extChartAt I x).symm)) (extChartAt I x x)
          (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w)) := by
  rw [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    secondFundamentalForm_apply]
  simp only [range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm]

/-- On a boundaryless manifold, the second fundamental form takes values orthogonal to the range of
{lean}`mvfderiv I i x`. -/
@[simp]
theorem manifoldSecondFundamentalForm_apply_mem_orthogonal (i : M → F) (x : M)
    (v w : TangentSpace I x) :
    manifoldSecondFundamentalForm I i x v w ∈ (mvfderiv I i x).rangeᗮ := by
  rw [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm]
  exact secondFundamentalForm_apply_mem_orthogonal (𝕜 := 𝕜) (i ∘ (extChartAt I x).symm)
    (extChartAt I x x) (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w)

/-- Paired with a vector orthogonal to {lean}`(mvfderiv I i x).range`,
{name}`manifoldSecondFundamentalForm` agrees with the second derivative of the preferred coordinate
expression. -/
theorem inner_manifoldSecondFundamentalForm_apply_of_mem_orthogonal {ν : F}
    (hν : ν ∈ (mvfderiv I i x).rangeᗮ) (v w : TangentSpace I x) :
    ⟪ν, manifoldSecondFundamentalForm I i x v w⟫_𝕜 =
      ⟪ν, fderiv 𝕜 (fderiv 𝕜 (i ∘ (extChartAt I x).symm)) (extChartAt I x x)
        (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w)⟫_𝕜 := by
  rw [range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm] at hν
  exact inner_secondFundamentalForm_apply_of_mem_orthogonal hν _ _

/-- The second fundamental form of a map which is $`C^2` at {lean}`x` is symmetric. -/
theorem _root_.ContMDiffAt.manifoldSecondFundamentalForm_apply_comm
    (hi : ContMDiffAt I 𝓘(𝕜, F) 2 i x) (v w : TangentSpace I x) :
    manifoldSecondFundamentalForm I i x v w = manifoldSecondFundamentalForm I i x w v :=
  hi.contDiffAt_comp_extChartAt_symm.secondFundamentalForm_apply_comm
    (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w)

/-- *The second fundamental form in an arbitrary chart.* For a map $`i : M \to F` which is $`C^2` at
{lean}`x` on a boundaryless manifold, {lean}`manifoldSecondFundamentalForm I i x` equals the
{name}`secondFundamentalForm` of the coordinate expression {lean}`i ∘ (e.extend I).symm` in any
chart {lean}`e` of the $`C^2` maximal atlas containing {lean}`x`, evaluated on the images of the
tangent vectors under {lean}`mvfderiv I (e.extend I) x`. -/
theorem _root_.ContMDiffAt.manifoldSecondFundamentalForm_apply_eq_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M) (hx : x ∈ e.source)
    (hi : ContMDiffAt I 𝓘(𝕜, F) 2 i x) (v w : TangentSpace I x) :
    manifoldSecondFundamentalForm I i x v w =
      secondFundamentalForm 𝕜 (i ∘ (e.extend I).symm) (e.extend I x)
        (mvfderiv I (e.extend I) x v) (mvfderiv I (e.extend I) x w) := by
  set z := extChartAt I x x
  set φ : E → E := e.extend I ∘ (extChartAt I x).symm
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have hφ : ContDiffAt 𝕜 2 φ z := contDiffAt_extend_comp_extChartAt_symm he hx
  have hφz : φ z = e.extend I x := by simp [φ, z]
  have hDφ (u : TangentSpace I x) : fderiv 𝕜 φ z (tangentSpaceCastModel I x u) =
      mvfderiv I (e.extend I) x u :=
    (mvfderiv_apply_eq_fderiv_comp_extChartAt_symm (e.extend I) x u).symm
  have hsurj : Surjective (fderiv 𝕜 φ z) := by
    obtain ⟨L, hL⟩ : (fderiv 𝕜 φ z).IsInvertible :=
      isInvertible_fderiv_extend_comp_extChartAt_symm he1 hx
    rw [← hL, ContinuousLinearEquiv.coe_coe]
    exact L.surjective
  have hi_ext : ContDiffAt 𝕜 2 (i ∘ (e.extend I).symm) (φ z) :=
    hφz ▸ (contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).mp hi
  have hev : i ∘ (extChartAt I x).symm =ᶠ[𝓝 z] (i ∘ (e.extend I).symm) ∘ φ := by
    rw [comp_assoc]
    exact (extend_symm_comp_extend_comp_extChartAt_symm_eventuallyEq hx).fun_comp i |>.symm
  have hz : extChartAt I x x = z := rfl
  have hcongr := manifoldSecondFundamentalForm_congr_of_eventuallyEq (I := 𝓘(𝕜, E)) hev
  simp only [manifoldSecondFundamentalForm_modelSpace] at hcongr
  rw [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm, hz, hcongr,
    hi_ext.secondFundamentalForm_comp hφ hsurj, hφz, hDφ, hDφ]

/-- *Invariance under reparametrisation.* If $`\varphi : N \to M` is $`C^2` at {lean}`y` between
boundaryless manifolds with surjective differential at {lean}`y` (for instance, a local
diffeomorphism at {lean}`y`), and $`i : M \to F` is $`C^2` at {lean}`φ y`, then the second
fundamental form of $`i \circ \varphi` at {lean}`y` is that of {lean}`i` at {lean}`φ y` evaluated on
{lean}`mfderiv J I φ y v` and {lean}`mfderiv J I φ y w`. -/
theorem _root_.ContMDiffAt.manifoldSecondFundamentalForm_comp
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] {φ : N → M} {y : N}
    (hi : ContMDiffAt I 𝓘(𝕜, F) 2 i (φ y)) (hφ : ContMDiffAt J I 2 φ y)
    (hsurj : Surjective (mfderiv J I φ y)) (v w : TangentSpace J y) :
    manifoldSecondFundamentalForm J (i ∘ φ) y v w =
      manifoldSecondFundamentalForm I i (φ y) (mfderiv J I φ y v) (mfderiv J I φ y w) := by
  set z := extChartAt J y y
  set ψ : E' → E := extChartAt I (φ y) ∘ φ ∘ (extChartAt J y).symm
  have hψ : ContDiffAt 𝕜 2 ψ z := by
    have h := (contMDiffAt_iff.mp hφ).2
    rwa [J.range_eq_univ, contDiffWithinAt_univ] at h
  have hψz : ψ z = extChartAt I (φ y) (φ y) := by simp [ψ, z]
  have hDψ (u : TangentSpace J y) :
      fderiv 𝕜 ψ z (tangentSpaceCastModel J y u) =
        tangentSpaceCastModel I (φ y) (mfderiv J I φ y u) :=
    ((hφ.mdifferentiableAt two_ne_zero).tangentSpaceCastModel_mfderiv_apply u).symm
  have hsurjψ : Surjective (fderiv 𝕜 ψ z) := by
    intro u
    obtain ⟨u₀, hu₀⟩ := hsurj ((tangentSpaceCastModel I (φ y)).symm u)
    refine ⟨tangentSpaceCastModel J y u₀, ?_⟩
    rw [hDψ, hu₀, ContinuousLinearEquiv.apply_symm_apply]
  have hi_chart : ContDiffAt 𝕜 2 (i ∘ (extChartAt I (φ y)).symm) (ψ z) :=
    hψz ▸ hi.contDiffAt_comp_extChartAt_symm
  have hev : (i ∘ φ) ∘ (extChartAt J y).symm =ᶠ[𝓝 z] (i ∘ (extChartAt I (φ y)).symm) ∘ ψ := by
    have hcont : ContinuousAt (φ ∘ (extChartAt J y).symm) z :=
      (by simpa [z] using hφ.continuousAt : ContinuousAt φ ((extChartAt J y).symm z)).comp
        (continuousAt_extChartAt_symm (I := J) y)
    have hmem : (φ ∘ (extChartAt J y).symm) ⁻¹' (extChartAt I (φ y)).source ∈ 𝓝 z :=
      hcont.preimage_mem_nhds
        (by simpa [z] using extChartAt_source_mem_nhds (I := I) (φ y))
    filter_upwards [hmem] with u hu
    have hu' : φ ((extChartAt J y).symm u) ∈ (extChartAt I (φ y)).source := hu
    simp only [ψ, comp_apply, (extChartAt I (φ y)).left_inv hu']
  have hz : extChartAt J y y = z := rfl
  have hcongr := manifoldSecondFundamentalForm_congr_of_eventuallyEq (I := 𝓘(𝕜, E')) hev
  simp only [manifoldSecondFundamentalForm_modelSpace] at hcongr
  rw [manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm,
    manifoldSecondFundamentalForm_eq_secondFundamentalForm_comp_extChartAt_symm, hz, hcongr,
    hi_chart.secondFundamentalForm_comp hψ hsurjψ, hψz, hDψ, hDψ]

/-- Precomposing with a $`C^n` diffeomorphism ($`2 \le n`) between boundaryless manifolds pulls back
the second fundamental form along the differential of the diffeomorphism. -/
theorem _root_.Diffeomorph.manifoldSecondFundamentalForm_comp
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω} (Φ : N ≃ₘ^n⟮J, I⟯ M) (hn : 2 ≤ n)
    {y : N} (hi : ContMDiffAt I 𝓘(𝕜, F) 2 i (Φ y)) (v w : TangentSpace J y) :
    manifoldSecondFundamentalForm J (i ∘ Φ) y v w =
      manifoldSecondFundamentalForm I i (Φ y) (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hsurj : Surjective (mfderiv J I Φ y) := by
    rw [← Φ.mfderivToContinuousLinearEquiv_coe hn0 (x := y)]
    exact (Φ.mfderivToContinuousLinearEquiv hn0 y).surjective
  exact hi.manifoldSecondFundamentalForm_comp ((Φ.contMDiff.of_le hn).contMDiffAt) hsurj v w

end Boundaryless

end General

/-! ### Real manifolds: {name}`TauCeti.normalSubspace` -/

section Real

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On a real boundaryless manifold, the second fundamental form takes values in
{lean}`TauCeti.normalSubspace I i x`. -/
theorem manifoldSecondFundamentalForm_apply_mem_normalSubspace (i : M → V) (x : M)
    (v w : TangentSpace I x) :
    manifoldSecondFundamentalForm I i x v w ∈ normalSubspace I i x := by
  rw [← orthogonal_range_mvfderiv_eq_normalSubspace]
  exact manifoldSecondFundamentalForm_apply_mem_orthogonal i x v w

/-- Paired with a vector in {lean}`TauCeti.normalSubspace I i x`,
{name}`manifoldSecondFundamentalForm` agrees with the second derivative of the preferred coordinate
expression. -/
theorem inner_manifoldSecondFundamentalForm_apply_of_mem_normalSubspace {i : M → V} {x : M} {ν : V}
    (hν : ν ∈ normalSubspace I i x) (v w : TangentSpace I x) :
    ⟪ν, manifoldSecondFundamentalForm I i x v w⟫_ℝ =
      ⟪ν, fderiv ℝ (fderiv ℝ (i ∘ (extChartAt I x).symm)) (extChartAt I x x)
        (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w)⟫_ℝ := by
  rw [← orthogonal_range_mvfderiv_eq_normalSubspace] at hν
  exact inner_manifoldSecondFundamentalForm_apply_of_mem_orthogonal hν v w

end Real

end TauCeti

end
