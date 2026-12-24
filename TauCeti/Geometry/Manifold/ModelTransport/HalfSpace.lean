/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Half-space charts for a manifold without boundary

A manifold $`M` modelled on $`\mathbb{R}^{n+1}` ({forward_lean}`EuclideanSpace ℝ (Fin (n + 1))`,
with the model $`\mathcal{R} (n + 1)`) can also be read as a manifold modelled on the closed
half-space {forward_lean}`EuclideanHalfSpace (n + 1)`, with the model with corners
$`\mathcal{R}\partial (n + 1)`, all of whose points are interior points. Following each chart of
$`M` by {forward_lean}`TauCeti.EuclideanHalfSpace.interiorEmbedding n`, the diffeomorphism of
$`\mathbb{R}^{n+1}` onto the open half-space
{forward_lean}`{x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0}` that exponentiates the zeroth
coordinate, gives a half-space atlas whose transition maps are those of $`M` conjugated by
$`\operatorname{interiorEmbedding}(n)`. This is the change of model
{name}`OpenPartialHomeomorph.chartedSpaceComp` along $`\operatorname{interiorEmbedding}(n)`, and its
smoothness and the comparison of the two atlases come from
{name}`OpenPartialHomeomorph.isManifold_chartedSpaceComp` and
{name}`OpenPartialHomeomorph.chartedSpaceCompDiffeomorph`.

This lets statements made for manifolds with boundary, which are modelled on the half-space, be
applied to boundaryless manifolds given with charts in $`\mathbb{R}^{n+1}`, and back: closed
surfaces are usually given with charts in the plane, while the theory of compact surfaces, possibly
with boundary, is stated on the half-plane model. The converse construction, from a half-space
manifold with empty boundary to a vector-space atlas, is
{name (scope := "TauCeti.Geometry.Manifold.ModelTransport.Interior")}`TauCeti.BoundarylessModel.interiorChartedSpace`.

To avoid a second charted-space instance on $`M` itself, the half-space atlas lives on the type
synonym {forward_lean}`TauCeti.HalfSpaceModel n M`, which carries the topology of $`M`; the identity
map {forward}`TauCeti.HalfSpaceModel.homeomorph` applied to $`n` and $`M` compares the two.

## Main definitions

* {forward_lean}`TauCeti.HalfSpaceModel n M`: a copy of $`M`, with the topology of $`M` and the
  half-space atlas.
* {forward}`TauCeti.HalfSpaceModel.diffeomorph` applied to $`n`, $`M` and $`k`: the identity of $`M`
  as a $`C^k` diffeomorphism from the $`\mathbb{R}^{n+1}` atlas to the half-space atlas.

## Main results

* {forward}`TauCeti.HalfSpaceModel.instIsManifold`: the half-space atlas of a $`C^k` manifold is
  $`C^k`.
* {forward}`TauCeti.HalfSpaceModel.instBoundarylessManifold`: every point of the half-space model is
  an interior point, so its boundary
  $`\operatorname{boundary}_{\mathcal{R}\partial (n + 1)}(\operatorname{HalfSpaceModel}(n, M))` is
  empty ({name}`ModelWithCorners.Boundaryless.boundary_eq_empty`).
* {forward}`TauCeti.HalfSpaceModel.contMDiff_homeomorph_comp_comp_homeomorph_symm_iff`: a map
  between two such manifolds is $`C^k` for the half-space atlases exactly when it is $`C^k` for the
  original ones.

Through {name (scope := "TauCeti.Geometry.Diffeomorphism.Congr")}`Diffeomorph.diffCongr`, the
diffeomorphism {forward}`TauCeti.HalfSpaceModel.diffeomorph` applied to $`n`, $`M` and $`k`
identifies the self-diffeomorphism groups $`\operatorname{Diff}(\mathcal{R}(n + 1), M, k)` and
$`\operatorname{Diff}(\mathcal{R}\partial(n + 1), \operatorname{HalfSpaceModel}(n, M), k)`,
compatibly with the underlying homeomorphisms
({name (scope := "TauCeti.Geometry.Diffeomorphism.Congr")}`Diffeomorph.toHomeomorph_diffCongr`); for
compact $`M`,
{name (scope := "TauCeti.Geometry.Diffeomorphism.Congr")}`Diffeomorph.diffCongrContinuousMulEquiv`
makes this identification a homeomorphism for the weak Whitney topologies. Likewise
{name (scope := "TauCeti.Geometry.Diffeomorphism.Diffeotopy.Congr")}`Diffeomorph.diffeotopyCongr`
identifies the diffeotopies of $`M` for the two atlases, so that corresponding diffeotopies have
corresponding time slices
({name (scope := "TauCeti.Geometry.Diffeomorphism.Diffeotopy.Congr")}`Diffeomorph.timeSlice_diffeotopyCongr`).

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, second edition, Springer GTM 218 (2013),
  Chapter 1, section Manifolds with Boundary.
-/

public noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology

namespace TauCeti

/-- A copy of a manifold {lean}`M` modelled on $`\mathbb{R}^{n+1}`, carrying the topology of
{lean}`M` and the atlas modelled on the closed half-space {forward_lean}`EuclideanHalfSpace (n + 1)`
obtained by following each chart of {lean}`M` by
{forward_lean}`TauCeti.EuclideanHalfSpace.interiorEmbedding n`. -/
-- The exported carrier and chart equalities require this body under Lean's module system.
@[expose] def HalfSpaceModel (_n : ℕ) (M : Type*) := M

namespace HalfSpaceModel

instance {n : ℕ} {M : Type*} [Nonempty M] : Nonempty (HalfSpaceModel n M) :=
  inferInstanceAs (Nonempty M)

variable (n : ℕ) (M : Type*) [TopologicalSpace M]

/-- The half-space model inherits the topology of the original manifold. -/
instance : TopologicalSpace (HalfSpaceModel n M) := inferInstanceAs (TopologicalSpace M)

instance [T2Space M] : T2Space (HalfSpaceModel n M) := inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (HalfSpaceModel n M) := inferInstanceAs (CompactSpace M)

instance [SecondCountableTopology M] : SecondCountableTopology (HalfSpaceModel n M) :=
  inferInstanceAs (SecondCountableTopology M)

instance [PreconnectedSpace M] : PreconnectedSpace (HalfSpaceModel n M) :=
  inferInstanceAs (PreconnectedSpace M)

instance [ConnectedSpace M] : ConnectedSpace (HalfSpaceModel n M) :=
  inferInstanceAs (ConnectedSpace M)

/-- The identity homeomorphism from {lean}`M` to its half-space model. -/
def homeomorph : M ≃ₜ HalfSpaceModel n M :=
  Homeomorph.refl M

/-- The identity homeomorphism sends each point to the same point of the half-space model. -/
@[simp]
theorem homeomorph_apply (x : M) : homeomorph n M x = x :=
  (rfl)

/-- The inverse identity homeomorphism sends each point back to the same point of {lean}`M`. -/
@[simp]
theorem homeomorph_symm_apply (x : HalfSpaceModel n M) : (homeomorph n M).symm x = x :=
  (rfl)

variable {n M} [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

/-- The half-space atlas: the charts of {lean}`M` followed by
$`\operatorname{interiorEmbedding}(n)`. -/
instance instChartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) (HalfSpaceModel n M) :=
  ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
    (EuclideanHalfSpace.interiorEmbedding n)).chartedSpaceComp (by simp) M

/-- The half-space atlas consists of the charts of {lean}`M` followed by
$`\operatorname{interiorEmbedding}(n)`. -/
theorem atlas_eq :
    atlas (EuclideanHalfSpace (n + 1)) (HalfSpaceModel n M) =
      (· ≫ₕ (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
        (EuclideanHalfSpace.interiorEmbedding n)) '' atlas (EuclideanSpace ℝ (Fin (n + 1))) M :=
  OpenPartialHomeomorph.atlas_chartedSpaceComp _ _ M

/-- The preferred half-space chart at {lean}`x` is the preferred chart of {lean}`M` at {lean}`x`
followed by $`\operatorname{interiorEmbedding}(n)`. -/
theorem chartAt_eq (x : HalfSpaceModel n M) :
    chartAt (EuclideanHalfSpace (n + 1)) x =
      chartAt (EuclideanSpace ℝ (Fin (n + 1))) ((homeomorph n M).symm x) ≫ₕ
        (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
          (EuclideanHalfSpace.interiorEmbedding n) :=
  OpenPartialHomeomorph.chartAt_chartedSpaceComp _ _ ((homeomorph n M).symm x)

/-- The preferred half-space chart at {lean}`x` applies the preferred chart of {lean}`M` at
{lean}`x` and then $`\operatorname{interiorEmbedding}(n)`. -/
@[simp]
theorem chartAt_apply (x y : HalfSpaceModel n M) :
    chartAt (EuclideanHalfSpace (n + 1)) x y =
      EuclideanHalfSpace.interiorEmbedding n
        (chartAt (EuclideanSpace ℝ (Fin (n + 1))) ((homeomorph n M).symm x)
          ((homeomorph n M).symm y)) :=
  congrArg (· ((homeomorph n M).symm y)) (chartAt_eq x)

/-- The inverse of the preferred half-space chart at {lean}`x` undoes
$`\operatorname{interiorEmbedding}(n)` and then the preferred chart of {lean}`M` at {lean}`x`. -/
@[simp]
theorem chartAt_symm_apply (x : HalfSpaceModel n M) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (chartAt (EuclideanHalfSpace (n + 1)) x).symm (EuclideanHalfSpace.interiorEmbedding n v) =
      homeomorph n M
        ((chartAt (EuclideanSpace ℝ (Fin (n + 1))) ((homeomorph n M).symm x)).symm v) := by
  -- `chartAt_eq` changes the domain of the chart from `HalfSpaceModel n M` to `M`, so it cannot be
  -- rewritten under `symm`; apply both sides, as charts on `M`, to the point instead.
  refine (congrArg (fun e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)) ↦
    e.symm (EuclideanHalfSpace.interiorEmbedding n v)) (chartAt_eq x)).trans ?_
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    comp_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, homeomorph_apply]

variable {k : ℕ∞ω}

/-- The half-space atlas of a $`C^k` manifold is a $`C^k` atlas. -/
instance instIsManifold [IsManifold (𝓡 (n + 1)) k M] :
    IsManifold (𝓡∂ (n + 1)) k (HalfSpaceModel n M) :=
  OpenPartialHomeomorph.isManifold_chartedSpaceComp _ (by simp)
    (EuclideanHalfSpace.contMDiff_interiorEmbedding n)
    (EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target n) M

/-- Every point of the half-space model is an interior point: the zeroth coordinate of its image
in its preferred chart is an exponential, hence positive. -/
instance instBoundarylessManifold :
    BoundarylessManifold (𝓡∂ (n + 1)) (HalfSpaceModel n M) where
  isInteriorPoint' x := by
    simpa [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace,
      EuclideanHalfSpace.interiorEmbedding_coe_apply_zero] using Real.exp_pos _

variable (n M k) in
/-- The identity of {lean}`M` as a $`C^k` diffeomorphism from the original atlas, modelled on
$`\mathbb{R}^{n+1}`, to the half-space atlas. -/
def diffeomorph :
    M ≃ₘ^k⟮𝓡 (n + 1), 𝓡∂ (n + 1)⟯ HalfSpaceModel n M :=
  Diffeomorph.symm <|
    ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
      (EuclideanHalfSpace.interiorEmbedding n)).chartedSpaceCompDiffeomorph (by simp)
      (EuclideanHalfSpace.contMDiff_interiorEmbedding n)
      (EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target n) M

/-- The diffeomorphism {lean}`diffeomorph n M k` is the identity homeomorphism. -/
@[simp]
theorem coe_diffeomorph :
    ⇑(diffeomorph n M k) = homeomorph n M :=
  -- `diffeomorph n M k` is the inverse of `chartedSpaceCompDiffeomorph`, whose coercion is `id`,
  -- and `homeomorph n M` is `Homeomorph.refl M`, whose coercion is `id` too. The two agree once
  -- `diffeomorph`, `homeomorph` and the type synonym `HalfSpaceModel n M = M` are unfolded;
  -- `simp` cannot do this, since the instances `instChartedSpace` and `chartedSpaceComp` differ.
  ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
    (EuclideanHalfSpace.interiorEmbedding n)).coe_chartedSpaceCompDiffeomorph_symm (by simp)
    (EuclideanHalfSpace.contMDiff_interiorEmbedding n)
    (EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target n) M

/-- The inverse of {lean}`diffeomorph n M k` is the inverse identity homeomorphism. -/
@[simp]
theorem coe_diffeomorph_symm :
    ⇑(diffeomorph n M k).symm = (homeomorph n M).symm :=
  -- As for `coe_diffeomorph`: `(diffeomorph n M k).symm` is `chartedSpaceCompDiffeomorph` by
  -- `Diffeomorph.symm_symm`, which holds by definition, and both coercions are `id` once
  -- `diffeomorph`, `homeomorph` and `HalfSpaceModel n M = M` are unfolded.
  ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
    (EuclideanHalfSpace.interiorEmbedding n)).coe_chartedSpaceCompDiffeomorph (by simp)
    (EuclideanHalfSpace.contMDiff_interiorEmbedding n)
    (EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target n) M

/-- The homeomorphism underlying {lean}`diffeomorph n M k` is {lean}`homeomorph n M`. -/
@[simp]
theorem toHomeomorph_diffeomorph :
    (diffeomorph n M k).toHomeomorph = homeomorph n M :=
  Homeomorph.ext (congrFun coe_diffeomorph)

/-- A map between two manifolds modelled on Euclidean spaces is $`C^k` for their half-space atlases
exactly when it is $`C^k` for their original atlases. -/
theorem contMDiff_homeomorph_comp_comp_homeomorph_symm_iff
    {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
    {f : M → N} :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (m + 1)) k (homeomorph m N ∘ f ∘ (homeomorph n M).symm) ↔
      ContMDiff (𝓡 (n + 1)) (𝓡 (m + 1)) k f := by
  rw [← coe_diffeomorph (n := m) (M := N) (k := k),
    ← coe_diffeomorph_symm (n := n) (M := M) (k := k),
    Diffeomorph.contMDiff_diffeomorph_comp_iff _ le_rfl,
    Diffeomorph.contMDiff_comp_diffeomorph_iff _ le_rfl]

end HalfSpaceModel

end TauCeti
