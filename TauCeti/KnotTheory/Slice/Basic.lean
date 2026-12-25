/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Group.BallSphere
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Neat
public import TauCeti.KnotTheory.SmoothCircle
import Mathlib.Analysis.Complex.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothly and topologically slice knots

A knot $`K \subseteq S^3` is *smoothly slice* if it bounds a smoothly embedded disc in the four-ball
$`D^4`: a disc $`D \subseteq D^4` meeting the boundary sphere exactly along its own boundary circle,
with $`\partial D = K`. This file states sliceness on the geometric presentation of a knot, a smooth
circle embedding $`K : S^1 \to S^n` ({name}`TauCeti.SmoothCircleEmbedding`), for the unit sphere of
an $`(n + 1)`-dimensional real inner product space $`E`, so that $`S^3 \subseteq \mathbb{R}^4` is
the case $`n = 3`.

A *smooth slice disc* for $`K` ({forward_lean}`TauCeti.IsSmoothSliceDisc K Φ`) is a map $`\Phi`
from the closed unit disc of $`\mathbb{C}` to the closed unit ball of $`E` which

* is a smooth embedding in the sense of manifolds with boundary ({name}`Manifold.IsSmoothEmbedding`
  for the half-space models of {name}`TauCeti.instChartedSpaceClosedBall`);
* is properly embedded: the preimage of the manifold boundary of $`D^{n+1}`, the unit sphere, is the
  manifold boundary of $`D^2`, the unit circle; and
* restricts to $`K` on the boundary circle, through the inclusion
  {name}`Set.inclusion` {name}`Metric.sphere_subset_closedBall` of the circle into the disc.

No separate neatness condition is needed. Mathlib's {name}`Manifold.IsImmersion` is a chart normal
form, not an injectivity condition on the differential: around every point there are half-space
charts of the disc and of the ball in which $`\Phi` is the restriction of a linear map
$`u \mapsto \operatorname{equiv}(u, 0)` on the whole chart target
({name}`Manifold.ImmersionAtProp`). The boundary coordinate of the ball therefore pulls back to a
linear functional on the model half-plane, nonnegative on the half-plane and, by
{forward}`TauCeti.IsSmoothSliceDisc.preimage_boundary`, vanishing exactly on its boundary line; so
it is a positive multiple of the boundary coordinate of the disc. Hence a smooth slice disc is neat:
it meets the boundary sphere transversally, as in the usual notion of a properly embedded smooth
slice disc.

$`K` is smoothly slice ({forward_lean}`TauCeti.IsSmoothlySlice K`) when such a disc exists.

A *locally flat slice disc* ({forward_lean}`TauCeti.IsTopologicalSliceDisc K Φ`) asks only for a
locally flat embedding $`\Phi` ({name}`TauCeti.IsLocallyFlat`) which meets the unit sphere exactly
along the unit circle and restricts to $`K` there. Local flatness is taken with tangential model the
half-plane {lean}`EuclideanHalfSpace 2` and complementary model $`\mathbb{R}^{n-1}`: around every
point of the disc a chart of the ball, valued in
$`\operatorname{EuclideanHalfSpace}(2) \times \mathbb{R}^{n-1}`, carries the disc exactly onto
{lean}`EuclideanHalfSpace 2` $`\times \{0\}`, so that at the boundary circle the disc is flat up to
the boundary sphere. $`K` is topologically slice ({forward_lean}`TauCeti.IsTopologicallySlice K`)
when such a disc exists. The two notions are kept separate on purpose: the gap between them is the
content of Freedman's theorem that Alexander-polynomial-one knots are topologically slice, and of
the existence of topologically but not smoothly slice knots. In the forward direction a smooth
slice disc is a locally flat one ({forward}`TauCeti.IsSmoothSliceDisc.isTopologicalSliceDisc`): it
is a neat smooth embedding of manifolds with boundary, hence locally flat with complementary model
$`\mathbb{R}^{n-1}` by
{name}`TauCeti.IsLocallyFlat.of_isSmoothEmbedding_of_preimage_boundary_of_sub_eq`.

The predicate is exercised on the great circles: a great circle
{forward_lean}`TauCeti.SmoothCircleEmbedding.greatCircle ι` bounds the flat disc $`\iota D^2`, the
restriction of the linear isometry $`\iota` to the closed unit balls, which is a smooth embedding of
manifolds with boundary ({name}`LinearIsometry.isSmoothEmbedding_unitClosedBallMap`). In particular
the unknot is smoothly slice.

## Main definitions

* {forward_lean}`TauCeti.IsSmoothSliceDisc K Φ`: $`\Phi` is a smooth slice disc for $`K`.
* {forward_lean}`TauCeti.IsSmoothlySlice K`: $`K` bounds a smooth slice disc.
* {forward_lean}`TauCeti.IsTopologicalSliceDisc K Φ`: $`\Phi` is a locally flat slice disc for $`K`.
* {forward_lean}`TauCeti.IsTopologicallySlice K`: $`K` bounds a locally flat slice disc.

Both kinds of sliceness are invariant under the two canonical reparametrizations of the circle,
rotation and reversal: each reparametrizes the slice disc by the corresponding linear isometry of
the plane, which is a diffeomorphism of the disc
({name}`LinearIsometryEquiv.unitClosedBallDiffeomorph`). In particular sliceness does not depend on
the orientation of the knot. More generally a slice disc can be reparametrized by any diffeomorphism
of the disc preserving its boundary circle ({forward}`TauCeti.IsSmoothSliceDisc.comp_diffeomorph`),
so sliceness is invariant under the corresponding reparametrization of the knot
({forward}`TauCeti.isSmoothlySlice_congr_diffeomorph`); invariance under diffeomorphisms of the
circle given by a lift is derived from this in
{module -checked}`TauCeti.KnotTheory.Slice.Reparametrization`. Dually, both kinds of sliceness are
invariant under linear isometries $`e`, a linear isometric equivalence from $`E` to $`F`, of the
ambient spaces, which carry a slice disc $`\Phi` for $`K` to the slice disc $`e \circ \Phi` for
$`e \circ K`; this is what makes sliceness invariant under taking mirror images.

## Main results

* {forward}`TauCeti.IsSmoothSliceDisc.norm_eq_one_iff`: a slice disc meets the unit sphere exactly
  along the unit circle.
* {forward}`TauCeti.IsSmoothSliceDisc.comp_diffeomorph`,
  {forward}`TauCeti.IsSmoothSliceDisc.comp_unitClosedBallMap`: reparametrizing a slice disc by a
  diffeomorphism of the disc preserving its boundary circle, for instance a linear isometry of the
  plane, gives a slice disc for the correspondingly reparametrized knot.
* {forward}`TauCeti.isSmoothlySlice_congr_diffeomorph`: smooth sliceness is invariant under
  reparametrization by the boundary values of a diffeomorphism of the disc.
* {forward}`TauCeti.isSmoothlySlice_rotate_iff`, {forward}`TauCeti.isSmoothlySlice_reverse_iff`:
  sliceness is invariant under rotation and reversal of the parametrization.
* {forward}`TauCeti.IsSmoothSliceDisc.unitClosedBallMap_comp`,
  {forward}`TauCeti.isSmoothlySlice_congr_linearIsometryEquiv`: sliceness is invariant under linear
  isometries of the ambient spaces.
* {forward}`TauCeti.isSmoothSliceDisc_greatCircle_unitClosedBallMap`: the flat disc $`\iota D^2` is
  a slice disc for the great circle $`\iota S^1`.
* {forward}`TauCeti.isSmoothlySlice_greatCircle`, {forward}`TauCeti.isSmoothlySlice_unknot`: great
  circles, and in particular the unknot, are smoothly slice.
* {forward}`TauCeti.IsSmoothSliceDisc.isTopologicalSliceDisc`,
  {forward}`TauCeti.IsSmoothlySlice.isTopologicallySlice`: smoothly slice knots are topologically
  slice.
* {forward}`TauCeti.IsTopologicalSliceDisc.comp_homeomorph`: reparametrizing a locally flat slice
  disc by a homeomorphism of the disc preserving its boundary circle gives a locally flat slice
  disc.
* {forward}`TauCeti.isTopologicallySlice_congr_homeomorph`: topological sliceness is invariant under
  reparametrization by the boundary values of a homeomorphism of the disc.
* {forward}`TauCeti.isTopologicallySlice_rotate_iff`,
  {forward}`TauCeti.isTopologicallySlice_reverse_iff`: topological sliceness is invariant under
  rotation and reversal of the parametrization.
* {forward}`TauCeti.IsTopologicalSliceDisc.unitClosedBallMap_comp`,
  {forward}`TauCeti.isTopologicallySlice_congr_linearIsometryEquiv`: topological sliceness is
  invariant under linear isometries of the ambient spaces.
* {forward}`TauCeti.isTopologicalSliceDisc_greatCircle_unitClosedBallMap`: the flat disc
  $`\iota D^2` is a locally flat slice disc for the great circle $`\iota S^1`.
* {forward}`TauCeti.isTopologicallySlice_greatCircle`,
  {forward}`TauCeti.isTopologicallySlice_unknot`: great circles, and in particular the unknot, are
  topologically slice.

## References

* W. B. R. Lickorish, _An Introduction to Knot Theory_, Springer GTM 175 (1997), Chapter 8, for
  slice knots.
* C. Livingston, _A survey of classical knot concordance_, in _Handbook of Knot Theory_ (2005),
  Section 2, for smooth versus topological sliceness.
* M. Freedman and F. Quinn, _Topology of 4-Manifolds_, Princeton (1990), Section 11.7, for locally
  flat slice discs.
-/

public section

noncomputable section

open scoped EuclideanSpace

open Manifold Metric Module Set
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fact (finrank ℝ F = n + 1)]

/-- A *smooth slice disc* for a smooth circle embedding $`K : S^1 \to S^n` in the unit sphere of
{lean}`E`: a smooth embedding {lean}`Φ` of the closed unit disc of $`\mathbb{C}` into the closed
unit ball of {lean}`E`, in the sense of manifolds with boundary, which is properly embedded (the
preimage of the boundary sphere is the boundary circle) and restricts to {lean}`K` on the boundary
circle. -/
structure IsSmoothSliceDisc (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1) : Prop where
  /-- The disc is a smooth embedding of manifolds with boundary. -/
  isSmoothEmbedding : IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ (n + 1)) ∞ Φ
  /-- The disc is properly embedded: it meets the boundary sphere exactly along its boundary
  circle. -/
  preimage_boundary : Φ ⁻¹' (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) =
    (𝓡∂ 2).boundary (closedBall (0 : ℂ) 1)
  /-- The disc restricts to {lean}`K` on its boundary circle. -/
  apply_inclusion (z : Circle) : (Φ (Set.inclusion sphere_subset_closedBall z) : E) = K z

/-- A smooth circle embedding $`K : S^1 \to S^n` is *smoothly slice* if it bounds a smooth slice
disc in the closed unit ball $`D^{n+1}`. -/
def IsSmoothlySlice (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  ∃ Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1, IsSmoothSliceDisc K Φ

variable {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- A smoothly slice knot bounds a smooth slice disc. -/
theorem IsSmoothlySlice.elim (h : IsSmoothlySlice K) :
    ∃ Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1, IsSmoothSliceDisc K Φ :=
  h

namespace IsSmoothSliceDisc

variable {Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1}

/-- A knot with a smooth slice disc is smoothly slice. -/
theorem isSmoothlySlice (h : IsSmoothSliceDisc K Φ) : IsSmoothlySlice K :=
  ⟨Φ, h⟩

/-- A smooth slice disc is a smooth map of manifolds with boundary. -/
theorem contMDiff (h : IsSmoothSliceDisc K Φ) : ContMDiff (𝓡∂ 2) (𝓡∂ (n + 1)) ∞ Φ :=
  h.isSmoothEmbedding.contMDiff

/-- A smooth slice disc is a topological embedding. -/
theorem isEmbedding (h : IsSmoothSliceDisc K Φ) : Topology.IsEmbedding Φ :=
  h.isSmoothEmbedding.isEmbedding

/-- A smooth slice disc is injective. -/
theorem injective (h : IsSmoothSliceDisc K Φ) : Function.Injective Φ :=
  h.isEmbedding.injective

/-- A slice disc meets the unit sphere exactly along the unit circle: a point of the disc is sent
to a unit vector exactly when it is a unit vector. -/
theorem norm_eq_one_iff (h : IsSmoothSliceDisc K Φ) (x : closedBall (0 : ℂ) 1) :
    ‖(Φ x : E)‖ = 1 ↔ ‖(x : ℂ)‖ = 1 := by
  have hx := congrArg (x ∈ ·) h.preimage_boundary
  simpa [boundary_closedBall] using hx

/-- The image of the boundary circle under a slice disc for {lean}`K` is the image of {lean}`K`. -/
theorem image_range_inclusion (h : IsSmoothSliceDisc K Φ) :
    (Subtype.val ∘ Φ) '' range (fun z : Circle ↦ Set.inclusion sphere_subset_closedBall z) =
      Subtype.val '' range K := by
  ext y
  simp only [mem_image, mem_range, exists_exists_eq_and, Function.comp_apply, h.apply_inclusion]

/-- Reparametrizing a slice disc for {lean}`K` by a diffeomorphism {lean}`D` of the closed unit disc
gives a slice disc for the reparametrization of {lean}`K` along the circle (a diffeomorphism
preserves the boundary circle automatically): if {lean}`D` is {lean}`σ : Circle → Circle` on the
circle and $`K' = K \circ \sigma`, then $`\Phi \circ D` is a slice disc for {lean}`K'`. -/
theorem comp_diffeomorph (h : IsSmoothSliceDisc K Φ)
    (D : closedBall (0 : ℂ) 1 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ closedBall (0 : ℂ) 1)
    {σ : Circle → Circle}
    (hσ : ∀ z : Circle, D (Set.inclusion sphere_subset_closedBall z) =
      Set.inclusion sphere_subset_closedBall (σ z))
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (hK' : ∀ z, K' z = K (σ z)) :
    IsSmoothSliceDisc K' (Φ ∘ D) where
  isSmoothEmbedding := isSmoothEmbedding_comp_diffeomorph D h.isSmoothEmbedding
  preimage_boundary := by
    rw [preimage_comp, h.preimage_boundary]
    exact D.preimage_boundary (by simp)
  apply_inclusion z := by rw [Function.comp_apply, hσ, h.apply_inclusion, hK']

/-- Reparametrizing a slice disc for {lean}`K` by a linear isometry {lean}`e` of the plane gives a
slice disc for the reparametrization of {lean}`K` along the circle: if {lean}`σ : Circle → Circle`
is {lean}`e` on the circle and $`K' = K \circ \sigma`, then $`\Phi \circ e` is a slice disc for
{lean}`K'`. -/
theorem comp_unitClosedBallMap (h : IsSmoothSliceDisc K Φ) (e : ℂ ≃ₗᵢ[ℝ] ℂ) {σ : Circle → Circle}
    (hσ : ∀ z, (σ z : ℂ) = e z) {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (hK' : ∀ z, K' z = K (σ z)) :
    IsSmoothSliceDisc K' (Φ ∘ e.toLinearIsometry.unitClosedBallMap) := by
  have := h.comp_diffeomorph (e.unitClosedBallDiffeomorph (k := ∞))
    (fun z ↦ Subtype.ext (by simp [hσ])) hK'
  rwa [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph] at this

/-- Transporting a smooth slice disc for {lean}`K` along a linear isometry {lean}`e : E ≃ₗᵢ[ℝ] F` of
the ambient spaces gives a smooth slice disc for the transported knot: if $`K' = e \circ K`, then
$`e \circ \Phi` is a smooth slice disc for {lean}`K'`. -/
theorem unitClosedBallMap_comp (h : IsSmoothSliceDisc K Φ) (e : E ≃ₗᵢ[ℝ] F)
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1)} (hK' : ∀ z, (K' z : F) = e (K z)) :
    IsSmoothSliceDisc K' (e.toLinearIsometry.unitClosedBallMap ∘ Φ) where
  isSmoothEmbedding := by
    have := isSmoothEmbedding_diffeomorph_comp h.isSmoothEmbedding
      (e.unitClosedBallDiffeomorph (k := ∞))
    rwa [LinearIsometryEquiv.coe_unitClosedBallDiffeomorph] at this
  preimage_boundary := by
    ext x
    simpa [boundary_closedBall] using h.norm_eq_one_iff x
  apply_inclusion z := by simp [h.apply_inclusion, hK']

end IsSmoothSliceDisc

/-- *Smooth sliceness is invariant under reparametrization by a disc diffeomorphism.* If a
diffeomorphism {lean}`D` of the closed unit disc is {lean}`σ` on the boundary circle, then
$`K \circ \sigma` is smoothly slice exactly when {lean}`K` is. -/
theorem isSmoothlySlice_congr_diffeomorph {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {σ : Circle → Circle} (D : closedBall (0 : ℂ) 1 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ closedBall (0 : ℂ) 1)
    (hσ : ∀ z : Circle, D (Set.inclusion sphere_subset_closedBall z) =
      Set.inclusion sphere_subset_closedBall (σ z))
    (hK' : ∀ z, K' z = K (σ z)) :
    IsSmoothlySlice K' ↔ IsSmoothlySlice K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, hΦ⟩ := h.elim
    have hD : ∀ x, ‖(D x : ℂ)‖ = 1 ↔ ‖(x : ℂ)‖ = 1 := fun x ↦ by
      simpa [boundary_closedBall] using congrArg (x ∈ ·) (D.preimage_boundary (n := ∞) (by simp)
        (I := 𝓡∂ 2) (I' := 𝓡∂ 2))
    refine (hΦ.comp_diffeomorph D.symm
      (fun z ↦ (D.toEquiv.inclusion_restrictUnitSphere_symm_apply hD z).symm)
      fun z ↦ ?_).isSmoothlySlice
    exact ((hK' _).trans (congrArg K (D.toEquiv.apply_restrictUnitSphere_symm hD hσ z))).symm
  · obtain ⟨Φ, hΦ⟩ := h.elim
    exact (hΦ.comp_diffeomorph D hσ hK').isSmoothlySlice

/-! ### Invariance under rotation and reversal -/

/-- Rotating the parametrization of a smoothly slice knot gives a smoothly slice knot. -/
theorem IsSmoothlySlice.rotate (h : IsSmoothlySlice K) (a : Circle) :
    IsSmoothlySlice (K.rotate a) := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.comp_unitClosedBallMap (rotation a) (σ := (a * ·))
    (fun z ↦ by simp [rotation_apply]) fun z ↦ by simp⟩

/-- Smooth sliceness does not depend on the rotation of the parametrization. -/
@[simp]
theorem isSmoothlySlice_rotate_iff (a : Circle) :
    IsSmoothlySlice (K.rotate a) ↔ IsSmoothlySlice K :=
  ⟨fun h ↦ by simpa using h.rotate a⁻¹, fun h ↦ h.rotate a⟩

/-- Reversing the orientation of a smoothly slice knot gives a smoothly slice knot. -/
theorem IsSmoothlySlice.reverse (h : IsSmoothlySlice K) : IsSmoothlySlice K.reverse := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.comp_unitClosedBallMap Complex.conjLIE (σ := (·⁻¹))
    (fun z ↦ (Circle.coe_inv_eq_conj z).trans (Complex.conjLIE_apply z).symm) fun z ↦ by simp⟩

/-- Smooth sliceness does not depend on the orientation of the knot. -/
@[simp]
theorem isSmoothlySlice_reverse_iff : IsSmoothlySlice K.reverse ↔ IsSmoothlySlice K :=
  ⟨fun h ↦ by simpa using h.reverse, fun h ↦ h.reverse⟩

/-- Transporting a smoothly slice knot along a linear isometry of the ambient spaces gives a
smoothly slice knot. -/
theorem IsSmoothlySlice.of_linearIsometryEquiv (h : IsSmoothlySlice K) (e : E ≃ₗᵢ[ℝ] F)
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1)} (hK' : ∀ z, (K' z : F) = e (K z)) :
    IsSmoothlySlice K' := by
  obtain ⟨Φ, hΦ⟩ := h
  exact (hΦ.unitClosedBallMap_comp e hK').isSmoothlySlice

/-- Smooth sliceness is invariant under linear isometries of the ambient spaces: if
$`K' = e \circ K` for a linear isometry {lean}`e : E ≃ₗᵢ[ℝ] F`, then {lean}`K'` is smoothly slice
exactly when {lean}`K` is. -/
theorem isSmoothlySlice_congr_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1)} (hK' : ∀ z, (K' z : F) = e (K z)) :
    IsSmoothlySlice K' ↔ IsSmoothlySlice K :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e.symm fun z ↦ by simp [hK'],
    fun h ↦ h.of_linearIsometryEquiv e hK'⟩

/-- The flat disc $`\iota D^2` is a smooth slice disc for the great circle $`\iota S^1`. -/
theorem isSmoothSliceDisc_greatCircle_unitClosedBallMap (ι : ℂ →ₗᵢ[ℝ] E) :
    IsSmoothSliceDisc (SmoothCircleEmbedding.greatCircle (n := n) ι) ι.unitClosedBallMap where
  isSmoothEmbedding := ι.isSmoothEmbedding_unitClosedBallMap
  preimage_boundary := by
    ext x
    simp [boundary_closedBall]
  apply_inclusion z := by simp

/-- *Great circles are smoothly slice*: they bound flat discs. -/
theorem isSmoothlySlice_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    IsSmoothlySlice (SmoothCircleEmbedding.greatCircle (n := n) ι) :=
  (isSmoothSliceDisc_greatCircle_unitClosedBallMap ι).isSmoothlySlice

/-- *The unknot is smoothly slice*: it bounds the flat disc of the first coordinate plane. -/
theorem isSmoothlySlice_unknot : IsSmoothlySlice unknot :=
  IsSmoothSliceDisc.isSmoothlySlice (Φ := complexToEuclideanFour.unitClosedBallMap)
    { isSmoothSliceDisc_greatCircle_unitClosedBallMap complexToEuclideanFour with
      apply_inclusion := fun z ↦ by simp }

/-! ### Topological sliceness -/

/-- A *locally flat slice disc* for a smooth circle embedding $`K : S^1 \to S^n` in the unit sphere
of {lean}`E`: a map {lean}`Φ` from the closed unit disc of $`\mathbb{C}` to the closed unit ball of
{lean}`E` which is a locally flat embedding, meets the unit sphere exactly along the unit circle,
and restricts to {lean}`K` on the boundary circle.

Local flatness has tangential model the half-plane {lean}`EuclideanHalfSpace 2` and complementary
model $`\mathbb{R}^{n-1}`: around every point of the disc there is a chart of the ball, valued in
$`\operatorname{EuclideanHalfSpace}(2) \times \mathbb{R}^{n-1}`, carrying the disc exactly onto
{lean}`EuclideanHalfSpace 2` $`\times \{0\}`. -/
structure IsTopologicalSliceDisc (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1) : Prop where
  /-- The disc is a locally flat embedding, flat up to the boundary sphere. -/
  isLocallyFlat : IsLocallyFlat (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin (n - 1))) Φ
  /-- The disc is properly embedded: a point of the disc is sent to a unit vector exactly when it
  is a unit vector. -/
  norm_eq_one_iff (x : closedBall (0 : ℂ) 1) : ‖(Φ x : E)‖ = 1 ↔ ‖(x : ℂ)‖ = 1
  /-- The disc restricts to {lean}`K` on its boundary circle. -/
  apply_inclusion (z : Circle) : (Φ (Set.inclusion sphere_subset_closedBall z) : E) = K z

/-- A smooth circle embedding $`K : S^1 \to S^n` is *topologically slice* if it bounds a locally
flat slice disc in the closed unit ball $`D^{n+1}`. -/
def IsTopologicallySlice (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  ∃ Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1, IsTopologicalSliceDisc K Φ

/-- A topologically slice knot bounds a locally flat slice disc. -/
theorem IsTopologicallySlice.elim (h : IsTopologicallySlice K) :
    ∃ Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1, IsTopologicalSliceDisc K Φ :=
  h

namespace IsTopologicalSliceDisc

variable {Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1}

/-- A knot with a locally flat slice disc is topologically slice. -/
theorem isTopologicallySlice (h : IsTopologicalSliceDisc K Φ) : IsTopologicallySlice K :=
  ⟨Φ, h⟩

/-- A locally flat slice disc is continuous. -/
theorem continuous (h : IsTopologicalSliceDisc K Φ) : Continuous Φ :=
  h.isLocallyFlat.continuous

/-- A locally flat slice disc is a topological embedding. -/
theorem isEmbedding (h : IsTopologicalSliceDisc K Φ) : Topology.IsEmbedding Φ :=
  h.isLocallyFlat.isEmbedding

/-- A locally flat slice disc is injective. -/
theorem injective (h : IsTopologicalSliceDisc K Φ) : Function.Injective Φ :=
  h.isLocallyFlat.injective

/-- A locally flat slice disc is properly embedded: the preimage of the manifold boundary of the
ball, the unit sphere, is the manifold boundary of the disc, the unit circle. -/
theorem preimage_boundary (h : IsTopologicalSliceDisc K Φ) :
    Φ ⁻¹' (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) =
      (𝓡∂ 2).boundary (closedBall (0 : ℂ) 1) := by
  ext x
  simp [boundary_closedBall, h.norm_eq_one_iff]

/-- The image of the boundary circle under a locally flat slice disc for {lean}`K` is the image of
{lean}`K`. -/
theorem image_range_inclusion (h : IsTopologicalSliceDisc K Φ) :
    (Subtype.val ∘ Φ) '' range (fun z : Circle ↦ Set.inclusion sphere_subset_closedBall z) =
      Subtype.val '' range K := by
  ext y
  simp only [mem_image, mem_range, exists_exists_eq_and, Function.comp_apply, h.apply_inclusion]

/-- Reparametrizing a locally flat slice disc for {lean}`K` by a homeomorphism {lean}`D` of the
closed unit disc which preserves the boundary circle gives a locally flat slice disc for the
reparametrization of {lean}`K` along the circle: if {lean}`D` is {lean}`σ : Circle → Circle` on the
circle and $`K' = K \circ \sigma`, then $`\Phi \circ D` is a locally flat slice disc for {lean}`K'`.
-/
theorem comp_homeomorph (h : IsTopologicalSliceDisc K Φ)
    (D : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hD : ∀ x, ‖(D x : ℂ)‖ = 1 ↔ ‖(x : ℂ)‖ = 1) {σ : Circle → Circle}
    (hσ : ∀ z : Circle, D (Set.inclusion sphere_subset_closedBall z) =
      Set.inclusion sphere_subset_closedBall (σ z))
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (hK' : ∀ z, K' z = K (σ z)) :
    IsTopologicalSliceDisc K' (Φ ∘ D) where
  isLocallyFlat := h.isLocallyFlat.comp_homeomorph D
  norm_eq_one_iff x := by rw [Function.comp_apply, h.norm_eq_one_iff, hD]
  apply_inclusion z := by rw [Function.comp_apply, hσ, h.apply_inclusion, hK']

/-- Reparametrizing a locally flat slice disc for {lean}`K` by a linear isometry {lean}`e` of the
plane gives a locally flat slice disc for the reparametrization of {lean}`K` along the circle: if
{lean}`σ : Circle → Circle` is {lean}`e` on the circle and $`K' = K \circ \sigma`, then
$`\Phi \circ e` is a locally flat slice disc for {lean}`K'`. -/
theorem comp_unitClosedBallMap (h : IsTopologicalSliceDisc K Φ) (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    {σ : Circle → Circle} (hσ : ∀ z, (σ z : ℂ) = e z)
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (hK' : ∀ z, K' z = K (σ z)) :
    IsTopologicalSliceDisc K' (Φ ∘ e.toLinearIsometry.unitClosedBallMap) := by
  have := h.comp_homeomorph (e.unitClosedBallDiffeomorph (m := 2) (n := 2) (k := ∞)).toHomeomorph
    (fun x ↦ by simp) (fun z ↦ Subtype.ext (by simp [hσ])) hK'
  rwa [Diffeomorph.coe_toHomeomorph, LinearIsometryEquiv.coe_unitClosedBallDiffeomorph] at this

/-- Transporting a locally flat slice disc for {lean}`K` along a linear isometry
{lean}`e : E ≃ₗᵢ[ℝ] F` of the ambient spaces gives a locally flat slice disc for the transported
knot: if $`K' = e \circ K`, then $`e \circ \Phi` is a locally flat slice disc for {lean}`K'`. -/
theorem unitClosedBallMap_comp (h : IsTopologicalSliceDisc K Φ) (e : E ≃ₗᵢ[ℝ] F)
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1)} (hK' : ∀ z, (K' z : F) = e (K z)) :
    IsTopologicalSliceDisc K' (e.toLinearIsometry.unitClosedBallMap ∘ Φ) where
  isLocallyFlat := by
    have := h.isLocallyFlat.homeomorph_comp
      (e.unitClosedBallDiffeomorph (m := n + 1) (n := n + 1) (k := ∞)).toHomeomorph
    rwa [Diffeomorph.coe_toHomeomorph, LinearIsometryEquiv.coe_unitClosedBallDiffeomorph] at this
  norm_eq_one_iff x := by simp [h.norm_eq_one_iff]
  apply_inclusion z := by simp [h.apply_inclusion, hK']

end IsTopologicalSliceDisc

/-- *Topological sliceness is invariant under reparametrization by a disc homeomorphism.* If a
homeomorphism {lean}`D` of the closed unit disc preserves the boundary circle and is {lean}`σ`
there, then $`K \circ \sigma` is topologically slice exactly when {lean}`K` is. -/
theorem isTopologicallySlice_congr_homeomorph
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {σ : Circle → Circle}
    (D : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hD : ∀ x, ‖(D x : ℂ)‖ = 1 ↔ ‖(x : ℂ)‖ = 1)
    (hσ : ∀ z : Circle, D (Set.inclusion sphere_subset_closedBall z) =
      Set.inclusion sphere_subset_closedBall (σ z))
    (hK' : ∀ z, K' z = K (σ z)) :
    IsTopologicallySlice K' ↔ IsTopologicallySlice K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, hΦ⟩ := h.elim
    refine (hΦ.comp_homeomorph D.symm (D.toEquiv.norm_symm_apply_eq_one_iff hD)
      (fun z ↦ (D.toEquiv.inclusion_restrictUnitSphere_symm_apply hD z).symm)
      fun z ↦ ?_).isTopologicallySlice
    exact ((hK' _).trans (congrArg K (D.toEquiv.apply_restrictUnitSphere_symm hD hσ z))).symm
  · obtain ⟨Φ, hΦ⟩ := h.elim
    exact (hΦ.comp_homeomorph D hD hσ hK').isTopologicallySlice

/-- *A smooth slice disc is a locally flat slice disc.* A smooth slice disc is a neat smooth
embedding of manifolds with boundary, so it is locally flat with tangential model the half-plane
and complementary model $`\mathbb{R}^{n-1}`
({name}`TauCeti.IsLocallyFlat.of_isSmoothEmbedding_of_preimage_boundary_of_sub_eq`). -/
theorem IsSmoothSliceDisc.isTopologicalSliceDisc {Φ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1}
    (h : IsSmoothSliceDisc K Φ) : IsTopologicalSliceDisc K Φ where
  isLocallyFlat := .of_isSmoothEmbedding_of_preimage_boundary_of_sub_eq
    h.isSmoothEmbedding h.preimage_boundary (by omega)
  norm_eq_one_iff := h.norm_eq_one_iff
  apply_inclusion := h.apply_inclusion

/-- *Smoothly slice knots are topologically slice.* -/
theorem IsSmoothlySlice.isTopologicallySlice (h : IsSmoothlySlice K) : IsTopologicallySlice K := by
  obtain ⟨Φ, hΦ⟩ := h
  exact hΦ.isTopologicalSliceDisc.isTopologicallySlice

/-- Rotating the parametrization of a topologically slice knot gives a topologically slice knot. -/
theorem IsTopologicallySlice.rotate (h : IsTopologicallySlice K) (a : Circle) :
    IsTopologicallySlice (K.rotate a) := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.comp_unitClosedBallMap (rotation a) (σ := (a * ·))
    (fun z ↦ by simp [rotation_apply]) fun z ↦ by simp⟩

/-- Topological sliceness does not depend on the rotation of the parametrization. -/
@[simp]
theorem isTopologicallySlice_rotate_iff (a : Circle) :
    IsTopologicallySlice (K.rotate a) ↔ IsTopologicallySlice K :=
  ⟨fun h ↦ by simpa using h.rotate a⁻¹, fun h ↦ h.rotate a⟩

/-- Reversing the orientation of a topologically slice knot gives a topologically slice knot. -/
theorem IsTopologicallySlice.reverse (h : IsTopologicallySlice K) :
    IsTopologicallySlice K.reverse := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.comp_unitClosedBallMap Complex.conjLIE (σ := (·⁻¹))
    (fun z ↦ (Circle.coe_inv_eq_conj z).trans (Complex.conjLIE_apply z).symm) fun z ↦ by simp⟩

/-- Topological sliceness does not depend on the orientation of the knot. -/
@[simp]
theorem isTopologicallySlice_reverse_iff :
    IsTopologicallySlice K.reverse ↔ IsTopologicallySlice K :=
  ⟨fun h ↦ by simpa using h.reverse, fun h ↦ h.reverse⟩

/-- Transporting a topologically slice knot along a linear isometry of the ambient spaces gives a
topologically slice knot. -/
theorem IsTopologicallySlice.of_linearIsometryEquiv (h : IsTopologicallySlice K)
    (e : E ≃ₗᵢ[ℝ] F) {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1)}
    (hK' : ∀ z, (K' z : F) = e (K z)) : IsTopologicallySlice K' := by
  obtain ⟨Φ, hΦ⟩ := h
  exact (hΦ.unitClosedBallMap_comp e hK').isTopologicallySlice

/-- Topological sliceness is invariant under linear isometries of the ambient spaces: if
$`K' = e \circ K` for a linear isometry {lean}`e : E ≃ₗᵢ[ℝ] F`, then {lean}`K'` is topologically
slice exactly when {lean}`K` is. -/
theorem isTopologicallySlice_congr_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    {K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : F) 1)} (hK' : ∀ z, (K' z : F) = e (K z)) :
    IsTopologicallySlice K' ↔ IsTopologicallySlice K :=
  ⟨fun h ↦ h.of_linearIsometryEquiv e.symm fun z ↦ by simp [hK'],
    fun h ↦ h.of_linearIsometryEquiv e hK'⟩

/-- The flat disc $`\iota D^2` is a locally flat slice disc for the great circle $`\iota S^1`. -/
theorem isTopologicalSliceDisc_greatCircle_unitClosedBallMap (ι : ℂ →ₗᵢ[ℝ] E) :
    IsTopologicalSliceDisc (SmoothCircleEmbedding.greatCircle (n := n) ι) ι.unitClosedBallMap :=
  (isSmoothSliceDisc_greatCircle_unitClosedBallMap ι).isTopologicalSliceDisc

/-- *Great circles are topologically slice*: they bound locally flat discs. -/
theorem isTopologicallySlice_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    IsTopologicallySlice (SmoothCircleEmbedding.greatCircle (n := n) ι) :=
  (isSmoothlySlice_greatCircle ι).isTopologicallySlice

/-- *The unknot is topologically slice*: the flat disc bounding it is locally flat. -/
theorem isTopologicallySlice_unknot : IsTopologicallySlice unknot :=
  isSmoothlySlice_unknot.isTopologicallySlice

end TauCeti
