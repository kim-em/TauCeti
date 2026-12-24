/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing orientations along local diffeomorphisms

Let $`f : M \to X` and $`g : N \to X` be injective $`C^n` local diffeomorphisms, $`n \ne 0`, whose
ranges cover $`X`, and let $`o_1` and $`o_2` be orientations of $`M` and $`N`. If, at every pair of
points $`x : M` and $`y : N` with $`f(x) = g(y)`, the derivatives of $`f` and $`g` carry the tangent
orientations of $`o_1` and $`o_2` to the same orientation of the tangent space of $`X`, then $`X`
carries an orientation such that $`f` and $`g` preserve orientation everywhere, from $`o_1` and
$`o_2` to it ({forward}`TauCeti.Manifold.Orientation.glue`).

Its tangent orientation at a point of $`X` is carried from $`o_1` or $`o_2` through a preimage under
$`f` or $`g`; the hypothesis makes this independent of the preimage, and the tangent orientations
are locally constant because near the image of a point they are carried from an orientation by a
local diffeomorphism ({name}`IsLocalDiffeomorphAt.eventually_mapOrientation_eq`).

The piece $`M` is modelled on the same space as $`X`, while $`N` may be modelled on another space of
the same dimension. For instance, the cylinder $`\partial M \times (-1, 1)` around the seam of a
manifold glued along its boundary is modelled on a product.

This is how manifolds glued from two oriented pieces, such as connected sums and composites of
cobordisms, are oriented.

## Main definitions

* {forward}`TauCeti.Manifold.Orientation.glue`: the orientation glued from orientations of the two
  pieces.

## Main results

* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glue_left`,
  {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glue_right`: the two local
  diffeomorphisms preserve orientation from $`o_1` and $`o_2` to the glued orientation.
* {forward}`TauCeti.Manifold.Orientation.eq_glue_iff`: this property characterizes the glued
  orientation.
* {forward}`TauCeti.Manifold.Orientation.map_orientationAt_eq_of_comp_eventuallyEq`: the hypothesis
  of {forward (full := TauCeti.Manifold.Orientation.glue)}`glue` at a point of the overlap, when
  both pieces are read off a common oriented source by orientation-preserving maps.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in Mathematics
  218, Springer (2013), Chapter 15 (orientations, and their pullbacks along local
  diffeomorphisms).
-/

public section

noncomputable section

open Set Function Filter Module
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {ι : Type*} [Fintype ι] {f : M → X} {g : N → X}
  (hf : IsLocalDiffeomorph I I n f) (hg : IsLocalDiffeomorph I' I n g)
  (hf' : Injective f) (hg' : Injective g) (hfg : range f ∪ range g = univ)
  (o₁ : Orientation I M ι) (o₂ : Orientation I' N ι)

/-- The tangent orientation of {lean}`X` at {lean}`h y`, carried from {lean}`o` by the derivative of
{lean}`h` at {lean}`y`. -/
private def carry {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    {h : Y → X} (hh : IsLocalDiffeomorph IY I n h) (o : Orientation IY Y ι) (y : Y) :
    _root_.Orientation ℝ (TangentSpace I (h y)) ι :=
  _root_.Orientation.map ι ((hh y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
    (o.orientationAt y)

omit [FiniteDimensional ℝ E] [IsManifold I 1 X] in
/-- An injective local diffeomorphism carries an orientation to the same tangent orientation at
two points with the same image. -/
private theorem carry_eq_of_eq {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [FiniteDimensional ℝ EY] [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y] {h : Y → X}
    (hh : IsLocalDiffeomorph IY I n h) (hh' : Injective h) (o : Orientation IY Y ι) {y y' : Y}
    (hy : h y = h y') : carry hh o y = carry hh o y' := by
  obtain rfl := hh' hy
  rfl

open Classical in
/-- The tangent orientation of {lean}`X` at {lean}`p`, carried from {lean}`o₁` through a preimage
under {lean}`f` if there is one, and from {lean}`o₂` through a preimage under {lean}`g` otherwise.
-/
private def glueAt (p : X) : _root_.Orientation ℝ (TangentSpace I p) ι :=
  if hp : p ∈ range f then carry hf o₁ hp.choose
  else if hq : p ∈ range g then carry hg o₂ hq.choose
  -- The ranges of `f` and `g` cover `X`, so this case does not occur.
  else ((finBasisOfFinrankEq ℝ E o₁.card_eq.symm).reindex (Fintype.equivFin ι).symm).orientation

variable {o₁ o₂}
  (h : ∀ x y, f x = g y →
    _root_.Orientation.map ι ((hf x).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (o₁.orientationAt x) =
      _root_.Orientation.map ι ((hg y).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (o₂.orientationAt y))

omit [IsManifold I 1 X] in
include hf' in
private theorem glueAt_left (x : M) : glueAt hf hg o₁ o₂ (f x) = carry hf o₁ x := by
  have hp : f x ∈ range f := mem_range_self x
  simp only [glueAt, hp, ↓reduceDIte]
  exact carry_eq_of_eq hf hf' o₁ hp.choose_spec

omit [IsManifold I 1 X] in
include hg' h in
private theorem glueAt_right (y : N) : glueAt hf hg o₁ o₂ (g y) = carry hg o₂ y := by
  have hq : g y ∈ range g := mem_range_self y
  by_cases hp : g y ∈ range f
  · simp only [glueAt, hp, ↓reduceDIte]
    exact h _ y hp.choose_spec
  · simp only [glueAt, hp, hq, ↓reduceDIte]
    exact carry_eq_of_eq hg hg' o₂ hq.choose_spec

open Classical in
/-- *Gluing orientations.* Let $`f : M \to X` and $`g : N \to X` be injective $`C^n` local
diffeomorphisms, $`n \ne 0`, whose ranges cover {lean}`X`, and let {lean}`o₁` and {lean}`o₂` orient
{lean}`M` and {lean}`N`. If at any $`x` and $`y` with $`f(x) = g(y)` the derivatives of {lean}`f`
and {lean}`g` carry the tangent orientations of {lean}`o₁` and {lean}`o₂` to the same orientation,
then {lean}`X` carries the orientation whose tangent orientation is carried from {lean}`o₁` along
{lean}`f` and from {lean}`o₂` along {lean}`g`
({forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glue_left`,
{forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_glue_right`). -/
def glue : Orientation I X ι :=
  -- The model orientation only selects a representative lift, which the quotient forgets.
  ofVectorBundleOrientation
    (((finBasisOfFinrankEq ℝ E o₁.card_eq.symm).reindex (Fintype.equivFin ι).symm).orientation)
    o₁.card_eq
    ⟨glueAt hf hg o₁ o₂, fun b ↦ by
      -- Near the image of a point of `M` or `N`, the tangent orientations are carried from `o₁`
      -- or `o₂` by a local diffeomorphism, so they are locally constant.
      obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hfg.symm ▸ mem_univ b
      · exact (hf x).eventually_mapOrientation_eq o₁ (glueAt hf hg o₁ o₂)
          (.of_forall fun x' ↦ ⟨(hf x').mfderivToContinuousLinearEquiv (NeZero.ne n), rfl,
            (glueAt_left hf hg hf' x').symm⟩)
      · exact (hg y).eventually_mapOrientation_eq o₂ (glueAt hf hg o₁ o₂)
          (.of_forall fun y' ↦ ⟨(hg y').mfderivToContinuousLinearEquiv (NeZero.ne n), rfl,
            (glueAt_right hf hg hg' h y').symm⟩)⟩

/-- {lean}`f` preserves orientation from {lean}`o₁` to the glued orientation. -/
theorem isOrientationPreservingAt_glue_left (x : M) :
    IsOrientationPreservingAt o₁ (glue hf hg hf' hg' hfg h) f x := by
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ x
    ((hf x).mfderivToContinuousLinearEquiv (NeZero.ne n)) rfl).2 ?_
  rw [glue, orientationAt_ofVectorBundleOrientation]
  exact (glueAt_left hf hg hf' x).symm

/-- {lean}`g` preserves orientation from {lean}`o₂` to the glued orientation. -/
theorem isOrientationPreservingAt_glue_right (y : N) :
    IsOrientationPreservingAt o₂ (glue hf hg hf' hg' hfg h) g y := by
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ y
    ((hg y).mfderivToContinuousLinearEquiv (NeZero.ne n)) rfl).2 ?_
  rw [glue, orientationAt_ofVectorBundleOrientation]
  exact (glueAt_right hf hg hg' h y).symm

/-- *The glued orientation is characterized by the pieces.* An orientation of {lean}`X` is the glued
orientation exactly when {lean}`f` and {lean}`g` preserve orientation from {lean}`o₁` and {lean}`o₂`
to it. -/
theorem eq_glue_iff {o : Orientation I X ι} :
    o = glue hf hg hf' hg' hfg h ↔
      (∀ x, IsOrientationPreservingAt o₁ o f x) ∧ ∀ y, IsOrientationPreservingAt o₂ o g y := by
  refine ⟨?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isOrientationPreservingAt_glue_left hf hg hf' hg' hfg h,
      isOrientationPreservingAt_glue_right hf hg hf' hg' hfg h⟩
  ext p
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hfg.symm ▸ mem_univ p
  · exact (hl x).orientationAt_eq (isOrientationPreservingAt_glue_left hf hg hf' hg' hfg h x)
  · exact (hr y).orientationAt_eq (isOrientationPreservingAt_glue_right hf hg hf' hg' hfg h y)

omit [IsManifold I 1 X] in
/-- *Agreement through a common source.* Let $`\rho_1 : P \to M` and $`\rho_2 : P \to N` preserve
orientation at {lean}`w` from an orientation {lean}`oP` of {lean}`P` to {lean}`o₁` and {lean}`o₂`;
{lean}`P` may have its own model. If $`f \circ \rho_1 = g \circ \rho_2` near {lean}`w`, then the
derivatives of {lean}`f` and {lean}`g` carry {lean}`o₁` and {lean}`o₂` to the same tangent
orientation at {lean}`f (ρ₁ w) = g (ρ₂ w)`. This is how the hypothesis of
{name}`TauCeti.Manifold.Orientation.glue` is checked on an overlap read off a common source. -/
theorem map_orientationAt_eq_of_comp_eventuallyEq {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    [IsManifold I'' 1 P] {oP : Orientation I'' P ι}
    {ρ₁ : P → M} {ρ₂ : P → N} {w : P} (hρ₁ : IsOrientationPreservingAt oP o₁ ρ₁ w)
    (hρ₂ : IsOrientationPreservingAt oP o₂ ρ₂ w) (hρ : f ∘ ρ₁ =ᶠ[𝓝 w] g ∘ ρ₂) :
    _root_.Orientation.map ι
        ((hf (ρ₁ w)).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (o₁.orientationAt (ρ₁ w)) =
      _root_.Orientation.map ι
        ((hg (ρ₂ w)).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv
        (o₂.orientationAt (ρ₂ w)) := by
  obtain ⟨A, hA, hAo⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 hρ₁
  obtain ⟨B, hB, hBo⟩ := (isOrientationPreservingAt_iff _ _ _ _).1 hρ₂
  -- The two composites of derivatives are derivatives of the same map out of `P`.
  have hL : A.toLinearEquiv.trans
        ((hf (ρ₁ w)).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv =
      B.toLinearEquiv.trans
        ((hg (ρ₂ w)).mfderivToContinuousLinearEquiv (NeZero.ne n)).toLinearEquiv := by
    have h₁ := mfderiv_comp w ((hf (ρ₁ w)).mdifferentiableAt (NeZero.ne n))
      (mdifferentiableAt_of_isInvertible_mfderiv hρ₁.isInvertible_mfderiv)
    have h₂ := mfderiv_comp w ((hg (ρ₂ w)).mdifferentiableAt (NeZero.ne n))
      (mdifferentiableAt_of_isInvertible_mfderiv hρ₂.isInvertible_mfderiv)
    rw [hρ.mfderiv_eq, h₂, ← hA, ← hB] at h₁
    ext v
    exact (congrArg (fun L ↦ L v) h₁).symm
  rw [← hAo, ← hBo, ← _root_.Orientation.map_trans, ← _root_.Orientation.map_trans]
  exact congrArg (fun L ↦ _root_.Orientation.map ι L (oP.orientationAt w)) hL

end TauCeti.Manifold.Orientation
