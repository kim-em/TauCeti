/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.Orientation.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting smooth orientations to {name}`TauCeti.BoundarylessModel`

Let $`(M, I)` be a boundaryless $`C^1` manifold modelled on a finite-dimensional real normed space
$`E`. Pulling an orientation $`o` of $`M` back along the inverse of the identity diffeomorphism
{name}`TauCeti.BoundarylessModel.diffeomorph` applied to $`I` and $`1` equips the
vector-space-modelled copy {name}`TauCeti.BoundarylessModel` applied to $`I` and $`M` with an
orientation {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel` of $`o` under which both
directions of {name}`TauCeti.BoundarylessModel.homeomorph` applied to $`I` and $`M` preserve
orientation at every point.

When a change of model vector space $`L`, a continuous $`\mathbb{R}`-linear equivalence from $`E` to
$`F` is also needed, compose first with
{name (scope := "TauCeti.Geometry.Manifold.Orientation.LinearEquiv")}`TauCeti.Manifold.Orientation.transContinuousLinearEquiv`:
{forward}`TauCeti.Manifold.Orientation.toBoundarylessModel` of
{name (scope := "TauCeti.Geometry.Manifold.Orientation.LinearEquiv")}`TauCeti.Manifold.Orientation.transContinuousLinearEquiv`
applied to $`o` and $`L`.

## Main definitions

* {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel`: transport a manifold orientation of a
  boundaryless $`C^1` manifold $`(M, I)` to {name}`TauCeti.BoundarylessModel` applied to $`I` and
  $`M`.

## Main results

* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_homeomorph_symm_toBoundarylessModel`,
  {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_homeomorph_toBoundarylessModel`:
  both directions of {name}`TauCeti.BoundarylessModel.homeomorph` applied to $`I` and $`M` preserve
  orientation between $`o` and {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel` of $`o`.
* {forward}`TauCeti.Manifold.Orientation.eq_toBoundarylessModel_iff`:
  {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel` of $`o` is the unique orientation of
  {name}`TauCeti.BoundarylessModel` applied to $`I` and $`M` from which {name}`Homeomorph.symm` of
  {name}`TauCeti.BoundarylessModel.homeomorph` applied to $`I` and $`M` preserves orientation
  everywhere.
* {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel_neg`,
  {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel_injective`,
  {forward}`TauCeti.Manifold.Orientation.toBoundarylessModel_inj`: compatibility with negation and
  injectivity.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [Fintype ι]

/-- Transport an orientation {lean}`o` of a boundaryless $`C^1` manifold $`(M, I)` to its
vector-space-modelled copy {lean}`BoundarylessModel I M`, by pulling {lean}`o` back along the
inverse of the identity diffeomorphism {lean}`BoundarylessModel.diffeomorph I (M := M) 1`. -/
def toBoundarylessModel (o : Manifold.Orientation I M ι) :
    Manifold.Orientation 𝓘(ℝ, E) (BoundarylessModel I M) ι :=
  o.pullback (BoundarylessModel.diffeomorph I (M := M) 1).symm.contMDiff
    (fun _ ↦ (BoundarylessModel.diffeomorph I (M := M) 1).symm.isInvertible_mfderiv one_ne_zero)
    o.card_eq

/-- Explicit pullback formula for {name}`toBoundarylessModel`. -/
theorem toBoundarylessModel_def (o : Manifold.Orientation I M ι) :
    o.toBoundarylessModel =
      o.pullback (BoundarylessModel.diffeomorph I (M := M) 1).symm.contMDiff
        (fun _ ↦ (BoundarylessModel.diffeomorph I (M := M) 1).symm.isInvertible_mfderiv one_ne_zero)
        o.card_eq :=
  (rfl)

/-- Reversing the orientation commutes with transporting to {lean}`BoundarylessModel I M`. -/
@[simp]
theorem toBoundarylessModel_neg (o : Manifold.Orientation I M ι) :
    (-o).toBoundarylessModel = -o.toBoundarylessModel :=
  pullback_neg o _ _ _

/-- The inverse identity diffeomorphism from {lean}`BoundarylessModel I M` to {lean}`M` preserves
orientation from {lean}`o.toBoundarylessModel` to {lean}`o` at every point. -/
theorem isOrientationPreservingAt_diffeomorph_symm_toBoundarylessModel
    (o : Manifold.Orientation I M ι) (x : BoundarylessModel I M) :
    IsOrientationPreservingAt o.toBoundarylessModel o
      (BoundarylessModel.diffeomorph I (M := M) 1).symm x :=
  isOrientationPreservingAt_pullback o _ _ _ x

/-- The inverse identity homeomorphism {lean}`(BoundarylessModel.homeomorph I M).symm` preserves
orientation from {lean}`o.toBoundarylessModel` to {lean}`o` at every point. -/
@[simp]
theorem isOrientationPreservingAt_homeomorph_symm_toBoundarylessModel
    (o : Manifold.Orientation I M ι) (x : BoundarylessModel I M) :
    IsOrientationPreservingAt o.toBoundarylessModel o
      (BoundarylessModel.homeomorph I M).symm x := by
  simpa only [BoundarylessModel.coe_diffeomorph_symm] using
    o.isOrientationPreservingAt_diffeomorph_symm_toBoundarylessModel x

/-- The identity homeomorphism {lean}`BoundarylessModel.homeomorph I M` preserves orientation from
{lean}`o` to {lean}`o.toBoundarylessModel` at every point. -/
@[simp]
theorem isOrientationPreservingAt_homeomorph_toBoundarylessModel
    (o : Manifold.Orientation I M ι) (x : M) :
    IsOrientationPreservingAt o o.toBoundarylessModel (BoundarylessModel.homeomorph I M) x := by
  let Φ := BoundarylessModel.diffeomorph I (M := M) 1
  have hsymm : Φ.symm.symm = Φ := rfl
  simpa only [hsymm, Φ, BoundarylessModel.coe_diffeomorph] using
    (o.isOrientationPreservingAt_diffeomorph_symm_toBoundarylessModel
      (Φ.symm.symm x)).diffeomorph_symm one_ne_zero

/-- {lean}`o.toBoundarylessModel` is the unique orientation of {lean}`BoundarylessModel I M` from
which {lean}`(BoundarylessModel.homeomorph I M).symm` preserves orientation at every point. -/
theorem eq_toBoundarylessModel_iff (o : Manifold.Orientation I M ι)
    {o' : Manifold.Orientation 𝓘(ℝ, E) (BoundarylessModel I M) ι} :
    o' = o.toBoundarylessModel ↔
      ∀ x, IsOrientationPreservingAt o' o (BoundarylessModel.homeomorph I M).symm x := by
  simpa only [toBoundarylessModel_def, BoundarylessModel.coe_diffeomorph_symm] using
    eq_pullback_iff o (BoundarylessModel.diffeomorph I (M := M) 1).symm.contMDiff
      (fun _ ↦ (BoundarylessModel.diffeomorph I (M := M) 1).symm.isInvertible_mfderiv one_ne_zero)
      o.card_eq (o := o')

/-- Transporting orientations to {lean}`BoundarylessModel I M` is injective. -/
theorem toBoundarylessModel_injective :
    Function.Injective (toBoundarylessModel (I := I) (M := M) (ι := ι)) := by
  intro o₁ o₂ h
  ext x
  have h₁ := o₁.isOrientationPreservingAt_homeomorph_symm_toBoundarylessModel
    (BoundarylessModel.homeomorph I M x)
  have h₂ := o₂.isOrientationPreservingAt_homeomorph_symm_toBoundarylessModel
    (BoundarylessModel.homeomorph I M x)
  rw [← h] at h₂
  exact Homeomorph.symm_apply_apply (BoundarylessModel.homeomorph I M) x ▸ h₁.orientationAt_eq h₂

@[simp]
theorem toBoundarylessModel_inj {o₁ o₂ : Manifold.Orientation I M ι} :
    o₁.toBoundarylessModel = o₂.toBoundarylessModel ↔ o₁ = o₂ :=
  toBoundarylessModel_injective.eq_iff

end TauCeti.Manifold.Orientation
