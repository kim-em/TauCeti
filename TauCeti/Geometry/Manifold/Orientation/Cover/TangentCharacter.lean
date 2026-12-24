/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
public import TauCeti.Geometry.Manifold.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation character of a manifold and orientation-reversing loops

Let $`M` be a $`C^1` manifold modelled on a finite-dimensional real normed space $`E`, with
$`I : \operatorname{ModelWithCorners}(\mathbb{R}, E, H)`. The orientation character of $`M` at
$`x : M` is the orientation character of its tangent bundle: $`w_1`, a group homomorphism from
$`\pi_1(M, x)` to $`\mathbb{Z}^\times`, sending a loop to the sign of the permutation of the two
orientations of $`T_xM` obtained by continuing them around the loop (lifting it to the orientation
double cover). All declarations below are in the
{name (scope := "TauCeti.Geometry.Manifold.Orientation.Cover.Basic")}`TauCeti.Manifold.OrientationCover`
namespace; the main results are:

* {forward (full := TauCeti.Manifold.OrientationCover.orientable_iff_tangentOrientationCharacter_eq_one)}`orientable_iff_tangentOrientationCharacter_eq_one`:
  a connected manifold is orientable ({name}`TauCeti.Orientable` for $`I` and $`M`) exactly when its
  tangent orientation character is trivial.
* {forward (full := TauCeti.Manifold.OrientationCover.not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one)}`not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one`:
  if $`M` is connected, non-orientability is equivalent to the existence of a fundamental group
  element with orientation character $`-1`. This is the loop-existence input to the odd-dimensional
  orientation argument. The invariance of the free-loop orientation character under free homotopy is
  {name}`TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined`.

The orientation character is {name}`TauCeti.VectorBundleOrientationCover.orientationCharacter` for
the tangent bundle of the manifold, whose fibres are {name}`TangentSpace`. The relation with the
sign of the holonomy determinant of a closed geodesic is proved in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.Geodesic.Holonomy`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §3.H (local coefficients
  and the orientation character).
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section


namespace TauCeti.Manifold.OrientationCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The *orientation character of the manifold {lean}`M` at {lean}`x`*: the orientation character of
the tangent bundle. It is a homomorphism from $`\pi_1(M, x)` to $`\mathbb{Z}^\times`. -/
abbrev tangentOrientationCharacter (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (x : M) :
    FundamentalGroup M x →* ℤˣ :=
  TauCeti.VectorBundleOrientationCover.orientationCharacter E
    (fun x : M => TangentSpace I x)
    (Fintype.card_fin (Module.finrank ℝ E)) x

/-- *Orientability is triviality of the orientation character.* A connected manifold is
orientable exactly when its tangent orientation character is trivial. -/
theorem orientable_iff_tangentOrientationCharacter_eq_one [ConnectedSpace M] (x : M) :
    TauCeti.Orientable I M ↔ tangentOrientationCharacter I x = 1 := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  exact (TauCeti.orientable_iff_nonempty_vectorBundleOrientation (I := I) (M := M)).trans
    (TauCeti.VectorBundleOrientation.nonempty_iff_orientationCharacter_eq_one
      (Fintype.card_fin (Module.finrank ℝ E)) x)

/-- *Orientability forces the orientation character to be trivial.* An orientable manifold has
orientation character $`1` on every loop. -/
theorem tangentOrientationCharacter_eq_one_of_orientable (h : TauCeti.Orientable I M)
    (x : M) (g : FundamentalGroup M x) :
    tangentOrientationCharacter I x g = 1 := by
  obtain ⟨o⟩ := (TauCeti.orientable_iff_nonempty_vectorBundleOrientation (I := I) (M := M)).mp h
  exact o.orientationCharacter_eq_one (hι := Fintype.card_fin (Module.finrank ℝ E)) (b := x) g

/-- *A manifold is non-orientable exactly when an orientation-reversing loop exists.* -/
theorem not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one
    [ConnectedSpace M] (x : M) :
    ¬ TauCeti.Orientable I M ↔
      ∃ g : FundamentalGroup M x, tangentOrientationCharacter I x g = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne : tangentOrientationCharacter I x ≠ 1 := by
      intro h1
      exact h ((orientable_iff_tangentOrientationCharacter_eq_one x).mpr h1)
    by_contra hnone
    apply hne
    refine MonoidHom.ext fun g => ?_
    by_contra hg
    exact hnone ⟨g, Int.units_ne_iff_eq_neg.mp hg⟩
  rintro ⟨g, hg⟩ hO
  have h1 := tangentOrientationCharacter_eq_one_of_orientable hO x g
  exact (Int.units_ne_iff_eq_neg.mpr hg) h1

/-! ### Nontriviality of the free homotopy class -/

end TauCeti.Manifold.OrientationCover
