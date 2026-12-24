/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.Geometry.Manifold.Orientation.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation of the flat torus

The translations of $`\mathbb{R}^n` by the integer lattice have derivative the identity
({name}`TauCeti.FlatTorus.mfderiv_vadd`), so they preserve the standard orientation of
$`\mathbb{R}^n`, in which the standard basis is positive. It therefore descends to the flat torus
$`\mathbb{R}^n / \mathbb{Z}^n` ({forward_lean}`TauCeti.FlatTorus.orientation n`, an instance of
{name}`TauCeti.Manifold.Orientation.addQuotient`), and the projection
$`\pi : \mathbb{R}^n \to \mathbb{R}^n / \mathbb{Z}^n` preserves orientation
({forward}`TauCeti.FlatTorus.isOrientationPreservingAt_mk`). Its tangent spaces are $`\mathbb{R}^n`,
on which it is the orientation of the standard basis at every point
({forward}`TauCeti.FlatTorus.orientationAt_orientation`). With the flat metric this makes the flat
torus a compact oriented Riemannian manifold, on which Hodge theory applies.

## Main definitions

* {forward_lean}`TauCeti.FlatTorus.orientation n`: the standard orientation of the flat torus.

## Main results

* {forward}`TauCeti.FlatTorus.isOrientationPreservingAt_mk`: the projection preserves orientation.
* {forward}`TauCeti.FlatTorus.orientationAt_orientation`: the standard basis is positive at every
  point.
-/

public section

noncomputable section

open TauCeti.Manifold.Orientation
open scoped Manifold

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

variable {n : ℕ}

/-- A translation of $`\mathbb{R}^n` by a vector of the integer lattice preserves the standard
orientation. -/
theorem isOrientationPreservingAt_vadd (l : lattice n) (x : ℝ^n) :
    IsOrientationPreservingAt (euclideanSpace n) (euclideanSpace n) (l +ᵥ · : (ℝ^n) → ℝ^n) x := by
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ x (ContinuousLinearEquiv.refl ℝ (ℝ^n))
    (mfderiv_vadd l x).symm).mpr ?_
  rw [orientationAt_euclideanSpace, orientationAt_euclideanSpace]
  exact DFunLike.congr_fun (_root_.Orientation.map_refl (Fin n)) _

/-- The standard orientation of the flat torus $`\mathbb{R}^n / \mathbb{Z}^n`, descended from the
orientation of $`\mathbb{R}^n` in which the standard basis is positive. -/
def orientation (n : ℕ) : Manifold.Orientation 𝓘(ℝ, ℝ^n) (FlatTorus n) (Fin n) :=
  (euclideanSpace n).addQuotient isOrientationPreservingAt_vadd

/-- The projection $`\pi : \mathbb{R}^n \to \mathbb{R}^n / \mathbb{Z}^n` preserves orientation, from
the standard orientation of $`\mathbb{R}^n` to that of the flat torus. -/
theorem isOrientationPreservingAt_mk (x : ℝ^n) :
    IsOrientationPreservingAt (euclideanSpace n) (orientation n) mk x := by
  rw [show (mk : (ℝ^n) → FlatTorus n) = _ from funext mk_def]
  exact isOrientationPreservingAt_addQuotientMk _ _ x

/-- At every point of the flat torus, whose tangent spaces are $`\mathbb{R}^n`, the standard
orientation is the orientation of the standard basis. -/
@[simp]
theorem orientationAt_orientation (x : FlatTorus n) :
    (orientation n).orientationAt x = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  -- The derivative of the projection is the identity of `ℝⁿ`.
  rw [← (isOrientationPreservingAt_iff_of_coe_eq _ _ _ y (ContinuousLinearEquiv.refl ℝ (ℝ^n))
    (mfderiv_mk y).symm).mp (isOrientationPreservingAt_mk y), orientationAt_euclideanSpace]
  exact DFunLike.congr_fun (_root_.Orientation.map_refl (Fin n)) _

end FlatTorus

end TauCeti
