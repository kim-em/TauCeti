/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard orientation of $`\mathbb{R}^p`

The standard orientation of
$`\mathbb{R}^p = \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(p))`
({forward_lean}`TauCeti.Manifold.Orientation.euclideanSpace p`) is the constant orientation in which
the standard basis $`(e_1, \ldots, e_p)` is positive. It is the $`\mathbb{R}^p` analogue of
{name}`TauCeti.Manifold.Orientation.real`.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Manifold.Orientation

/-- The standard orientation of $`\mathbb{R}^p`, the constant orientation in which the standard
basis $`(e_1, \ldots, e_p)` is positive. -/
def euclideanSpace (p : ℕ) :
    Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p)) (Fin p) :=
  model (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.orientation (by simp)

/-- The standard orientation of $`\mathbb{R}^p` is the constant model orientation of the standard
basis. -/
theorem euclideanSpace_eq_model (p : ℕ) :
    euclideanSpace p = model (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.orientation (by simp) :=
  (rfl)

/-- At every point of $`\mathbb{R}^p`, the standard orientation is the orientation of the standard
basis. -/
@[simp]
theorem orientationAt_euclideanSpace (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    orientationAt (euclideanSpace p) x = (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.orientation :=
  orientationAt_model ..

end TauCeti.Manifold.Orientation
