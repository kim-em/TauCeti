/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle at a point between the geodesics towards two other points

{forward_lean}`UpperHalfPlane.interiorAngle A B C` is the angle at $`A` between the geodesics from
$`A` to $`B` and from $`A` to $`C`: the angle
{forward_lean (ns := TauCeti.UpperHalfPlane)}`geodesicAngle` between the geodesic lines
{forward_lean (ns := TauCeti.UpperHalfPlane)}`geodesicBetween A B` and
{forward_lean (ns := TauCeti.UpperHalfPlane)}`geodesicBetween A C`. It is symmetric in $`B` and $`C`
({forward}`UpperHalfPlane.interiorAngle_comm`), lies in $`[0, \pi]`
({forward}`UpperHalfPlane.interiorAngle_nonneg`, {forward}`UpperHalfPlane.interiorAngle_le_pi`), and
is invariant under $`\operatorname{PSL}(2, \mathbb{R})` when $`A \ne B` and $`A \ne C`
({forward (full := TauCeti.UpperHalfPlane.interiorAngle_smul)}`interiorAngle_smul`). It is the
interior angle of hyperbolic triangles and polygons.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

/-- The interior angle at {lean}`A` between the directions to {lean}`B` and to {lean}`C`: the angle
between the geodesics from {lean}`A` to {lean}`B` and from {lean}`A` to {lean}`C`. -/
def interiorAngle (A B C : ℍ) : ℝ :=
  geodesicAngle (geodesicBetween A B) (geodesicBetween A C)

-- The body of `interiorAngle` is not `@[expose]`d, so downstream modules rewrite with this.
/-- {name}`interiorAngle` is the angle between the geodesics from {lean}`A` to {lean}`B` and from
{lean}`A` to {lean}`C`. -/
theorem interiorAngle_def (A B C : ℍ) :
    interiorAngle A B C = geodesicAngle (geodesicBetween A B) (geodesicBetween A C) := by rfl

/-- The interior angle at {lean}`A` does not depend on the order of the other two vertices. -/
theorem interiorAngle_comm (A B C : ℍ) : interiorAngle A C B = interiorAngle A B C :=
  geodesicAngle_comm _ _

/-- Interior angles are nonnegative. -/
theorem interiorAngle_nonneg (A B C : ℍ) : 0 ≤ interiorAngle A B C :=
  geodesicAngle_nonneg _ _

/-- Interior angles are at most $`\pi`. -/
theorem interiorAngle_le_pi (A B C : ℍ) : interiorAngle A B C ≤ π :=
  geodesicAngle_le_pi _ _

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- Interior angles at {lean}`A` are invariant under the action, for $`A \ne B` and $`A \ne C`. -/
theorem interiorAngle_smul (h : PSL(2, ℝ)) {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C) :
    interiorAngle (h • A) (h • B) (h • C) = interiorAngle A B C := by
  rw [interiorAngle_def, interiorAngle_def, geodesicBetween_smul h hAB, geodesicBetween_smul h hAC,
    geodesicAngle_mul _ _ _ (by rw [geodesicLine_geodesicBetween_zero,
      geodesicLine_geodesicBetween_zero])]

end TauCeti.UpperHalfPlane
