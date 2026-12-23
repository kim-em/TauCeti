/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.TautologicalPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The tautological point is the generic point, pushed along the pullback

The tautological point of an isogeny $`\varphi : W_1 \longrightarrow W_2` is the point of $`W_2`
over $`F(W_1)` whose coordinates are the pullbacks of the two coordinate functions of $`W_2`. Those
pullbacks are the images of the generic coordinates of $`W_2` under the function-field map
$`\varphi^*`, so the tautological point is nothing but the generic point of $`W_2` transported along
$`\varphi^*` by Mathlib's {name}`WeierstrassCurve.Affine.Point.map`.

The transport is an {name}`AddMonoidHom` and is functorial, so the tautological point of a composite
$`\psi \circ \varphi` is the tautological point of $`\psi` transported along $`\varphi^*`. This
expresses a composite of pullbacks as a statement in the group $`W_3 / F(W_1)`, which is how
$`[m] \circ [n] = [m n]` is proved in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp`.

## Main results

* {forward}`TauCeti.Isogeny.tautologicalPoint_eq_map_genericPoint`: the tautological point of
  $`\varphi` is the generic point of $`W_2` transported along $`\varphi^*`.
* {forward}`TauCeti.Isogeny.tautologicalPoint_comp`: the tautological point of a composite
  $`\psi \circ \varphi` is the tautological point of $`\psi` transported along $`\varphi^*`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.
-/

public section

open Polynomial

open WeierstrassCurve.Affine

open scoped Polynomial.Bivariate

namespace TauCeti

open _root_.WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

namespace Isogeny

variable [W₂.IsElliptic]

/-- *The tautological point is the generic point transported along the pullback.* -/
@[simp]
theorem tautologicalPoint_eq_map_genericPoint (φ : Isogeny W₁ W₂) :
    φ.pullback.tautologicalPoint = Point.map φ.fieldPullback (genericPoint W₂) := by
  refine Point.eq_of_coords (CoordinatePullback.tautologicalPoint_ne_zero _) ?_ ?_ ?_
  · rw [genericPoint_eq_some, Point.map_some]
    exact Point.some_ne_zero _
  · rw [CoordinatePullback.xCoord_tautologicalPoint, Point.xCoord_map, xCoord_genericPoint,
      genericX_def, φ.fieldPullback_algebraMap, AdjoinRoot.mk_C]
  · rw [CoordinatePullback.yCoord_tautologicalPoint, Point.yCoord_map, yCoord_genericPoint,
      genericY_def, φ.fieldPullback_algebraMap, AdjoinRoot.mk_X]

variable [W₃.IsElliptic]

omit [W₂.IsElliptic] in
/-- *The tautological point of a composite* is the tautological point of the outer isogeny
transported along the function-field pullback of the inner isogeny. -/
-- Not `@[simp]`: `Isogeny.comp_pullback` is itself `@[simp]`, so it rewrites this left-hand side
-- to `(φ.fieldPullback.comp ψ.pullback).tautologicalPoint` before this rule could fire, and
-- `simpNF` rejects the pair.
theorem tautologicalPoint_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).pullback.tautologicalPoint =
      Point.map φ.fieldPullback ψ.pullback.tautologicalPoint := by
  rw [comp_pullback, CoordinatePullback.tautologicalPoint_comp]

end Isogeny

end TauCeti

end
