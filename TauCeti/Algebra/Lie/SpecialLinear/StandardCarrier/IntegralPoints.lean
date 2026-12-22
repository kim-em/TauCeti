/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Generation
import Mathlib.Topology.Algebra.Group.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral points of the type A full-weight carrier

This file identifies the integral matrix points of the full-weight type $`A_r` carrier with the
image of $`\operatorname{SL}_{r+1}(\mathbb{Z})`. It applies the ring-general carrier generation
theorem to the existing generation of the integral special linear group by transvections.

## Main results

* {forward}`TauCeti.SlStd.points_int_eq_range_toGL`: the integral carrier points are exactly the
  image of $`\operatorname{SL}_{r+1}(\mathbb{Z})` in $`\operatorname{GL}_{r+1}(\mathbb{Z})`.
* {forward}`TauCeti.SlStd.mem_points_int_iff_det_eq_one`: integral carrier-point membership is
  equivalent to having determinant one.
-/

public section

namespace TauCeti.SlStd

variable (r : ℕ)

/-- Over the integers, the matrix points of the full-weight type $`A_r` carrier are exactly the
range of the canonical inclusion of $`\operatorname{SL}_{r+1}` into $`\operatorname{GL}_{r+1}`. -/
theorem points_int_eq_range_toGL :
    points r ℤ =
      (Matrix.SpecialLinearGroup.toGL (n := Fin (r + 1)) (R := ℤ)).range :=
  points_eq_range_toGL_of_transvection_generation r
    Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top

/-- Over the integers, a general linear matrix is a point of the full-weight type $`A_r` carrier
if and only if its determinant is one. -/
theorem mem_points_int_iff_det_eq_one (g : Matrix.GeneralLinearGroup (Fin (r + 1)) ℤ) :
    g ∈ points r ℤ ↔ Matrix.GeneralLinearGroup.det g = 1 := by
  rw [points_int_eq_range_toGL r]
  have h := SetLike.ext_iff.mp
    (Matrix.SpecialLinearGroup.range_toGL_eq_ker_det (n := Fin (r + 1)) (R := ℤ)) g
  simpa only [MonoidHom.mem_ker] using h

end TauCeti.SlStd
