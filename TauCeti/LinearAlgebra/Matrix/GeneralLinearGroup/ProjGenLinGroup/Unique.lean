/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective general linear group in rank one

For a singleton index type $`n` ({forward_lean}`[Unique n]`) every invertible matrix is scalar
({name}`Matrix.GeneralLinearGroup.eq_scalar_det`), so $`\operatorname{PGL}(n, R)` is trivial.

## Main results

* {forward}`Matrix.ProjGenLinGroup.instSubsingletonOfUnique`: $`\operatorname{PGL}(n, R)` is a
  subsingleton for {forward_lean}`[Unique n]`.
-/

public section

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [Unique n] [CommRing R]

/-- In rank one the projective general linear group is trivial. -/
instance instSubsingletonOfUnique : Subsingleton PGL(n, R) :=
  ⟨fun x y => by
    induction x using induction_on with | mk A =>
    induction y using induction_on with | mk B =>
    rw [GeneralLinearGroup.eq_scalar_det A, GeneralLinearGroup.eq_scalar_det B, mk_scalar,
      mk_scalar]⟩

end Matrix.ProjGenLinGroup
