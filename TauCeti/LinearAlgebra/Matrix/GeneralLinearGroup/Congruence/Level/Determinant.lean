/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2K0` and `TauCeti.GL2K1` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
-- `Matrix.GeneralLinearGroup.diagonal` occurs in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of the congruence levels of $`\operatorname{GL}_2`

For a commutative ring $`A` and an ideal $`I`, the diagonal matrix $`\operatorname{diag}(u, 1)` of a
unit $`u` lies in $`K_1(I) \subseteq K_0(I)` and has determinant $`u`, so the determinants of
$`K_0(I)` and $`K_1(I)` fill $`A^x`.

## Main results

* {forward}`TauCeti.GL2K1.diagGL_mem`, {forward}`TauCeti.GL2K0.diagGL_mem`:
  $`\operatorname{diag}(u, 1) \in K_1(I) \subseteq K_0(I)`.
* {forward}`TauCeti.GL2K1.map_det`, {forward}`TauCeti.GL2K0.map_det`: the determinants of $`K_1(I)`
  and $`K_0(I)` are all of $`A^x`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- The matrix $`\operatorname{diag}(u, 1)` lies in $`K_1(I)`. -/
theorem GL2K1.diagGL_mem (u : Aˣ) : GeneralLinearGroup.diagonal ![u, 1] ∈ GL2K1 I := by
  rw [GL2K1.mem_iff]
  simp

/-- The matrix $`\operatorname{diag}(u, 1)` lies in $`K_0(I)`. -/
theorem GL2K0.diagGL_mem (u : Aˣ) : GeneralLinearGroup.diagonal ![u, 1] ∈ GL2K0 I :=
  GL2K1.le_GL2K0 I (GL2K1.diagGL_mem I u)

/-- *The determinants of $`K_1(I)` are all of $`A^x`.* -/
theorem GL2K1.map_det : (GL2K1 I).map GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ ⟨_, GL2K1.diagGL_mem I u, by simp⟩

/-- *The determinants of $`K_0(I)` are all of $`A^x`.* -/
theorem GL2K0.map_det : (GL2K0 I).map GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.mpr ((GL2K1.map_det I).ge.trans (Subgroup.map_mono (GL2K1.le_GL2K0 I)))

end TauCeti
