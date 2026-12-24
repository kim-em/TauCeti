/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Orientation
import TauCeti.Geometry.Symplectic.Complex.TwoDim
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex orientations of planes read in $`\mathbb{C}`

Let $`V` be a real plane with an almost complex structure $`J`, and
$`L \colon V \xrightarrow{\sim} \mathbb{C}` a real-linear isomorphism. The complex orientation of
$`J` ({name}`TauCeti.AlmostComplexStructure.orientation`) is the orientation of every basis
$`(v, J(v))`, $`v \ne 0`. So $`L` carries it to the standard orientation of $`\mathbb{C}` exactly
when $`(L(v), L(J(v)))` is a positive basis of $`\mathbb{C}`, that is, when the area
$`\operatorname{Im}(\operatorname{conj}(L(v)) \cdot L(J(v)))` is positive
({forward}`TauCeti.AlmostComplexStructure.map_orientation_eq_complex_orientation_iff`). In
particular the sign of this area does not depend on $`v`.

This is how a real-valued criterion of the form
$`\operatorname{Im}(\operatorname{conj}(L(n)) \cdot L(J(n))) > 0`, for the derivative $`L` of a
complex-valued normal coordinate, is read off from orientations: for a coordinate of the normal
plane of a pseudoholomorphic curve, it says that the coordinate carries the complex orientation of
the normal plane to that of $`\mathbb{C}`.
-/

public section

open Module ComplexConjugate

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- *The complex orientation of a plane, read in $`\mathbb{C}`.* A real-linear isomorphism {lean}`L`
from a plane with an almost complex structure {lean}`J` to $`\mathbb{C}` carries the complex
orientation of {lean}`J` to the standard orientation of $`\mathbb{C}` exactly when
$`\operatorname{Im}(\operatorname{conj}(L(v)) \cdot L(J(v))) > 0`, for any nonzero {lean}`v`. -/
theorem map_orientation_eq_complex_orientation_iff (J : AlmostComplexStructure V)
    (hk : finrank ℝ V = 2) (L : V ≃ₗ[ℝ] ℂ) {v : V} (hv : v ≠ 0) :
    (J.orientation hk).map (Fin 2) L = Complex.orientation ↔ 0 < (conj (L v) * L (J v)).im := by
  have : Fact (finrank ℝ V = 2) := ⟨hk⟩
  have hb : J.orientation hk = (J.basisPair hv).orientation :=
    J.orientation_eq_basis_orientation (n := 1) (fun i ↦ by fin_cases i; simp) hk
  rw [hb, ← Basis.orientation_map, Complex.orientation, eq_comm, Basis.orientation_eq_iff_det_pos]
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Complex.mul_im, mul_comm]

end TauCeti.AlmostComplexStructure
