/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.PolynomialLaw.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option doc.verso true

/-!
# Examples: $`D(1 + r r') = D(1 + r' r)`

* For the determinant $`\det \circ \rho` of a matrix representation, the identity is Mathlib's
  {name (scope := "Mathlib.LinearAlgebra.Matrix.SchurComplement")}`Matrix.det_one_add_mul_comm` at
  $`\rho r` and $`\rho r'`.
* For the determinant of the identity representation of $`M_2(\mathbb{Z})` and the matrix units
  $`r = E_{12}`, $`r' = E_{21}`, the products $`r r' = E_{11}` and $`r' r = E_{22}` differ, while
  both $`1 + r r'` and $`1 + r' r` have determinant $`2`.
-/

open TauCeti Determinant Matrix

-- For `det ∘ ρ` the identity is `Matrix.det_one_add_mul_comm`.
example {A R n : Type*} [CommRing A] [Ring R] [Algebra A R] [Fintype n] [DecidableEq n]
    (ρ : R →ₐ[A] Matrix n n A) (r r' : R) :
    (1 + ρ r * ρ r').det = (1 + ρ r' * ρ r).det := by
  simpa using (algHomDet ρ).map_one_add_mul_comm r r'

-- The matrix units `E₁₂` and `E₂₁` of `M₂(ℤ)` do not commute ...
example : !![(0 : ℤ), 1; 0, 0] * !![0, 0; 1, 0] ≠ !![0, 0; 1, 0] * !![(0 : ℤ), 1; 0, 0] := by
  intro h
  simpa using congrFun (congrFun h 0) 0

-- ... but `det (1 + r r') = det (1 + r' r) = 2` for the identity representation.
example : algHomDet (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ))
      (1 + !![0, 1; 0, 0] * !![0, 0; 1, 0]) = 2 ∧
    algHomDet (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ))
      (1 + !![0, 0; 1, 0] * !![0, 1; 0, 0]) = 2 := by
  refine ⟨?_, by rw [← map_one_add_mul_comm, algHomDet_apply]; simp [det_fin_two, one_fin_two]⟩
  rw [algHomDet_apply]
  simp [det_fin_two, one_fin_two]
