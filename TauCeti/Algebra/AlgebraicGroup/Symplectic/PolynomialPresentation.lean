/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PolynomialPresentation
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The polynomial presentation of the symplectic coordinate algebra

The coordinate algebra of $`\operatorname{Sp}_{2m}` is the polynomial algebra on the matrix entries
modulo the entries of $`X J_m X^T - J_m`, over every commutative ring and for every $`m`, including
$`m = 0`. This is the constant-form presentation {name}`TauCeti.ConstantForm.polynomialPresentation`
at $`C = J_m`, whose determinant is a unit. No determinant localization is needed:
$`X J_m X^T = J_m` makes $`-J_m X^T J_m` an inverse of $`X` in the polynomial quotient.

## Main declarations

* {forward}`TauCeti.Symplectic.polynomialPresentation`: the polynomial presentation of
  $`O(\operatorname{Sp}_{2m})`.
-/

public section

namespace TauCeti.Symplectic

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The coordinate algebra of $`\operatorname{Sp}_{2m}` is the polynomial algebra on the matrix
entries modulo the entries of $`X J_m X^T - J_m`, over every commutative ring and for every
{lean}`m`. -/
noncomputable abbrev polynomialPresentation :
    coordinateHopfAlgebra R m ≃ₐ[R]
      MvPolynomial (Fin (m + m) × Fin (m + m)) R ⧸
        ConstantForm.polynomialRelationIdeal R (m + m) (JFin m R) :=
  ConstantForm.polynomialPresentation R (m + m) (JFin m R)
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_JFin m R))

end TauCeti.Symplectic
