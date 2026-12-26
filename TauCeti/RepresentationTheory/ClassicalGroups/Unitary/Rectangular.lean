/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational.PolynomialAction
public import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Product

set_option doc.verso true

/-!
# The unitary restriction of forms on rectangular matrices

For the substitution $`P(Z) \mapsto P(g^T \cdot Z \cdot h)` each factor acts polynomially
({name}`TauCeti.isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inl` and
{name}`TauCeti.isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inr`). Thus
Weyl's unitarian trick for a pair of general linear groups applies to the homogeneous
forms in this action, as used in R. Howe, _Perspectives on invariant theory_, §2.1: restricting
the action to $`U(m) \times U(n)` does not change which subspaces of forms are irreducible
constituents. The subrepresentation lattices themselves correspond through
{name}`TauCeti.unitaryProdSubrepresentationOrderIso` applied to the two polynomiality results.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

/-- *The two-sided action on degree-{lean}`d` forms on rectangular matrices is irreducible exactly
when its restriction to $`U(m) \times U(n)` is.* -/
theorem isIrreducible_rectangularHomogeneousMatrixRep_comp_prodMap_toUnits_iff (m n d : ℕ) :
    Representation.IsIrreducible ((rectangularHomogeneousMatrixRep d).comp (MonoidHom.prodMap
      (Unitary.toUnits : Matrix.unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ)
      (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))) ↔
      (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := ℂ) d).IsIrreducible :=
  isIrreducible_comp_prodMap_toUnits_iff
    (isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inl m n d).isRationalRep
    (isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inr m n d).isRationalRep

end TauCeti
