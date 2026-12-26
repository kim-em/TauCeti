/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

set_option doc.verso true

/-!
# The associated graded ring of a local ring over its residue field

For a commutative local ring $`(R, \mathfrak{m}, \kappa)`, the associated graded ring
$`gr_{\mathfrak{m}} R = \bigoplus \nu, \mathfrak{m}^v / \mathfrak{m}^{v+1}` is an algebra over
$`R / \mathfrak{m}` through its degree-zero part. This file transports that structure to the residue
field $`\kappa` = {name}`IsLocalRing.ResidueField` of $`R`, so that $`gr_{\mathfrak{m}} R` is a
$`\kappa`-algebra with $`R` acting through $`\kappa`.
-/

public section

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R]

/-- The associated graded ring of the maximal ideal is an algebra over the residue field. -/
noncomputable instance : Algebra (ResidueField R) (maximalIdeal R).AssociatedGraded :=
  inferInstanceAs (Algebra (R ⧸ maximalIdeal R) (maximalIdeal R).AssociatedGraded)

/-- Scalars from the local ring act through its residue field on the associated graded ring. -/
instance : IsScalarTower R (ResidueField R) (maximalIdeal R).AssociatedGraded :=
  inferInstanceAs (IsScalarTower R (R ⧸ maximalIdeal R) (maximalIdeal R).AssociatedGraded)

/-- The degree-zero class of a residue is the scalar class of its representative. -/
@[simp]
theorem algebraMap_associatedGraded_residue (r : R) :
    algebraMap (ResidueField R) (maximalIdeal R).AssociatedGraded (residue R r) =
      algebraMap R (maximalIdeal R).AssociatedGraded r :=
  Ideal.AssociatedGraded.algebraMap_quotient_mk r

end IsLocalRing
