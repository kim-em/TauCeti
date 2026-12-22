/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Etale
import scripts.DocRoles

set_option doc.verso true

/-!
# Étaleness of diagonalizable groups

For a commutative ring $`R` and a finitely generated commutative group $`G`, the diagonalizable
group scheme $`D(G) = \operatorname{Spec} R[G]` is étale over $`\operatorname{Spec} R` exactly when
the group algebra $`R[G]` is an étale $`R`-algebra; this is the diagonalizable case of
{name}`TauCeti.algebraEtale_iff_etale_hopfSpec`. Combined with
{name (scope := "TauCeti.Algebra.MonoidAlgebra.Etale")}`TauCeti.MonoidAlgebra.etale_of_isUnit_card`,
$`D(G)` is étale whenever the order of $`G` is a unit of $`R`, and by
{name (scope := "TauCeti.Algebra.MonoidAlgebra.Etale")}`TauCeti.MonoidAlgebra.etale_iff_isUnit_card`
the converse holds over a field.

## Main declarations

* {forward}`TauCeti.DiagonalizableGroup.etale_groupScheme_iff`: the structural morphism of $`D(G)`
  is étale exactly when $`R[G]` is an étale $`R`-algebra.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.DiagonalizableGroup

universe u

/-- The diagonalizable group scheme $`\operatorname{Spec} R[G]` is étale over {lean}`R` exactly when
the group algebra $`R[G]` is an étale {lean}`R`-algebra. -/
theorem etale_groupScheme_iff (R : Type u) [CommRing R] (G : FGCommGrpCat.{u}) :
    Etale (groupScheme R G).X.hom ↔ Algebra.Etale R (MonoidAlgebra R G) := by
  rw [groupScheme_def]
  exact (algebraEtale_iff_etale_hopfSpec R _).symm

end TauCeti.DiagonalizableGroup
