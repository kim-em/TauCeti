/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of diagonalizable groups from characters

For a commutative semiring $`R`, a commutative group $`G`, and a commutative $`R`-algebra $`A`,
every character $`\chi`, a monoid homomorphism from $`G` to $`A^\times`, extends by
{name}`MonoidAlgebra.lift` to an $`R`-algebra homomorphism $`\operatorname{point}(\chi)` from
$`R[G]` to $`A`.

Separating this lightweight construction from
{module -checked}`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic` allows ordinary
group-ring character evaluation ({module -checked}`TauCeti.Algebra.MonoidAlgebra.CharEval.Basic`) to
reuse {forward (full := TauCeti.DiagonalizableGroup.point)}`DiagonalizableGroup.point` without
importing Hopf algebra or Laurent polynomial machinery.

## Main definitions

* {forward}`TauCeti.DiagonalizableGroup.point`: the $`R[G]`-point extending a character of $`G`.

## Main results

* {forward}`TauCeti.DiagonalizableGroup.point_single` and
  {forward}`TauCeti.DiagonalizableGroup.point_single_one`: values of
  {forward (full := TauCeti.DiagonalizableGroup.point)}`point` on group-algebra basis elements.
-/

public section

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {G : Type w}
variable [CommSemiring R] [CommSemiring A] [Algebra R A] [CommGroup G]

/-- The $`R[G]`-point of the diagonalizable group $`D(G)` corresponding to a character of {lean}`G`.
It is the algebra map extending {lean}`χ` via the universal property of the group algebra; it sends
$`\operatorname{single}(g, r)` to $`r \cdot \chi g`. -/
noncomputable def point (χ : G →* Aˣ) : MonoidAlgebra R G →ₐ[R] A :=
  MonoidAlgebra.lift R A G ((Units.coeHom A).comp χ)

/-- The point associated to a character sends $`\operatorname{single}(g, r)` to $`r \cdot \chi g`.
-/
@[simp]
theorem point_single (χ : G →* Aˣ) (g : G) (r : R) :
    point (R := R) χ (MonoidAlgebra.single g r) = r • (χ g : A) := by
  rw [point, MonoidAlgebra.lift_single, MonoidHom.coe_comp, Function.comp_apply,
    Units.coeHom_apply]

/-- The point associated to a character sends the group-like {lean}`MonoidAlgebra.single g (1 : R)`
to {lean}`χ g`. -/
theorem point_single_one (χ : G →* Aˣ) (g : G) :
    point (R := R) χ (MonoidAlgebra.single g 1) = (χ g : A) := by
  rw [point_single, one_smul]

end DiagonalizableGroup

end TauCeti
