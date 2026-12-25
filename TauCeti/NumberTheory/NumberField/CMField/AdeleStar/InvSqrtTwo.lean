/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of the infinite adele $`1/\sqrt{2}` of a CM field

For any field $`E`, {name}`TauCeti.invSqrtTwo` $`E` (in
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Basic`) is the infinite adele with component
$`1/\sqrt{2}` at every infinite place, satisfying $`2 \cdot r \cdot r = 1`
({name}`TauCeti.two_mul_invSqrtTwo_mul_self`). When $`E` is an algebraic CM field, with the
conjugation of the infinite adeles ({name}`NumberField.IsCMField.infiniteAdeleConj`) it is
self-adjoint ({forward}`TauCeti.star_invSqrtTwo`), as every real infinite adele is
({name}`TauCeti.star_infiniteAdeleOfReal`), which together with
{name}`TauCeti.two_mul_invSqrtTwo_mul_self` makes
$`r \cdot \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}` a unitary matrix over the infinite adeles.
-/

public section
noncomputable section

open NumberField ComplexConjugate

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- The infinite adele $`1/\sqrt{2}` of a CM field is fixed by complex conjugation. -/
@[simp]
theorem star_invSqrtTwo : star (invSqrtTwo E) = invSqrtTwo E := by
  rw [invSqrtTwo_eq_infiniteAdeleOfReal, star_infiniteAdeleOfReal]

end TauCeti
