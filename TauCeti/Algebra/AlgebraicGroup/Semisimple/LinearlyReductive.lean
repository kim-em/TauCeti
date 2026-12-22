/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Lie
public import TauCeti.Algebra.AlgebraicGroup.Representation.CompleteReducibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Semisimple affine groups are linearly reductive in characteristic zero

Every finite-dimensional rational representation of a semisimple affine group over a field
of characteristic zero is completely reducible. The ground field need not be algebraically
closed, and the group need not split.

The Lie-algebra comparison is in {module}`TauCeti.Algebra.AlgebraicGroup.Semisimple.Lie`. Linear
reductivity supplies complete reducibility for rational representations of semisimple groups over
the original field.

## Main declarations

* {forward}`TauCeti.semisimpleCommHopfAlgProperty.linearlyReductive`: semisimple affine groups in
  characteristic zero are linearly reductive.

## References

* J. E. Humphreys, _Linear Algebraic Groups_, §13.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 22.
* {module}`TauCeti.Algebra.AlgebraicGroup.Semisimple.Lie`: semisimplicity of the tangent Lie
  algebra.
* {module}`TauCeti.Algebra.AlgebraicGroup.Representation.CompleteReducibility`: the comodule form of
  Weyl's theorem.
-/

public section

namespace TauCeti.semisimpleCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *Semisimple affine groups are linearly reductive in characteristic zero.* Every
finite-dimensional rational representation is completely reducible, without a splitting or
algebraic-closedness assumption on the field. -/
theorem linearlyReductive (hH : semisimpleCommHopfAlgProperty k H) :
    linearlyReductiveCommHopfAlgProperty k H.obj := by
  let _ := hH.isKilling_lieAlgebra
  exact linearlyReductiveCommHopfAlgProperty.of_geometricallyConnected_of_isKilling
    hH.geometricallyConnected

end TauCeti.semisimpleCommHopfAlgProperty
