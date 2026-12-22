/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.RingTheory.GradedAlgebra.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# Opposites of differential graded algebras

The opposite of a differential graded algebra uses the Koszul-signed multiplication

$`op a \cdot op b = (-1)^{|a| \cdot |b|} \cdot op (b \cdot a)`.

With this multiplication, the unchanged differential
$`d(\operatorname{op} a) = \operatorname{op}(d(a))` again obeys the graded Leibniz rule. The
ordinary multiplicative opposite does not: reversing the two factors without the Koszul sign puts
the Leibniz sign on the wrong term.

The opposite differential
{name (full := TauCeti.GradedOpposite.differential)}`GradedOpposite.differential` and the transport
of its degree and Leibniz laws live with the graded opposite itself, in
{module}`TauCeti.RingTheory.GradedAlgebra.Opposite`; this file adds the square-zero law.

## Main results

* {forward (full := TauCeti.IsNonUnitalDGAlgebra.gradedOpposite)}`IsNonUnitalDGAlgebra.gradedOpposite`:
  the same construction for nonunital DG algebras.
* {forward (full := TauCeti.IsDGAlgebra.gradedOpposite)}`IsDGAlgebra.gradedOpposite`: the
  Koszul-signed opposite of a differential graded algebra is a differential graded algebra.

The convention follows B. Keller, _Deriving DG categories_, Section 1, and B. Keller,
_Introduction to A-infinity algebras and modules_, Section 3.1.
-/

public section

open scoped DirectSum

namespace TauCeti

universe uR uA

namespace IsNonUnitalDGAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  {G : InternalGrading R A ℤ} [SetLike.GradedMul G.piece] [decomp : DirectSum.Decomposition G.piece]
  {d : A →ₗ[R] A}

/-- The Koszul-signed graded opposite of a nonunital differential graded algebra, with the
same differential on underlying elements. -/
theorem gradedOpposite (h : IsNonUnitalDGAlgebra G.piece d) :
    IsNonUnitalDGAlgebra (GradedOpposite.grading G).piece (GradedOpposite.differential G d) where
  map_mem hx := GradedOpposite.differential_map_mem G h.map_mem hx
  sq_zero x := by
    rw [← GradedOpposite.op_unop G x, GradedOpposite.differential_op,
      GradedOpposite.differential_op, h.sq_zero, GradedOpposite.op_zero]
  leibniz hx y := GradedOpposite.differential_leibniz G h.map_mem h.leibniz hx y

end IsNonUnitalDGAlgebra

namespace IsDGAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}

/-- The Koszul-signed graded opposite of a differential graded algebra, with the same differential
on underlying elements. -/
theorem gradedOpposite (h : IsDGAlgebra G.piece d) :
    IsDGAlgebra (GradedOpposite.grading G).piece (GradedOpposite.differential G d) := by
  have ho : IsNonUnitalDGAlgebra (GradedOpposite.grading G).piece
      (GradedOpposite.differential G d) :=
    h.toIsNonUnitalDGAlgebra.gradedOpposite (decomp := ‹GradedAlgebra G.piece›.toDecomposition)
  exact ⟨ho.map_mem, ho.sq_zero, ho.leibniz⟩

end IsDGAlgebra

end TauCeti
