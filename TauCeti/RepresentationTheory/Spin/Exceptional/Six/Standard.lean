/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.Six.SpecialLinear
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Standard
import TauCeti.RepresentationTheory.Spin.Exceptional.Six.HalfSpinDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard half-spin modules in dimension six

The matrix-product model of the even Clifford algebra of three hyperbolic planes reads its first
factor on the even half-spin module. Under the resulting equivalence
$`\operatorname{Spin}_6 \simeq \operatorname{SL}_4`, this realizes the even half-spin representation
as the standard four-dimensional representation. The odd half-spin representation is its dual by
reversal.

The comparison is stated over any field of characteristic different from two. It uses the canonical
split polarization of $`\operatorname{splitEvenForm}(K, 3)`, so the chosen coordinates agree with
the existing matrix-product model.

## Main results

* {forward}`TauCeti.nonempty_hyperbolicSix_halfSpin_equiv_stdSLRep_and_dual`: the even half-spin
  module is the pulled-back standard $`\operatorname{SL}_4` module, and the odd half-spin module is
  its dual.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 20.
* C. Chevalley, _The Algebraic Theory of Spinors_ (1954), Chapter II.
-/

public section

open _root_.CliffordAlgebra

namespace TauCeti

open Module

universe u v

variable (K : Type u) [Field K]

variable [NeZero (2 : K)]

/-- The invertibility witness used by the characteristic-not-two Clifford APIs. -/
local instance hyperbolicSixStandardInvertibleTwo : Invertible (2 : K) :=
  invertibleOfNonzero (NeZero.ne (2 : K))

/-- For three hyperbolic planes, the even half-spin representation is the standard four-dimensional
representation pulled back along {name}`hyperbolicSixSpinEquivSpecialLinear`, and the odd half-spin
representation is its dual. -/
theorem nonempty_hyperbolicSix_halfSpin_equiv_stdSLRep_and_dual :
    Nonempty
        ((spinPlusSubrep (splitEvenPolarization K 3)
          (splitEvenPolarization_line K 3)).toRepresentation.Equiv
            ((stdSLRep K 4).comp
              (hyperbolicSixSpinEquivSpecialLinear K).toMonoidHom)) ∧
      Nonempty
        ((spinMinusSubrep (splitEvenPolarization K 3)
          (splitEvenPolarization_line K 3)).toRepresentation.Equiv
            (Representation.dual
              ((stdSLRep K 4).comp
                (hyperbolicSixSpinEquivSpecialLinear K).toMonoidHom))) := by
  let P := splitEvenPolarization K 3
  have hline := splitEvenPolarization_line K 3
  have hV := finrank_splitEvenSpace K 3
  have h := nonempty_spinPlusSubrep_equiv_stdSLRep_of_matrix_action hline _
    (hyperbolicSixSpinEquivSpecialLinear K).toMonoidHom
    (coe_spinGroupEquivSpecialLinearGroupOfFinrankEqSix_apply P hV)
  exact ⟨h, nonempty_spinMinusSubrep_equiv_dual_of_spinPlusSubrep_equiv P hV hline _ h⟩

end TauCeti
