/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over

set_option doc.verso true

/-!
# The general linear group is reductive over a ring

The general linear group $`\operatorname{GL}_n` is a reductive affine group scheme over every
commutative base ring, in every natural rank. In particular, the integral general linear group and
all its specializations satisfy the reductivity condition used by a pinning.

Smoothness over the base is supplied by
{name (full := TauCeti.GeneralLinear.instSmoothCoordinateHopfAlgebra)}`GeneralLinear.instSmoothCoordinateHopfAlgebra`.
The canonical
{name (full := TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebraBaseChangeIso)}`GeneralLinear.finiteTypeCoordinateHopfAlgebraBaseChangeIso`
identifies every geometric fiber with the general linear group over that field, where
{name (full := TauCeti.GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra)}`GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`
proves reductivity in arbitrary characteristic. No reducedness or connectedness of the base ring is
required.

The assembly follows {module -checked}`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Over`
and {module -checked}`TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Over`.

## References

* B. Conrad, _Reductive Group Schemes_ (2014), Definition 3.1.1 and Example 3.2.3.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 19.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe u

/-- The general linear group is reductive over every commutative base ring, in every rank
and without a restriction on characteristic. -/
theorem reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra
    (R : Type u) [CommRing R] (n : ℕ) :
    reductiveCommHopfAlgPropertyOver R (finiteTypeCoordinateHopfAlgebra R n) := by
  rw [reductiveCommHopfAlgPropertyOver_iff]
  refine ⟨?_, ?_⟩
  · rw [← smoothCommHopfAlgProperty_iff, finiteTypeCoordinateHopfAlgebra_obj]
    exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  · intro k _ _ _
    exact (reductiveCommHopfAlgProperty k).prop_of_iso
      (finiteTypeCoordinateHopfAlgebraBaseChangeIso R k n).symm
      (reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n)

end TauCeti.GeneralLinear
