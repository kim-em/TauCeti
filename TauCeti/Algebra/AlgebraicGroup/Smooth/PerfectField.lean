/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.PerfectField
public import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth affine groups over perfect fields

Over a perfect field, ordinary and geometric reducedness of a commutative Hopf algebra agree
({name}`TauCeti.geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField`). For a
finite-type one this gives the coordinate criterion

$$`\text{smooth over a perfect field} \iff \text{reduced coordinate ring}.`

So the reduced subgroup of an affine group of finite type over a perfect field is smooth, which is
how smooth closed subgroups such as the reduced center are produced over such a field. Over an
imperfect field of characteristic $`p` the criterion fails: for $`a \in k` not a $`p`-th power, the
closed subgroup $`x^p = a \cdot y^p` of the plane $`\mathbb{G}_a \times \mathbb{G}_a` has an
integral coordinate ring, which acquires the nilpotent $`x - b \cdot y` once a $`p`-th root $`b` of
$`a` is adjoined.

## Main declarations

* {forward}`TauCeti.smoothCommHopfAlgProperty_of_perfectField_of_isReduced`: a reduced finite-type
  commutative Hopf algebra over a perfect field is smooth.
* {forward}`TauCeti.smoothCommHopfAlgProperty_iff_isReduced_of_perfectField`: the coordinate
  smoothness criterion.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 1.26 and Corollary 1.27.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Chapters 6 and 11.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

/-- *A reduced finite-type commutative Hopf algebra over a perfect field is smooth.* -/
theorem smoothCommHopfAlgProperty_of_perfectField_of_isReduced
    (k : Type u) [Field k] [PerfectField k] (H : CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] [IsReduced H] :
    smoothCommHopfAlgProperty k H :=
  smoothCommHopfAlgProperty_of_geometricallyReduced k H
    ((geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField k H).mpr ‹_›)

/-- For a finite-type commutative Hopf algebra over a perfect field, smoothness is equivalent to
reducedness of its coordinate ring. -/
theorem smoothCommHopfAlgProperty_iff_isReduced_of_perfectField
    (k : Type u) [Field k] [PerfectField k] (H : CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] :
    smoothCommHopfAlgProperty k H ↔ IsReduced H := by
  rw [smoothCommHopfAlgProperty_iff_geometricallyReduced,
    geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField]

end TauCeti
