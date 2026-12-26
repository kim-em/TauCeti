/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.FiniteFieldSplitting
public import TauCeti.RepresentationTheory.GroupAlgebra.Split

set_option doc.verso true

/-!
# Finite fields with enough roots of unity: the split presentation

Let $`k` be a finite field of characteristic $`p` containing a primitive $`m`-th
root of unity, where the order of every $`p`-regular element of the finite group
$`G` divides $`m`. The finite-field splitting theorem
({name}`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`) says that
every simple $`k[G]`-module has a one-dimensional endomorphism ring. This file
records the assembled consequence of that theorem in split-presentation form:
the radical quotient of $`k[G]` admits a split Wedderburn presentation over $`k`
(so $`k` is a splitting field for $`G` in the sense of its semisimple quotient).
(For comparison, for every algebraically
closed field $`L` and finite monoid $`G`, $`L[G] / J(L[G])` admits a split
Wedderburn presentation over $`L` directly, by
{name}`IsSemisimpleRing.splitWedderburnAlgebraPresentation` applied to the semisimple
quotient; no separate assembly is needed.)

See also
{name}`TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur`
(the radical-quotient splitting criterion) and
{name}`TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity` (the finite-field
splitting theorem in its scalar-Schur form).

## Main results

* {forward}`TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_finite_of_hasEnoughRootsOfUnity`:
  the radical quotient of $`k[G]` is split over the finite field $`k`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge
  University Press (2016), Theorem 9.2.7, p. 144 (splitting fields).
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

variable {k G : Type*} [Field k] [Finite k] [Group G] [Finite G] {m : ℕ} [NeZero m]

/-- *A finite field with enough roots of unity splits the group algebra.*
Let {lean}`k` be a finite field of characteristic {lean}`p` containing a primitive {lean}`m`-th
root of unity, where the order of every {lean}`p`-regular element of the finite
group {lean}`G` divides {lean}`m`. Then the quotient of $`k[G]` by its Jacobson radical
admits a split Wedderburn presentation over {lean}`k`: it is a product of matrix
algebras over {lean}`k`. -/
theorem
    nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_finite_of_hasEnoughRootsOfUnity
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) :
    Nonempty (SplitWedderburnAlgebraPresentation k
      (MonoidAlgebra k G ⧸ Ring.jacobson (MonoidAlgebra k G))) :=
  nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur
    (scalarSchur_of_finite_of_hasEnoughRootsOfUnity p hdvd)

end TauCeti
