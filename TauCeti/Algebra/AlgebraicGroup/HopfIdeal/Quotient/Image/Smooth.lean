/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Properties
public import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of affine group images

Let $`f : H \longrightarrow K` be a morphism of commutative Hopf algebras over a field.
Contravariantly, $`f` represents a homomorphism from the affine group with coordinate algebra $`K`
to the one with coordinate algebra $`H`. If the target ambient group is of finite type, its
scheme-theoretic image has coordinate algebra

$$`H / \ker f.`

When the source group is smooth, its coordinate algebra is geometrically reduced. The image
coordinate algebra embeds in the source coordinate algebra, so it is geometrically reduced as
well. Finite type of the ambient group passes to the quotient, and the equivalence between
geometric reducedness and smoothness for finite-type affine groups then proves that the image is
smooth.

This is the smoothness step in forming the product of two connected normal smooth unipotent
closed subgroups as the image of their multiplication map. Unipotence of that image requires the
separate quotient-closure argument; it is not asserted here.

## Main declaration

* {forward}`TauCeti.smoothCommHopfAlgProperty.image`: a finite-type affine group image of a smooth
  affine group is smooth.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Sections 1 and 5.a.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Sections 11 and 16.

The binary-product step for the unipotent radical uses the scheme-theoretic image of multiplication
from a semidirect product; this file supplies smoothness of that image once the source product is
known to be smooth.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace smoothCommHopfAlgProperty

variable {k : Type u} [Field k]
variable {H K : CommHopfAlgCat.{u} k}

/-- *The scheme-theoretic image in a finite-type affine group of a smooth affine group is
smooth.*

Here $`f : H \longrightarrow K` is contravariant: {lean}`K` is the coordinate algebra of the source
group, while {lean}`H` is the coordinate algebra of the ambient group. The finite-type hypothesis is
therefore on {lean}`H`; it passes to {lean}`CommHopfAlgCat.image f`, the quotient $`H / \ker f`. -/
theorem image [Algebra.FiniteType k H] (f : H ⟶ K)
    (hK : smoothCommHopfAlgProperty k K) :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.image f) :=
  smoothCommHopfAlgProperty_of_geometricallyReduced k (CommHopfAlgCat.image f)
    ((geometricallyReducedCommHopfAlgProperty_of_smooth k K hK).image f)

end smoothCommHopfAlgProperty

end TauCeti
