/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# The dynamic Levi as the affine quotient of the dynamic parabolic

Let $`\lambda : \mathbb{G}_m \to G` be a cocharacter of an affine group scheme, with dynamic
parabolic $`P(\lambda)`, dynamic unipotent subgroup $`U(\lambda)` and dynamic Levi subgroup
$`Z(\lambda)`. The limit morphism $`P(\lambda) \to Z(\lambda)` has kernel $`U(\lambda)` and the
inclusion $`Z(\lambda) \hookrightarrow P(\lambda)` as a section. This file reads that split
extension on coordinate algebras.

The functions on $`P(\lambda)` invariant under translation by $`U(\lambda)` are exactly the
pullbacks of functions on $`Z(\lambda)` along the limit morphism, and restriction to $`Z(\lambda)`
maps the algebra of invariants $`O(P(\lambda))^{U(\lambda)}` isomorphically onto $`O(Z(\lambda))`.
So $`Z(\lambda)` is a complement of $`U(\lambda)` in $`P(\lambda)` in the sense of
{name}`TauCeti.HopfIdeal.IsComplement`, the coordinate form used for Levi complements: the composite
$`O(P)^U \to O(P) \to O(P) / J` is bijective, where $`J` cuts out $`Z(\lambda)` in $`P(\lambda)`.

These statements hold over every commutative base ring, with no smoothness, flatness or
finite-type hypothesis: the section makes the coordinate map of the limit morphism an effective
monomorphism of rings. They are the affine-quotient counterpart of the fppf quotient
{name}`BialgHom.parabolicLeviFppfQuotientIso`.

## Main declarations

* {forward}`BialgHom.coinvariants_unipotentDefiningHopfIdeal_map_parabolic`: the
  $`U(\lambda)`-invariant functions on $`P(\lambda)` are the pullbacks of functions on
  $`Z(\lambda)`.
* {forward}`BialgHom.isComplement_unipotentDefiningHopfIdeal_map_leviDefiningHopfIdeal_map_parabolic`:
  $`Z(\lambda)` is a complement of $`U(\lambda)` in $`P(\lambda)`, that is, restriction to
  $`Z(\lambda)` is bijective on the $`U(\lambda)`-invariant functions on $`P(\lambda)`.
* {forward}`BialgHom.faithfullyFlat_parabolicLimitToLeviCoordinateMap`: over a field, the coordinate
  map of the limit morphism is faithfully flat.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- *The functions on $`P(\lambda)` invariant under $`U(\lambda)` are the pullbacks of functions on
$`Z(\lambda)` along the limit morphism*, over every commutative base ring. -/
theorem coinvariants_unipotentDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom).coinvariants =
      (parabolicLimitToLeviCoordinateMap l).hom.toAlgHom.range := by
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact (parabolicLimitToLeviCoordinateMap l).coinvariants_kernelHopfIdeal_eq_range_of_leftInverse
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.toAlgHom.toRingHom
    (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)

/-- *The dynamic Levi is a complement of the dynamic unipotent subgroup in the dynamic parabolic.*
Restriction to $`Z(\lambda)` maps the $`U(\lambda)`-invariant functions on $`P(\lambda)` bijectively
onto the functions on $`Z(\lambda)`: with $`J` the Hopf ideal of $`Z(\lambda)` in $`O(P(\lambda))`,
the composite $`O(P(\lambda))^{U(\lambda)} \to O(P(\lambda)) \to O(P(\lambda)) / J` is bijective,
over every commutative base ring. -/
theorem isComplement_unipotentDefiningHopfIdeal_map_leviDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom).IsComplement
      ((leviDefiningHopfIdeal l).map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H)
          (parabolicDefiningHopfIdeal l)).hom) := by
  -- The inclusion of `Z(λ)` is a section of the limit morphism, and a function on `P(λ)` lies in
  -- the ideal of `Z(λ)` exactly when its restriction vanishes.
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact (parabolicLimitToLeviCoordinateMap l).isComplement_kernelHopfIdeal_of_leftInverse
    (CommHopfAlgCat.quotientMapOfLe (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.toAlgHom.toRingHom
    (quotientMapOfLe_parabolicLimitToLeviCoordinateMap_apply l)
    (CommHopfAlgCat.quotientMapOfLe_ker (_root_.CommHopfAlgCat.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l))

/-- Over a field, the coordinate map $`O(Z(\lambda)) \to O(P(\lambda))` of the limit morphism of the
dynamic parabolic is faithfully flat. -/
theorem faithfullyFlat_parabolicLimitToLeviCoordinateMap {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] (l : H →ₐc[k] LaurentPolynomial k) :
    (parabolicLimitToLeviCoordinateMap l).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (parabolicLimitToLeviCoordinateMap l).faithfullyFlat_of_injective
    (parabolicLimitToLeviCoordinateMap_injective l)

end BialgHom
