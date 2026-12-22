/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import scripts.DocRoles

set_option doc.verso true

/-!
# The unipotent radical of a dynamic parabolic

Let $`\lambda : \mathbb{G}_m \to G` be a cocharacter of a smooth affine group of finite type over a
field $`k`, with dynamic parabolic $`P(\lambda)`, dynamic unipotent subgroup $`U(\lambda)` and
dynamic Levi subgroup $`Z(\lambda)`. The subgroup $`U(\lambda)` is smooth, geometrically connected
and unipotent, and it is normal in $`P(\lambda)`, as the kernel of the limit morphism
$`P(\lambda) \to Z(\lambda)`. It therefore lies in the $`k`-unipotent radical $`R_u(P(\lambda))`,
the greatest smooth connected normal unipotent $`k`-subgroup of $`P(\lambda)`.

The radical is computed from the Levi subgroup: $`R_u(P(\lambda))` is the inverse image of
$`R_u(Z(\lambda))` under the limit morphism, that is,
$`R_u(P(\lambda)) = U(\lambda) \rtimes R_u(Z(\lambda))`. Consequently $`U(\lambda)` is the
$`k`-unipotent radical of $`P(\lambda)` exactly when the $`k`-unipotent radical of $`Z(\lambda)` is
trivial, for instance when $`Z(\lambda)` is reductive or pseudo-reductive. In that case
$`Z(\lambda)` is a complement of $`R_u(P(\lambda))` in $`P(\lambda)`: restriction to $`Z(\lambda)`
maps the functions on $`P(\lambda)` invariant under $`R_u(P(\lambda))` bijectively onto the
functions on $`Z(\lambda)`.

No connectedness or reductivity of $`G` is assumed, and the field is arbitrary. Without smoothness
of $`G` the subgroup $`U(\lambda)` need not be smooth, and then it does not lie in the
$`k`-unipotent radical: for $`G = \alpha_p \rtimes \mathbb{G}_m` in characteristic $`p`, with
$`\mathbb{G}_m` scaling $`\alpha_p`, and $`\lambda` the inclusion of $`\mathbb{G}_m`, one has
$`P(\lambda) = G` and $`U(\lambda) = \alpha_p`, while the $`k`-unipotent radical of $`G` is trivial.

## Main declarations

* {forward}`BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic`:
  $`U(\lambda)` is a connected normal smooth unipotent closed subgroup of $`P(\lambda)`.
* {forward}`BialgHom.isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap`:
  the same statement for $`U(\lambda)` presented as the kernel of the limit morphism
  $`P(\lambda) \to Z(\lambda)`.
* {forward}`BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map`:
  $`R_u(P(\lambda))` is the inverse image of $`R_u(Z(\lambda))` under the limit morphism.
* {forward}`BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff`:
  $`U(\lambda)` is the $`k`-unipotent radical of $`P(\lambda)` exactly when that of $`Z(\lambda)` is
  trivial.
* {forward}`BialgHom.isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic`:
  if the $`k`-unipotent radical of $`Z(\lambda)` is trivial, then $`Z(\lambda)` is a complement of
  the $`k`-unipotent radical of $`P(\lambda)`.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, 2nd ed. (2015), §2.1.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *The dynamic unipotent subgroup is a connected normal smooth unipotent closed subgroup of the
dynamic parabolic*, for a smooth affine group of finite type over a field. -/
theorem isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
      (l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom) := by
  -- By the third isomorphism theorem, the subgroup of `P(λ)` cut out by the image of the ideal
  -- of `U(λ)` is `U(λ)` itself.
  let e := (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
    (parabolicDefiningHopfIdeal l)).quotientIsoQuotientQuotient rfl
      (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)
  exact .mk (isNormal_unipotentDefiningHopfIdeal_map_parabolic l)
    ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e
      (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l))
    ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _ e)
      (smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l))

/-- *The kernel of the limit morphism $`P(\lambda) \to Z(\lambda)` is a connected normal smooth
unipotent closed subgroup of the dynamic parabolic*, for a smooth affine group of finite type over a
field: that kernel is the dynamic unipotent subgroup $`U(\lambda)`. -/
theorem isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
      (CommHopfAlgCat.kernelHopfIdeal (parabolicLimitToLeviCoordinateMap l)) := by
  rw [kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic l

/-- *The unipotent radical of a dynamic parabolic is the inverse image of the unipotent radical of
the dynamic Levi under the limit morphism*: $`R_u(P(\lambda)) = U(\lambda) \rtimes R_u(Z(\lambda))`,
for a smooth affine group of finite type over a field. Contravariantly, the defining ideal of the
{lean}`k`-unipotent radical of $`P(\lambda)` is the extension, along the coordinate map of the limit
morphism $`P(\lambda) \to Z(\lambda)`, of the defining ideal of the {lean}`k`-unipotent radical of
$`Z(\lambda)`. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))).map
          (parabolicLimitToLeviCoordinateMap l).hom :=
  FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_map_of_isUnipotentRadicalCandidate
    (Q := FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))
    (G := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
    (parabolicLimitToLeviCoordinateMap l) (faithfullyFlat_parabolicLimitToLeviCoordinateMap l)
    (isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap l)

/-- *The dynamic unipotent subgroup is the unipotent radical of the dynamic parabolic exactly
when the unipotent radical of the dynamic Levi is trivial*, for a smooth affine group of finite
type over a field. The radicals are the {lean}`k`-unipotent radicals. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
        l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
            (parabolicDefiningHopfIdeal l)).hom ↔
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
        HopfIdeal.augmentation k
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) := by
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_kernelHopfIdeal_iff
    (Q := FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))
    (G := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
    (parabolicLimitToLeviCoordinateMap l) (faithfullyFlat_parabolicLimitToLeviCoordinateMap l)
    (isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap l)

/-- *The dynamic Levi is a complement of the unipotent radical of the dynamic parabolic when its own
unipotent radical is trivial.* Let $`G` be a smooth affine group of finite type over a field
{lean}`k` and $`\lambda` a cocharacter such that the {lean}`k`-unipotent radical of $`Z(\lambda)` is
trivial. With $`J` the Hopf ideal of $`Z(\lambda)` in $`O(P(\lambda))` and $`R_u(P(\lambda))` the
{lean}`k`-unipotent radical, the composite
$`O(P(\lambda))^{R_u(P(\lambda))} \to O(P(\lambda)) \to O(P(\lambda)) / J` is bijective: restriction
to $`Z(\lambda)` identifies the functions on $`P(\lambda)` invariant under $`R_u(P(\lambda))` with
the functions on $`Z(\lambda)`. -/
theorem isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k)
    (hZ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
      HopfIdeal.augmentation k (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))) :
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))).IsComplement
      ((leviDefiningHopfIdeal l).map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom) := by
  rw [(unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff l).mpr hZ]
  exact isComplement_unipotentDefiningHopfIdeal_map_leviDefiningHopfIdeal_map_parabolic l

end BialgHom
