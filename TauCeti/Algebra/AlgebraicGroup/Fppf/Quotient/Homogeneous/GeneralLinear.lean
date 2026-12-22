/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients of general linear groups by faithfully represented reductive groups

Let $`G` be an affine group of finite type over a field $`k` of characteristic zero, and let
$`\rho : G \to \operatorname{GL}_n` be a faithful representation, given by a comodule $`M` with a
basis $`b` indexed by {forward_lean}`Fin n`. Faithfulness says that the coordinate morphism
$`\rho^* : O(\operatorname{GL}_n) \longrightarrow O(G)` is surjective, so $`\rho` identifies $`G`
with the closed subgroup of $`\operatorname{GL}_n` cut out by the kernel of $`\rho^*`.

When $`G` is reductive, the fppf homogeneous quotient $`\operatorname{GL}_n/G` is the affine scheme
$`\operatorname{Spec} O(\operatorname{GL}_n)^G`. Here $`O(\operatorname{GL}_n)^G` is the algebra of
functions $`f` on $`\operatorname{GL}_n` invariant under right translation by $`G`, that is,
$`(id \otimes \rho^*) (\Delta f) = f \otimes 1`
({name}`TauCeti.HopfIdeal.mem_coinvariants_ker_iff`). The quotient map restricts points of
$`\operatorname{GL}_n` to these invariants, and {name}`TauCeti.HopfIdeal.coinvariantsPointsHomEquiv`
gives its universal property. This is the affine direction of Matsushima's criterion applied to the
ambient group $`\operatorname{GL}_n`.

## Main declarations

* {forward}`TauCeti.Comodule.isIso_fppfHomogeneousQuotientToCoinvariantsPoints_ker_coordinateBialgHom`:
  for a faithful representation of a reductive group in characteristic zero, restriction to the
  invariants identifies $`\operatorname{GL}_n/G` with the sheaf of points of
  $`\operatorname{Spec} O(\operatorname{GL}_n)^G`.

## References

* Y. Matsushima, _Espaces homogènes de Stein des groupes de Lie complexes_, Nagoya Math. J.
  *16* (1960), 205–218.
* J. S. Milne, _Algebraic Groups_ (2017), §5.c and Chapter 12.
-/

public section

open CategoryTheory Module

namespace TauCeti.Comodule

universe u

variable {k H M : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommMonoid M] [Module k M] [Comodule k H M] {n : ℕ}

/-- *$`\operatorname{GL}_n/G` is affine for a faithful reductive representation.* Let $`G` be a
reductive group over a field of characteristic zero and $`\rho : G \to \operatorname{GL}_n` a
faithful representation with coordinate morphism
$`\rho^* : O(\operatorname{GL}_n) \longrightarrow O(G)`. Restriction to the functions on
$`\operatorname{GL}_n` invariant under right translation by $`G` identifies the fppf homogeneous
quotient $`\operatorname{GL}_n/G` with the sheaf of points of
$`\operatorname{Spec} O(\operatorname{GL}_n)^G`. -/
theorem isIso_fppfHomogeneousQuotientToCoinvariantsPoints_ker_coordinateBialgHom
    (b : Basis (Fin n) k M) (hM : IsFaithful (k := k) (H := H) (V := M))
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    IsIso (HopfIdeal.fppfHomogeneousQuotientToCoinvariantsPoints
      (HopfIdeal.ker (coordinateBialgHom (H := H) b))) :=
  HopfIdeal.isIso_fppfHomogeneousQuotientToCoinvariantsPoints_ker_of_reductive
    (FiniteTypeCommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b))
    ((coordinateBialgHom_surjective_iff_isFaithful b).mpr hM) hH

end TauCeti.Comodule
