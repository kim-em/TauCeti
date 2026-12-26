/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Permutation
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic polynomials of permutation representations

For a group $`G` acting on a finite set $`\Omega`, the characteristic polynomial of $`g : G` in the
permutation representation {name}`Representation.ofMulAction` of $`G` on $`\Omega` over $`R` is
$`\prod (X^d - 1)`, and its reverse
$`\det(1 - X(g))` is $`\prod (1 - X^d)`, where $`d` ranges over the full cycle type of the
permutation {name}`MulAction.toPerm` $`g` of $`\Omega`.

In characteristic zero, the reversed product determines its multiset of exponents, so equivalent
permutation representations induce permutations with the same full cycle type at every group
element.

## Main results

* {forward}`Representation.coeffLinearEquiv_conj_ofMulAction`:
  {name}`MonoidAlgebra.coeffLinearEquiv` intertwines
  {forward_lean (ns := Representation.Equiv)}`ofMulAction` with {name}`Finsupp.lmapDomain` for
  {name}`MulAction.toPerm`.
* {forward}`Representation.charpoly_ofMulAction_eq`: the characteristic polynomial of
  $`\operatorname{ofMulAction}(R, G, \Omega, g)` equals that of
  the {name}`Finsupp.lmapDomain` map of {name}`MulAction.toPerm` $`g`, an $`R`-linear map on
  $`\Omega \to_0 R`.
* {forward}`Representation.charpoly_ofMulAction`,
  {forward}`Representation.reverse_charpoly_ofMulAction`: the characteristic polynomial and reversed
  characteristic polynomial of a permutation representation at an element $`g` in terms of
  {name}`MulAction.toPerm` $`g`.
* {forward}`Representation.charpoly_ofMulAction_map`: the characteristic polynomial of a permutation
  representation commutes with every change of coefficient ring.
* {forward}`Representation.Equiv.fullCycleType_toPerm_eq`: in characteristic zero, equivalent
  permutation representations have equal full cycle types at every group element.
-/

public section

open Polynomial

namespace Representation

variable {R G Ω : Type*} [CommRing R] [Group G] [MulAction G Ω]

/-- {name}`MonoidAlgebra.coeffLinearEquiv` over {lean}`R` conjugates the permutation representation
of {lean}`g` to {lean}`Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)`. -/
theorem coeffLinearEquiv_conj_ofMulAction (g : G) :
    (MonoidAlgebra.coeffLinearEquiv R).conj (ofMulAction R G Ω g) =
      Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω) := by
  apply Finsupp.lhom_ext
  intro x r
  simp [LinearEquiv.conj_apply, MonoidAlgebra.coeffLinearEquiv_symm_apply,
    MonoidAlgebra.ofCoeff_single, ofMulAction_single, MonoidAlgebra.coeff_single]

/-- The characteristic polynomial of {lean}`g` in the permutation representation of a finite
{lean}`G`-set {lean}`Ω` equals that of
{lean}`Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)`. -/
theorem charpoly_ofMulAction_eq [Finite Ω] (g : G) :
    (ofMulAction R G Ω g).charpoly =
      (Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Ω)).charpoly := by
  rw [← coeffLinearEquiv_conj_ofMulAction g, LinearEquiv.charpoly_conj]

variable [Fintype Ω] [DecidableEq Ω]

/-- The characteristic polynomial of {lean}`g` in the permutation representation of a finite
{lean}`G`-set {lean}`Ω` is $`\prod (X^d - 1)`, the product over the full cycle type of the
permutation of {lean}`Ω` by {lean}`g`. -/
theorem charpoly_ofMulAction (g : G) :
    (ofMulAction R G Ω g).charpoly =
      ((MulAction.toPerm g : Equiv.Perm Ω).fullCycleType.map fun d ↦ X ^ d - 1).prod := by
  rw [charpoly_ofMulAction_eq, Equiv.Perm.charpoly_lmapDomain]

omit [Fintype Ω] [DecidableEq Ω] in
/-- The characteristic polynomial of {lean}`g` on the permutation module $`R[\Omega]`, mapped along
a ring homomorphism {lean}`f : R →+* S`, is its characteristic polynomial on $`S[\Omega]`: both are
$`\prod (X^d - 1)` over the cycle lengths $`d` of {lean}`g` on {lean}`Ω`. -/
theorem charpoly_ofMulAction_map [Finite Ω] {S : Type*} [CommRing S] (f : R →+* S) (g : G) :
    (ofMulAction R G Ω g).charpoly.map f = (ofMulAction S G Ω g).charpoly := by
  classical
  let := Fintype.ofFinite Ω
  rw [charpoly_ofMulAction, charpoly_ofMulAction, Polynomial.map_multiset_prod, Multiset.map_map]
  simp

/-- The reversed characteristic polynomial $`\det(1 - X(g))` of {lean}`g` in the permutation
representation of a finite {lean}`G`-set {lean}`Ω` is $`\prod (1 - X^d)`, the product over the full
cycle type of the permutation of {lean}`Ω` by {lean}`g`. -/
theorem reverse_charpoly_ofMulAction (g : G) :
    (ofMulAction R G Ω g).charpoly.reverse =
      ((MulAction.toPerm g : Equiv.Perm Ω).fullCycleType.map fun d ↦ 1 - X ^ d).prod := by
  rw [charpoly_ofMulAction_eq, Equiv.Perm.reverse_charpoly_lmapDomain]

namespace Equiv

/-- *Equivalent permutation representations have the same cycle types in characteristic zero.* Over
a commutative ring of characteristic zero, if two permutation representations of a group {lean}`G`
on finite sets are equivalent, then every element of {lean}`G` acts with the same full cycle type on
both sets. -/
theorem fullCycleType_toPerm_eq {R G X Y : Type*} [CommRing R] [CharZero R] [Group G]
    [MulAction G X] [MulAction G Y] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : (ofMulAction R G X).Equiv (ofMulAction R G Y)) (g : G) :
    (MulAction.toPerm g : Equiv.Perm X).fullCycleType =
      (MulAction.toPerm g : Equiv.Perm Y).fullCycleType := by
  have h : (Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm X)).charpoly =
      (Finsupp.lmapDomain R R (MulAction.toPerm g : Equiv.Perm Y)).charpoly := by
    rw [← charpoly_ofMulAction_eq, ← charpoly_ofMulAction_eq, e.charpoly_apply_eq g]
  exact (Equiv.Perm.charpoly_lmapDomain_eq_iff _ _).mp h

end Equiv

end Representation
