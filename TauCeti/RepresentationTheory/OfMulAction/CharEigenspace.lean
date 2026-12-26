/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.OfMulAction.CharTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# Character eigensubmodules of permutation representations

Let a finite group $`\Gamma` act on a type $`X`, and let $`\chi`, a monoid homomorphism from
$`\Gamma` to $`k^\times`, be a linear character with values in a commutative ring $`k` without zero
divisors. The $`\chi`-eigensubmodule
$`k[X]^{\chi} = \{v \mid g \cdot v = \chi(g) v \text{ for all } g\}` of the permutation
representation $`k[X]` is the space of invariants of the twist of $`k[X]` by $`\chi^{-1}`
({name}`Representation.charEigenspace_eq_invariants_charTwist`), so the orbit basis of those
invariants ({name}`TauCeti.twistedInvariantOrbitSumBasis`) is a basis of $`k[X]^{\chi}`. Its index
set is the set of orbits on which $`\chi^{-1}`, equivalently $`\chi`
({name}`TauCeti.charTrivialOrbits_inv`), is trivial on stabilizers. Since stabilizers along an orbit
are conjugate and $`\ker \chi` is normal, for any group, an orbit qualifies as soon as the
stabilizer of one of its points lies in $`\ker \chi` ({name}`TauCeti.mem_charTrivialOrbits_iff`).

This file records that basis indexed by {name}`TauCeti.charTrivialOrbits` of $`X` and $`\chi`, the
coefficient of an
eigenvector at any point of a qualifying orbit in terms of its coordinate, and the resulting rank of
the $`\chi`-eigensubmodule of a base-changed permutation lattice. For the Galois group of a Galois
extension of number fields acting on the primes above a set of primes of the base field, the orbits
are the primes below and the stabilizers are their decomposition groups; for a faithful character
the rank therefore counts the primes that split completely. This is the count of the primes above
$`p` that split completely in the fixed field of a totally odd character in Gross's $`p`-adic
regulator.

## Main results

* {forward}`TauCeti.charEigenspaceOfMulActionBasis`: for a finite group and $`k` without zero
  divisors, $`k[X]^{\chi}` is free on {name}`TauCeti.charTrivialOrbits` of $`X` and $`\chi`, the
  coordinate at an orbit
  being the coefficient at its chosen representative
  ({forward}`TauCeti.charEigenspaceOfMulActionBasis_repr_apply`); its vector at an orbit is the
  twisted orbit sum for $`\chi^{-1}` at the representative
  ({forward}`TauCeti.coe_charEigenspaceOfMulActionBasis_apply`).
* {forward}`TauCeti.coeff_smul_out_eq_mul_repr`: at another point
  $`g \cdot \operatorname{out}(\omega)` of the orbit the coefficient is the coordinate times the
  unit $`\chi(g^{-1})`.
* {forward}`TauCeti.finrank_charEigenspace_baseChange_ofMulAction`: for a permutation lattice
  $`R[X]` and a domain $`A`, the rank of $`(A \otimes R[X])^{\chi}` is the number of orbits in
  $`\operatorname{charTrivialOrbits}(X, \chi)`.

## References

* B. H. Gross, _p-adic L-series at s = 0_, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
* S. Dasgupta, M. Kakde and K. Ventullo, _On the Gross–Stark conjecture_, Ann. of Math. 188
  (2018), 833–870, §1.
-/

public section

namespace TauCeti

open Representation MonoidAlgebra

variable {k Γ X : Type*} [CommRing k] [Group Γ] [MulAction Γ X] (χ : Γ →* kˣ)

variable [Finite Γ] [NoZeroDivisors k]

variable (k Γ X) in
/-- *The eigenvector basis of a permutation representation.* For a finite group {lean}`Γ` acting on
{lean}`X` and a linear character {lean}`χ : Γ →* kˣ` with values in a ring without zero divisors,
the {lean}`χ`-eigensubmodule of $`k[X]` is free on the orbits on which {lean}`χ` is trivial on
stabilizers. It is the orbit basis {name}`TauCeti.twistedInvariantOrbitSumBasis` of the invariants
of the twist by $`\chi^{-1}`, transported along
{name}`Representation.charEigenspace_eq_invariants_charTwist`. The coordinate of an eigenvector at
an orbit $`\omega` is its coefficient at the chosen representative $`\operatorname{out}(\omega)`
({forward}`TauCeti.charEigenspaceOfMulActionBasis_repr_apply`). -/
noncomputable def charEigenspaceOfMulActionBasis :
    Module.Basis (charTrivialOrbits X χ) k ((ofMulAction k Γ X).charEigenspace χ) :=
  ((twistedInvariantOrbitSumBasis fun _ h ↦ isLeftRegular_sub_one_of_ne_one χ⁻¹ h).map
    (LinearEquiv.ofEq _ _ (charEigenspace_eq_invariants_charTwist _ χ).symm)).reindex
      (Set.equivOfEq (charTrivialOrbits_inv X χ))

variable {χ}

/-- The basis vector at an orbit {lean}`ω` is the twisted orbit sum for $`\chi^{-1}` at its
representative $`\operatorname{out}(\omega)`: the vector with coefficient $`\chi(g)^{-1}` at
$`g \cdot \operatorname{out}(\omega)` and $`0` off the orbit. -/
@[simp]
theorem coe_charEigenspaceOfMulActionBasis_apply (ω : charTrivialOrbits X χ) :
    (charEigenspaceOfMulActionBasis k Γ X χ ω : k[X]) = twistedOrbitSum χ⁻¹ ω.val.out := by
  simp [charEigenspaceOfMulActionBasis]

/-- The coordinate of an eigenvector at an orbit is its coefficient at the representative. -/
@[simp]
theorem charEigenspaceOfMulActionBasis_repr_apply (v : (ofMulAction k Γ X).charEigenspace χ)
    (ω : charTrivialOrbits X χ) :
    (charEigenspaceOfMulActionBasis k Γ X χ).repr v ω = (v : k[X]).coeff ω.val.out := by
  simp [charEigenspaceOfMulActionBasis]

/-- The coefficient of an eigenvector at the point $`g \cdot \operatorname{out}(\omega)` of an orbit
{lean}`ω` is $`\chi(g^{-1})` times its coordinate at {lean}`ω`. -/
theorem coeff_smul_out_eq_mul_repr (v : (ofMulAction k Γ X).charEigenspace χ)
    (ω : charTrivialOrbits X χ) (g : Γ) :
    (v : k[X]).coeff (g • ω.val.out) =
      (χ g⁻¹ : k) * (charEigenspaceOfMulActionBasis k Γ X χ).repr v ω := by
  have hv : (v : k[X]) ∈ (charTwist χ⁻¹ (ofMulAction k Γ X)).invariants :=
    charEigenspace_eq_invariants_charTwist (ofMulAction k Γ X) χ ▸ v.property
  rw [charEigenspaceOfMulActionBasis_repr_apply,
    (mem_invariants_charTwist_ofMulAction_iff χ⁻¹).1 hv, MonoidHom.inv_apply, map_inv]

variable (Γ X) in
/-- *The rank of an eigensubmodule of a base-changed permutation lattice*: for a finite group
{lean}`Γ` and an {lean}`R`-algebra {lean}`A` which is a domain, the {lean}`χ`-eigensubmodule of
$`A \otimes_{R} R[X]` has rank the number of orbits on which {lean}`χ` is trivial on stabilizers.
For $`R = \mathbb{Z}` this computes the {lean}`χ`-component of a permutation lattice tensored with a
field. -/
theorem finrank_charEigenspace_baseChange_ofMulAction (R : Type*) [CommSemiring R] {A : Type*}
    [CommRing A] [IsDomain A] [Algebra R A] (χ : Γ →* Aˣ) :
    Module.finrank A (((ofMulAction R Γ X).baseChange A).charEigenspace χ) =
      Nat.card (charTrivialOrbits X χ) :=
  ((baseChangeOfMulActionEquiv R A Γ X).charEigenspaceEquiv χ).finrank_eq.trans
    (Module.finrank_eq_nat_card_basis (charEigenspaceOfMulActionBasis A Γ X χ))

end TauCeti
