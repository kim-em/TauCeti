/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Group.PowerClassGroup.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal $`p`-quotient of a commutative group

For a commutative group $`G` and a natural number $`p`, {forward}`TauCeti.MaximalPQuotient` of $`G`
and $`p` is the quotient of $`G` by its $`\operatorname{ordProj}_p(\#G)`-th powers, where
$`\operatorname{ordProj}_p(\#G)` is the full power of $`p` dividing the order $`\#G`. When $`G` is
finite and $`p` is prime this is the maximal $`p`-quotient of $`G`: it is a $`p`-group of order
$`\operatorname{ordProj}_p(\#G)`, and every homomorphism from $`G` to a $`p`-group factors through
it ({forward}`TauCeti.MaximalPQuotient.lift`). When $`G` is infinite ($`\#G = 0`) or $`p` is not
prime, $`\operatorname{ordProj}_p(\#G) = 1` and the quotient is trivial.

The main example is the unit group $`k(v)^x` of the residue field at a finite place $`v` of a number
field: its maximal $`p`-quotient $`\Delta_v` is the group through which, at an auxiliary prime $`v`
of the Taylor–Wiles method, the inertia characters of a deformation factor. The unit group of a
finite domain is cyclic, so its maximal $`p`-quotient is cyclic too.

## Main definitions

* {forward}`TauCeti.MaximalPQuotient` of $`G` and $`p`: the quotient
  $`G / G^{\operatorname{ordProj}_p(\#G)}`, a commutative group.
* {forward}`TauCeti.MaximalPQuotient.of`: the quotient map a monoid homomorphism from $`G` to
  {forward}`TauCeti.MaximalPQuotient` of $`G` and $`p`.
* {forward}`TauCeti.MaximalPQuotient.lift`: for finite $`G` and prime $`p`, a homomorphism from $`G`
  to a $`p`-group factors through {forward}`TauCeti.MaximalPQuotient` of $`G` and $`p`.

## Main results

* {forward}`TauCeti.MaximalPQuotient.ker_of`: the kernel of the quotient map is the subgroup of
  $`\operatorname{ordProj}_p(\#G)`-th powers.
* {forward}`TauCeti.MaximalPQuotient.natCard_eq`: {forward}`TauCeti.MaximalPQuotient` of $`G` and
  $`p` has $`\operatorname{ordProj}_p(\#G)` elements.
* {forward}`TauCeti.MaximalPQuotient.isPGroup`: {forward}`TauCeti.MaximalPQuotient` of $`G` and $`p`
  is a $`p`-group.
* The instances: {forward}`TauCeti.MaximalPQuotient` of $`G` and $`p` is finite, cyclic when $`G`
  is, and cyclic when $`G` is the unit group of a domain.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] (p : ℕ)

/-- *The maximal {lean}`p`-quotient* of a commutative group {lean}`G`: the quotient of {lean}`G` by
its $`\operatorname{ordProj}_p(\#G)`-th powers, $`\operatorname{ordProj}_p(\#G)` being the full
power of {lean}`p` dividing $`\#G`. For finite {lean}`G` and prime {lean}`p` it is the largest
quotient of {lean}`G` that is a {lean}`p`-group ({forward}`TauCeti.MaximalPQuotient.lift`); for
infinite {lean}`G` or non-prime {lean}`p` it is trivial. -/
@[expose] def MaximalPQuotient : Type _ :=
  G ⧸ (powMonoidHom (ordProj[p] (Nat.card G)) : G →* G).range

namespace MaximalPQuotient

noncomputable instance : CommGroup (MaximalPQuotient G p) :=
  QuotientGroup.Quotient.commGroup _

/-- The quotient map from {lean}`G` onto its maximal {lean}`p`-quotient. -/
noncomputable def of : G →* MaximalPQuotient G p :=
  QuotientGroup.mk' _

/-- The quotient map onto the maximal {lean}`p`-quotient is surjective. -/
theorem of_surjective : Function.Surjective (of G p) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of the quotient map onto the maximal {lean}`p`-quotient is the subgroup of
$`\operatorname{ordProj}_p(\#G)`-th powers. -/
@[simp]
theorem ker_of : (of G p).ker = (powMonoidHom (ordProj[p] (Nat.card G)) : G →* G).range :=
  QuotientGroup.ker_mk' _

/-- An element of {lean}`G` maps to $`1` in the maximal {lean}`p`-quotient exactly when it is an
$`\operatorname{ordProj}_p(\#G)`-th power. -/
theorem of_eq_one_iff {g : G} : of G p g = 1 ↔ ∃ h : G, h ^ ordProj[p] (Nat.card G) = g := by
  rw [← MonoidHom.mem_ker, ker_of]
  simp

variable {G p}

/-- Two homomorphisms out of the maximal {lean}`p`-quotient that agree on the image of {lean}`G` are
equal. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {f g : MaximalPQuotient G p →* M}
    (h : f.comp (of G p) = g.comp (of G p)) : f = g :=
  QuotientGroup.monoidHom_ext _ h

/-- *The universal property of the maximal {lean}`p`-quotient.* For a finite commutative group
{lean}`G` and a prime {lean}`p`, every homomorphism from {lean}`G` to a {lean}`p`-group {lean}`P`
factors through {lean}`MaximalPQuotient G p`. -/
noncomputable def lift [Finite G] [hp : Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    (f : G →* P) : MaximalPQuotient G p →* P :=
  QuotientGroup.lift _ f <| by
    rintro _ ⟨g, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, ← orderOf_dvd_iff_pow_eq_one]
    -- The order of `f g` is a power of `p` dividing `#G`, so it divides `ordProj[p] #G`.
    obtain ⟨k, hk⟩ := hP (f g)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hk)
    have hdvd : p ^ j ∣ Nat.card G := hj ▸ (orderOf_map_dvd f g).trans (orderOf_dvd_natCard g)
    rw [hj]
    exact (hp.out.pow_dvd_iff_dvd_ordProj Nat.card_pos.ne').1 hdvd

@[simp]
theorem lift_of [Finite G] [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P) (f : G →* P)
    (g : G) : lift hP f (of G p g) = f g :=
  QuotientGroup.lift_mk' _ _ g

@[simp]
theorem lift_comp_of [Finite G] [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    (f : G →* P) : (lift hP f).comp (of G p) = f :=
  MonoidHom.ext (lift_of hP f)

variable (G p)

/-- *The order of the maximal {lean}`p`-quotient* is $`\operatorname{ordProj}_p(\#G)`, the full
power of {lean}`p` dividing $`\#G`. -/
theorem natCard_eq : Nat.card (MaximalPQuotient G p) = ordProj[p] (Nat.card G) := by
  rw [MaximalPQuotient, ← Subgroup.index_eq_card]
  exact index_range_powMonoidHom_ordProj G p

instance : Finite (MaximalPQuotient G p) :=
  Nat.finite_of_card_ne_zero <| (natCard_eq G p).trans_ne (Nat.ordProj_pos _ p).ne'

/-- The maximal {lean}`p`-quotient is a {lean}`p`-group. -/
theorem isPGroup : IsPGroup p (MaximalPQuotient G p) :=
  .of_card (natCard_eq G p)

instance [IsCyclic G] : IsCyclic (MaximalPQuotient G p) :=
  isCyclic_of_surjective (of G p) (of_surjective G p)

/-- The maximal {lean}`p`-quotient of the unit group of a domain is cyclic: for a finite domain the
unit group is cyclic, and for an infinite one the maximal {lean}`p`-quotient is trivial. -/
instance isCyclic_units (R : Type*) [CommRing R] [IsDomain R] :
    IsCyclic (MaximalPQuotient Rˣ p) := by
  rcases finite_or_infinite Rˣ with _ | _
  · infer_instance
  · -- `#Rˣ = 0`, so the maximal `p`-quotient has `ordProj[p] 0 = 1` element.
    have h : Nat.card (MaximalPQuotient Rˣ p) = 1 := by
      simp [natCard_eq, Nat.card_eq_zero_of_infinite]
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact isCyclic_of_subsingleton

end MaximalPQuotient

end TauCeti
