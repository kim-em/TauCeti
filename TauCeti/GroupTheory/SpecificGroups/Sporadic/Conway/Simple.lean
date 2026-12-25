/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormalClosure
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.SignChangeCentralizer
import TauCeti.GroupTheory.QuotientGroup.Simple
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Simplicity of the first Conway group

Let $`\mathrm{Co}_0` be the isometry group of the Leech lattice $`\Lambda` and
$`\mathrm{Co}_1 = \mathrm{Co}_0 / \{\pm 1\}` the first Conway group. This file proves that a normal
subgroup of $`\mathrm{Co}_0` lies in $`\{\pm 1\}` or is all of $`\mathrm{Co}_0`, and deduces that
$`\mathrm{Co}_1` is simple.

The proof combines two facts about the monomial subgroup $`N = 2^{12} : M_{24}` of $`\mathrm{Co}_0`,
the group of the isometries that permute the coordinates by an automorphism of the extended binary
Golay code and change the signs on a codeword. Let $`K` be a normal subgroup of $`\mathrm{Co}_0`.

* If $`K \sqcap N` lies in $`\{\pm 1\}`, then so does $`K`
  ({name}`TauCeti.Sporadic.Co0.le_zpowers_neg_of_inf_monomialSubgroup_le`): a nontrivial normal
  subgroup of $`\mathrm{Co}_1` contains a nontrivial element centralized by a group of sign changes
  of index at most two in the image of $`2^{12}`, and such an element is monomial.
* If $`K` contains a monomial isometry other than $`\pm1`, then $`K` is everything
  ({name}`TauCeti.Sporadic.Co0.eq_top_of_normal_of_mem_monomialSubgroup`): the simplicity of
  $`M_{24}` and commutators with sign changes put $`N` inside $`K`, a braid relation puts Conway's
  isometry $`\xi` of the standard sextet inside $`K`, and $`N` and $`\xi` generate $`\mathrm{Co}_0`.

A normal subgroup of $`\mathrm{Co}_1` pulls back to a normal subgroup of $`\mathrm{Co}_0`, so it is
trivial or everything ({name}`QuotientGroup.isSimpleGroup_of_forall_normal`). The group
$`\mathrm{Co}_1` is nontrivial because it has $`4157776806543360000` elements
({name}`TauCeti.Sporadic.card_Co1`).

The group $`\mathrm{Co}_1` also acts irreducibly on $`\Lambda / 2\Lambda`
({name (scope := "TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Irreducible")}`TauCeti.Sporadic.Co1.instIsIrreducibleModTwo`).
Simplicity and this irreducibility are the two hypotheses on the quotient in the list of the normal
subgroups of an extension of a simple group by an extraspecial group
({name (scope := "TauCeti.GroupTheory.NormalSubgroup.Extraspecial.Basic")}`Subgroup.Normal.eq_bot_or_eq_map_center_ker_or_eq_ker_or_eq_top`),
whose motivating case is the centralizer $`2^{1+24}.\mathrm{Co}_1` of an involution of the Monster.

The results are about the group $`\mathrm{Co}_1` defined from the Leech lattice. They do not
identify it with a group given by generators and relations.

## Main results

* {forward}`Subgroup.le_zpowers_neg_leechLattice_or_eq_top_of_normal`: a normal subgroup of
  $`\mathrm{Co}_0` lies in $`\{\pm 1\}` or is {lean}`(⊤ : Subgroup TauCeti.Sporadic.Co0)`.
* {forward}`TauCeti.Sporadic.isSimpleGroup_Co1`: the first Conway group $`\mathrm{Co}_1` is simple.

## References

* J. H. Conway, _A group of order 8,315,553,613,086,720,000_, Bull. London Math. Soc. *1*
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, third edition,
  Springer, 1999, Chapter 10, §3.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice

/-- *The normal subgroups of $`\mathrm{Co}_0`.* A normal subgroup of the isometry group of the Leech
lattice lies in $`\{\pm 1\}` or is the whole group. -/
theorem _root_.Subgroup.le_zpowers_neg_leechLattice_or_eq_top_of_normal (K : Subgroup Co0)
    [K.Normal] :
    K ≤ Subgroup.zpowers (Isometry.neg leechLattice) ∨ K = ⊤ := by
  by_cases h : K ⊓ Co0.monomialSubgroup ≤ Subgroup.zpowers (Isometry.neg leechLattice)
  · exact Or.inl (Co0.le_zpowers_neg_of_inf_monomialSubgroup_le h)
  · obtain ⟨g, ⟨hgK, hgN⟩, hg⟩ := not_le_iff_exists_mem_notMem.mp h
    rw [Isometry.mem_zpowers_neg_iff, not_or] at hg
    exact Or.inr (Co0.eq_top_of_normal_of_mem_monomialSubgroup hgK hgN hg.1 hg.2)

/-- *The first Conway group $`\mathrm{Co}_1` is simple.* Here $`\mathrm{Co}_1` is the quotient of
the isometry group $`\mathrm{Co}_0` of the Leech lattice by $`\{\pm 1\}`. -/
instance isSimpleGroup_Co1 : IsSimpleGroup Co1 :=
  have : Nontrivial Co1 := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_Co1]; norm_num)
  QuotientGroup.isSimpleGroup_of_forall_normal (QuotientGroup.nontrivial_iff.mp this)
    fun K _ ↦ K.le_zpowers_neg_leechLattice_or_eq_top_of_normal

end TauCeti.Sporadic
