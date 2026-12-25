/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cardinality of coset spaces

Let $`W` be a subgroup of a group $`G` and $`K \subseteq G` a union of left cosets of $`W`, that is
$`k \cdot w \in K` for $`k \in K` and $`w \in W`. The left cosets of $`W` meeting $`K` are those
contained in $`K`, so $`K` is recovered from its image in $`G / W`. This file counts that image
along a refinement $`W' \le W`: each coset of $`W` is the union of $`[W : W']` cosets of $`W'`. In
particular a subgroup $`U \ge W` meets exactly $`[U : W]` left cosets of $`W`. These counts compute
volumes of compact open sets in a locally profinite group, which are finite unions of cosets of a
compact open subgroup.

## Main results

* {forward}`Subgroup.mk_mem_image_iff_of_forall_mul_mem`: for a union $`K` of left cosets of $`W`,
  the coset of $`g` lies in the image of $`K` exactly when $`g \in K`.
* {forward}`Subgroup.ncard_image_mk_of_le`: for $`W' \le W`, a union of left cosets of $`W` meets
  $`[W : W']` times as many left cosets of $`W'` as of $`W`.
* {forward}`Subgroup.ncard_image_mk_eq_relIndex`: a subgroup $`U \ge W` meets $`[U : W]` left cosets
  of $`W`.
* {forward}`Subgroup.relIndex_eq_ncard_orbit`: the relative index of $`W` in any subgroup $`U` is
  the number of left cosets of $`W` in the orbit of the coset $`W` under $`U`.
* {forward}`Subgroup.finite_of_relIndex_ne_zero` and {forward}`Subgroup.natCard_le_of_relIndex_le`:
  one step of a tower of subgroups. A subgroup $`U` in which a finite subgroup $`W` has nonzero
  relative index is finite, and for $`W \le U` a bound $`n` on the relative index gives
  $`|U| \le n \cdot |W|`.
* {forward}`Subgroup.card_quotient_lt_card_of_ne_bot`: in a finite group, the coset space of a
  nontrivial subgroup has smaller cardinality than the group.
* {forward}`QuotientGroup.finite_support_indicator_of_isFiniteRelIndex`: if $`K \cap K'` has finite
  index in $`K'`, the indicator of $`K'` is supported on finitely many left cosets of $`K`.
-/

public section

open Set

namespace Subgroup

variable {G : Type*} [Group G] {W : Subgroup G} {K : Set G}

/-- If the group order is nonzero in a semiring, so is the order of every subgroup. -/
theorem natCast_card_ne_zero_of_natCast_card_group_ne_zero {A : Type*} [Semiring A]
    (H : Subgroup G) (hG : (Nat.card G : A) ≠ 0) : (Nat.card H : A) ≠ 0 :=
  ne_zero_of_dvd_ne_zero hG (Nat.cast_dvd_cast H.card_subgroup_dvd_card)

/-- If the {name}`Fintype.card` of the group is nonzero in a semiring, so is the order of every
subgroup. -/
theorem natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero {A : Type*} [Semiring A]
    [Fintype G] (H : Subgroup G) (hG : (Fintype.card G : A) ≠ 0) : (Nat.card H : A) ≠ 0 :=
  H.natCast_card_ne_zero_of_natCast_card_group_ne_zero
    (by simpa only [Nat.card_eq_fintype_card] using hG)

/-- For a union {lean}`K` of left cosets of {lean}`W`, the coset of {lean}`g` meets {lean}`K` only
when $`g \in K`. -/
@[to_additive /-- For a union {lean}`K` of cosets of {lean}`W`, the coset of {lean}`g` meets
{lean}`K` only when $`g \in K`. -/]
theorem mk_mem_image_iff_of_forall_mul_mem (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) {g : G} :
    (g : G ⧸ W) ∈ ((↑) : G → G ⧸ W) '' K ↔ g ∈ K := by
  refine ⟨fun ⟨k, hk, hkg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  simpa using hKW k hk _ (QuotientGroup.eq.1 hkg)

/-- *Counting cosets along a refinement.* If {lean}`K` is a union of left cosets of {lean}`W` and
$`W' \le W`, then {lean}`K` meets $`[W : W']` times as many left cosets of {lean}`W'` as of
{lean}`W`. -/
@[to_additive /-- If {lean}`K` is a union of cosets of {lean}`W` and $`W' \le W`, then {lean}`K`
meets $`[W : W']` times as many cosets of {lean}`W'` as of {lean}`W`. -/]
theorem ncard_image_mk_of_le (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) {W' : Subgroup G}
    (h : W' ≤ W) :
    (((↑) : G → G ⧸ W') '' K).ncard = (((↑) : G → G ⧸ W) '' K).ncard * W'.relIndex W := by
  let e := quotientEquivProdOfLE h
  -- The first coordinate of the tower equivalence is the projection `G ⧸ W' → G ⧸ W`.
  have he (g : G) : (e (g : G ⧸ W')).1 = (g : G ⧸ W) := by
    simp [e, quotientEquivProdOfLE_apply]
  have himage : e '' (((↑) : G → G ⧸ W') '' K) = (((↑) : G → G ⧸ W) '' K) ×ˢ univ := by
    ext ⟨q, r⟩
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hkqr⟩
      exact ⟨⟨k, hk, by rw [← he, hkqr]⟩, trivial⟩
    · rintro ⟨hq, -⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (q, r))
      have hgq : (g : G ⧸ W) = q := by rw [← he, hg, e.apply_symm_apply]
      refine ⟨g, ⟨g, (mk_mem_image_iff_of_forall_mul_mem hKW).1 (hgq ▸ hq), rfl⟩, ?_⟩
      rw [hg, e.apply_symm_apply]
  rw [← ncard_image_of_injective _ e.injective, himage, ncard_prod, ncard_univ,
    ← index_eq_card, relIndex]

/-- A subgroup {lean}`U` containing {lean}`W` meets exactly $`[U : W]` left cosets of {lean}`W`. -/
@[to_additive /-- An additive subgroup {lean}`U` containing {lean}`W` meets exactly $`[U : W]`
cosets of {lean}`W`. -/]
theorem ncard_image_mk_eq_relIndex {U : Subgroup G} (h : W ≤ U) :
    (((↑) : G → G ⧸ W) '' U).ncard = W.relIndex U := by
  have hU : ∀ k ∈ (U : Set G), ∀ w ∈ U, k * w ∈ (U : Set G) := fun _ hk _ hw ↦ U.mul_mem hk hw
  have hone : ((↑) : G → G ⧸ U) '' U = {((1 : G) : G ⧸ U)} := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [mk_mem_image_iff_of_forall_mul_mem hU, mem_singleton_iff, eq_comm, QuotientGroup.eq,
      inv_one, one_mul, SetLike.mem_coe]
  rw [ncard_image_mk_of_le hU h, hone, ncard_singleton, one_mul]

/-- The relative index of {lean}`W` in a subgroup {lean}`U` is the number of left cosets of
{lean}`W` in the orbit of the coset {lean}`W` under {lean}`U`. Unlike
{name}`Subgroup.ncard_image_mk_eq_relIndex`, this does not assume $`W \le U`. -/
@[to_additive /-- The relative index of {lean}`W` in an additive subgroup {lean}`U` is the number of
cosets of {lean}`W` in the orbit of the coset {lean}`W` under {lean}`U`. Unlike
{name}`AddSubgroup.ncard_image_mk_eq_relIndex`, this does not assume $`W \le U`. -/]
theorem relIndex_eq_ncard_orbit (W U : Subgroup G) :
    W.relIndex U = (MulAction.orbit U ((1 : G) : G ⧸ W)).ncard := by
  rw [relIndex, ← MulAction.index_stabilizer, ← MulAction.stabilizer_subgroupOf,
    MulAction.stabilizer_quotient]

/-- A subgroup {lean}`U` in which a finite subgroup {lean}`W` has nonzero relative index is finite.
-/
@[to_additive /-- An additive subgroup {lean}`U` in which a finite additive subgroup {lean}`W` has
nonzero relative index is finite. -/]
theorem finite_of_relIndex_ne_zero {U : Subgroup G} [Finite W] (h : W.relIndex U ≠ 0) :
    Finite U :=
  have : Finite (W ⊓ U : Subgroup G) := Finite.of_injective _ (inclusion_injective inf_le_left)
  Nat.finite_of_card_ne_zero (W.relIndex_mul_card U ▸ mul_ne_zero h Nat.card_pos.ne')

/-- A subgroup {lean}`U` in which a subgroup $`W \le U` has relative index at most {lean}`n` has at
most {lean}`n` times as many elements as {lean}`W`. -/
@[to_additive /-- An additive subgroup {lean}`U` in which an additive subgroup $`W \le U` has
relative index at most {lean}`n` has at most {lean}`n` times as many elements as {lean}`W`. -/]
theorem natCard_le_of_relIndex_le {U : Subgroup G} {n : ℕ} (h : W ≤ U)
    (hn : W.relIndex U ≤ n) : Nat.card U ≤ n * Nat.card W := by
  rw [← W.relIndex_mul_card U, inf_of_le_left h]
  exact Nat.mul_le_mul_right _ hn

/-- The coset space $`G / H` of a nontrivial subgroup of a finite group {lean}`G` has strictly
smaller cardinality than {lean}`G`, whether or not {lean}`H` is normal. -/
theorem card_quotient_lt_card_of_ne_bot [Finite G] (H : Subgroup G) (hH : H ≠ ⊥) :
    Nat.card (G ⧸ H) < Nat.card G := by
  have hcard : 1 < Nat.card H := H.one_lt_card_iff_ne_bot.mpr hH
  rw [H.card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos hcard

end Subgroup

namespace QuotientGroup

variable {A G : Type*} [Zero A] [One A] [Group G] {K K' : Subgroup G}

/-- If $`K \cap K'` has finite index in {lean}`K'`, the indicator of {lean}`K'` is supported on
finitely many left cosets of {lean}`K`: a left coset of {lean}`K` meeting {lean}`K'` is the image of
a left coset of $`K \cap K'` in {lean}`K'`. -/
theorem finite_support_indicator_of_isFiniteRelIndex [K.IsFiniteRelIndex K'] :
    (Function.support fun q : G ⧸ K ↦ (K' : Set G).indicator (1 : G → A) q.out).Finite := by
  refine (Set.finite_range fun q : K' ⧸ K.subgroupOf K' ↦ ((q.out : G) : G ⧸ K)).subset
    fun q hq ↦ ?_
  -- `q.out = q.out * 1 ∈ K' K` lies in the coset of the representative of a coset of `K` in `K'`
  obtain ⟨w, hw⟩ := QuotientGroup.exists_out_inv_mul_mem (H := K)
    (Set.mem_mul.mpr ⟨q.out, Set.mem_of_indicator_ne_zero hq, 1, K.one_mem, mul_one _⟩)
  exact ⟨w, by rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]; exact hw⟩

end QuotientGroup
