/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.GroupTheory.DoubleCoset.Finite
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.GroupTheory.QuotientGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mackey subgroup

For subgroups $`H` and $`K` of a group $`G` and an element $`s : G`, the _Mackey subgroup_

$`\operatorname{mackeySubgroup}(s, H, K) = K \sqcap sHs^{-1}`

is the subgroup on which the summand of the Mackey decomposition attached to the double coset $`KsH`
lives: the conjugate representation $`{}^s A` is a representation of $`sHs^{-1}`, it is restricted
along $`\operatorname{mackeySubgroup}(s, H, K) \le sHs^{-1}` and then induced along
$`\operatorname{mackeySubgroup}(s, H, K) \le K`. The two inclusions are pinned here as
{forward}`TauCeti.mackeyToConjH` and {forward}`TauCeti.mackeyToK`; there is no second intersection
with $`K`.

The reason the Mackey subgroup is the right object is geometric. The group $`K` acts on $`G / H` by
translation, and the stabilizer of the coset $`sH` is exactly
$`\operatorname{mackeySubgroup}(s, H, K)`
({forward}`TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`, resting on the description
{name}`TauCeti.stabilizer_quotientGroup_mk` of the stabilizer in $`G` as the conjugate $`sHs^{-1}`).
The $`K`-orbit of $`sH` is the image of the double coset $`KsH`
({name}`TauCeti.preimage_orbit_eq_doubleCoset`), so the partition of $`G / H` into $`K`-orbits is
the partition of $`G` into double cosets, and orbit-stabilizer turns each orbit into an index:
$`|K \cdot sH| = [K : K \sqcap sHs^{-1}]`. This is the combinatorial content of the Mackey
decomposition, and it yields the classical double-coset size formula
$`|KsH| \cdot |K \sqcap sHs^{-1}| = |K| \cdot |H|`
({name}`TauCeti.card_doubleCoset_mul_card_inf_conj_smul`). The facts about the translation action
that this rests on are generic group theory and live with the topics they belong to: the stabilizer
description and the orbit size in {module}`TauCeti.GroupTheory.QuotientGroup.Basic`, the
identification of a double coset with an orbit in {module}`TauCeti.GroupTheory.DoubleCoset.Orbits`,
and the double-coset size formulas in {module}`TauCeti.GroupTheory.DoubleCoset.Finite`.

Because the Mackey decomposition is indexed by double cosets while its summands are built from a
_chosen_ representative, the dependence on the representative has to be pinned too: replacing $`s`
by $`k \cdot s \cdot h` with $`k \in K` and $`h \in H` conjugates the Mackey subgroup by $`k`
({forward}`TauCeti.mackeySubgroup_conj`), so the two subgroups are isomorphic
({forward}`TauCeti.mackeySubgroupCongr`) and in particular have the same index in $`K`. Nothing here
asserts a canonical representative-independent summand; that would need coherent conjugation
equivalences of the representations themselves.

Everything in this file is a statement about subgroups of $`G`, with no coefficients and no
representations; it is placed with the induction files because
{forward (full := TauCeti.mackeySubgroup)}`mackeySubgroup` is the subgroup along which the
restriction and induction in each summand of the Mackey decomposition run.

## Main definitions

* {forward}`TauCeti.mackeySubgroup`: the subgroup $`K \sqcap sHs^{-1}`.
* {forward}`TauCeti.mackeyToK`, {forward}`TauCeti.mackeyToConjH`: the two inclusions of the Mackey
  subgroup, into $`K` and into $`sHs^{-1}`.
* {forward}`TauCeti.mackeySubgroupCongr`: the isomorphism between the Mackey subgroups of two
  representatives of one double coset, and {forward}`TauCeti.mackeySubgroupOfCongr`, the same
  isomorphism with both sides read as subgroups of $`K`.
* {forward}`TauCeti.mackeySubgroupSelfEquiv`: the identification of the Mackey subgroup of a
  representative lying in $`H` with $`H` itself.
* {forward}`TauCeti.mackeySubgroupNormalEquiv`: for normal $`H`, the same identification at every
  representative.

## Main statements

* {forward}`TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`: the stabilizer of $`sH` in $`K` is the
  Mackey subgroup.
* {forward}`TauCeti.mackeySubgroup_conj`: changing the double-coset representative conjugates the
  Mackey subgroup.
* {forward}`TauCeti.relIndex_mackeySubgroup_conj`: that index depends only on the double coset.
* {forward}`TauCeti.invMulMulMemEquivMackeySubgroup`,
  {forward}`TauCeti.nonempty_equiv_mackeySubgroup_of_mk_eq`,
  {forward}`TauCeti.natCard_inv_mul_mul_mem`, {forward}`TauCeti.natCard_inv_mul_mul_mem_eq_ite`,
  {forward}`TauCeti.finite_inv_mul_mul_mem`: the $`k \in K` with $`s^{-1} k s \in H` are the Mackey
  subgroup, and for $`y` in the double coset $`KsH` the $`k \in K` with $`s^{-1} k y \in H` are in
  bijection with it (and empty off $`KsH`).
* {forward}`TauCeti.nonempty_mulEquiv_mackeySubgroup_of_mk_eq`: two representatives of one double
  coset have isomorphic Mackey subgroups.
* {forward}`TauCeti.stabilizer_smul_eq_mackeySubgroup_subgroupOf`: the same stabilizer description
  for an arbitrary $`G`-set, at a translate $`s \cdot p`.
* {forward}`TauCeti.mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card`: for $`H` of prime order
  the Mackey subgroup is $`\bot` unless the whole conjugate $`sHs^{-1}` lies in $`K`.
* {forward}`TauCeti.mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card`: at $`K = H` that
  dichotomy reads: $`H` meets each of its conjugates in $`\bot` or in itself.
* {forward}`TauCeti.exists_notMem_mackeySubgroup_eq_bot_of_prime_card_of_not_normal`: a non-normal
  subgroup of prime order therefore has a conjugate meeting it trivially.
* {forward}`TauCeti.mackeySubgroup_comap`, {forward}`TauCeti.finite_mackeySubgroup_comap`: pulling
  back subgroups along a group homomorphism commutes with forming the Mackey subgroup, and preserves
  finiteness when the homomorphism is injective.
* {forward}`TauCeti.mackeySubgroup_pi`: the Mackey subgroup of a tuple at product subgroups is the
  product of the Mackey subgroups of its coordinates.
* {forward}`MonoidHom.natCard_comap_map_stabilizer_dvd`: the preimage under an injective monoid
  homomorphism $`\psi` from $`\Delta` to $`Q` of the $`\pi`-image of the $`K`-stabilizer of a coset
  $`g \Gamma` has order dividing $`|\Gamma \cap g^{-1} K g|`.

## References

* {cite "serre1977"}[J.-P. Serre, _Linear Representations of Finite Groups_], Section 7.3.

## Provenance

{forward}`MonoidHom.natCard_comap_map_stabilizer_dvd` is adapted and generalized from the
source's base-level patching lemma on the cardinality of the comap of the map of a stabilizer, in
[grh/src/Lib/GaloisRep/TaylorWiles.lean][TaylorWiles] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[TaylorWiles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/TaylorWiles.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MulAction
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G]

/-- The *Mackey subgroup* $`K \sqcap sHs^{-1}`: the subgroup carrying the summand of the Mackey
decomposition attached to the double coset $`KsH`.

It comes with the two inclusions {forward}`TauCeti.mackeyToConjH` into $`sHs^{-1}`, along which the
conjugate representation $`{}^s A` is restricted, and {forward}`TauCeti.mackeyToK` into {lean}`K`,
along which the result is induced. -/
def mackeySubgroup (s : G) (H K : Subgroup G) : Subgroup G :=
  K ⊓ MulAut.conj s • H

variable {s : G} {H K : Subgroup G}

/-- The Mackey subgroup unfolded: it is the intersection of {lean}`K` with the conjugate
$`sHs^{-1}`. -/
theorem mackeySubgroup_def (s : G) (H K : Subgroup G) :
    mackeySubgroup s H K = K ⊓ MulAut.conj s • H :=
  (rfl)

@[simp]
theorem mem_mackeySubgroup_iff {x : G} :
    x ∈ mackeySubgroup s H K ↔ x ∈ K ∧ s⁻¹ * x * s ∈ H := by
  simp [mackeySubgroup_def]

/-- Enlarging the first subgroup argument enlarges the Mackey subgroup. -/
theorem mackeySubgroup_mono_left {J : Subgroup G} (h : H ≤ J) :
    mackeySubgroup s H K ≤ mackeySubgroup s J K := by
  intro x hx
  exact mem_mackeySubgroup_iff.mpr ((mem_mackeySubgroup_iff.mp hx).imp_right (fun hy ↦ h hy))

/-- The Mackey subgroup is contained in {lean}`K`, the second subgroup argument. -/
theorem mackeySubgroup_le_right : mackeySubgroup s H K ≤ K :=
  inf_le_left

/-- The Mackey subgroup is contained in the conjugate $`sHs^{-1}` of the first subgroup argument. -/
theorem mackeySubgroup_le_conj : mackeySubgroup s H K ≤ MulAut.conj s • H :=
  inf_le_right

variable (s H K) in
/-- The inclusion of the Mackey subgroup into {lean}`K`, along which the Mackey summand is induced.
-/
def mackeyToK : mackeySubgroup s H K →* K :=
  Subgroup.inclusion mackeySubgroup_le_right

variable (s H K) in
/-- The inclusion of the Mackey subgroup into $`sHs^{-1}`, along which the conjugate representation
$`{}^s A` is restricted. -/
def mackeyToConjH : mackeySubgroup s H K →* (MulAut.conj s • H : Subgroup G) :=
  Subgroup.inclusion mackeySubgroup_le_conj

@[simp]
theorem coe_mackeyToK_apply (x : mackeySubgroup s H K) : (mackeyToK s H K x : G) = (x : G) :=
  (rfl)

@[simp]
theorem coe_mackeyToConjH_apply (x : mackeySubgroup s H K) :
    (mackeyToConjH s H K x : G) = (x : G) :=
  (rfl)

theorem mackeyToK_injective : Function.Injective (mackeyToK s H K) :=
  Subgroup.inclusion_injective _

theorem mackeyToConjH_injective : Function.Injective (mackeyToConjH s H K) :=
  Subgroup.inclusion_injective _

section Special

-- Not `@[simp]`: `simp` reaches `K ⊓ H` here through `mackeySubgroup_of_mem` and `one_mem`.
theorem mackeySubgroup_one (H K : Subgroup G) : mackeySubgroup 1 H K = K ⊓ H := by
  rw [mackeySubgroup_def, conj_one_smul]

/-- A representative lying in {lean}`H` gives back the plain intersection $`K \sqcap H`. -/
@[simp]
theorem mackeySubgroup_of_mem (hs : s ∈ H) : mackeySubgroup s H K = K ⊓ H := by
  rw [mackeySubgroup_def, Subgroup.conj_smul_eq_self_of_mem hs]

/-- A representative lying in {lean}`H` has all of {lean}`H` for its Mackey subgroup, so the Mackey
subgroup sits inside {lean}`H` as the top subgroup. -/
theorem mackeySubgroup_subgroupOf_self_of_mem (hs : s ∈ H) :
    (mackeySubgroup s H H).subgroupOf H = ⊤ := by
  rw [mackeySubgroup_of_mem hs, inf_idem, Subgroup.subgroupOf_self]

/-- The Mackey subgroup of a representative lying in {lean}`H`, identified with {lean}`H` itself. -/
noncomputable def mackeySubgroupSelfEquiv (hs : s ∈ H) :
    ((mackeySubgroup s H H).subgroupOf H) ≃* H :=
  (MulEquiv.subgroupCongr (mackeySubgroup_subgroupOf_self_of_mem hs)).trans Subgroup.topEquiv

@[simp]
theorem coe_mackeySubgroupSelfEquiv_apply (hs : s ∈ H)
    (y : (mackeySubgroup s H H).subgroupOf H) :
    (mackeySubgroupSelfEquiv hs y : H) = (y : H) :=
  (rfl)

/-- For a representative in {lean}`H`, the canonical Mackey-subgroup inclusion covers all of
{lean}`H`. -/
theorem mackeySubgroup_subgroupOf_subtype_surjective (hs : s ∈ H) :
    Function.Surjective ((mackeySubgroup s H H).subgroupOf H).subtype := by
  intro h
  obtain ⟨y, hy⟩ := (mackeySubgroupSelfEquiv hs).surjective h
  exact ⟨y, (coe_mackeySubgroupSelfEquiv_apply hs y).symm.trans hy⟩

/-- For a normal {lean}`H` the Mackey subgroup does not depend on the representative at all: it is
$`K \sqcap H` for every {lean}`s`. This is why Clifford theory over a normal subgroup only ever sees
the one intersection. -/
@[simp]
theorem mackeySubgroup_of_normal [H.Normal] : mackeySubgroup s H K = K ⊓ H := by
  rw [mackeySubgroup_def, Subgroup.Normal.conj_smul_eq_self]

/-- For a normal subgroup, the Mackey subgroup at every representative is the whole subgroup.
This is the group equivalence used to read a Mackey intertwining space over {lean}`H` itself. -/
noncomputable def mackeySubgroupNormalEquiv (s : G) [H.Normal] :
    ((mackeySubgroup s H H).subgroupOf H) ≃* H :=
  (MulEquiv.subgroupCongr (by
    rw [mackeySubgroup_of_normal, inf_idem, Subgroup.subgroupOf_self])).trans Subgroup.topEquiv

@[simp]
theorem coe_mackeySubgroupNormalEquiv_apply (s : G) [H.Normal]
    (y : (mackeySubgroup s H H).subgroupOf H) :
    (mackeySubgroupNormalEquiv s y : H) = (y : H) := by
  simp [mackeySubgroupNormalEquiv]

/-- The homomorphism underlying {name}`mackeySubgroupNormalEquiv` is the canonical inclusion into
{lean}`H`. -/
@[simp]
theorem coe_mackeySubgroupNormalEquiv (s : G) [H.Normal] :
    (mackeySubgroupNormalEquiv (H := H) s : ((mackeySubgroup s H H).subgroupOf H) →* H) =
      ((mackeySubgroup s H H).subgroupOf H).subtype := by
  ext y
  exact congrArg Subtype.val (coe_mackeySubgroupNormalEquiv_apply s y)

/-- Inducing from the whole group leaves nothing to intersect: the Mackey subgroup is {lean}`K`. -/
-- Not `@[simp]`: `simp` reaches `K` here through `mackeySubgroup_of_mem` and `Subgroup.mem_top`.
theorem mackeySubgroup_top_left (s : G) (K : Subgroup G) : mackeySubgroup s ⊤ K = K := by
  ext x; simp

/-- Restricting to the whole group leaves the bare conjugate $`sHs^{-1}`. -/
@[simp]
theorem mackeySubgroup_top_right (s : G) (H : Subgroup G) :
    mackeySubgroup s H ⊤ = MulAut.conj s • H := by
  ext x; simp

end Special

section Representative

/-- *Changing the representative of a double coset conjugates the Mackey subgroup.* Replacing
{lean}`s` by $`k \cdot s \cdot h`, with $`k \in K` and $`h \in H`, leaves the double coset $`KsH`
unchanged and replaces $`K \sqcap sHs^{-1}` by its conjugate $`k (K \sqcap sHs^{-1}) k^{-1}`. -/
theorem mackeySubgroup_conj {k h : G} (hk : k ∈ K) (hh : h ∈ H) :
    mackeySubgroup (k * s * h) H K = MulAut.conj k • mackeySubgroup s H K := by
  rw [mackeySubgroup_def, mackeySubgroup_def, Subgroup.smul_inf,
    Subgroup.conj_smul_eq_self_of_mem hk, conj_mul_smul, conj_mul_smul,
    Subgroup.conj_smul_eq_self_of_mem hh]

/-- The Mackey subgroups of two representatives of one double coset are isomorphic, by
conjugation.  This is the invariance that makes the _index_ of the Mackey subgroup, and hence the
dimension of the Mackey summand, a function of the double coset alone. -/
def mackeySubgroupCongr {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G) :
    mackeySubgroup s H K ≃* mackeySubgroup (k * s * h) H K :=
  (Subgroup.equivSMul (MulAut.conj k) (mackeySubgroup s H K)).trans
    (MulEquiv.subgroupCongr (mackeySubgroup_conj hk hh).symm)

@[simp]
theorem coe_mackeySubgroupCongr_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (x : mackeySubgroup s H K) :
    (mackeySubgroupCongr hk hh s x : G) = k * (x : G) * k⁻¹ := by
  simp [mackeySubgroupCongr]

@[simp]
theorem coe_mackeySubgroupCongr_symm_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (y : mackeySubgroup (k * s * h) H K) :
    ((mackeySubgroupCongr hk hh s).symm y : G) = k⁻¹ * (y : G) * k := by
  have hy : k * ((mackeySubgroupCongr hk hh s).symm y : G) * k⁻¹ = (y : G) := by
    rw [← coe_mackeySubgroupCongr_apply hk hh s, MulEquiv.apply_symm_apply]
  rw [← hy]
  simp [mul_assoc]

/-- The same isomorphism as {name}`TauCeti.mackeySubgroupCongr`, with both Mackey subgroups read
inside {lean}`K` along {name}`TauCeti.mackeySubgroup_le_right`. That is where the Mackey summands
live, so this is the form in which a change of representative is transported. -/
def mackeySubgroupOfCongr {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G) :
    (mackeySubgroup s H K).subgroupOf K ≃* (mackeySubgroup (k * s * h) H K).subgroupOf K :=
  ((Subgroup.subgroupOfEquivOfLe (mackeySubgroup_le_right (s := s) (H := H) (K := K))).trans
      (mackeySubgroupCongr hk hh s)).trans
    (Subgroup.subgroupOfEquivOfLe
      (mackeySubgroup_le_right (s := k * s * h) (H := H) (K := K))).symm

@[simp]
theorem coe_mackeySubgroupOfCongr_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (y : (mackeySubgroup s H K).subgroupOf K) :
    ((mackeySubgroupOfCongr hk hh s y : K) : G) = k * ((y : K) : G) * k⁻¹ := by
  simp [mackeySubgroupOfCongr]

@[simp]
theorem coe_mackeySubgroupOfCongr_symm_apply {k h : G} (hk : k ∈ K) (hh : h ∈ H) (s : G)
    (y : (mackeySubgroup (k * s * h) H K).subgroupOf K) :
    (((mackeySubgroupOfCongr hk hh s).symm y : K) : G) = k⁻¹ * ((y : K) : G) * k := by
  have hy : k * ((((mackeySubgroupOfCongr hk hh s).symm y : K)) : G) * k⁻¹ = ((y : K) : G) := by
    rw [← coe_mackeySubgroupOfCongr_apply hk hh s, MulEquiv.apply_symm_apply]
  rw [← hy]
  simp [mul_assoc]

/-- The $`k \in K` with $`s^{-1} k s \in H` are the elements of the Mackey subgroup
$`K \sqcap sHs^{-1}`. -/
def invMulMulMemEquivMackeySubgroup (s : G) (H K : Subgroup G) :
    {k : K // s⁻¹ * k * s ∈ H} ≃ mackeySubgroup s H K :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ K) fun g ↦ s⁻¹ * g * s ∈ H).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_mackeySubgroup_iff.symm)

/-- {name}`TauCeti.invMulMulMemEquivMackeySubgroup` does not change the underlying element of
{lean}`G`. -/
@[simp]
theorem coe_invMulMulMemEquivMackeySubgroup_apply (s : G) (H K : Subgroup G)
    (k : {k : K // s⁻¹ * k * s ∈ H}) : (invMulMulMemEquivMackeySubgroup s H K k : G) = k := by
  simp [invMulMulMemEquivMackeySubgroup]

/-- Read in {lean}`K` along {name}`TauCeti.mackeyToK`,
{name}`TauCeti.invMulMulMemEquivMackeySubgroup` does not change the element of {lean}`K`. -/
@[simp]
theorem mackeyToK_invMulMulMemEquivMackeySubgroup_apply (s : G) (H K : Subgroup G)
    (k : {k : K // s⁻¹ * k * s ∈ H}) :
    mackeyToK s H K (invMulMulMemEquivMackeySubgroup s H K k) = k.val :=
  Subtype.ext (by simp)

/-- The inverse of {name}`TauCeti.invMulMulMemEquivMackeySubgroup` is {name}`TauCeti.mackeyToK` on
the underlying element of {lean}`K`. -/
@[simp]
theorem coe_invMulMulMemEquivMackeySubgroup_symm_apply (s : G) (H K : Subgroup G)
    (m : mackeySubgroup s H K) :
    ((invMulMulMemEquivMackeySubgroup s H K).symm m : K) = mackeyToK s H K m :=
  Subtype.ext (by simp [invMulMulMemEquivMackeySubgroup])

/-- On the double coset $`KsH`, the $`k \in K` with $`s^{-1} k y \in H` are in bijection with the
Mackey subgroup $`K \sqcap sHs^{-1}`, by $`k \mapsto k k_0` for $`y = k_0 s h_0`. -/
theorem nonempty_equiv_mackeySubgroup_of_mk_eq {y : G}
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H y) :
    Nonempty ({k : K // s⁻¹ * k * y ∈ H} ≃ mackeySubgroup s H K) := by
  obtain ⟨k₀, hk₀, h₀, hh₀, rfl⟩ := DoubleCoset.eq.1 h
  exact ⟨(DoubleCoset.invMulMulMemEquivOfEq s ⟨k₀, hk₀⟩ ⟨h₀, hh₀⟩ rfl).trans
    (invMulMulMemEquivMackeySubgroup s H K)⟩

/-- The Mackey subgroups of two representatives {lean}`s`, {lean}`t` of one double coset
$`KsH = KtH` are isomorphic (by {name}`TauCeti.mackeySubgroupCongr`). -/
theorem nonempty_mulEquiv_mackeySubgroup_of_mk_eq {t : G}
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H t) :
    Nonempty (mackeySubgroup s H K ≃* mackeySubgroup t H K) := by
  obtain ⟨k₀, hk₀, h₀, hh₀, rfl⟩ := DoubleCoset.eq.1 h
  exact ⟨mackeySubgroupCongr hk₀ hh₀ s⟩

/-- On the double coset $`KsH`, the $`k \in K` with $`s^{-1} k y \in H` have the same
{name}`Nat.card` as the Mackey subgroup $`K \sqcap sHs^{-1}`; both are $`0` when they are infinite.
-/
theorem natCard_inv_mul_mul_mem {y : G} (h : DoubleCoset.mk K H s = DoubleCoset.mk K H y) :
    Nat.card {k : K // s⁻¹ * k * y ∈ H} = Nat.card (mackeySubgroup s H K) :=
  Nat.card_congr (nonempty_equiv_mackeySubgroup_of_mk_eq h).some

/-- The number of $`k \in K` with $`s^{-1} k y \in H` is {lean}`Nat.card (mackeySubgroup s H K)`
when {lean}`s` and {lean}`y` lie in the same double coset $`KsH = KyH`, and $`0` otherwise. -/
theorem natCard_inv_mul_mul_mem_eq_ite [DecidableEq (DoubleCoset.Quotient (K : Set G) H)] (y : G) :
    Nat.card {k : K // s⁻¹ * k * y ∈ H} =
      if DoubleCoset.mk K H s = DoubleCoset.mk K H y then
        Nat.card (mackeySubgroup s H K)
      else 0 := by
  split_ifs with h
  · exact natCard_inv_mul_mul_mem h
  · have := DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne (Ne.symm h)
    exact Nat.card_of_isEmpty

/-- If the Mackey subgroup $`K \sqcap sHs^{-1}` is finite, there are finitely many $`k \in K` with
$`s^{-1} k y \in H`, for every {lean}`y`. -/
theorem finite_inv_mul_mul_mem [Finite (mackeySubgroup s H K)] (y : G) :
    Finite {k : K // s⁻¹ * k * y ∈ H} := by
  by_cases h : DoubleCoset.mk K H s = DoubleCoset.mk K H y
  · exact Finite.of_equiv _ (nonempty_equiv_mackeySubgroup_of_mk_eq h).some.symm
  · have := DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne (Ne.symm h)
    infer_instance

end Representative

section Orbit

/-- *The Mackey subgroup is a stabilizer*: it is the stabilizer of the coset $`sH` for the
translation action of {lean}`K` on $`G / H`, read as a subgroup of {lean}`K`. -/
@[simp]
theorem stabilizer_eq_mackeySubgroup_subgroupOf (s : G) (H K : Subgroup G) :
    stabilizer (↥K) ((s : G ⧸ H)) = (mackeySubgroup s H K).subgroupOf K := by
  ext g
  -- `K` acts on `G ⧸ H` through `Subgroup.subtype K`, so stabilizing in `K` is stabilizing in
  -- `G` while lying in `K`, and `stabilizer_quotientGroup_mk` identifies the latter with `sHs⁻¹`.
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, mem_stabilizer_iff,
    Subgroup.smul_def, ← mem_stabilizer_iff,
    stabilizer_quotientGroup_mk, mem_conj_smul]
  exact ⟨fun hg => ⟨g.property, hg⟩, fun hg => hg.2⟩

/-- Conjugation by {lean}`g` identifies the stabiliser $`J \cap g^{-1} \Gamma g` of the coset
$`g^{-1} \Gamma` with $`\Gamma \cap g J g^{-1}`, the stabiliser of the coset $`g J` in {lean}`Γ`. -/
def mackeySubgroupInvEquiv (Γ J : Subgroup G) (g : G) :
    mackeySubgroup g⁻¹ Γ J ≃* mackeySubgroup g J Γ where
  toEquiv := (MulAut.conj g).toEquiv.subtypeEquiv fun x ↦ by
    simp [mul_assoc, and_comm]
  map_mul' x y := Subtype.ext (map_mul (MulAut.conj g) (x : G) (y : G))

/-- The inverse-representative equivalence acts by conjugation by {lean}`g` on ambient elements. -/
@[simp]
theorem coe_mackeySubgroupInvEquiv_apply (Γ J : Subgroup G) (g : G)
    (x : mackeySubgroup g⁻¹ Γ J) : (mackeySubgroupInvEquiv Γ J g x : G) = g * (x : G) * g⁻¹ :=
  (rfl)

/-- The level-side stabiliser, read inside {lean}`J`, has the same {name}`Nat.card` as its conjugate
in {lean}`Γ`. -/
theorem natCard_mackeySubgroup_inv_subgroupOf (Γ J : Subgroup G) (g : G) :
    Nat.card ((mackeySubgroup g⁻¹ Γ J).subgroupOf J) = Nat.card (mackeySubgroup g J Γ) :=
  Nat.card_congr ((Subgroup.subgroupOfEquivOfLe mackeySubgroup_le_right).trans
    (mackeySubgroupInvEquiv Γ J g)).toEquiv

/-- If {lean}`H` has finite index in {lean}`G` then the Mackey subgroup has finite index in
{lean}`K`, so the Mackey summand attached to {lean}`s` is induced along a finite-index inclusion. -/
instance instIsFiniteRelIndexMackeySubgroup (s : G) (H K : Subgroup G) [H.FiniteIndex] :
    (mackeySubgroup s H K).IsFiniteRelIndex K where
  relIndex_ne_zero := by
    rw [mackeySubgroup_def, ← Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf]
    have : Finite (orbit K ((s : G ⧸ H))) := Set.Finite.to_subtype (Set.toFinite _)
    exact Nat.card_ne_zero.2 ⟨⟨⟨_, mem_orbit_self _⟩⟩, this⟩

/-- The index of the Mackey subgroup in {lean}`K` depends only on the double coset $`KsH`, not on
the representative {lean}`s` chosen inside it: the two subgroups are conjugate by an element of
{lean}`K` ({name}`TauCeti.mackeySubgroup_conj`), and conjugation fixes {lean}`K`, so it preserves
the relative index. -/
theorem relIndex_mackeySubgroup_conj {s k h : G} {H K : Subgroup G} (hk : k ∈ K) (hh : h ∈ H) :
    (mackeySubgroup (k * s * h) H K).relIndex K = (mackeySubgroup s H K).relIndex K :=
  calc (mackeySubgroup (k * s * h) H K).relIndex K
      = (MulAut.conj k • mackeySubgroup s H K).relIndex (MulAut.conj k • K) := by
        rw [mackeySubgroup_conj hk hh, Subgroup.conj_smul_eq_self_of_mem hk]
    _ = (mackeySubgroup s H K).relIndex K := Subgroup.relIndex_pointwise_smul _ _ _

section Translate

variable {α : Type*} [MulAction G α]

/-- *The Mackey subgroup is a stabilizer, for an arbitrary action.* For a point {lean}`p` of any
{lean}`G`-set and $`s : G`, the stabilizer of the translate $`s \cdot p` in a subgroup {lean}`Γ` is
the Mackey subgroup of {lean}`Γ` and {lean}`stabilizer G p` at {lean}`s`, read inside {lean}`Γ`.

{name}`stabilizer_eq_mackeySubgroup_subgroupOf` above is the same statement for the translation
action of {lean}`Γ` on $`G / H`. Neither implies the other: that one is stated for Mathlib's
{name}`MulAction.quotient` action on cosets, this one for the restriction of scalars
{name}`Subgroup.instMulActionSubtypeMem`, and the action of $`\Gamma` on $`G / H` has both. The
general form is the one a sum over the points of an arbitrary {lean}`G`-set needs. -/
theorem stabilizer_smul_eq_mackeySubgroup_subgroupOf (s : G) (Γ : Subgroup G) (p : α) :
    stabilizer (↥Γ) (s • p) = (mackeySubgroup s (stabilizer G p) Γ).subgroupOf Γ := by
  ext g
  rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, mem_stabilizer_iff, Subgroup.smul_def,
    mem_stabilizer_iff, mul_smul, mul_smul]
  exact ⟨fun hg => ⟨g.property, inv_smul_eq_iff.mpr hg⟩, fun hg => inv_smul_eq_iff.mp hg.2⟩

end Translate

end Orbit

section PrimeCard

/-- *A subgroup of prime order either meets {lean}`K` trivially after conjugation, or is carried
inside {lean}`K` altogether.* The Mackey subgroup $`K \sqcap sHs^{-1}` sits inside the conjugate
$`sHs^{-1}`, a group of prime order {lean}`Nat.card H`, so read inside $`sHs^{-1}` it is $`\bot` or
$`\top`. -/
theorem mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card (hp : (Nat.card H).Prime) (s : G)
    (K : Subgroup G) :
    mackeySubgroup s H K = ⊥ ∨ (MulAut.conj s • H : Subgroup G) ≤ K := by
  have _ : Fact (Nat.card (MulAut.conj s • H : Subgroup G)).Prime :=
    ⟨by rw [card_conj_smul_eq]; exact hp⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card
      ((mackeySubgroup s H K).subgroupOf (MulAut.conj s • H)) with h | h
  · exact Or.inl ((Subgroup.subgroupOf_eq_bot.mp h).eq_bot_of_le mackeySubgroup_le_conj)
  · exact Or.inr ((Subgroup.subgroupOf_eq_top.mp h).trans mackeySubgroup_le_right)

/-- *A subgroup of prime order meets each of its conjugates in $`\bot` or in itself.* This is
{name}`TauCeti.mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card` at $`K = H`: the containment
$`sHs^{-1} \le H` it produces is an equality because conjugate subgroups have the same finite order.
-/
theorem mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card (hp : (Nat.card H).Prime)
    (s : G) : mackeySubgroup s H H = ⊥ ∨ (MulAut.conj s • H : Subgroup G) = H := by
  have _ : Finite H := Nat.finite_of_card_ne_zero hp.ne_zero
  refine (mackeySubgroup_eq_bot_or_conj_smul_le_of_prime_card hp s H).imp id fun hle => ?_
  exact Subgroup.eq_of_le_of_card_ge hle (card_conj_smul_eq s H).ge

/-- *A non-normal subgroup of prime order has a conjugate meeting it trivially.* If every conjugate
of {lean}`H` were {lean}`H` itself, {lean}`H` would be normal; so some conjugate is different, and
by {name}`TauCeti.mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card` it then meets
{lean}`H` trivially. The conjugating element lies outside {lean}`H`, since conjugating by an element
of {lean}`H` preserves {lean}`H`. -/
theorem exists_notMem_mackeySubgroup_eq_bot_of_prime_card_of_not_normal
    (hp : (Nat.card H).Prime) (hH : ¬ H.Normal) : ∃ s ∉ H, mackeySubgroup s H H = ⊥ := by
  by_contra hcon
  push Not at hcon
  refine hH (Subgroup.Normal.of_conjugate_fixed fun g => ?_)
  by_cases hg : g ∈ H
  · exact Subgroup.conj_smul_eq_self_of_mem hg
  · -- At an element outside `H` the Mackey subgroup is not `⊥`, so the conjugate is `H` itself.
    exact (mackeySubgroup_self_eq_bot_or_conj_smul_eq_self_of_prime_card hp g).resolve_left
      (hcon g hg)

end PrimeCard

section Comap

/-- Pulling back two subgroups along a group homomorphism {lean}`f : G' →* G` commutes with forming
the Mackey subgroup. -/
theorem mackeySubgroup_comap {G' : Type*} [Group G'] (f : G' →* G) (h : G') (H K : Subgroup G) :
    mackeySubgroup h (H.comap f) (K.comap f) = (mackeySubgroup (f h) H K).comap f := by
  ext x
  simp [mem_mackeySubgroup_iff, map_mul, map_inv]

/-- If {lean}`f : G' →* G` is injective and {lean}`mackeySubgroup (f h) H K` is finite, then
{lean}`mackeySubgroup h (H.comap f) (K.comap f)` is finite. -/
theorem finite_mackeySubgroup_comap {G' : Type*} [Group G'] {f : G' →* G}
    (hf : Function.Injective f) {h : G'} {H K : Subgroup G}
    [Finite (mackeySubgroup (f h) H K)] :
    Finite (mackeySubgroup h (H.comap f) (K.comap f)) := by
  rw [mackeySubgroup_comap]
  exact Finite.of_injective
    (fun x : (mackeySubgroup (f h) H K).comap f ↦
      (⟨f x.val, x.property⟩ : mackeySubgroup (f h) H K))
    fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- The Mackey subgroup $`(\prod \Gamma i) \cap g (\prod K i) g^{-1}` of a tuple {lean}`g` is the
product of the Mackey subgroups $`\Gamma i \cap g_i K i g_i^{-1}` of its coordinates. -/
@[simp]
theorem mackeySubgroup_pi {ι : Type*} {G' : ι → Type*} [∀ i, Group (G' i)]
    (Γ K : ∀ i, Subgroup (G' i)) (g : ∀ i, G' i) :
    mackeySubgroup g (Subgroup.pi Set.univ K) (Subgroup.pi Set.univ Γ) =
      Subgroup.pi Set.univ fun i ↦ mackeySubgroup (g i) (K i) (Γ i) := by
  ext x
  simp only [mem_mackeySubgroup_iff, Subgroup.mem_pi, Set.mem_univ, true_implies, Pi.mul_apply,
    Pi.inv_apply, forall_and]

end Comap

end TauCeti

namespace MonoidHom

/-- For a coset $`g \Gamma` in $`G / \Gamma`, the preimage under an injective homomorphism
{lean}`ψ : Δ →* Q` of the {lean}`π`-image of the {lean}`K`-stabilizer of $`g \Gamma` has cardinality
dividing {lean}`Nat.card (TauCeti.mackeySubgroup g⁻¹ K Γ)`. -/
theorem natCard_comap_map_stabilizer_dvd {G Q Δ : Type*} [Group G] [Group Q] [Group Δ]
    {Γ K : Subgroup G} (π : K →* Q) {ψ : Δ →* Q} (hψ : Function.Injective ψ) (g : G) :
    Nat.card (((stabilizer K (g : G ⧸ Γ)).map π).comap ψ) ∣
      Nat.card (TauCeti.mackeySubgroup g⁻¹ K Γ) := by
  have h_card := TauCeti.natCard_mackeySubgroup_inv_subgroupOf Γ K g⁻¹
  rw [inv_inv] at h_card
  calc
    Nat.card (((stabilizer K (g : G ⧸ Γ)).map π).comap ψ)
      ∣ Nat.card ((stabilizer K (g : G ⧸ Γ)).map π) :=
        ((stabilizer K (g : G ⧸ Γ)).map π).card_comap_dvd_of_injective _ hψ
    _ ∣ Nat.card (stabilizer K (g : G ⧸ Γ)) := (stabilizer K (g : G ⧸ Γ)).card_map_dvd π
    _ = Nat.card (TauCeti.mackeySubgroup g⁻¹ K Γ) := by
        rw [TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf, h_card]

end MonoidHom
