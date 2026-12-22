/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Group.Subgroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating subgroups and joining with a normalizing subgroup

Mathlib writes the conjugate $`sHs^{-1}` of a subgroup $`H` of a group $`G` as the pointwise scalar
action {name}`MulAut.conj` $`s` acting pointwise on $`H`. This file records the membership criterion
for that subgroup; the laws making $`s \mapsto \operatorname{MulAut.conj}(s) \bullet (-)` an action
of $`G`, on subgroups as on any type on which {name}`MulAut` $`G` acts, are in
{module -checked}`TauCeti.Algebra.Group.Action.End`.

{name}`Subgroup.mem_pointwise_smul_iff_inv_smul_mem` fixes the orientation: membership of $`x` in
{name}`MulAut.conj` $`s` acting pointwise on $`H` is $`s^{-1} \cdot x \cdot s \in H`, so
{name}`MulAut.conj` $`s` acting pointwise on $`H` is $`sHs^{-1}` and not $`s^{-1}Hs`.
{forward}`TauCeti.mem_conj_smul` pins that reading in the form the conjugate representation
({module -checked}`TauCeti.RepresentationTheory.Induction.Conjugate`) and the Mackey subgroup
({module -checked}`TauCeti.RepresentationTheory.Induction.Mackey.Subgroup`) consume, so neither can
be silently orientation-reversed.

When $`K` normalizes $`H`, Mathlib computes the carrier of the join $`H \sqcup K` as the pointwise
product $`H \cdot K` ({name}`Subgroup.coe_mul_of_right_le_normalizer_left`). This file also records
the elementwise form of that computation: every element of $`H \sqcup K` is a product $`x \cdot t`
with $`x \in H` and $`t \in K`.

## Main statements

* {forward}`TauCeti.mem_conj_smul`: membership in $`sHs^{-1}` is $`s^{-1} \cdot x \cdot s \in H`.
* {forward}`TauCeti.mul_mem_mul_subgroup_iff`: right multiplication by an element of $`H` preserves
  $`s \cdot H`.
* {forward}`TauCeti.card_conj_smul_eq`: conjugation preserves the number of elements of a subgroup.
* {forward}`TauCeti.map_conj_eq_conj_smul`: the image of $`H` under the inner automorphism of $`s`
  is {name}`MulAut.conj` $`s` acting pointwise on $`H`, which converts Mathlib's statements phrased
  with {name}`Subgroup.map`, such as
  {name (scope := "Mathlib.GroupTheory.GroupAction.Basic")}`MulAction.stabilizer_smul_eq_stabilizer_map_conj`
  and {name (scope := "Mathlib.RingTheory.Ideal.Pointwise")}`Ideal.inertia_smul`, to this
  convention.
* {forward}`Subgroup.conjAct_inv_smul_inf_conjAct_smul`,
  {forward}`Subgroup.conjAct_inv_smul_inf_conjAct_smul_le`: the intersection $`U \cap gUg^{-1}`,
  conjugated back by $`g^{-1}`, is $`g^{-1}Ug \cap U`, so it lies in $`U`.
* {forward}`Subgroup.subset_mul_inf_of_subset_mul`: if $`V \le U` and $`U \subseteq V K`, then
  $`U \subseteq V (U \cap K)`.
* {forward}`Subgroup.equivSMul_conj_symm_apply_coe`: pulling an element of $`sHs^{-1}` back to $`H`
  along {name}`Subgroup.equivSMul` applied to {name}`MulAut.conj` $`s` and $`H` is conjugation by
  $`s^{-1}`.
* {forward}`Subgroup.mem_sup_of_right_le_normalizer_left`: if $`K` normalizes $`H`, an element of
  $`H \sqcup K` is a product of an element of $`H` followed by an element of $`K`.
* {forward}`Subgroup.exists_mul_eq_of_mul_eq_univ`: if $`G = H K`, every element of $`G` is a
  product of an element of $`H` followed by an element of $`K`.
* {forward}`Subgroup.conj_smul_eq_of_conj_smul_subgroupOf_eq`: subgroups of $`L` that are conjugate
  inside $`L` are conjugate in $`G`.
* {forward}`Subgroup.conj_smul_sup_eq_sup_of_map_mk'`,
  {forward}`Subgroup.exists_conj_smul_eq_of_map_mk'`: if the images of $`H` and $`K` in $`G / Q` are
  conjugate by the image of $`g`, then $`gHg^{-1} \sqcup Q = K \sqcup Q`; so subgroups containing
  $`Q` with conjugate images in $`G / Q` are conjugate.
* {forward}`Subgroup.mem_smul_set_iff_exists_smul_mem`: a point lies in the translate $`H \cdot t`
  of a set by a subgroup exactly when some element of $`H` moves it into $`t`.
* {forward}`TauCeti.inv_mul_mem_of_mem_smul_set` and {forward}`TauCeti.div_mem_of_mem_smul_set`
  (with additive versions {forward}`TauCeti.neg_add_mem_of_mem_vadd_set` and
  {forward}`TauCeti.sub_mem_of_mem_vadd_set`): two elements in the same left coset $`g \cdot H`
  satisfy $`x^{-1} \cdot y \in H`, and $`x / y \in H` in a commutative group.
-/

public section

open scoped Pointwise

namespace TauCeti

section Group

variable {G : Type*} [Group G]

/-- Membership in $`sHs^{-1}`, in the conjugation convention {lean}`MulAut.conj s • H`. -/
@[simp]
theorem mem_conj_smul (s : G) (H : Subgroup G) (x : G) :
    x ∈ (MulAut.conj s • H : Subgroup G) ↔ s⁻¹ * x * s ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp

/-- The image of a subgroup under the inner automorphism of {lean}`s` is its conjugate
{lean}`MulAut.conj s • H`. -/
theorem map_conj_eq_conj_smul (s : G) (H : Subgroup G) :
    H.map (MulAut.conj s : G →* G) = MulAut.conj s • H :=
  -- The pointwise action of `MulAut G` on subgroups is defined as `Subgroup.map`.
  (rfl)

/-- Conjugation preserves the number of elements of a subgroup. -/
theorem card_conj_smul_eq (s : G) (H : Subgroup G) :
    Nat.card (MulAut.conj s • H : Subgroup G) = Nat.card H :=
  Nat.card_congr (Subgroup.equivSMul (MulAut.conj s) H).toEquiv.symm

/-- The image of a finite subgroup under a pointwise action, such as its conjugate
{name}`MulAut.conj` $`s` acting pointwise on $`H`, is finite. -/
instance {α : Type*} [Group α] [MulDistribMulAction α G] (a : α) (H : Subgroup G) [Finite H] :
    Finite (a • H : Subgroup G) :=
  Finite.of_equiv _ (Subgroup.equivSMul a H).toEquiv

/-- Right multiplication by an element of {lean}`H` preserves the set $`s \cdot H`. -/
@[to_additive /-- Right addition of an element of {lean}`H` preserves the set $`s + H`. -/]
theorem mul_mem_mul_subgroup_iff {s : Set G} {H : Subgroup G} {g m : G} (hm : m ∈ H) :
    g * m ∈ s * (H : Set G) ↔ g ∈ s * (H : Set G) := by
  refine ⟨fun ⟨k, hk, u, hu, h⟩ ↦ ⟨k, hk, u * m⁻¹, H.mul_mem hu (H.inv_mem hm), ?_⟩,
    fun ⟨k, hk, u, hu, h⟩ ↦ ⟨k, hk, u * m, H.mul_mem hu hm, ?_⟩⟩
  · dsimp only at h ⊢
    rw [← mul_assoc, h, mul_inv_cancel_right]
  · dsimp only at h ⊢
    rw [← mul_assoc, h]

/-- Two elements of the same left coset {lean}`g • (H : Set G)` satisfy $`x^{-1} \cdot y \in H`. -/
@[to_additive /-- Two elements of the same left additive coset {lean}`g +ᵥ (H : Set G)` satisfy
$`-x + y \in H`. -/]
theorem inv_mul_mem_of_mem_smul_set {S : Type*} [SetLike S G] [SubgroupClass S G]
    {H : S} {g x y : G} (hx : x ∈ g • (H : Set G)) (hy : y ∈ g • (H : Set G)) : x⁻¹ * y ∈ H := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe] at hx hy
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using mul_mem (inv_mem hx) hy

end Group

/-- Two elements of the same left coset {lean}`g • (H : Set G)` in a commutative group satisfy
$`x / y \in H`. -/
@[to_additive /-- Two elements of the same left additive coset {lean}`g +ᵥ (H : Set G)` in an
additive commutative group satisfy $`x - y \in H`. -/]
theorem div_mem_of_mem_smul_set {G S : Type*} [CommGroup G] [SetLike S G] [SubgroupClass S G]
    {H : S} {g x y : G} (hx : x ∈ g • (H : Set G)) (hy : y ∈ g • (H : Set G)) : x / y ∈ H := by
  rw [div_eq_inv_mul]
  exact inv_mul_mem_of_mem_smul_set hy hx

end TauCeti

namespace Subgroup

/-- Pulling an element of $`gHg^{-1}` back to {lean}`H` along {lean}`equivSMul (MulAut.conj g) H` is
conjugation by $`g^{-1}`. -/
theorem equivSMul_conj_symm_apply_coe {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (x : ↥(MulAut.conj g • H)) :
    ((equivSMul (MulAut.conj g) H).symm x : G) = g⁻¹ * x * g :=
  (equivSMul_symm_apply_coe _ _ _).trans (MulAut.conj_inv_apply g x)

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- An element of $`H \sqcup K` is a product of an element of {lean}`H` followed by an element of
{lean}`K`, as soon as {lean}`K` normalizes {lean}`H`. -/
@[to_additive /-- An element of $`H \sqcup K` is a sum of an element of {lean}`H` followed by an
element of {lean}`K`, as soon as {lean}`K` normalizes {lean}`H`. -/]
theorem mem_sup_of_right_le_normalizer_left (hLE : K ≤ normalizer (H : Set G)) {g : G} :
    g ∈ H ⊔ K ↔ ∃ x ∈ H, ∃ t ∈ K, x * t = g := by
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left H K hLE, Set.mem_mul]
  simp only [SetLike.mem_coe]

/-- The intersection of {lean}`U` with its conjugate $`gUg^{-1}`, translated back by $`g^{-1}`, is
$`g^{-1}Ug \cap U`. -/
theorem conjAct_inv_smul_inf_conjAct_smul (U : Subgroup G) (g : G) :
    ConjAct.toConjAct g⁻¹ • (U ⊓ ConjAct.toConjAct g • U) = ConjAct.toConjAct g⁻¹ • U ⊓ U := by
  rw [smul_inf, map_inv, inv_smul_smul]

/-- The intersection of {lean}`U` with its conjugate $`gUg^{-1}`, translated back by $`g^{-1}`, lies
in {lean}`U`. -/
theorem conjAct_inv_smul_inf_conjAct_smul_le (U : Subgroup G) (g : G) :
    ConjAct.toConjAct g⁻¹ • (U ⊓ ConjAct.toConjAct g • U) ≤ U :=
  (conjAct_inv_smul_inf_conjAct_smul U g).trans_le inf_le_right

/-- If $`V \le U` and {lean}`U` is covered by the products $`V K`, then it is covered by the
products $`V (U \cap K)`, since $`V (K \cap U) = V K \cap U` ({name}`Subgroup.mul_inf_assoc`). -/
theorem subset_mul_inf_of_subset_mul {U V : Subgroup G} (hle : V ≤ U)
    (h : (U : Set G) ⊆ V * K) : (U : Set G) ⊆ V * (U ⊓ K : Subgroup G) := by
  rw [inf_comm, mul_inf_assoc V K U hle]
  exact Set.subset_inter h subset_rfl

/-- If $`G = H K`, every element of {lean}`G` is a product of an element of {lean}`H` followed by an
element of {lean}`K`. -/
@[to_additive /-- If $`G = H + K`, every element of {lean}`G` is a sum of an element of {lean}`H`
followed by an element of {lean}`K`. -/]
theorem exists_mul_eq_of_mul_eq_univ (hHK : (H : Set G) * (K : Set G) = Set.univ) (g : G) :
    ∃ (h : H) (k : K), (h * k : G) = g := by
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 (by rw [hHK]; exact Set.mem_univ g)
  exact ⟨⟨h, hh⟩, ⟨k, hk⟩, rfl⟩

/-- A point lies in the translate $`H \cdot t` of a set {lean}`t` by a subgroup {lean}`H` exactly
when some element of {lean}`H` moves it into {lean}`t`. -/
@[to_additive /-- A point lies in the translate $`H +_{v} t` of a set {lean}`t` by an additive
subgroup {lean}`H` exactly when some element of {lean}`H` moves it into {lean}`t`. -/]
theorem mem_smul_set_iff_exists_smul_mem {α : Type*} [MulAction G α] {t : Set α} {x : α} :
    x ∈ (H : Set G) • t ↔ ∃ g ∈ H, g • x ∈ t := by
  rw [Set.mem_smul]
  constructor
  · rintro ⟨g, hg, y, hy, rfl⟩
    exact ⟨g⁻¹, H.inv_mem hg, by rwa [inv_smul_smul]⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g⁻¹, H.inv_mem hg, g • x, hx, inv_smul_smul g x⟩

/-- Subgroups $`X, Y \le L` whose versions in {lean}`L` are conjugate by $`y \in L` are conjugate by
{lean}`y` in {lean}`G`. -/
theorem conj_smul_eq_of_conj_smul_subgroupOf_eq {L X Y : Subgroup G} (hX : X ≤ L) (hY : Y ≤ L)
    (y : L) (h : MulAut.conj y • X.subgroupOf L = Y.subgroupOf L) :
    MulAut.conj (y : G) • X = Y := by
  rwa [conj_smul_subgroupOf hX, subgroupOf_inj, inf_of_le_left (conj_smul_le_of_le hX y),
    inf_of_le_left hY] at h

section Quotient

variable {Q : Subgroup G} [Q.Normal]

/-- If the images of {lean}`H` and {lean}`K` in $`G / Q` are conjugate by the image of {lean}`g`,
then $`gHg^{-1}` and {lean}`K` have the same join with {lean}`Q`. -/
theorem conj_smul_sup_eq_sup_of_map_mk' (g : G)
    (h : MulAut.conj (QuotientGroup.mk' Q g) • H.map (QuotientGroup.mk' Q) =
      K.map (QuotientGroup.mk' Q)) :
    MulAut.conj g • H ⊔ Q = K ⊔ Q := by
  have h' := map_map_conj H (QuotientGroup.mk' Q) g
  rw [MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe, TauCeti.map_conj_eq_conj_smul,
    TauCeti.map_conj_eq_conj_smul, h] at h'
  have := congrArg (comap (QuotientGroup.mk' Q)) h'
  rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at this

/-- If two subgroups containing a normal subgroup {lean}`Q` have conjugate images in $`G / Q`, they
are conjugate. -/
theorem exists_conj_smul_eq_of_map_mk' (hQH : Q ≤ H) (hQK : Q ≤ K) (x : G ⧸ Q)
    (hx : MulAut.conj x • H.map (QuotientGroup.mk' Q) = K.map (QuotientGroup.mk' Q)) :
    ∃ g : G, MulAut.conj g • H = K := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q x
  have hQg : Q ≤ MulAut.conj g • H := by
    rw [← Normal.conj_smul_eq_self g Q]
    exact pointwise_smul_le_pointwise_smul_iff.mpr hQH
  have h := conj_smul_sup_eq_sup_of_map_mk' g hx
  rw [sup_eq_left.mpr hQg, sup_eq_left.mpr hQK] at h
  exact ⟨g, h⟩

end Quotient

end Subgroup
