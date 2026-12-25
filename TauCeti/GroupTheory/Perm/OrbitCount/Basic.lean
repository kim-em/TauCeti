/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.GroupTheory.Perm.Partition
import Mathlib.Logic.Equiv.Option
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.ProdCongr
import TauCeti.Order.MinMax
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of orbits of a permutation

A permutation $`\sigma` of a type $`\alpha` partitions $`\alpha` into the classes of
{forward_lean}`Equiv.Perm.SameCycle σ`. This file counts them: {forward_lean}`TauCeti.orbitCount σ`
is the cardinality of that quotient. Unlike {name}`Equiv.Perm.cycleType`, which records only the
cycles of length at least two, every fixed point of $`\sigma` contributes an orbit of its own here.

The file then proves how the count responds to three ways of changing a permutation: adjoining a
point, splicing a fixed point into another orbit, and merging two orbits. The first two compare a
permutation with one of a _different_ type and are stated to allow that; the third compares two
permutations of the same type.

* {forward}`TauCeti.orbitCount_eq_natCard_orbitRelQuotient_zpowers`: the orbit count is the number
  of orbits of the cyclic subgroup $`\langle\sigma\rangle`.
* {forward}`TauCeti.orbitCount_conj`: conjugation does not change the number of orbits.
* {forward}`TauCeti.orbitCount_mul_comm` and {forward}`Equiv.Perm.sameCycle_mul_comm_iff`: the two
  products $`\sigma \cdot \tau` and $`\tau \cdot \sigma` are conjugate, so they have the same number
  of orbits, and their cycles correspond under $`\sigma`.
* {forward}`Function.Involutive.orbitCount_eq_natCard_le`: an involution of a linear order has one
  orbit for each point $`i` with $`i \le f i`.
* {forward}`TauCeti.orbitCount_prodCongrRight_const`: permuting the second factor of a product by
  the same permutation over every point of the first multiplies the number of orbits by the size of
  the first factor.
* {forward}`Equiv.Perm.orbitCount_eq_card_parts_partition`: on a finite type, the orbit count is the
  number of parts in Mathlib's full, fixed-point-aware permutation partition, through
  {name}`Equiv.Perm.card_fullCycleType` of {module}`TauCeti.GroupTheory.Perm.Partition`.
* {forward}`Equiv.Perm.card_eq_orbitCount_of_map_eq_fullCycleType`: reading
  {forward_lean (ns := TauCeti)}`orbitCount σ` from any finite set whose values match
  $`\operatorname{fullCycleType}(\sigma)`.
* {forward}`TauCeti.orbitCount_eq_one_of_forall_sameCycle`: a transitive permutation of a nonempty
  type has orbit count one.
* {forward}`TauCeti.exists_not_sameCycle_apply_of_isPretransitive_closure`: if $`\sigma` has more
  than one orbit but generates a transitive group together with a set $`S`, then some member of $`S`
  moves a point to another orbit of $`\sigma`.
* {forward}`Equiv.Perm.orbitCount_le_card`: on a finite type, a permutation has at most as many
  orbits as the type has points, the orbits being the classes of a partition of it.
* {forward}`Equiv.Perm.card_image_invariantColouringEquiv_le_orbitCount` and
  {forward}`Equiv.Perm.card_image_invariantColouringEquiv_eq_orbitCount_iff`: an invariant colouring
  uses at most one colour per orbit and attains the bound exactly when its orbit labels are
  injective.
* {forward}`Equiv.Perm.SameCycle.of_forall_sameCycle_apply`: a permutation moving every point within
  its cycle of $`\pi` has each of its cycles inside a cycle of $`\pi`.
* {forward}`Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply`: inserting points into the cycles
  of a permutation keeps one cycle on every fibre of an invariant map.
* {forward}`TauCeti.orbitCount_le_card_orbitRelQuotient`: a subgroup of permutations moving every
  point within its cycle of $`\pi` has at least as many orbits as $`\pi`.
* {forward}`Equiv.Perm.card_le_orderOf_mul_orbitCount`: conversely, the number of points is at most
  the order of the permutation times its number of orbits, each orbit length dividing the order.
* {forward}`Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount`: the sign is determined by the
  parity of the number of points minus the number of orbits, and
  {forward}`Equiv.Perm.neg_one_pow_card_mul_sign` restates this as
  $`(-1)^{|\alpha|} \cdot \operatorname{sign}(\sigma) = (-1)^{\operatorname{orbitCount}(\sigma)}` in
  any ring.
* {forward}`Equiv.Perm.mul_orbitCount_of_pow_prime_eq_one`: if $`\sigma^p = 1` for a prime $`p`,
  then $`p` times the number of orbits is the number of points plus $`p - 1` times the number of
  fixed points.
* {forward}`TauCeti.orbitCount_add_one_eq_of_semiconj`: if
  {forward_lean (ns := TauCeti)}`(σ : Equiv.Perm α)` is carried by an injection
  $`f : \alpha \to \beta` to {forward_lean (ns := TauCeti)}`(τ : Equiv.Perm β)`, and $`f` misses
  exactly one point $`p` of $`\beta`, then $`\tau` has one orbit more than $`\sigma` — the extra
  orbit is the fixed point $`p`.
* {forward}`TauCeti.orbitCount_mul_swap_add_one`: multiplying a permutation by a transposition that
  moves one of its fixed points splices that fixed point into another orbit, so the count drops by
  one.
* {forward}`List.IsSwapForest.map` transports swap forests along embeddings.
* {forward}`List.IsSwapForest.orbitCount_mul_add_length`: a swap forest of $`n` transpositions
  removes $`n` orbits from a permutation fixing its inserted endpoints;
  {forward (full := List.IsSwapForest.orbitCount_add_length)}`orbitCount_add_length` specializes
  this to the identity.
* {forward}`TauCeti.orbitCount_add_one_of_merge`: if the orbits of $`\tau` are the orbits of
  $`\sigma` with the orbit of one point and the orbit of another merged, then $`\tau` has one orbit
  fewer.

Composing {forward}`TauCeti.orbitCount_add_one_eq_of_semiconj` with
{forward}`TauCeti.orbitCount_mul_swap_add_one` says that adjoining a point to a permutation and
immediately splicing it into an existing orbit leaves the number of orbits unchanged. That composite
is the reason this file exists: it is the invariance of the number of components of a link under the
stabilization move on braids, in {module -checked}`TauCeti.KnotTheory.Markov.Basic`.

## Implementation notes

{forward (full := TauCeti.orbitCount)}`orbitCount` is {name}`Nat.card` of a {name}`Quotient`, so it
is $`0` when the permutation has infinitely many orbits or no orbits at all. The three
orbit-addition and orbit-removal results assume only that the quotient of the relevant permutation
by {name}`Equiv.Perm.SameCycle` is finite; conjugation preserves the count without any finiteness
assumption.

The two cross-type results, {forward}`TauCeti.orbitCount_add_one_eq_of_semiconj` and
{forward}`TauCeti.orbitCount_mul_swap_add_one`, are deduced from one private lemma,
{forward}`TauCeti.orbitCount_add_one_eq_aux`, whose input is a map $`F : \alpha \to \beta` carrying
the orbits of $`\sigma` bijectively onto the orbits of $`\tau` other than a fixed point $`p` of
$`\tau`. Its {forward_lean (ns := Equiv.Perm.SameCycle)}`SameCycle` hypothesis comes from Mathlib's
{name}`Equiv.Perm.sameCycle_extendDomain` for adjoining a point. For splicing a point into an orbit,
a one-step statement is propagated over all integer powers by the private lemma
{forward}`TauCeti.sameCycle_zpow_of_forall_sameCycle_apply`, whose public form is
{forward}`Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply`.
{forward}`TauCeti.orbitCount_add_one_of_merge` does not go through that lemma: it exhibits the
orbits of $`\tau` as the orbits of $`\sigma` with one class removed and finishes through
{name}`Equiv.optionSubtypeNe`.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm
open scoped Finset

variable {α β : Type*}

/-- The number of orbits of the cyclic group generated by a permutation {lean}`σ`, that is, the
number of classes of {lean}`Equiv.Perm.SameCycle σ`. Every fixed point of {lean}`σ` is an orbit, so
on a finite type this counts the cycles of {lean}`σ` _together with_ its fixed points, whereas
{name}`Equiv.Perm.cycleType` records only the former. Being a {name}`Nat.card`, it is $`0` when
there are infinitely many orbits. -/
noncomputable def orbitCount (σ : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- The orbit count is the cardinality of the type of orbits. -/
theorem orbitCount_def (σ : Equiv.Perm α) :
    orbitCount σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := (rfl)

/-- The orbit count is the number of orbits of the cyclic subgroup $`\langle\sigma\rangle`. -/
theorem orbitCount_eq_natCard_orbitRelQuotient_zpowers (σ : Equiv.Perm α) :
    orbitCount σ = Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) := by
  rw [orbitCount_def]
  exact Nat.card_congr (Quotient.congrRight fun _ _ ↦ (Equiv.Perm.orbitRel_zpowers_apply σ).symm)

/-- An invariant colouring uses at most one colour per orbit. -/
theorem _root_.Equiv.Perm.card_image_invariantColouringEquiv_le_orbitCount
    {ι γ : Type*} [Fintype ι] [DecidableEq γ] (π : Perm ι) (f : Quotient (SameCycle.setoid π) → γ) :
    (Finset.univ.image (invariantColouringEquiv π f).val).card ≤ orbitCount π := by
  rw [π.card_image_invariantColouringEquiv, orbitCount_def]
  exact Finite.card_range_le f

/-- An invariant colouring uses as many colours as there are orbits exactly when its orbit labels
are injective. -/
theorem _root_.Equiv.Perm.card_image_invariantColouringEquiv_eq_orbitCount_iff
    {ι γ : Type*} [Fintype ι] [DecidableEq γ] (π : Perm ι) (f : Quotient (SameCycle.setoid π) → γ) :
    (Finset.univ.image (invariantColouringEquiv π f).val).card = orbitCount π ↔
      Function.Injective f := by
  rw [π.card_image_invariantColouringEquiv, orbitCount_def]
  have h : (Set.univ : Set (Quotient (SameCycle.setoid π))).Finite := Set.finite_univ
  simpa only [Set.image_univ, Set.injOn_univ, ← Nat.card_coe_set_eq, Nat.card_univ] using
    Set.ncard_image_iff (f := f) h

/-- Each point of {lean}`α` is its own orbit under the identity permutation. -/
@[simp]
theorem orbitCount_one : orbitCount (1 : Equiv.Perm α) = Nat.card α := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (SameCycle.setoid (1 : Perm α)))
    ⟨fun x y hxy ↦ ?_, Quotient.mk_surjective⟩)).symm
  exact sameCycle_one.mp (Quotient.eq.mp hxy)

/-- A permutation with a single orbit on a nonempty type has orbit count one. -/
theorem orbitCount_eq_one_of_forall_sameCycle [Nonempty α] {σ : Equiv.Perm α}
    (h : ∀ x y, σ.SameCycle x y) : orbitCount σ = 1 := by
  let _ : Nonempty (Quotient (SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty α))⟩
  let _ : Subsingleton (Quotient (SameCycle.setoid σ)) :=
    ⟨fun q r => Quotient.inductionOn q fun x => Quotient.inductionOn r fun y =>
      Quotient.sound (h x y)⟩
  exact Nat.card_unique

/-- A permutation of a finite type has at most one orbit exactly when any two points lie in the
same cycle. On a nonempty type this means exactly one orbit, and on the empty type there are
none. -/
theorem orbitCount_le_one_iff [Finite α] {σ : Equiv.Perm α} :
    orbitCount σ ≤ 1 ↔ ∀ x y, σ.SameCycle x y := by
  rw [orbitCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun _ x y ↦ Quotient.exact (Subsingleton.elim (Quotient.mk (SameCycle.setoid σ) x)
    (Quotient.mk _ y)), fun h ↦ ⟨fun q r ↦ Quotient.inductionOn₂ q r fun x y ↦
      Quotient.sound (h x y)⟩⟩

/-- If a permutation {lean}`σ` with more than one orbit generates, together with a set {lean}`S` of
permutations, a subgroup acting transitively, then some permutation in {lean}`S` moves some point to
a different orbit of {lean}`σ`. -/
theorem exists_not_sameCycle_apply_of_isPretransitive_closure [Nonempty α] {σ : Equiv.Perm α}
    {S : Set (Equiv.Perm α)} (hconn : MulAction.IsPretransitive (Subgroup.closure (insert σ S)) α)
    (hσ : orbitCount σ ≠ 1) : ∃ g ∈ S, ∃ x, ¬ σ.SameCycle x (g x) := by
  by_contra! h
  refine hσ (orbitCount_eq_one_of_forall_sameCycle fun x y ↦ Quotient.exact
    (apply_eq_apply_of_isPretransitive_closure (f := Quotient.mk (SameCycle.setoid σ)) ?_
      hconn x y))
  rintro g (rfl | hg) z
  · exact Quotient.sound ⟨-1, by simp⟩
  · exact (Quotient.sound (h g hg z)).symm

/-- A permutation of a finite type has at most as many orbits as there are points. -/
theorem _root_.Equiv.Perm.orbitCount_le_card [Finite α] (σ : Equiv.Perm α) :
    orbitCount σ ≤ Nat.card α :=
  Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective

/-- A permutation of a finite nonempty type has a positive number of orbits. -/
theorem _root_.Equiv.Perm.orbitCount_pos [Finite α] [Nonempty α] (σ : Equiv.Perm α) :
    0 < orbitCount σ := by
  let _ : Nonempty (Quotient (SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty α))⟩
  rw [orbitCount_def]
  exact Nat.card_pos

/-- Conjugate permutations have the same number of orbits: conjugation by {lean}`g` relabels the
points by {lean}`g`, hence relabels the orbits. -/
@[simp]
theorem orbitCount_conj (g σ : Equiv.Perm α) : orbitCount (g * σ * g⁻¹) = orbitCount σ := by
  refine (Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ)
    (rb := SameCycle.setoid (g * σ * g⁻¹)) g fun x y ↦ ?_)).symm
  have h : SameCycle (g * σ * g⁻¹) (g x) (g y) ↔ SameCycle σ x y := by
    rw [sameCycle_conj]
    simp
  exact h.symm

/-- The two products of a pair of permutations are conjugate by either factor, so a pair of points
lies in one cycle of $`\tau \cdot \sigma` exactly when their images under {lean}`σ` lie in one cycle
of $`\sigma \cdot \tau`. -/
theorem _root_.Equiv.Perm.sameCycle_mul_comm_iff (σ τ : Equiv.Perm α) {x y : α} :
    (τ * σ).SameCycle x y ↔ (σ * τ).SameCycle (σ x) (σ y) := by
  rw [show σ * τ = σ * (τ * σ) * σ⁻¹ by group, sameCycle_conj]
  simp

/-- The two products of a pair of permutations have the same number of orbits, being conjugate
by either factor. -/
theorem orbitCount_mul_comm (σ τ : Equiv.Perm α) : orbitCount (σ * τ) = orbitCount (τ * σ) := by
  rw [← orbitCount_conj σ (τ * σ)]
  group

/-- Inverting a permutation does not change its number of orbits. -/
@[simp]
theorem _root_.Equiv.Perm.orbitCount_inv (σ : Equiv.Perm α) : orbitCount σ⁻¹ = orbitCount σ := by
  exact Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ⁻¹)
    (rb := SameCycle.setoid σ) (Equiv.refl α) fun _ _ ↦ sameCycle_inv)

/-- Transporting a permutation along an equivalence of its underlying type does not change its
number of orbits. -/
@[simp]
theorem _root_.Equiv.orbitCount_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    orbitCount (e.permCongr σ) = orbitCount σ := by
  refine (Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ)
    (rb := SameCycle.setoid (e.permCongr σ)) e fun x y ↦ ?_)).symm
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hz : e.permCongr (σ ^ i) = (e.permCongr σ) ^ i := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom σ i
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hi]
  · rintro ⟨i, hi⟩
    refine ⟨i, e.injective ?_⟩
    have hz : e.permCongr (σ ^ i) = (e.permCongr σ) ^ i := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom σ i
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hi
    exact hi

/-- An involution of a linearly ordered type has one orbit for each point $`i` with $`i \le f i`:
each orbit $`\{i, f(i)\}` is represented by its least element. -/
theorem _root_.Function.Involutive.orbitCount_eq_natCard_le [LinearOrder α] {f : Equiv.Perm α}
    (hf : Function.Involutive f) : orbitCount f = Nat.card {i : α // i ≤ f i} := by
  -- each orbit `{i, f i}` is sent to its least element
  let r : α → {i : α // i ≤ f i} := fun i ↦ ⟨min i (f i), by
    rcases le_total i (f i) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h, hf i]
      exact h⟩
  have hr : Function.Surjective r := fun i ↦ ⟨i, Subtype.ext (min_eq_left i.property)⟩
  have hker (i j : α) : f.SameCycle i j ↔ r i = r j := by
    rw [hf.sameCycle_iff, Subtype.ext_iff]
    simpa only [r, eq_comm (a := j), eq_comm (a := f j), eq_comm (a := min j (f j))]
      using (hf.min_eq_min_iff (i := j) (j := i)).symm
  rw [orbitCount_def]
  exact Nat.card_congr ((Quotient.congrRight (r := SameCycle.setoid f) (r' := Setoid.ker r)
    hker).trans (Setoid.quotientKerEquivOfSurjective r hr))

/-- Rotating the second coordinate of $`\alpha \times \beta` by the same permutation {lean}`τ` over
every point of {lean}`α` has one copy of each orbit of {lean}`τ` over every point of {lean}`α`. -/
theorem orbitCount_prodCongrRight_const (τ : Equiv.Perm β) :
    orbitCount (Equiv.prodCongrRight fun _ : α ↦ τ) = Nat.card α * orbitCount τ := by
  have hsc : ∀ x y : α × β, SameCycle (Equiv.prodCongrRight fun _ : α ↦ τ) x y ↔
      (1 : Equiv.Perm α).SameCycle x.1 y.1 ∧ τ.SameCycle x.2 y.2 := fun _ _ ↦
    (sameCycle_prodCongrRight_iff _).trans (and_congr_left' sameCycle_one.symm)
  rw [orbitCount_def, Nat.card_congr ((Quotient.congr (rb := (SameCycle.setoid 1).prod
    (SameCycle.setoid τ)) (Equiv.refl _) hsc).trans (Setoid.prodQuotientEquiv _ _).symm),
    Nat.card_prod, ← orbitCount_def, ← orbitCount_def, orbitCount_one]

section Finite

variable [Fintype α] [DecidableEq α]

/-- The number of permutation orbits is the number of parts in its full cycle partition. This
identifies {name}`orbitCount`, defined from {name}`SameCycle`, with Mathlib's fixed-point-aware
cycle data. -/
theorem _root_.Equiv.Perm.orbitCount_eq_card_parts_partition (σ : Equiv.Perm α) :
    orbitCount σ = σ.partition.parts.card := by
  rw [orbitCount_def, ← Equiv.Perm.card_fullCycleType, Equiv.Perm.fullCycleType_def]

/-- If a multiset of values of {lean}`w` on a finite set {lean}`s` equals {lean}`fullCycleType σ`,
then {lean}`s` has {lean}`orbitCount σ` elements. -/
theorem _root_.Equiv.Perm.card_eq_orbitCount_of_map_eq_fullCycleType {ι : Type*}
    {s : Finset ι} {w : ι → ℕ} {σ : Equiv.Perm α}
    (h : s.val.map w = Equiv.Perm.fullCycleType σ) :
    s.card = orbitCount σ := by
  have hc := congrArg Multiset.card h
  rwa [Multiset.card_map, Finset.card_val, Equiv.Perm.fullCycleType_def,
    ← Equiv.Perm.orbitCount_eq_card_parts_partition] at hc

/-- The sign of a finite permutation is the parity of the number of points minus the number of
orbits. Fixed points contribute once to both numbers and hence do not affect the sign. -/
theorem _root_.Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card α - orbitCount σ) := by
  rw [Equiv.Perm.sign_of_parts_partition, ← orbitCount_eq_card_parts_partition]
  have hle := σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have h : Fintype.card α + orbitCount σ =
      (Fintype.card α - orbitCount σ) + 2 * orbitCount σ := by
    omega
  rw [h, pow_add, pow_mul]
  simp

/-- The sign of a finite permutation times $`(-1)^{|\alpha|}` is $`(-1)` to the number of orbits, in
any ring. -/
theorem _root_.Equiv.Perm.neg_one_pow_card_mul_sign {R : Type*} [Ring R] (σ : Equiv.Perm α) :
    (-1 : R) ^ Fintype.card α * ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ orbitCount σ := by
  have hle := σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hadd : Fintype.card α + (Fintype.card α - orbitCount σ) =
      orbitCount σ + 2 * (Fintype.card α - orbitCount σ) := by
    omega
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, hadd, pow_add, pow_mul]
  simp

/-- If $`\sigma^p = 1` for a prime {lean}`p`, every orbit of {lean}`σ` is a fixed point or has
exactly {lean}`p` points, so {lean}`p` times the number of orbits is the number of points plus
$`p - 1` times the number of fixed points. -/
theorem _root_.Equiv.Perm.mul_orbitCount_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm α} (hσ : σ ^ p = 1) :
    p * orbitCount σ = Fintype.card α + (p - 1) * #{x | σ x = x} := by
  have hfix : #{x | σ x = x} = Fintype.card α - #σ.supportFinset := by
    rw [← count_one_fullCycleType_eq_card_filter, count_one_fullCycleType]
  have hsum := σ.sum_cycleType
  rw [cycleType_of_pow_prime_eq_one hσ, Multiset.sum_replicate, smul_eq_mul] at hsum
  obtain ⟨F, hF⟩ := Nat.exists_eq_add_of_le (Finset.card_le_univ σ.supportFinset)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (Fact.out : p.Prime).pos
  rw [orbitCount_eq_card_parts_partition, card_parts_partition, hfix, hF, ← hsum]
  simp only [zero_add, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  ring

end Finite

/-- A permutation of a finite type has at least {lean}`Nat.card α / orderOf σ` orbits: every orbit
has length dividing the order of {lean}`σ`, so at most {lean}`orderOf σ` points. -/
theorem _root_.Equiv.Perm.card_le_orderOf_mul_orbitCount [Finite α] (σ : Equiv.Perm α) :
    Nat.card α ≤ orderOf σ * orbitCount σ := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, orbitCount_eq_card_parts_partition, mul_comm, ← smul_eq_mul]
  exact σ.partition.parts_sum.symm.le.trans <| Multiset.sum_le_card_nsmul _ _ fun k hk ↦
    Nat.le_of_dvd (orderOf_pos σ) (dvd_of_mem_parts_partition hk)

/-- Propagate a one-step comparison over all integer powers: if every point {lean}`x` of {lean}`β`
lies in the same {lean}`π`-cycle as its image {lean}`g x` does after one step of {lean}`σ`, then it
lies in the same {lean}`π`-cycle as its image after any number of steps, forwards or backwards. -/
private theorem sameCycle_zpow_of_forall_sameCycle_apply {π : Equiv.Perm α}
    {σ : Equiv.Perm β} {g : β → α}
    (h : ∀ x, SameCycle π (g x) (g (σ x))) (i : ℤ) (x : β) :
    SameCycle π (g x) (g ((σ ^ i) x)) := by
  have hinv : ∀ x, SameCycle π (g x) (g (σ⁻¹ x)) := fun x ↦ by
    have hx : σ (σ⁻¹ x) = x := by simp
    have hstep := h (σ⁻¹ x)
    rw [hx] at hstep
    exact hstep.symm
  have hneg : (σ : Equiv.Perm β) ^ (-1 : ℤ) = σ⁻¹ := by simp
  induction i using Int.induction_on generalizing x with
  | zero => simpa using SameCycle.refl π (g x)
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (h x).trans (ih (σ x))
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, hneg, Equiv.Perm.mul_apply]
    exact (hinv x).trans (ih (σ⁻¹ x))

/-- If a map {lean}`g` carries every point and its image under {lean}`σ` into one cycle of
{lean}`π`, then it carries each cycle of {lean}`σ` into a cycle of {lean}`π`. -/
theorem _root_.Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply {π : Equiv.Perm α}
    {σ : Equiv.Perm β} {g : β → α} (h : ∀ x, π.SameCycle (g x) (g (σ x))) {x y : β}
    (hxy : σ.SameCycle x y) : π.SameCycle (g x) (g y) := by
  obtain ⟨i, rfl⟩ := hxy
  exact sameCycle_zpow_of_forall_sameCycle_apply h i x

/-- If {lean}`τ` moves every point within its cycle of {lean}`π`, then each cycle of {lean}`τ` lies
in a cycle of {lean}`π`. -/
theorem _root_.Equiv.Perm.SameCycle.of_forall_sameCycle_apply {π τ : Equiv.Perm α}
    (h : ∀ x, π.SameCycle x (τ x)) {x y : α} (hxy : τ.SameCycle x y) : π.SameCycle x y :=
  hxy.map_of_forall_sameCycle_apply (g := id) h

/-- *Inserting points into cycles keeps one cycle per fibre.* Suppose {lean}`σ` is one cycle on
every fibre of $`f : \beta \to \iota`, and {lean}`π` preserves a map $`g : \alpha \to \iota` which
restricts to {lean}`f` along {lean}`e`. If {lean}`e` carries each step of {lean}`σ` into a cycle of
{lean}`π` and every point of {lean}`α` lies on the cycle of some $`e(x)`, then {lean}`π` is one
cycle on every fibre of {lean}`g`. This is the situation of a permutation {lean}`π` whose cycles are
those of {lean}`σ` with new points inserted between consecutive points, read through the inclusion
{lean}`e` of the old points. -/
theorem _root_.Equiv.Perm.isCycleOn_fiber_of_forall_sameCycle_apply {ι : Type*}
    {σ : Equiv.Perm β} {π : Equiv.Perm α} {e : β → α} {f : β → ι} {g : α → ι}
    (hσ : ∀ i, σ.IsCycleOn {x | f x = i}) (hg : ∀ y, g (π y) = g y)
    (hge : ∀ x, g (e x) = f x) (hstep : ∀ x, π.SameCycle (e x) (e (σ x)))
    (hcover : ∀ y, ∃ x, π.SameCycle (e x) y) (i : ι) :
    π.IsCycleOn {y | g y = i} := by
  refine ⟨π.bijOn fun y => by simp [hg], fun y hy z hz => ?_⟩
  obtain ⟨x, hx⟩ := hcover y
  obtain ⟨x', hx'⟩ := hcover z
  have hxi : f x = i := by rw [← hge, hx.apply_eq_of_apply_eq hg]; exact hy
  have hxi' : f x' = i := by rw [← hge, hx'.apply_eq_of_apply_eq hg]; exact hz
  exact hx.symm.trans
    ((SameCycle.map_of_forall_sameCycle_apply hstep ((hσ i).2 hxi hxi')).trans hx')

/-- If every permutation in a subgroup {lean}`H` moves every point within its cycle of {lean}`π`,
then {lean}`H` has at least as many orbits as {lean}`π`: each orbit of {lean}`H` lies in a cycle of
{lean}`π`. -/
theorem orbitCount_le_card_orbitRelQuotient [Finite α] {π : Equiv.Perm α}
    {H : Subgroup (Equiv.Perm α)} (hH : ∀ g ∈ H, ∀ x, π.SameCycle x (g x)) :
    orbitCount π ≤ Nat.card (MulAction.orbitRel.Quotient H α) := by
  let f : MulAction.orbitRel.Quotient H α → Quotient (SameCycle.setoid π) :=
    fun q => Quotient.liftOn' q (fun x => Quotient.mk'' x) fun a b hab => by
      apply Quotient.sound
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
      obtain ⟨g, rfl⟩ := hab
      exact (hH g g.property b).symm
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn
    exact ⟨Quotient.mk'' _, rfl⟩
  rw [orbitCount_def]
  exact Nat.card_le_card_of_surjective f hf

/-- The counting step shared by the two results below. A map $`F : \alpha \to \beta` whose fibrewise
behaviour identifies the {lean}`σ`-orbits with the {lean}`τ`-orbits, and whose image is exactly the
complement of a fixed point {lean}`p` of {lean}`τ`, exhibits {lean}`τ` as having one orbit more than
{lean}`σ`. -/
private theorem orbitCount_add_one_eq_aux {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    [Finite (Quotient (SameCycle.setoid τ))]
    {F : α → β} {p : β} (hiff : ∀ x y, SameCycle σ x y ↔ SameCycle τ (F x) (F y))
    (hne : ∀ x, F x ≠ p) (hp : τ p = p) (hsurj : ∀ y, y ≠ p → ∃ x, F x = y) :
    orbitCount σ + 1 = orbitCount τ := by
  classical
  -- The orbits of `σ` are exactly the orbits of `τ` other than the singleton `{p}`.
  have key : Quotient (SameCycle.setoid σ) ≃
      { c : Quotient (SameCycle.setoid τ) // c ≠ Quotient.mk _ p } := by
    refine Equiv.ofBijective
      (fun c ↦ ⟨Quotient.map F (fun x y hxy ↦ (hiff x y).mp hxy) c, ?_⟩) ⟨?_, ?_⟩
    · induction c using Quotient.ind with
      | _ x =>
        refine fun hx ↦ hne x ?_
        exact (Quotient.eq.mp hx).eq_of_right (by simpa [Function.IsFixedPt] using hp)
    · refine fun c d hcd ↦ ?_
      induction c using Quotient.ind with
      | _ x =>
        induction d using Quotient.ind with
        | _ y =>
          exact Quotient.sound ((hiff x y).mpr (Quotient.eq.mp (congrArg Subtype.val hcd)))
    · rintro ⟨c, hc⟩
      induction c using Quotient.ind with
      | _ y =>
        obtain ⟨x, rfl⟩ := hsurj y fun hy ↦ hc (congrArg _ hy)
        exact ⟨Quotient.mk _ x, rfl⟩
  unfold orbitCount
  rw [Nat.card_congr key,
    ← Finite.card_option (α := { c : Quotient (SameCycle.setoid τ) // c ≠ Quotient.mk _ p })]
  exact Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk (SameCycle.setoid τ) p))

/-- *Adjoining a fixed point adds one orbit.* If an injection $`f : \alpha \to \beta` intertwines
{lean}`σ : Equiv.Perm α` with {lean}`τ : Equiv.Perm β` and its image is the complement of a single
point {lean}`p`, then {lean}`p` is a fixed point of {lean}`τ` and is the only orbit of {lean}`τ`
that is not an orbit of {lean}`σ`. -/
theorem orbitCount_add_one_eq_of_semiconj {f : α → β} {p : β} {σ : Equiv.Perm α}
    {τ : Equiv.Perm β} [Finite (Quotient (SameCycle.setoid τ))]
    (hf : Function.Injective f) (hfp : ∀ x, f x ≠ p)
    (hsurj : ∀ y, y ≠ p → ∃ x, f x = y) (hcomm : Function.Semiconj f σ τ) :
    orbitCount σ + 1 = orbitCount τ := by
  -- The point `p` is missed by `f`, and `τ` preserves the image of `f`, so `τ` fixes `p`.
  have hp : τ p = p := by
    by_contra hcon
    obtain ⟨x, hx⟩ := hsurj (τ p) hcon
    refine hfp (σ⁻¹ x) (τ.injective ?_)
    rw [← hcomm (σ⁻¹ x)]
    simp [hx]
  classical
  let e : α ≃ {y : β // y ≠ p} := Equiv.ofBijective (fun x ↦ ⟨f x, hfp x⟩) ⟨
    fun x y hxy ↦ hf (Subtype.ext_iff.mp hxy), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y hy
      exact ⟨x, rfl⟩⟩
  have hτ : τ = σ.extendDomain e := by
    ext y
    by_cases hy : y = p
    · subst y
      rw [Equiv.Perm.extendDomain_apply_not_subtype]
      · exact hp
      · exact fun h ↦ h rfl
    · obtain ⟨x, rfl⟩ := hsurj y hy
      have he : (e x : β) = f x := rfl
      rw [← he, Equiv.Perm.extendDomain_apply_image]
      exact (hcomm x).symm
  refine orbitCount_add_one_eq_aux (F := f) (fun x y ↦ ?_) hfp hp hsurj
  rw [hτ]
  exact (Equiv.Perm.sameCycle_extendDomain (g := σ) (f := e)).symm

/-- *Splicing a fixed point into another orbit removes one orbit.* If {lean}`τ` fixes {lean}`p` and
$`a \ne p`, then in {lean}`τ * Equiv.swap a p` the point {lean}`p` has joined the orbit of
{lean}`a`, and no other orbit has changed. -/
theorem orbitCount_mul_swap_add_one [DecidableEq β] {τ : Equiv.Perm β}
    [Finite (Quotient (SameCycle.setoid τ))] {p a : β}
    (hp : τ p = p) (hne : a ≠ p) :
    orbitCount (τ * Equiv.swap a p) + 1 = orbitCount τ := by
  classical
  set σ : Equiv.Perm β := τ * Equiv.swap a p with hσdef
  -- The three values of `σ` that differ from those of `τ`.
  have hσp : σ p = τ a := by rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hσa : σ a = p := by rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hp]
  have hσx : ∀ x, x ≠ a → x ≠ p → σ x = τ x := fun x hxa hxp ↦ by
    rw [hσdef, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxp]
  have hτne : ∀ x, x ≠ p → τ x ≠ p := fun x hx h ↦ hx (τ.injective (h.trans hp.symm))
  -- `F` collapses `p` onto `a`, matching the `σ`-orbits with the `τ`-orbits other than `{p}`.
  set F : β → β := fun x ↦ if x = p then a else x with hFdef
  have hFp : F p = a := by simp [hFdef]
  have hFx : ∀ x, x ≠ p → F x = x := fun x hx ↦ by simp [hFdef, hx]
  have hFne : ∀ x, F x ≠ p := fun x ↦ by
    rcases eq_or_ne x p with rfl | hx
    · rw [hFp]; exact hne
    · rw [hFx x hx]; exact hx
  -- One step of `σ` keeps `F` inside a single `τ`-orbit.
  have hstep : ∀ x, SameCycle τ (F x) (F (σ x)) := by
    intro x
    rcases eq_or_ne x p with rfl | hxp
    · rw [hFp, hσp, hFx _ (hτne a hne)]
      exact sameCycle_apply_right.mpr (SameCycle.refl τ a)
    rcases eq_or_ne x a with rfl | hxa
    · rw [hFx _ hxp, hσa, hFp]
    · rw [hFx _ hxp, hσx x hxa hxp, hFx _ (hτne x hxp)]
      exact sameCycle_apply_right.mpr (SameCycle.refl τ x)
  -- One step of `τ` keeps a point inside a single `σ`-orbit.
  have hback : ∀ x, SameCycle σ x (τ x) := by
    intro x
    rcases eq_or_ne x p with rfl | hxp
    · exact ⟨0, by simp [hp]⟩
    rcases eq_or_ne x a with rfl | hxa
    · have h1 : SameCycle σ x p := ⟨1, by simpa using hσa⟩
      have h2 : SameCycle σ p (τ x) := ⟨1, by simpa using hσp⟩
      exact h1.trans h2
    · exact ⟨1, by simpa using hσx x hxa hxp⟩
  -- Every point lies in the same `σ`-orbit as its image under `F`.
  have hFsame : ∀ x, SameCycle σ x (F x) := by
    intro x
    rcases eq_or_ne x p with rfl | hx
    · rw [hFp]
      have h1 : SameCycle σ a x := ⟨1, by simpa using hσa⟩
      exact h1.symm
    · rw [hFx x hx]
  refine orbitCount_add_one_eq_aux (F := F) (fun x y ↦ ⟨?_, ?_⟩) hFne hp fun y hy ↦ ⟨y, hFx y hy⟩
  · rintro ⟨i, rfl⟩
    exact sameCycle_zpow_of_forall_sameCycle_apply hstep i x
  · rintro ⟨i, hi⟩
    have hxy : SameCycle σ (F x) (F y) := by
      refine (sameCycle_zpow_of_forall_sameCycle_apply (π := σ) (σ := τ) (g := id) hback i
        (F x)).trans ?_
      rw [id, hi]
    exact ((hFsame x).trans hxy).trans (hFsame y).symm

/-- A list of transpositions $`[(a_1, p_1), \ldots, (a_n, p_n)]` is a _swap forest_ if each factor
$`\operatorname{swap}(a_i, p_i)` moves a point $`p_i \ne a_i` that the product of the later factors
still fixes. The head of the list is the rightmost factor of the product
{lean}`fun factors : List (β × β) => (factors.reverse.map (Function.uncurry Equiv.swap)).prod`, so
each factor splices a fixed point into another orbit, as in
{name}`TauCeti.orbitCount_mul_swap_add_one`. -/
def _root_.List.IsSwapForest [DecidableEq β] : List (β × β) → Prop
  | [] => True
  | (a, p) :: factors =>
      factors.IsSwapForest ∧
        (factors.reverse.map (Function.uncurry Equiv.swap)).prod p = p ∧ a ≠ p

/-- The empty list of transpositions is a swap forest. -/
@[simp] theorem _root_.List.isSwapForest_nil [DecidableEq β] :
    ([] : List (β × β)).IsSwapForest :=
  trivial

/-- Unfolding {name}`List.IsSwapForest` at a cons: the tail is a swap forest and the new factor
moves a point $`p \ne a` fixed by the product of the tail. -/
@[simp] theorem _root_.List.isSwapForest_cons [DecidableEq β] (a p : β)
    (factors : List (β × β)) :
    ((a, p) :: factors).IsSwapForest ↔
      factors.IsSwapForest ∧
        (factors.reverse.map (Function.uncurry Equiv.swap)).prod p = p ∧ a ≠ p :=
  Iff.rfl

/-- Embedding the endpoints of a swap forest preserves the forest property. -/
theorem _root_.List.IsSwapForest.map {γ : Type*} [DecidableEq β] [DecidableEq γ]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) (e : β ↪ γ) :
    (factors.map (fun factor ↦ (e factor.1, e factor.2))).IsSwapForest := by
  have hprod : ∀ (pairs : List (β × β)) (x : β),
      (pairs.map (fun factor ↦ Equiv.swap (e factor.1) (e factor.2))).prod (e x) =
        e ((pairs.map (Function.uncurry Equiv.swap)).prod x) := by
    intro pairs x
    induction pairs with
    | nil => simp
    | cons factor pairs ih =>
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        rw [ih, ← e.injective.map_swap]
        rfl
  induction factors with
  | nil => simp
  | cons factor factors ih =>
      rcases factor with ⟨a, p⟩
      simp only [List.map_cons, List.isSwapForest_cons]
      refine ⟨ih hforest.1, ?_, fun h ↦ hforest.2.2 (e.injective h)⟩
      simpa only [← List.map_reverse, List.map_map, Function.comp_def,
        Function.uncurry_def] using
        (hprod factors.reverse p).trans (congrArg e hforest.2.1)

/-- *A swap forest splices fixed points into a permutation.* If the permutation fixes the
second endpoint of every factor, multiplying by the forest removes one orbit per factor. -/
theorem _root_.List.IsSwapForest.orbitCount_mul_add_length [DecidableEq β] [Finite β]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) (τ : Equiv.Perm β)
    (hfix : ∀ factor ∈ factors, τ factor.2 = factor.2) :
    orbitCount (τ * (factors.reverse.map (Function.uncurry Equiv.swap)).prod) +
      factors.length = orbitCount τ := by
  induction factors with
  | nil => simp
  | cons factor factors ih =>
      rcases factor with ⟨a, p⟩
      have hfixed : (τ * (factors.reverse.map (Function.uncurry Equiv.swap)).prod) p = p := by
        rw [Equiv.Perm.mul_apply, hforest.2.1]
        exact hfix (a, p) (by simp)
      have hstep := orbitCount_mul_swap_add_one hfixed hforest.2.2
      have htail := ih hforest.1 (fun factor hf ↦ hfix factor (List.mem_cons_of_mem _ hf))
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Function.uncurry_apply_pair, List.length_cons, mul_assoc] at hstep ⊢
      omega

/-- *A swap forest removes one orbit per factor.* The product of a swap forest of $`n`
transpositions on a finite type has $`n` orbits fewer than the identity. -/
theorem _root_.List.IsSwapForest.orbitCount_add_length [DecidableEq β] [Finite β]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) :
    orbitCount (factors.reverse.map (Function.uncurry Equiv.swap)).prod + factors.length =
      Nat.card β := by
  simpa [orbitCount_one] using hforest.orbitCount_mul_add_length 1 (by simp)

/-- *A swap forest splices fixed points on the left.* If a permutation fixes the second
endpoint of every factor, multiplying by the factors in their listed order removes one orbit
per factor. -/
theorem _root_.List.IsSwapForest.orbitCount_prod_mul_add_length [DecidableEq β] [Finite β]
    {factors : List (β × β)} (hforest : factors.IsSwapForest) (τ : Equiv.Perm β)
    (hfix : ∀ factor ∈ factors, τ factor.2 = factor.2) :
    orbitCount ((factors.map (Function.uncurry Equiv.swap)).prod * τ) + factors.length =
      orbitCount τ := by
  have hfix' : ∀ factor ∈ factors, τ⁻¹ factor.2 = factor.2 := by
    intro factor hf
    apply τ.injective
    simp [hfix factor hf]
  have hcount := hforest.orbitCount_mul_add_length τ⁻¹ hfix'
  have hprod : (factors.reverse.map (Function.uncurry Equiv.swap)).prod =
      (factors.map (Function.uncurry Equiv.swap)).prod⁻¹ := by
    rw [List.map_reverse, List.prod_reverse_noncomm, List.map_map]
    simp only [Function.comp_def, Function.uncurry_def, Equiv.swap_inv]
  rw [hprod, ← mul_inv_rev, Equiv.Perm.orbitCount_inv, Equiv.Perm.orbitCount_inv] at hcount
  exact hcount

/-- *Merging two orbits removes one orbit.* If every orbit of {lean}`σ` is contained in an orbit of
{lean}`τ`, if two points {lean}`a` and {lean}`b` lying in different orbits of {lean}`σ` lie in one
orbit of {lean}`τ`, and if no orbit of {lean}`τ` merges more than those two, then {lean}`τ` has
exactly one orbit fewer than {lean}`σ`. The last hypothesis is the honest content: without it
nothing stops {lean}`τ` from gluing the orbits of {lean}`σ` wholesale. -/
theorem orbitCount_add_one_of_merge {σ τ : Equiv.Perm α}
    [Finite (Quotient (SameCycle.setoid σ))] {a b : α}
    (hle : ∀ {u v : α}, SameCycle σ u v → SameCycle τ u v)
    (hmerge : ∀ {u v : α}, SameCycle τ u v → SameCycle σ u v ∨
      ((SameCycle σ u a ∨ SameCycle σ u b) ∧ (SameCycle σ v a ∨ SameCycle σ v b)))
    (hab : SameCycle τ a b) (hnab : ¬ SameCycle σ a b) :
    orbitCount τ + 1 = orbitCount σ := by
  classical
  -- The orbits of `τ` are the orbits of `σ` other than the orbit of `b`, which has been absorbed
  -- into the orbit of `a`.
  have key : {c : Quotient (SameCycle.setoid σ) // c ≠ Quotient.mk _ b} ≃
      Quotient (SameCycle.setoid τ) := by
    refine Equiv.ofBijective (fun c ↦ Quotient.map id (fun _ _ h ↦ hle h) c.val) ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      obtain ⟨v, rfl⟩ := Quotient.exists_rep d
      have hub : ¬ SameCycle σ u b := fun h ↦ hc (Quotient.sound h)
      have hvb : ¬ SameCycle σ v b := fun h ↦ hd (Quotient.sound h)
      refine Subtype.ext (Quotient.sound ?_)
      rcases hmerge (Quotient.exact hcd) with huv | ⟨hu, hv⟩
      · exact huv
      · exact (hu.resolve_right hub).trans (hv.resolve_right hvb).symm
    · intro c
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      by_cases hzb : SameCycle σ z b
      · exact ⟨⟨Quotient.mk _ a, fun h ↦ hnab (Quotient.exact h)⟩,
          Quotient.sound (hab.trans (hle hzb).symm)⟩
      · exact ⟨⟨Quotient.mk _ z, fun h ↦ hzb (Quotient.exact h)⟩, rfl⟩
  unfold orbitCount
  rw [← Nat.card_congr key, ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk (SameCycle.setoid σ) b))

end TauCeti
