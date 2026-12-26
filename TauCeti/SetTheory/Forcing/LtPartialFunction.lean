/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.Order.PFilter.Generic
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.Distributive
public import TauCeti.SetTheory.Forcing.FinitePartialFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial functions of size less than $`\kappa` and collapse forcing

For a cardinal $`\kappa` and values $`\beta : \iota \to \operatorname{Type} v`, a *partial function
of size less than $`\kappa`* assigns a value in $`\beta i` to each coordinate $`i` of a domain with
fewer than $`\kappa` coordinates. Ordered by reverse extension these form a forcing preorder,
Kunen's $`\operatorname{Fn}(I, J, \kappa)`. The case {forward_lean}`κ = ℵ₀` is the forcing of finite
partial functions, presented by finite maps in {name}`TauCeti.Forcing.FinitePartialFunction`; the
two presentations are order isomorphic
({forward}`TauCeti.Forcing.FinitePartialFunction.orderIsoLtPartialFunction`). The *collapse*
$`\operatorname{Col}(\kappa, \lambda)`, for a regular infinite cardinal $`\kappa` and a set
$`\lambda`, is the case of the coordinates
{forward_lean (ns := TauCeti.Forcing)}`(κ : Cardinal).ord.ToType` and the constant values
$`\lambda`: partial functions from $`\kappa` to $`\lambda` whose domains have cardinality less than
$`\kappa`. This is the convention used here.

As for finite conditions, $`q \le p` means that $`q` extends $`p`: every value $`p` assigns is
assigned by $`q`. Two conditions *agree* when they take the same value at every coordinate both
decide. Conditions with a common strengthening agree, and for infinite $`\kappa` agreeing conditions
have one, their union.

The point of the size bound is *closure*. For a regular $`\kappa`, the union of fewer than $`\kappa`
domains each of size less than $`\kappa` again has size less than $`\kappa`. So fewer than $`\kappa`
pairwise compatible conditions have a greatest lower bound, their union, and the forcing is
$`<\kappa`-closed. By {name}`TauCeti.Forcing.IsLtClosed.isLtDistributive` it is then
$`<\kappa`-distributive. Through a completion map,
{name (scope := "TauCeti.SetTheory.Forcing.BName.Distributive")}`TauCeti.Forcing.CompletionMap.exists_le_forall_le_eqVal_toBName`
turns this into the statement that the forcing adds no new sequences of ground objects of length
less than $`\kappa`: below a condition forcing fewer than $`\kappa` names into ground sets, the
conditions deciding all of them are dense.

The union of a filter of conditions is a partial function. Two families of requirements control its
shape. For infinite $`\kappa`, the requirement to decide a coordinate with a nonempty set of values
is dense, and a filter meets all of them exactly when its union is total. With constant values $`A`
and at least $`\kappa` coordinates, the requirement to take a prescribed value somewhere is also
dense, and a filter meeting these has a union onto $`A`. For the collapse
$`\operatorname{Col}(\kappa, \lambda)` the union of a filter meeting both families is a surjection
from $`\kappa` onto $`\lambda`. When the cardinality of $`\lambda` exceeds $`\kappa` no such filter
exists, since its union would map $`\kappa` onto $`\lambda`; for an ordinal $`\lambda \ge \kappa`
this is a comparison of cardinalities, not of ordinals. So these theorems are about filters that are
generic only over a ground model $`M`: there $`\kappa` and $`\lambda` are compared by the cardinals
of $`M`, and when the cardinality of $`\lambda` in $`M` exceeds $`\kappa` the generic filter
collapses $`\lambda` to $`\kappa`. The theorems assume only that the filter meets the stated tests,
with no model or countability assumption.

## Main definitions

* {forward_lean}`TauCeti.Forcing.LtPartialFunction κ β`: partial functions of size less than
  $`\kappa`.
* {forward}`TauCeti.Forcing.LtPartialFunction.lookup` and
  {forward (full := TauCeti.Forcing.LtPartialFunction.dom)}`dom`: the value at a coordinate and the
  domain.
* {forward}`TauCeti.Forcing.LtPartialFunction.Agree`: agreement on the common domain.
* {forward}`TauCeti.Forcing.LtPartialFunction.sUnion`: the union of a set of conditions, as a
  partial function.

## Main results

* {forward}`TauCeti.Forcing.LtPartialFunction.le_def`: the forcing order by lookups.
* {forward}`TauCeti.Forcing.LtPartialFunction.exists_le_le_iff_agree`: for infinite $`\kappa`, two
  conditions are compatible exactly when they agree.
* {forward}`TauCeti.Forcing.LtPartialFunction.exists_isGLB_range`: for regular $`\kappa`, fewer than
  $`\kappa` pairwise compatible conditions have a greatest lower bound.
* {forward}`TauCeti.Forcing.LtPartialFunction.isLtClosed`,
  {forward}`TauCeti.Forcing.LtPartialFunction.isLtDistributive`: for regular $`\kappa`, the forcing
  is $`<\kappa`-closed, hence $`<\kappa`-distributive.
* {forward}`TauCeti.Forcing.LtPartialFunction.isCoinitial_setOf_mem_dom`,
  {forward}`TauCeti.Forcing.LtPartialFunction.isGeneric_range_setOf_mem_dom_iff`: the coordinate
  requirements are dense, and a filter meets them all exactly when its union is total.
* {forward}`TauCeti.Forcing.LtPartialFunction.isCoinitial_setOf_exists_lookup_eq_some`,
  {forward}`TauCeti.Forcing.LtPartialFunction.exists_surjective_sUnion_eq_some`: the range
  requirements are dense, and a filter meeting them and the coordinate requirements has a union onto
  the values.
* {forward}`TauCeti.Forcing.FinitePartialFunction.orderIsoLtPartialFunction`: finite partial
  functions are the partial functions of size less than {forward_lean}`ℵ₀`.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, North-Holland (1980), Chapter
  VII, §6 (the forcings $`\operatorname{Fn}(I, J, \kappa)` of partial functions of size less than
  $`\kappa`, and their closure for regular $`\kappa`).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 15 ($`\kappa`-closed
  forcing and the collapse $`\operatorname{Col}(\kappa, \lambda)`).
-/

public section

open Cardinal Set Order

universe u v

namespace TauCeti.Forcing

/-- A *partial function of size less than {lean}`κ`*: an assignment of a value in $`\beta i` to each
coordinate $`i` of a domain with fewer than {lean}`κ` coordinates, as a forcing condition. -/
structure LtPartialFunction (κ : Cardinal.{u}) {ι : Type u} (β : ι → Type v) where
  /-- The value at each coordinate: {forward_lean}`some b` on the domain, {name}`none` off it. -/
  lookup : (i : ι) → Option (β i)
  /-- The domain has fewer than {lean}`κ` coordinates. -/
  mk_lt : #{i | (lookup i).isSome} < κ

namespace LtPartialFunction

variable {κ : Cardinal.{u}} {ι : Type u} {β : ι → Type v}
variable {p q r : LtPartialFunction κ β} {i : ι} {b : β i}

/-- Conditions are determined by their lookups. -/
@[ext]
theorem ext (h : ∀ i, p.lookup i = q.lookup i) : p = q := by
  cases p; cases q
  congr
  exact funext h

/-! ### The domain -/

/-- The *domain* of a condition: the coordinates it decides. -/
def dom (p : LtPartialFunction κ β) : Set ι :=
  {i | (p.lookup i).isSome}

/-- A coordinate is in the domain exactly when the condition takes a value there. -/
@[simp]
theorem mem_dom : i ∈ p.dom ↔ (p.lookup i).isSome :=
  Iff.rfl

/-- A coordinate is in the domain exactly when the condition takes some value there. -/
theorem mem_dom_iff_exists : i ∈ p.dom ↔ ∃ b, p.lookup i = some b :=
  Option.isSome_iff_exists

/-- A condition is undefined exactly at the coordinates outside its domain. -/
@[grind =]
theorem lookup_eq_none_iff : p.lookup i = none ↔ i ∉ p.dom := by
  simp

/-- The domain of a condition has fewer than {lean}`κ` coordinates. -/
theorem mk_dom_lt (p : LtPartialFunction κ β) : #p.dom < κ :=
  p.mk_lt

/-- When there are at least {lean}`κ` coordinates, every condition leaves some coordinate undecided.
-/
theorem exists_notMem_dom (hι : κ ≤ #ι) (p : LtPartialFunction κ β) : ∃ i, i ∉ p.dom := by
  by_contra! h
  refine (p.mk_dom_lt.trans_le hι).ne ?_
  rw [eq_univ_of_forall h, mk_univ]

/-! ### The forcing order -/

/-- The *forcing order*, reverse extension: $`q \le p` when every value $`p` assigns is assigned by
$`q`. -/
instance instPartialOrder : PartialOrder (LtPartialFunction κ β) where
  le q p := ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → q.lookup i = some b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₁ (h₂ h)
  le_antisymm p q h₁ h₂ := ext fun i => by
    cases hp : p.lookup i with
    | some b => exact (h₂ hp).symm
    | none =>
      cases hq : q.lookup i with
      | none => rfl
      | some b => exact absurd (h₁ hq) (by simp [hp])

/-- The forcing order by lookups: $`q \le p` when every value {lean}`p` assigns is assigned by
{lean}`q`. -/
theorem le_def : q ≤ p ↔ ∀ ⦃i⦄ ⦃b : β i⦄, p.lookup i = some b → q.lookup i = some b :=
  Iff.rfl

/-- A stronger condition decides every coordinate the weaker one decides. -/
theorem dom_anti (h : q ≤ p) : p.dom ⊆ q.dom := fun _ hi => by
  obtain ⟨b, hb⟩ := mem_dom_iff_exists.1 hi
  exact mem_dom_iff_exists.2 ⟨b, le_def.1 h hb⟩

/-- A stronger condition takes the values of the weaker one on the domain of the weaker one. -/
theorem lookup_eq_of_le (h : q ≤ p) (hi : i ∈ p.dom) : q.lookup i = p.lookup i := by
  obtain ⟨b, hb⟩ := mem_dom_iff_exists.1 hi
  rw [hb, le_def.1 h hb]

/-! ### Agreement -/

/-- Two conditions *agree* when they assign the same value at every coordinate both decide. -/
def Agree (p q : LtPartialFunction κ β) : Prop :=
  ∀ ⦃i⦄ ⦃b b' : β i⦄, p.lookup i = some b → q.lookup i = some b' → b = b'

/-- Agreement, restated. -/
theorem agree_iff : p.Agree q ↔
    ∀ ⦃i⦄ ⦃b b' : β i⦄, p.lookup i = some b → q.lookup i = some b' → b = b' :=
  Iff.rfl

/-- Every condition agrees with itself. -/
@[refl]
theorem Agree.refl (p : LtPartialFunction κ β) : p.Agree p :=
  fun _ _ _ hb hb' => Option.some.inj (hb.symm.trans hb')

/-- Agreement is symmetric. -/
theorem Agree.symm (h : p.Agree q) : q.Agree p :=
  fun _ _ _ hq hp => (h hp hq).symm

/-- Two conditions with a common strengthening agree. -/
theorem agree_of_le_of_le (hp : r ≤ p) (hq : r ≤ q) : p.Agree q :=
  fun _ _ _ hb hb' => Option.some.inj ((le_def.1 hp hb).symm.trans (le_def.1 hq hb'))

/-! ### Unions -/

open Classical in
/-- The *union* of a set {lean}`G` of conditions, as a partial function: its value at {lean}`i` is a
value that some member of {lean}`G` assigns to {lean}`i`, and it is undefined at {lean}`i` when no
member of {lean}`G` decides {lean}`i`. When the members of {lean}`G` agree pairwise, for instance
when {lean}`G` is a filter, this value is unique
({forward}`TauCeti.Forcing.LtPartialFunction.sUnion_eq_some_iff`). -/
noncomputable def sUnion (G : Set (LtPartialFunction κ β)) (i : ι) : Option (β i) :=
  if h : ∃ b : β i, ∃ p ∈ G, p.lookup i = some b then some h.choose else none

variable {G : Set (LtPartialFunction κ β)}

/-- The union of a set of conditions is defined exactly at the coordinates some member decides. -/
@[simp]
theorem isSome_sUnion_iff : (sUnion G i).isSome ↔ ∃ p ∈ G, i ∈ p.dom := by
  simp only [sUnion, mem_dom_iff_exists]
  split_ifs with h
  · obtain ⟨b, p, hp, hb⟩ := h
    simpa using ⟨p, hp, b, hb⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    exact fun p hp b hb => h ⟨b, p, hp, hb⟩

/-- The coordinates at which the union of a set of conditions is defined are the union of the
domains of its members. -/
theorem setOf_isSome_sUnion : {i | (sUnion G i).isSome} = ⋃ p ∈ G, p.dom := by
  ext i
  simp [-mem_dom, isSome_sUnion_iff]

/-- The union of a set of conditions is undefined exactly at the coordinates no member decides. -/
@[simp]
theorem sUnion_eq_none_iff : sUnion G i = none ↔ ∀ p ∈ G, i ∉ p.dom := by
  rw [← Option.not_isSome_iff_eq_none, isSome_sUnion_iff]
  simp

/-- *The union of an agreeing set of conditions.* When the members of {lean}`G` agree pairwise, the
union of {lean}`G` assigns {lean}`b` to {lean}`i` exactly when some member of {lean}`G` does. -/
theorem sUnion_eq_some_iff (hG : ∀ p ∈ G, ∀ q ∈ G, p.Agree q) :
    sUnion G i = some b ↔ ∃ p ∈ G, p.lookup i = some b := by
  rw [sUnion]
  split_ifs with hc
  · rw [Option.some_inj]
    obtain ⟨q, hq, hqb⟩ := hc.choose_spec
    exact ⟨fun h => ⟨q, hq, h ▸ hqb⟩, fun ⟨p, hp, hpb⟩ => hG q hq p hp hqb hpb⟩
  · simp only [false_iff]
    exact fun ⟨p, hp, hpb⟩ => hc ⟨b, p, hp, hpb⟩

/-- The members of a linked set of conditions agree pairwise. -/
theorem agree_of_isLinked (hG : G.IsLinked) : ∀ p ∈ G, ∀ q ∈ G, p.Agree q := fun p hp q hq => by
  obtain ⟨r, hrp, hrq⟩ := Set.isLinked_iff.1 hG p hp q hq
  exact agree_of_le_of_le hrp hrq

/-- The union of a linked set of conditions takes every value its members assign. -/
theorem sUnion_eq_some_of_mem (hG : G.IsLinked) (hp : p ∈ G) (h : p.lookup i = some b) :
    sUnion G i = some b :=
  (sUnion_eq_some_iff (agree_of_isLinked hG)).2 ⟨p, hp, h⟩

/-- A pairwise agreeing set of conditions whose union has a domain of size less than {lean}`κ` has
its union as greatest lower bound. -/
private theorem isGLB_of_mk_lt (hG : ∀ p ∈ G, ∀ q ∈ G, p.Agree q)
    (hlt : #{i | (sUnion G i).isSome} < κ) : IsGLB G ⟨sUnion G, hlt⟩ :=
  ⟨fun _ hp => le_def.2 fun _ _ hb => (sUnion_eq_some_iff hG).2 ⟨_, hp, hb⟩,
    fun _ hr => le_def.2 fun _ _ hb => by
      obtain ⟨p, hp, hpb⟩ := (sUnion_eq_some_iff hG).1 hb
      exact le_def.1 (hr hp) hpb⟩

/-- *Compatibility is agreement.* For infinite {lean}`κ`, two conditions have a common strengthening
exactly when they agree; their union is then one. -/
theorem exists_le_le_iff_agree (hκ : ℵ₀ ≤ κ) : (∃ r, r ≤ p ∧ r ≤ q) ↔ p.Agree q := by
  refine ⟨fun ⟨r, hrp, hrq⟩ => agree_of_le_of_le hrp hrq, fun h => ?_⟩
  have hG : ∀ s ∈ ({p, q} : Set _), ∀ t ∈ ({p, q} : Set _), s.Agree t := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro s (rfl | rfl) t (rfl | rfl)
    exacts [.refl _, h, h.symm, .refl _]
  have hlt : #{i | (sUnion {p, q} i).isSome} < κ := by
    rw [setOf_isSome_sUnion, biUnion_pair]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ p.mk_dom_lt q.mk_dom_lt)
  have hglb := isGLB_of_mk_lt hG hlt
  exact ⟨_, hglb.1 (mem_insert p _), hglb.1 (mem_insert_of_mem p rfl)⟩

/-- *Fewer than {lean}`κ` compatible conditions have a greatest lower bound.* For a regular cardinal
{lean}`κ`, a pairwise compatible family of fewer than {lean}`κ` conditions has a greatest lower
bound, the union of its members. -/
theorem exists_isGLB_range (hκ : κ.IsRegular) {J : Type u} (hJ : #J < κ)
    {f : J → LtPartialFunction κ β} (hf : (range f).IsLinked) : ∃ q, IsGLB (range f) q := by
  -- The domain of the union is the union of fewer than `κ` domains of size less than `κ`.
  have hlt : #{i | (sUnion (range f) i).isSome} < κ := by
    rw [setOf_isSome_sUnion, biUnion_range, card_iUnion_lt_iff_forall_of_isRegular hκ hJ]
    exact fun j => (f j).mk_dom_lt
  exact ⟨_, isGLB_of_mk_lt (agree_of_isLinked hf) hlt⟩

/-- *Closure.* For a regular cardinal {lean}`κ`, partial functions of size less than {lean}`κ` form
a $`<\kappa`-closed forcing: every descending sequence of fewer than {lean}`κ` conditions has a
lower bound. -/
theorem isLtClosed (hκ : κ.IsRegular) : IsLtClosed κ (LtPartialFunction κ β) := by
  refine isLtClosed_iff.2 fun J _ _ _ hJ f hf => ?_
  -- Members of a descending sequence are comparable, hence compatible.
  have hlinked : (range f).IsLinked := by
    refine Set.isLinked_iff.2 ?_
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    rcases le_total j k with hjk | hkj
    exacts [⟨f k, hf hjk, le_rfl⟩, ⟨f j, le_rfl, hf hkj⟩]
  obtain ⟨q, hq⟩ := exists_isGLB_range hκ hJ hlinked
  exact ⟨q, fun j => hq.1 (mem_range_self j)⟩

/-- *Distributivity.* For a regular cardinal {lean}`κ`, partial functions of size less than
{lean}`κ` form a $`<\kappa`-distributive forcing: the intersection of fewer than {lean}`κ` dense
lower sets is dense. -/
theorem isLtDistributive (hκ : κ.IsRegular) : IsLtDistributive κ (LtPartialFunction κ β) :=
  (isLtClosed hκ).isLtDistributive

/-! ### Extension at a fresh coordinate -/

/-- For infinite {lean}`κ`, a condition extends to one taking any prescribed value at a coordinate
it leaves undecided. -/
theorem exists_le_lookup_eq_some (hκ : ℵ₀ ≤ κ) (hi : i ∉ p.dom) (b : β i) :
    ∃ q ≤ p, q.lookup i = some b := by
  classical
  have hdom : {j | (Function.update p.lookup i (some b) j).isSome} = insert i p.dom := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [Function.update_of_ne, *]
  have hlt : #{j | (Function.update p.lookup i (some b) j).isSome} < κ := by
    rw [hdom]
    exact mk_insert_le.trans_lt (add_lt_of_lt hκ p.mk_dom_lt (one_lt_aleph0.trans_le hκ))
  refine ⟨⟨_, hlt⟩, le_def.2 fun j c hc => ?_, Function.update_self ..⟩
  rcases eq_or_ne j i with rfl | hj
  · exact absurd (mem_dom_iff_exists.2 ⟨c, hc⟩) hi
  · simpa [Function.update_of_ne hj] using hc

/-! ### Coordinate requirements and totality -/

/-- The conditions deciding a coordinate form a lower set. -/
theorem isLowerSet_setOf_mem_dom (i : ι) : IsLowerSet {p : LtPartialFunction κ β | i ∈ p.dom} :=
  fun _ _ hqp hp => dom_anti hqp hp

/-- *Coordinate requirements are dense.* For infinite {lean}`κ` and nonempty {lean}`β i`, every
condition has a strengthening deciding {lean}`i`. -/
theorem isCoinitial_setOf_mem_dom (hκ : ℵ₀ ≤ κ) (i : ι) [Nonempty (β i)] :
    IsCoinitial {p : LtPartialFunction κ β | i ∈ p.dom} := by
  intro p
  by_cases hi : i ∈ p.dom
  · exact ⟨p, hi, le_rfl⟩
  · obtain ⟨q, hqp, hq⟩ := exists_le_lookup_eq_some hκ hi (Classical.arbitrary (β i))
    exact ⟨q, by simp [hq], hqp⟩

/-- *Generic unions are total.* A filter is generic for the coordinate requirements exactly when
its union is total. -/
theorem isGeneric_range_setOf_mem_dom_iff (G : PFilter (LtPartialFunction κ β)) :
    G.IsGeneric (range fun i : ι => {p : LtPartialFunction κ β | i ∈ p.dom}) ↔
      ∀ i, (sUnion (G : Set (LtPartialFunction κ β)) i).isSome := by
  simp only [PFilter.isGeneric_range, isSome_sUnion_iff, mem_ofPred_eq, SetLike.mem_coe]

/-! ### Range requirements and surjectivity -/

section Range

variable {A : Type v}

/-- The conditions taking the value {lean}`a` at some coordinate form a lower set. -/
theorem isLowerSet_setOf_exists_lookup_eq_some (a : A) :
    IsLowerSet {p : LtPartialFunction κ (fun _ : ι => A) | ∃ i, p.lookup i = some a} :=
  fun _ _ hqp ⟨i, hi⟩ => ⟨i, le_def.1 hqp hi⟩

/-- *Range requirements are dense.* For infinite {lean}`κ` and at least {lean}`κ` coordinates, every
condition has a strengthening taking a prescribed value somewhere. -/
theorem isCoinitial_setOf_exists_lookup_eq_some (hκ : ℵ₀ ≤ κ) (hι : κ ≤ #ι) (a : A) :
    IsCoinitial {p : LtPartialFunction κ (fun _ : ι => A) | ∃ i, p.lookup i = some a} := by
  intro p
  obtain ⟨i, hi⟩ := p.exists_notMem_dom hι
  obtain ⟨q, hqp, hq⟩ := exists_le_lookup_eq_some hκ hi a
  exact ⟨q, ⟨i, hq⟩, hqp⟩

/-- *Generic unions take every value.* A filter generic for the range requirements has a union
taking every value. -/
theorem exists_sUnion_eq_some_of_isGeneric (G : PFilter (LtPartialFunction κ fun _ : ι => A))
    (hG : G.IsGeneric (range fun a : A =>
      {p : LtPartialFunction κ (fun _ : ι => A) | ∃ i, p.lookup i = some a})) (a : A) :
    ∃ i, sUnion (G : Set (LtPartialFunction κ fun _ : ι => A)) i = some a := by
  obtain ⟨p, hp, i, hi⟩ := PFilter.isGeneric_range.1 hG a
  exact ⟨i, sUnion_eq_some_of_mem G.isCentered.isLinked hp hi⟩

/-- *Generic surjections.* A filter generic for the coordinate and the range requirements has as
union a total function onto the values. For the collapse, with coordinates {lean}`κ.ord.ToType`,
this is a surjection from {lean}`κ` onto the set of values. -/
theorem exists_surjective_sUnion_eq_some (G : PFilter (LtPartialFunction κ fun _ : ι => A))
    (hdom : G.IsGeneric (range fun i : ι =>
      {p : LtPartialFunction κ (fun _ : ι => A) | i ∈ p.dom}))
    (hran : G.IsGeneric (range fun a : A =>
      {p : LtPartialFunction κ (fun _ : ι => A) | ∃ i, p.lookup i = some a})) :
    ∃ g : ι → A, Function.Surjective g ∧
      ∀ i, sUnion (G : Set (LtPartialFunction κ fun _ : ι => A)) i = some (g i) := by
  have htot := (isGeneric_range_setOf_mem_dom_iff G).1 hdom
  refine ⟨fun i => (sUnion (G : Set (LtPartialFunction κ fun _ : ι => A)) i).get (htot i),
    fun a => ?_, fun i => by simp⟩
  obtain ⟨i, hi⟩ := exists_sUnion_eq_some_of_isGeneric G hran a
  exact ⟨i, by simp [hi]⟩

end Range

end LtPartialFunction

/-! ### Finite partial functions -/

namespace FinitePartialFunction

variable {ι : Type u} {β : ι → Type v} [DecidableEq ι]

/-- *Finite partial functions are the partial functions of size less than {lean}`ℵ₀`.* The two
presentations of the finite conditions, by finite maps and by lookups, are order isomorphic. -/
noncomputable def orderIsoLtPartialFunction :
    FinitePartialFunction β ≃o LtPartialFunction ℵ₀ β where
  toFun p := ⟨p.lookup, mk_set_lt_aleph0_iff.2 <| p.keys.finite_toSet.subset fun _ hi =>
    mem_keys.2 hi⟩
  invFun q := ⟨Finmap.keysLookupEquiv.symm
    ⟨((mk_set_lt_aleph0_iff.1 q.mk_dom_lt).toFinset, q.lookup), fun _ => by simp⟩⟩
  left_inv p := ext fun i => by simp
  right_inv q := LtPartialFunction.ext fun i => by simp
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, LtPartialFunction.le_def, le_def]

/-- The partial function of size less than {lean}`ℵ₀` of a finite partial function has the same
lookups. -/
@[simp]
theorem lookup_orderIsoLtPartialFunction (p : FinitePartialFunction β) (i : ι) :
    (orderIsoLtPartialFunction p).lookup i = p.lookup i :=
  (rfl)

/-- The finite partial function of a partial function of size less than {lean}`ℵ₀` has the same
lookups. -/
@[simp]
theorem lookup_orderIsoLtPartialFunction_symm (q : LtPartialFunction ℵ₀ β) (i : ι) :
    (orderIsoLtPartialFunction.symm q).lookup i = q.lookup i := by
  simp [orderIsoLtPartialFunction]

/-- The partial function of size less than {lean}`ℵ₀` of a finite partial function has the same
domain. -/
@[simp]
theorem dom_orderIsoLtPartialFunction (p : FinitePartialFunction β) :
    (orderIsoLtPartialFunction p).dom = ↑p.keys := by
  ext i
  simp [mem_keys]

/-- The finite partial function of a partial function of size less than {lean}`ℵ₀` has the same
domain. -/
@[simp]
theorem coe_keys_orderIsoLtPartialFunction_symm (q : LtPartialFunction ℵ₀ β) :
    (↑(orderIsoLtPartialFunction.symm q).keys : Set ι) = q.dom := by
  ext i
  simp [mem_keys]

end FinitePartialFunction

end TauCeti.Forcing
