/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Order.SuccPred.Nat
import scripts.DocRoles

set_option doc.verso true

/-!
# Monotonicity on sets: point updates, grids and two-sided minima

No function is both strictly monotone and strictly antitone on a set with two points
({forward}`Set.Nontrivial.not_strictMonoOn_and_strictAntiOn`).

Redefining a function at a single point $`a` keeps it strictly monotone on a set $`s` as long as the
new value lies strictly between the values at the points of $`s` on either side of $`a`
({forward}`StrictMonoOn.update`). For instance, a crossing time may be moved along a parameter
interval containing no other crossing time without changing the order of the crossings.

Likewise, redefining a monotone (antitone) function at a single point keeps it monotone (antitone)
as long as the new value lies between its values on either side ({forward}`Monotone.update`,
{forward}`Antitone.update`).

A function strictly monotone on $`s` maps the part of $`s` above $`a \in s` onto the part of
$`f '' s` above $`f(a)` ({forward}`StrictMonoOn.image_Ioi_inter`).

The consecutive intervals $`[f(i), f(i + 1)]`, $`i < n`, of a grid $`f` monotone through its last
point $`f(n)` follow one another: of two distinct ones, one ends before the other starts
({forward}`MonotoneOn.pairwise_succ_le_or_succ_le`). For a monotone $`\mathbb{Z}`-indexed sequence,
a point strictly inside one of these intervals lies in no other
({forward}`Monotone.mem_Icc_iff_eq_of_mem_Ioo`). For a monotone $`\mathbb{N}`-indexed sequence, a
point between two of its values that is not itself a value lies strictly inside one of these
intervals ({forward}`Monotone.exists_mem_Ioo_of_mem_Ioo`).

A decreasing surjection of a closed interval $`[a, b]` onto itself exchanges its endpoints
({forward}`Antitone.coe_apply_eq_left_of_surjective`,
{forward}`Antitone.coe_apply_eq_right_of_surjective`).

A strictly increasing family indexed by an order without a maximum lies strictly below exactly
its upper bounds ({forward}`StrictMono.forall_lt_iff_mem_upperBounds_range`).

An injective function is weakly increasing on every level set of a map $`f` exactly when it is
strictly increasing on every level set of $`f`
({forward}`Function.Injective.forall_le_imp_le_iff_forall_lt_imp_lt`).

A monotone map applied coordinatewise is monotone on functions ({forward}`Monotone.comp_left`), so
Mathlib's {name}`Monotone.mapsTo_Icc`, {name}`Monotone.map_isLeast` and
{name}`Monotone.map_isGreatest` apply to it: it maps the box $`[l, u]` into
$`[f \circ l, f \circ u]`, attaining both bounds when $`l \le u`.

A monotone map sending every point to a nonzero element sends two points with a common lower
bound to elements that meet ({forward}`Monotone.inf_ne_bot_of_exists_le_le`).

For a monotone map $`f`, $`f(x) < f(z)` exactly when $`x < z`, provided $`z \le x` whenever
$`f(z) = f(x)` ({forward}`Monotone.lt_iff_lt_of_eq_imp_le`).

A monotone map on an order with a least and a greatest element is constant as soon as it takes
the same value at both, since every value lies between those two
({forward}`Monotone.forall_apply_eq_iff_apply_bot_eq_apply_top`).

A function on a linearly ordered domain that decreases on $`s \cap (-\infty, a]` and increases on
$`s \cap [a, \infty)` attains its global minimum on $`s` at $`a`
({forward}`TauCeti.le_of_antitoneOn_monotoneOn`), strictly so away from $`a` when both halves are
strict ({forward}`TauCeti.lt_of_strictAntiOn_strictMonoOn`).

A function on a linearly ordered domain that takes one value on $`(-\infty, a]` and a different
value on $`[b, \infty)`, such as a profile going from $`0` to $`1`, has $`a \le b`
({forward}`TauCeti.le_of_forall_le_eq_of_forall_ge_eq`).

## Main results

* {forward}`Set.Nontrivial.not_strictMonoOn_and_strictAntiOn`: no function is both strictly monotone
  and strictly antitone on a set with two points.
* {forward}`StrictMonoOn.update`: a function strictly monotone on $`s \setminus \{a\}`, updated at
  $`a` to a value above its values before $`a` and below its values after $`a`, is strictly monotone
  on $`s`.
* {forward}`Monotone.update`, {forward}`Antitone.update`: a monotone (antitone) function updated at
  $`a` to a value between its values before and after $`a` stays monotone (antitone).
* {forward}`StrictMonoOn.image_Ioi_inter`: $`f '' ((a, \infty) \cap s) = (f a, \infty) \cap f '' s`
  for $`f` strictly monotone on $`s` and $`a \in s`.
* {forward}`MonotoneOn.pairwise_succ_le_or_succ_le`: distinct consecutive intervals of a monotone
  grid overlap at most at an endpoint.
* {forward}`Monotone.mem_Icc_iff_eq_of_mem_Ioo`: a point strictly inside the interval
  $`(a(k), a(k + 1))` of a monotone $`\mathbb{Z}`-indexed sequence lies in $`[a(q), a(q + 1)]`
  exactly when $`q = k`.
* {forward}`Monotone.exists_mem_Ioo_of_mem_Ioo`: a point of $`(f(i), f(j))` that is not a value of a
  monotone sequence $`f : \mathbb{N} \to \alpha` lies in a gap $`(f(l), f(l + 1))` with
  $`i \le l < j`.
* {forward}`Antitone.coe_apply_eq_left_of_surjective`,
  {forward}`Antitone.coe_apply_eq_right_of_surjective`: an antitone surjection of $`[a, b]` onto
  itself sends $`b` to $`a` and $`a` to $`b`.
* {forward}`StrictMono.forall_lt_iff_mem_upperBounds_range`: for $`f` strictly monotone on an index
  order without a maximum, $`f(i) < a` for all $`i` exactly when $`a` is an upper bound of
  {forward_lean (ns := Set.Nontrivial)}`range f`.
* {forward}`IsCofinal.forall_of_antitone`: an antitone predicate true on a cofinal set is true
  everywhere.
* {forward}`Monotone.comp_left`: a monotone map applied coordinatewise, $`g \mapsto f \circ g`, is
  monotone.
* {forward}`Monotone.inf_ne_bot_of_exists_le_le`: a monotone map into nonzero elements sends two
  points with a common lower bound to elements whose infimum is nonzero.
* {forward}`Monotone.lt_iff_lt_of_eq_imp_le`: for $`f` monotone, $`f x < f z \leftrightarrow x < z`
  when $`f(z) = f(x)` forces $`z \le x`.
* {forward}`Monotone.forall_apply_eq_iff_apply_bot_eq_apply_top`: a monotone map on an order with
  $`\bot` and $`\top` is constant exactly when $`f \bot = f \top`.
* {forward}`TauCeti.le_of_antitoneOn_monotoneOn`: if $`f` is antitone on $`s \cap (-\infty, a]` and
  monotone on $`s \cap [a, \infty)` with $`a \in s`, then $`f a \le f x` for all $`x \in s`.
* {forward}`TauCeti.lt_of_strictAntiOn_strictMonoOn`: if $`f` is strictly antitone on
  $`s \cap (-\infty, a]` and strictly monotone on $`s \cap [a, \infty)` with $`a \in s`, then
  $`f(a) < f(x)` for all $`x \in s` with $`x \ne a`.
* {forward}`TauCeti.le_of_forall_le_eq_of_forall_ge_eq`: if $`f = c` on $`(-\infty, a]` and $`f = d`
  on $`[b, \infty)` with $`c \ne d`, then $`a \le b`.
-/

public section

open Function Set

/-- An injective function {lean}`u` is weakly increasing on every level set of {lean}`f` exactly
when it is strictly increasing on every level set of {lean}`f`. -/
theorem Function.Injective.forall_le_imp_le_iff_forall_lt_imp_lt {ι α β : Type*} [PartialOrder ι]
    [PartialOrder β] {u : ι → β} (hu : Function.Injective u) {f : ι → α} :
    (∀ ⦃a b⦄, a ≤ b → f a = f b → u a ≤ u b) ↔ ∀ ⦃a b⦄, a < b → f a = f b → u a < u b :=
  ⟨fun h _ _ hab heq ↦ (h hab.le heq).lt_of_ne (hu.ne hab.ne), fun h _ _ hab heq ↦
    hab.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (h hlt heq).le⟩

/-- An antitone predicate on a preorder holds everywhere if it holds on a cofinal set. -/
theorem IsCofinal.forall_of_antitone {α : Type*} [Preorder α] {s : Set α} {p : α → Prop}
    (hs : IsCofinal s) (hp : Antitone p) (h : ∀ a ∈ s, p a) (a : α) : p a := by
  obtain ⟨b, hb, hab⟩ := hs a
  exact hp hab (h b hb)

/-- A function is not both strictly monotone and strictly antitone on a set with two points. -/
theorem Set.Nontrivial.not_strictMonoOn_and_strictAntiOn {α β : Type*} [LinearOrder α]
    [Preorder β] {f : α → β} {s : Set α} (hs : s.Nontrivial) :
    ¬(StrictMonoOn f s ∧ StrictAntiOn f s) := by
  rintro ⟨hm, ha⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  rcases hxy.lt_or_gt with h | h
  · exact lt_asymm (hm hx hy h) (ha hx hy h)
  · exact lt_asymm (hm hy hx h) (ha hy hx h)

/-- Updating a function at {lean}`a` keeps it strictly monotone on {lean}`s`, provided it is
strictly monotone on {lean}`s` away from {lean}`a` and the new value {lean}`b` lies above the values
at points of {lean}`s` before {lean}`a` and below those at points of {lean}`s` after {lean}`a`. -/
theorem StrictMonoOn.update {α β : Type*} [Preorder α] [Preorder β] [DecidableEq α] {f : α → β}
    {s : Set α} {a : α} (hf : StrictMonoOn f (s \ {a})) {b : β}
    (hlt : ∀ t ∈ s, t < a → f t < b) (hgt : ∀ t ∈ s, a < t → b < f t) :
    StrictMonoOn (update f a b) s := by
  intro x hx y hy hxy
  by_cases hxa : x = a
  · subst hxa
    rw [update_self, update_of_ne hxy.ne']
    exact hgt y hy hxy
  by_cases hya : y = a
  · subst hya
    rw [update_self, update_of_ne hxa]
    exact hlt x hx hxy
  rw [update_of_ne hxa, update_of_ne hya]
  exact hf ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy

/-- Updating a monotone function at {lean}`a` keeps it monotone, provided the new value {lean}`b`
lies above the values at points before {lean}`a` and below those at points after {lean}`a`. -/
theorem Monotone.update {α β : Type*} [PartialOrder α] [Preorder β] [DecidableEq α] {f : α → β}
    (hf : Monotone f) {a : α} {b : β} (hlt : ∀ t < a, f t ≤ b) (hgt : ∀ t, a < t → b ≤ f t) :
    Monotone (update f a b) := by
  intro x y hxy
  by_cases hxa : x = a <;> by_cases hya : y = a
  · subst hxa hya
    exact le_rfl
  · subst hxa
    rw [update_self, update_of_ne hya]
    exact hgt y (lt_of_le_of_ne hxy (Ne.symm hya))
  · subst hya
    rw [update_self, update_of_ne hxa]
    exact hlt x (lt_of_le_of_ne hxy hxa)
  · rw [update_of_ne hxa, update_of_ne hya]
    exact hf hxy

/-- Updating an antitone function at {lean}`a` keeps it antitone, provided the new value {lean}`b`
lies below the values at points before {lean}`a` and above those at points after {lean}`a`. -/
theorem Antitone.update {α β : Type*} [PartialOrder α] [Preorder β] [DecidableEq α] {f : α → β}
    (hf : Antitone f) {a : α} {b : β} (hlt : ∀ t < a, b ≤ f t) (hgt : ∀ t, a < t → f t ≤ b) :
    Antitone (update f a b) :=
  -- `Antitone f` is by definition `Monotone f` with `f` valued in the order dual `βᵒᵈ`.
  Monotone.update (β := βᵒᵈ) hf hlt hgt

/-- A function strictly monotone on {lean}`s` maps $`(a, \infty) \cap s` onto
$`(f a, \infty) \cap f '' s`, for $`a \in s`. -/
theorem StrictMonoOn.image_Ioi_inter {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}
    {s : Set α} (hf : StrictMonoOn f s) {a : α} (ha : a ∈ s) :
    f '' (Ioi a ∩ s) = Ioi (f a) ∩ f '' s := by
  ext y
  constructor
  · rintro ⟨x, ⟨hax, hx⟩, rfl⟩
    exact ⟨hf ha hx hax, mem_image_of_mem f hx⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨(hf.lt_iff_lt ha hx).1 hy, hx⟩, rfl⟩

/-- Distinct consecutive intervals $`[f(i), f(i + 1)]`, $`i < n`, of a grid monotone through its
last point {lean}`f n` overlap at most at an endpoint: one of them ends before the other starts. -/
theorem MonotoneOn.pairwise_succ_le_or_succ_le {α : Type*} [Preorder α] {f : ℕ → α} {n : ℕ}
    (hf : MonotoneOn f (Iic n)) :
    (Iio n).Pairwise fun i j ↦ f (i + 1) ≤ f j ∨ f (j + 1) ≤ f i := by
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hf (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (mem_Iic.mpr (le_of_lt hj))
      (Nat.succ_le_of_lt h))
  · exact Or.inr (hf (mem_Iic.mpr (Nat.succ_le_of_lt hj)) (mem_Iic.mpr (le_of_lt hi))
      (Nat.succ_le_of_lt h))

/-- A point strictly inside the interval {lean}`(a k, a (k + 1))` of a monotone
$`\mathbb{Z}`-indexed sequence {lean}`a` lies in the closed interval {lean}`[a q, a (q + 1)]`
exactly when $`q = k`. -/
theorem Monotone.mem_Icc_iff_eq_of_mem_Ioo {α : Type*} [Preorder α] {a : ℤ → α}
    (ha : Monotone a) {x : α} {k : ℤ} (hx : x ∈ Ioo (a k) (a (k + 1))) {q : ℤ} :
    x ∈ Icc (a q) (a (q + 1)) ↔ q = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨hx.1.le, hx.2.le⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h.2.trans_lt ((ha (by omega)).trans_lt hx.1)).false
  · exact ((hx.2.trans_le (ha (by omega))).trans_le h.1).false

/-- A point of {lean}`(f i, f j)` that is not a value of the monotone sequence
$`f : \mathbb{N} \to \alpha` lies strictly inside one of the intervals $`(f(l), f(l + 1))` with
$`i \le l < j`. -/
theorem Monotone.exists_mem_Ioo_of_mem_Ioo {α : Type*} [LinearOrder α] {f : ℕ → α}
    (hf : Monotone f) {i j : ℕ} {x : α} (hx : x ∈ Ioo (f i) (f j)) (hxf : ∀ m, f m ≠ x) :
    ∃ l, i ≤ l ∧ l < j ∧ x ∈ Ioo (f l) (f (l + 1)) := by
  have hx' : x ∈ ⋃ l ∈ Ico i j, Ioc (f l) (f (Order.succ l)) := by
    rw [hf.biUnion_Ico_Ioc_map_succ i j]
    exact Ioo_subset_Ioc_self hx
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
  rw [Order.succ_eq_add_one] at hxl
  exact ⟨l, hl.1, hl.2, hxl.1, hxl.2.lt_of_ne (hxf _).symm⟩

/-- An antitone surjection of $`[a, b]` onto itself sends {lean}`b` to {lean}`a`. -/
theorem Antitone.coe_apply_eq_left_of_surjective {α : Type*} [PartialOrder α] {a b : α}
    {f : Icc a b → Icc a b} (hf : Antitone f) (hs : Surjective f) {y : Icc a b}
    (hy : (y : α) = b) : (f y : α) = a := by
  obtain ⟨z, hz⟩ := hs ⟨a, left_mem_Icc.2 (y.property.1.trans y.property.2)⟩
  have hzy : z ≤ y := Subtype.coe_le_coe.1 (by rw [hy]; exact z.property.2)
  exact le_antisymm (by simpa [hz] using Subtype.coe_le_coe.2 (hf hzy)) (f y).property.1

/-- An antitone surjection of $`[a, b]` onto itself sends {lean}`a` to {lean}`b`. -/
theorem Antitone.coe_apply_eq_right_of_surjective {α : Type*} [PartialOrder α] {a b : α}
    {f : Icc a b → Icc a b} (hf : Antitone f) (hs : Surjective f) {y : Icc a b}
    (hy : (y : α) = a) : (f y : α) = b := by
  obtain ⟨z, hz⟩ := hs ⟨b, right_mem_Icc.2 (y.property.1.trans y.property.2)⟩
  have hzy : y ≤ z := Subtype.coe_le_coe.1 (by rw [hy]; exact z.property.1)
  exact le_antisymm (f y).property.2 (by simpa [hz] using Subtype.coe_le_coe.2 (hf hzy))

/-- A strictly increasing family indexed by an order without a maximum lies strictly below exactly
its upper bounds. -/
theorem StrictMono.forall_lt_iff_mem_upperBounds_range {α ι : Type*} [Preorder α] [Preorder ι]
    [NoMaxOrder ι] {f : ι → α} (hf : StrictMono f) {a : α} :
    (∀ i, f i < a) ↔ a ∈ upperBounds (Set.range f) := by
  rw [mem_upperBounds, Set.forall_mem_range]
  exact ⟨fun h i => (h i).le, fun h i => let ⟨j, hj⟩ := exists_gt i; (hf hj).trans_le (h j)⟩

/-- A monotone map applied coordinatewise is monotone: $`g \mapsto f \circ g` is monotone for the
pointwise order on functions. -/
theorem Monotone.comp_left {ι α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : Monotone f) : Monotone (f ∘ · : (ι → α) → ι → β) :=
  fun _ _ h => hf.comp_le_comp_left h

/-- A monotone map sending every point to a nonzero element sends two points with a common lower
bound to elements that meet. -/
theorem Monotone.inf_ne_bot_of_exists_le_le {α β : Type*} [Preorder α] [SemilatticeInf β]
    [OrderBot β] {f : α → β} (hf : Monotone f) (hf₀ : ∀ a, f a ≠ ⊥) {a b : α}
    (h : ∃ c, c ≤ a ∧ c ≤ b) : f a ⊓ f b ≠ ⊥ := by
  obtain ⟨c, hca, hcb⟩ := h
  exact fun h' ↦ hf₀ c (le_bot_iff.1 (h' ▸ le_inf (hf hca) (hf hcb)))

/-- For a monotone map {lean}`f`, {lean}`f x < f z` exactly when $`x < z`, as long as $`z \le x`
whenever {lean}`f z = f x`. -/
theorem Monotone.lt_iff_lt_of_eq_imp_le {α β : Type*} [LinearOrder α] [PartialOrder β]
    {f : α → β} (hf : Monotone f) {x z : α} (h : f z = f x → z ≤ x) : f x < f z ↔ x < z :=
  ⟨hf.reflect_lt, fun hxz => (hf hxz.le).lt_of_ne fun he => (h he.symm).not_gt hxz⟩

/-- A monotone map on an order with a least and a greatest element is constant exactly when it
takes the same value at $`\bot` and at $`\top`. -/
theorem Monotone.forall_apply_eq_iff_apply_bot_eq_apply_top {α β : Type*} [Preorder α]
    [OrderBot α] [OrderTop α] [PartialOrder β] {f : α → β} (hf : Monotone f) :
    (∀ a b, f a = f b) ↔ f ⊥ = f ⊤ := by
  refine ⟨fun h ↦ h ⊥ ⊤, fun h a b ↦ ?_⟩
  have key (c : α) : f c = f ⊥ := hf.eq_of_ge_of_le h bot_le le_top
  rw [key a, key b]

namespace TauCeti

/-- If {lean}`f` is antitone on $`s \cap (-\infty, a]` and monotone on $`s \cap [a, \infty)` with
$`a \in s`, then {lean}`f` attains its minimum on {lean}`s` at {lean}`a`. -/
theorem le_of_antitoneOn_monotoneOn {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}
    {s : Set α} {a x : α} (ha : a ∈ s) (hanti : AntitoneOn f (s ∩ Iic a))
    (hmono : MonotoneOn f (s ∩ Ici a)) (hx : x ∈ s) :
    f a ≤ f x :=
  (le_total x a).elim (fun h ↦ hanti ⟨hx, h⟩ ⟨ha, le_rfl⟩ h)
    (fun h ↦ hmono ⟨ha, le_rfl⟩ ⟨hx, h⟩ h)

/-- If {lean}`f` is strictly antitone on $`s \cap (-\infty, a]` and strictly monotone on
$`s \cap [a, \infty)` with $`a \in s`, then {lean}`f a < f x` for every $`x \in s` distinct from
{lean}`a`. -/
theorem lt_of_strictAntiOn_strictMonoOn {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}
    {s : Set α} {a x : α} (ha : a ∈ s) (hanti : StrictAntiOn f (s ∩ Iic a))
    (hmono : StrictMonoOn f (s ∩ Ici a)) (hx : x ∈ s) (hne : x ≠ a) :
    f a < f x :=
  hne.lt_or_gt.elim (fun h ↦ hanti ⟨hx, h.le⟩ ⟨ha, le_rfl⟩ h)
    (fun h ↦ hmono ⟨ha, le_rfl⟩ ⟨hx, h.le⟩ h)

/-- A function on a linear order which is {lean}`c` on $`(-\infty, a]` and $`d \ne c` on
$`[b, \infty)`, such as a profile which is $`0` for $`s \le a` and $`1` for $`s \ge b`, has
$`a \le b`. -/
theorem le_of_forall_le_eq_of_forall_ge_eq {α β : Type*} [LinearOrder α] {f : α → β} {a b : α}
    {c d : β} (hc : ∀ x ≤ a, f x = c) (hd : ∀ x ≥ b, f x = d) (hcd : c ≠ d) : a ≤ b :=
  le_of_not_gt fun h ↦ hcd ((hc b h.le).symm.trans (hd b le_rfl))

end TauCeti
