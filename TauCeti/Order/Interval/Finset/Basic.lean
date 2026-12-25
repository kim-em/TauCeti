/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Order.Interval.Set.OrdConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite interval partitions and cardinalities

Every closed interval $`[a, b]` together with the open lower ray $`(-\infty, a)` covers the closed
lower ray $`(-\infty, b]`, and the two pieces are disjoint whenever $`a \le b`. Also records the
two-element successor interval
$`\operatorname{Icc}(a, \operatorname{succ}(a)) = \{a, \operatorname{succ}(a)\}` and cardinality
decrease for nested closed intervals
$`\operatorname{Icc}(a_1, b_1) \subset \operatorname{Icc}(a_2, b_2)`, and that an order embedding
with order-connected range maps open intervals and intervals $`\operatorname{Ico}(x, y)` onto
intervals of the same kind. It also counts elements below a point and shows that this count
separates points in different gaps of a finset, and records that a locally finite order with a top
and a bottom element is finite.

## Main results

* {forward}`Finset.Ico_subset_compl_of_card_filter_lt_eq`: equal lower-cut counts in $`s` exclude
  $`s` from the intervening half-open interval.
* {forward}`Finset.injOn_card_filter_lt_of_uIcc_subset_compl_imp_eq`: lower-cut counts distinguish
  points in different complementary intervals.
* {forward}`Finset.Iio_disjoint_Icc`: $`\operatorname{Iio}(a)` and $`\operatorname{Icc}(b, c)` are
  disjoint when $`a \le b`.
* {forward}`Finset.Iio_union_Icc_eq_Iic`:
  $`\operatorname{Iio}(a) \cup \operatorname{Icc}(a, b) = \operatorname{Iic}(b)`
  when $`a \le b`.
* {forward}`Finset.Icc_self_succ`:
  $`\operatorname{Icc}(a, \operatorname{succ}(a)) = \{a, \operatorname{succ}(a)\}`.
* {forward}`Finset.Icc_self_add_one`: $`\operatorname{Icc}(a, a + 1) = \{a, a + 1\}` in a
  {name}`SuccAddOrder`.
* {forward}`Finset.card_Icc_lt_card_Icc_left`, {forward}`Finset.card_Icc_lt_card_Icc_right`: moving
  either endpoint strictly inwards on a nonempty closed interval strictly decreases its cardinality.
* {forward}`OrderEmbedding.map_Ioo`, {forward}`OrderEmbedding.map_Ico`: an order embedding with
  order-connected range maps $`\operatorname{Ioo}(x, y)` onto $`\operatorname{Ioo}(e(x), e(y))`, and
  likewise for {name}`Finset.Ico`, the finite set forms of {name}`OrderEmbedding.image_Ioo` and
  {name}`OrderEmbedding.image_Ico`.
* {forward}`Finite.of_locallyFiniteOrder_of_boundedOrder`: a locally finite order with a top and a
  bottom element is finite.
-/

public section

namespace Finset

variable {α : Type*}

/-- If {lean}`s` has equally many elements below {lean}`x` and below {lean}`y`, then
{lean}`Set.Ico x y` contains no element of {lean}`s`. -/
theorem Ico_subset_compl_of_card_filter_lt_eq [Preorder α]
    (s : Finset α) {x y : α} [DecidablePred (· < x)] [DecidablePred (· < y)]
    (h : (s.filter (· < x)).card = (s.filter (· < y)).card) :
    Set.Ico x y ⊆ (s : Set α)ᶜ := by
  intro z hz hzs
  have hxy : x ≤ y := hz.1.trans hz.2.le
  have hsub : s.filter (· < x) ⊆ s.filter (· < y) :=
    monotone_filter_right s (fun _ _ ha => ha.trans_le hxy)
  have heq : s.filter (· < x) = s.filter (· < y) := eq_of_subset_of_card_le hsub h.ge
  have hzcut : z ∈ s.filter (· < y) := mem_filter.mpr ⟨hzs, hz.2⟩
  rw [← heq] at hzcut
  exact hz.1.not_gt (mem_filter.mp hzcut).2

/-- Counting elements of {lean}`s` strictly below a point is injective on any set disjoint
from {lean}`s` with at most one point in each complementary interval. -/
theorem injOn_card_filter_lt_of_uIcc_subset_compl_imp_eq [LinearOrder α]
    (s : Finset α) {u : Set α} (hu : Disjoint u (s : Set α))
    (h : ∀ ⦃x y⦄, x ∈ u → y ∈ u → Set.uIcc x y ⊆ (s : Set α)ᶜ → x = y) :
    Set.InjOn (fun x => (s.filter (· < x)).card) u := by
  intro x hx y hy heq
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx heq.symm (le_of_not_ge hxy)).symm
  apply h hx hy
  rw [Set.uIcc_of_le hxy]
  intro z hz hzs
  exact (eq_or_lt_of_le hz.2).elim (fun hzy => Set.disjoint_left.mp hu hy (hzy ▸ hzs))
    (fun hzy => s.Ico_subset_compl_of_card_filter_lt_eq heq ⟨hz.1, hzy⟩ hzs)

section Preorder

variable [Preorder α] [LocallyFiniteOrder α]

section LocallyFiniteOrderBot

variable [LocallyFiniteOrderBot α] {a b c : α}

/-- {lean}`Iio a` and {lean}`Icc b c` are disjoint whenever $`a \le b`. -/
theorem Iio_disjoint_Icc (h : a ≤ b) : Disjoint (Iio a) (Icc b c) :=
  disjoint_left.2 fun _ hxa hbcx ↦ (mem_Iio.1 hxa).not_ge <| h.trans (mem_Icc.1 hbcx).1

end LocallyFiniteOrderBot

variable {a₁ a₂ b₁ b₂ : α}

/-- If $`[a_2, b_2]` is nonempty ($`a_2 \le b_2`) and $`[a_1, b_1]` is obtained from it by moving
the left endpoint strictly inwards ($`a_2 < a_1`) and the right endpoint not outwards
($`b_1 \le b_2`), then $`[a_1, b_1]` has strictly fewer elements than $`[a_2, b_2]`. This is the
cardinality form of {name}`Finset.Icc_ssubset_Icc_left`. -/
@[to_dual (rename := a₁ ↔ b₁, a₂ ↔ b₂, ha ↔ hb) (reorder := ha hb) card_Icc_lt_card_Icc_right
/-- If `[a₂, b₂]` is nonempty (`a₂ ≤ b₂`) and `[a₁, b₁]` is obtained from it by moving the left
endpoint not outwards (`a₂ ≤ a₁`) and the right endpoint strictly inwards (`b₁ < b₂`), then
`[a₁, b₁]` has strictly fewer elements than `[a₂, b₂]`. This is the cardinality form of
`Finset.Icc_ssubset_Icc_right`. -/]
theorem card_Icc_lt_card_Icc_left (hI : a₂ ≤ b₂) (ha : a₂ < a₁) (hb : b₁ ≤ b₂) :
    #(Icc a₁ b₁) < #(Icc a₂ b₂) :=
  card_lt_card (Icc_ssubset_Icc_left hI ha hb)

/-- An order embedding whose range is order-connected maps the open interval {lean}`Ioo x y` onto
the open interval {lean}`Ioo (e x) (e y)` between the images. This is the finite set form of
{name}`OrderEmbedding.image_Ioo`. -/
theorem _root_.OrderEmbedding.map_Ioo {β : Type*} [Preorder β] [LocallyFiniteOrder β]
    (e : α ↪o β) (he : (Set.range e).OrdConnected) (x y : α) :
    (Ioo x y).map e.toEmbedding = Ioo (e x) (e y) := by
  rw [← coe_inj, coe_map, coe_Ioo, coe_Ioo]
  exact e.image_Ioo he x y

/-- An order embedding whose range is order-connected maps the half-open interval {lean}`Ico x y`
onto the half-open interval {lean}`Ico (e x) (e y)` between the images. This is the finite set form
of {name}`OrderEmbedding.image_Ico`. -/
theorem _root_.OrderEmbedding.map_Ico {β : Type*} [Preorder β] [LocallyFiniteOrder β]
    (e : α ↪o β) (he : (Set.range e).OrdConnected) (x y : α) :
    (Ico x y).map e.toEmbedding = Ico (e x) (e y) := by
  rw [← coe_inj, coe_map, coe_Ico, coe_Ico]
  exact e.image_Ico he x y

/-- A locally finite order with a top and a bottom element is finite. -/
theorem _root_.Finite.of_locallyFiniteOrder_of_boundedOrder [BoundedOrder α] : Finite α :=
  Set.finite_univ_iff.1 (Set.Icc_bot_top (α := α) ▸ Set.finite_Icc ⊥ ⊤)

end Preorder

section LinearOrder

variable [LinearOrder α] [LocallyFiniteOrder α]

section LocallyFiniteOrderBot

variable [LocallyFiniteOrderBot α] {a b : α}

/-- The union of {lean}`Iio a` and {lean}`Icc a b` is {lean}`Iic b` whenever $`a \le b`. -/
theorem Iio_union_Icc_eq_Iic (h : a ≤ b) : Iio a ∪ Icc a b = Iic b :=
  coe_injective <| by simpa using Set.Iio_union_Icc_eq_Iic h

end LocallyFiniteOrderBot

section SuccOrder

variable [SuccOrder α]

/-- The closed interval {lean}`[a, Order.succ a]` equals {lean}`({a, Order.succ a} : Finset α)`. -/
theorem Icc_self_succ (a : α) : Icc a (Order.succ a) = {a, Order.succ a} := by
  rw [← insert_Icc_right_eq_Icc_succ (Order.le_succ a), Icc_self, pair_comm]

end SuccOrder

section SuccAddOrder

/-- The closed interval $`[a, a + 1]` equals {lean}`({a, a + 1} : Finset α)` in a
{name}`SuccAddOrder`. -/
theorem Icc_self_add_one [Add α] [One α] [SuccAddOrder α] (a : α) :
    Icc a (a + 1) = {a, a + 1} := by
  simpa only [Order.succ_eq_add_one] using Icc_self_succ a

end SuccAddOrder

end LinearOrder

end Finset
