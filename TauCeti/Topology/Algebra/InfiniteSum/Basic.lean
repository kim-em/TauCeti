/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and sums over subtypes, cosets and disjoint indicators

Mathlib's {name}`tprod_subtype` rewrites a product over a subtype $`\{b \mid p(b)\}` as a product
over the whole type of the multiplicative indicator. Two products over different subtypes therefore
agree as soon as the two indicators agree pointwise, which reduces such comparisons to a case split
on the defining predicates.

## Main results

* {forward (full := TauCeti.tprod_subtype_eq_of_mulIndicator_eq)}`tprod_subtype_eq_of_mulIndicator_eq`,
  {forward (full := TauCeti.tsum_subtype_eq_of_indicator_eq)}`tsum_subtype_eq_of_indicator_eq`:
  products (sums) over two subtypes agree when the factors (summands), extended by one (zero),
  agree.
* {forward (full := TauCeti.hasProd_map_ite_mem)}`hasProd_map_ite_mem`,
  {forward (full := TauCeti.hasSum_map_ite_mem)}`hasSum_map_ite_mem`: a family supported in a finite
  set $`s` and given there by a homomorphism $`\varphi` applied to $`f(m)` has product (sum)
  $`\varphi(\prod_{m \in s} f(m))` ($`\varphi(\sum_{m \in s} f(m))`).
* {forward (full := TauCeti.tprod_subtype_ite)}`tprod_subtype_ite`,
  {forward (full := TauCeti.tsum_subtype_ite)}`tsum_subtype_ite`: restricting a product (sum) over a
  set $`A` by $`\text{if } p(x) \text{ then } g(x) \text{ else } 1` ($`0`).
* {forward}`Pairwise.hasProd_mulIndicator_apply_of_mem`,
  {forward}`Pairwise.tprod_mulIndicator_apply_of_mem` (additive:
  {forward}`Pairwise.hasSum_indicator_apply_of_mem`,
  {forward}`Pairwise.tsum_indicator_apply_of_mem`): over a pairwise disjoint family of sets, at a
  point of the $`i`-th set, the product of the multiplicative indicators (the sum of the indicators)
  reduces to the $`i`-th factor (summand). This evaluates countably-valued functions written as
  $`\sum_n \mathbb{1}_{A_n} c_n` with disjoint $`A_n`.
* {forward}`Pairwise.hasProd_mulIndicator_apply`, {forward}`Pairwise.tprod_mulIndicator_apply_mem`
  (additive: {forward}`Pairwise.hasSum_indicator_apply`,
  {forward}`Pairwise.tsum_indicator_apply_mem`): at any point, such a product (sum) converges
  unconditionally, and its value is one (zero) or one of the factors (summands).
* {forward (full := TauCeti.tprod_subtype_int_le)}`tprod_subtype_int_le`,
  {forward (full := TauCeti.tsum_subtype_int_le)}`tsum_subtype_int_le`: a product (sum) over the
  integers up to $`n` is the product (sum) over $`\mathbb{N}` of the factors (summands) at $`n - i`.
* {forward (full := TauCeti.tprod_ite_and_eq)}`tprod_ite_and_eq`,
  {forward (full := TauCeti.tsum_ite_and_eq)}`tsum_ite_and_eq`: a product (sum) of the terms
  selected by $`p \land b = x` is the term at $`x` if $`p` holds, and one (zero) otherwise.
* {forward (full := TauCeti.tprod_not_disjoint_singleton_and_mem)}`tprod_not_disjoint_singleton_and_mem`,
  {forward (full := TauCeti.tsum_not_disjoint_singleton_and_mem)}`tsum_not_disjoint_singleton_and_mem`:
  the finite sets meeting $`\{i\}` and containing $`j` are the finite sets containing both $`i` and
  $`j`.
* {forward (full := TauCeti.hasProd_union_leftCoset)}`hasProd_union_leftCoset`,
  {forward (full := TauCeti.hasSum_union_leftAddCoset)}`hasSum_union_leftAddCoset`: a product (sum)
  over the union of a subgroup $`s` and a left coset $`g \cdot s` ($`g +_{v} s`) with $`g \notin s`,
  computed coset by coset.
* {forward (full := TauCeti.hasProd_quotient_of_le)}`hasProd_quotient_of_le`,
  {forward (full := TauCeti.hasSum_quotient_of_le)}`hasSum_quotient_of_le`: regroup a product (sum)
  over a subgroup $`K` by the left cosets of a subgroup $`H \le K`, using the chosen quotient
  representatives.
* {forward}`Finset.tprod_preimage_fiberwise`, {forward}`Finset.tsum_preimage_fiberwise`:
  decomposition of an infinite product (sum) over {forward_lean}`χ ⁻¹' F` for
  {forward_lean}`(F : Finset α)` into the finite product (sum) over fibers $`a \in F`.
* {forward}`Inseparable.hasProd_iff`, {forward}`Inseparable.hasSum_iff`: inseparable points are
  equivalent as limits of an infinite product (sum).
* {forward}`Multipliable.tprod_Ici_eq_mul`, {forward}`Summable.tsum_Ici_eq_add`: split off the least
  element of a closed upper interval in a partial order.
* {forward}`Multipliable.tprod_Ioi_eq_mul`, {forward}`Summable.tsum_Ioi_eq_add`: if $`n` is not
  maximal in a {name}`SuccAddOrder`, split off the first factor (term) $`f(n + 1)` of the tail over
  {name}`Set.Ioi` $`n`. This includes every finite cut in {lean}`ℕ∞`.
* {forward}`Filter.Tendsto.prod_Ioc_prod_atBot_atTop`,
  {forward}`Filter.Tendsto.sum_Ioc_prod_atBot_atTop`: in any locally finite linear order, if the
  partial products (sums) over $`(a, c]` and $`(c, b]` converge, then so do the two-sided partial
  products (sums) over {name (full := Finset.Ioc)}`Ioc` of $`a` and $`b` as $`a \to -\infty` and
  $`b \to \infty`, to the product (sum) of the two limits.
* {forward}`HasProd.tendsto_finprod_mem`, {forward}`HasSum.tendsto_finsum_mem`: the finite products
  (sums) over a monotone family of sets exhausting the support, each meeting it in a finite set,
  tend to the infinite product (sum).
-/

public section

open Function

namespace TauCeti

/-- Two products over subtypes agree when their factors, extended by one, agree. -/
@[to_additive /-- Two sums over subtypes agree when their summands, extended by zero, agree. -/]
theorem tprod_subtype_eq_of_mulIndicator_eq {α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {p q : β → Prop} {g g' : β → α}
    (h : ∀ b, {b | p b}.mulIndicator g b = {b | q b}.mulIndicator g' b) :
    ∏' b : {b // p b}, g b = ∏' b : {b // q b}, g' b :=
  (tprod_subtype {b | p b} g).trans <| (tprod_congr h).trans (tprod_subtype {b | q b} g').symm

/-- A family supported in a finite set {lean}`s` and given there by $`\varphi(f(m))` has product
{lean}`φ (∏ m ∈ s, f m)` for any monoid homomorphism {lean}`φ`. -/
@[to_additive /-- A family supported in a finite set {lean}`s` and given there by $`\varphi(f(m))`
sums to {lean}`φ (∑ m ∈ s, f m)` for any additive monoid homomorphism {lean}`φ`. -/]
theorem hasProd_map_ite_mem {ι α β F : Type*} [CommMonoid α] [CommMonoid β]
    [TopologicalSpace β] [FunLike F α β] [MonoidHomClass F α β] [DecidableEq ι]
    (φ : F) (s : Finset ι) (f : ι → α)
    (L : SummationFilter ι := SummationFilter.unconditional ι) [L.LeAtTop] :
    HasProd (fun m ↦ φ (if m ∈ s then f m else 1)) (φ (∏ m ∈ s, f m)) L := by
  have h : HasProd (fun m ↦ φ (if m ∈ s then f m else 1))
      (∏ m ∈ s, φ (if m ∈ s then f m else 1)) L :=
    hasProd_prod_of_ne_finset_one fun m hm ↦ by simp [hm]
  rwa [← map_prod, Finset.prod_ite_mem, Finset.inter_self] at h

/-- Restricting a product over a set {lean}`A` by
$`\text{if } p(x) \text{ then } g(x) \text{ else } 1` equals the product over {lean}`{x ∈ A | p x}`.
-/
@[to_additive /-- Restricting a sum over a set {lean}`A` by
$`\text{if } p(x) \text{ then } g(x) \text{ else } 0` equals the sum over {lean}`{x ∈ A | p x}`. -/]
theorem tprod_subtype_ite {α β : Type*} [CommMonoid β] [TopologicalSpace β]
    (A : Set α) (p : α → Prop) [DecidablePred p] (g : α → β) :
    (∏' x : A, if p x.val then g x.val else 1) = ∏' x : {x ∈ A | p x}, g x.val := by
  refine Eq.trans ?_ ((_root_.tprod_subtype {x : A | p x.val} (fun x : A ↦ g x.val)).symm.trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ A) p).tprod_eq fun x ↦ g x.val))
  refine tprod_congr fun x ↦ ?_
  by_cases h : p x.val <;> simp [Set.mulIndicator, h]

/-- A product of the factors selected by $`p \land b = x` is the factor at {lean}`x` if {lean}`p`
holds, and $`1` otherwise. -/
@[to_additive /-- A sum of the summands selected by $`p \land b = x` is the summand at {lean}`x` if
{lean}`p` holds, and $`0` otherwise. -/]
theorem tprod_ite_and_eq {α β : Type*} [CommMonoid α] [TopologicalSpace α] {p : Prop}
    [Decidable p] {x : β} [∀ b, Decidable (p ∧ b = x)] (f : β → α) :
    (∏' b, if p ∧ b = x then f b else 1) = if p then f x else 1 := by
  by_cases hp : p
  · rw [tprod_eq_mulSingle x fun b hb ↦ by simp [hb]]
    simp [hp]
  · simp [hp]

open scoped Pointwise in
/-- A product over the union of a subgroup {lean}`s` and its left coset $`g \cdot s`, for
$`g \notin s`, is the product over {lean}`s` times the product over the coset, the latter indexed by
{lean}`s` through $`x \mapsto g \cdot x`. -/
@[to_additive hasSum_union_leftAddCoset /-- A sum over the union of an additive subgroup {lean}`s`
and its left coset $`g +_{v} s`, for $`g \notin s`, is the sum over {lean}`s` plus the sum over the
coset, the latter indexed by {lean}`s` through $`x \mapsto g + x`. -/]
theorem hasProd_union_leftCoset {α G : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [Group G] {s : Subgroup G} {g : G} (hg : g ∉ s) {f : G → α} {a b : α}
    (ha : HasProd (fun x : s ↦ f x) a) (hb : HasProd (fun x : s ↦ f (g * x)) b) :
    HasProd (fun x : ↥((s : Set G) ∪ g • (s : Set G)) ↦ f x) (a * b) := by
  have hdisj : Disjoint (s : Set G) (g • (s : Set G)) :=
    Set.disjoint_left.mpr fun x hx hgx ↦
      hg (by simpa using s.mul_mem hx (s.inv_mem ((mem_leftCoset_iff g).mp hgx)))
  -- the inverse of `Subgroup.leftCosetEquivSubgroup g` is by definition `x ↦ g * x`
  exact ha.mul_disjoint hdisj ((Subgroup.leftCosetEquivSubgroup g).symm.hasProd_iff.mp hb)

/-- Regroup a product over a subgroup {lean}`K` by the left cosets of $`H \le K`, with the product
on each coset indexed by {lean}`H` using its chosen representative in {lean}`K ⧸ H.subgroupOf K`. -/
@[to_additive /-- Regroup a sum over an additive subgroup {lean}`K` by the cosets of $`H \le K`,
with the sum on each coset indexed by {lean}`H` using its chosen representative in
{lean}`K ⧸ H.addSubgroupOf K`. -/]
theorem hasProd_quotient_of_le {G α : Type*} [Group G] [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [RegularSpace α] {H K : Subgroup G} (h : H ≤ K) {f : G → α} {a : α}
    {g : K ⧸ H.subgroupOf K → α} (hf : HasProd (fun k : K ↦ f k) a)
    (hg : ∀ q, HasProd (fun l : H ↦ f ((q.out : K) * l)) (g q)) : HasProd g a := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := H.subgroupOf K)
  have hs := e.symm.hasProd_iff.mpr hf
  refine hs.prod_fiberwise fun q ↦ ?_
  have ht := (Subgroup.subgroupOfEquivOfLe h).toEquiv.hasProd_iff
    (f := fun l : H ↦ f ((q.out : K) * l)) |>.mpr (hg q)
  convert ht using 1
  ext l
  have hl : (((Subgroup.subgroupOfEquivOfLe h).toEquiv l : H) : G) = l :=
    Subgroup.subgroupOfEquivOfLe_apply_coe h l
  simp only [e, Function.comp_apply, Subgroup.groupEquivQuotientProdSubgroup_symm_apply,
    Subgroup.coe_mul, hl]

/-- A product over the integers up to {lean}`n` is the product over $`\mathbb{N}` of the factors
counted backwards from {lean}`n`. -/
@[to_additive /-- A sum over the integers up to {lean}`n` is the sum over $`\mathbb{N}` of the
summands counted backwards from {lean}`n`. -/]
theorem tprod_subtype_int_le {α : Type*} [CommMonoid α] [TopologicalSpace α] (f : ℤ → α)
    (n : ℤ) : ∏' j : {k : ℤ // k ≤ n}, f j = ∏' i : ℕ, f (n - i) :=
  -- `i ↦ n - i` identifies `ℕ` with the integers up to `n`.
  (Equiv.tprod_eq (α := α)
    ({ toFun i := ⟨n - i, by omega⟩
       invFun j := (n - j).toNat
       left_inv i := by simp
       right_inv j := Subtype.ext (by have := j.property; simp; omega) } :
      ℕ ≃ {k : ℤ // k ≤ n})
    fun j ↦ f j).symm

/-- The product over the sets meeting $`\{i\}` and containing {lean}`j` is the product over the sets
containing both {lean}`i` and {lean}`j`. -/
@[to_additive /-- The sum over the sets meeting $`\{i\}` and containing {lean}`j` is the sum over
the sets containing both {lean}`i` and {lean}`j`. -/]
theorem tprod_not_disjoint_singleton_and_mem {I α : Type*} [CommMonoid α] [TopologicalSpace α]
    (f : Finset I → α) (i j : I) :
    ∏' B : {B : Finset I // ¬Disjoint B {i} ∧ j ∈ B}, f B =
      ∏' B : {B : Finset I // i ∈ B ∧ j ∈ B}, f B :=
  (Equiv.subtypeEquivRight fun B ↦ by simp [Finset.disjoint_singleton_right]).tprod_eq
    fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ f B

end TauCeti

namespace Finset

/-- For a finite subset {lean}`F : Finset α`, when each fiber $`i \in \chi^{-1}(\{a\}) \mapsto f(i)`
is multipliable for $`a \in F`, the infinite product over {lean}`χ ⁻¹' F` decomposes as the finite
product over $`a \in F` of the fiber products. -/
@[to_additive /-- For a finite subset {lean}`F : Finset α`, when each fiber
$`i \in \chi^{-1}(\{a\}) \mapsto f(i)` is summable for $`a \in F`, the infinite sum over
{lean}`χ ⁻¹' F` decomposes as the finite sum over $`a \in F` of the fiber sums. -/]
theorem tprod_preimage_fiberwise {ι α E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {χ : ι → α} {f : ι → E} (F : Finset α)
    (hm : ∀ a ∈ F, Multipliable fun i : χ ⁻¹' {a} ↦ f i) :
    ∏' i : χ ⁻¹' (F : Set α), f i = ∏ a ∈ F, ∏' i : χ ⁻¹' {a}, f i := by
  rw [← Finset.set_biUnion_preimage_singleton χ F]
  exact Multipliable.tprod_finset_bUnion_disjoint
    (fun _ _ _ _ h ↦ Disjoint.preimage χ (Set.disjoint_singleton.mpr h)) hm

end Finset

namespace Pairwise

/-- At a point of the {lean}`i`-th set of a pairwise disjoint family, the product of the
multiplicative indicators has the {lean}`i`-th factor as its value. -/
@[to_additive /-- At a point of the {lean}`i`-th set of a pairwise disjoint family, the sum of the
indicators has the {lean}`i`-th summand as its value. -/]
theorem hasProd_mulIndicator_apply_of_mem {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) {i : ι} {x : β}
    (hx : x ∈ s i) : HasProd (fun j ↦ (s j).mulIndicator (f j) x) (f i x) := by
  convert hasProd_single i fun j hj ↦
    Set.mulIndicator_of_notMem (fun hxj ↦ Set.disjoint_left.1 (hs hj) hxj hx) (f j)
  exact (Set.mulIndicator_of_mem hx (f i)).symm

/-- At a point of the {lean}`i`-th set of a pairwise disjoint family, the product of the
multiplicative indicators is the {lean}`i`-th factor. -/
@[to_additive /-- At a point of the {lean}`i`-th set of a pairwise disjoint family, the sum of the
indicators is the {lean}`i`-th summand. -/]
theorem tprod_mulIndicator_apply_of_mem {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) {i : ι} {x : β}
    (hx : x ∈ s i) : ∏' j, (s j).mulIndicator (f j) x = f i x := by
  rw [tprod_eq_mulSingle i fun j hj ↦
    Set.mulIndicator_of_notMem (fun hxj ↦ Set.disjoint_left.1 (hs hj) hxj hx) (f j)]
  exact Set.mulIndicator_of_mem hx (f i)

/-- Over a pairwise disjoint family of sets, the multiplicative indicators at any point are
unconditionally multipliable: the product is the factor of the set containing the point, or one
if there is none. -/
@[to_additive /-- Over a pairwise disjoint family of sets, the indicators at any point are
unconditionally summable: the sum is the summand of the set containing the point, or zero if
there is none. -/]
theorem hasProd_mulIndicator_apply {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) (x : β) :
    HasProd (fun j ↦ (s j).mulIndicator (f j) x) (∏' j, (s j).mulIndicator (f j) x) := by
  by_cases hx : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hx
    rw [hs.tprod_mulIndicator_apply_of_mem f hi]
    exact hs.hasProd_mulIndicator_apply_of_mem f hi
  · have h1 (j : ι) : (s j).mulIndicator (f j) x = 1 :=
      Set.mulIndicator_of_notMem (fun hj ↦ hx ⟨j, hj⟩) (f j)
    simpa only [h1, tprod_one] using hasProd_one

/-- Over a pairwise disjoint family of sets, the product of the multiplicative indicators at a
point is one or one of the factors at that point. -/
@[to_additive /-- Over a pairwise disjoint family of sets, the sum of the indicators at a point
is zero or one of the summands at that point. -/]
theorem tprod_mulIndicator_apply_mem {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) (x : β) :
    ∏' j, (s j).mulIndicator (f j) x ∈ insert 1 (Set.range fun j ↦ f j x) := by
  by_cases hx : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hx
    exact Or.inr ⟨i, (hs.tprod_mulIndicator_apply_of_mem f hi).symm⟩
  · have h1 (j : ι) : (s j).mulIndicator (f j) x = 1 :=
      Set.mulIndicator_of_notMem (fun hj ↦ hx ⟨j, hj⟩) (f j)
    exact Or.inl (by simp only [h1, tprod_one])

end Pairwise

/-- Inseparable points have the same neighbourhoods, so a family has {lean}`L`-product {lean}`a` if
and only if it has {lean}`L`-product {lean}`b` whenever {lean}`a` and {lean}`b` are inseparable. -/
@[to_additive /-- Inseparable points have the same neighbourhoods, so a family has {lean}`L`-sum
{lean}`a` if and only if it has {lean}`L`-sum {lean}`b` whenever {lean}`a` and {lean}`b` are
inseparable. -/]
theorem Inseparable.hasProd_iff {α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : β → α} {a b : α} {L : SummationFilter β} (h : Inseparable a b) :
    HasProd f a L ↔ HasProd f b L := by
  simp only [HasProd, h.nhds_eq]

/-- Split the factor at {lean}`n` off a product over the closed upper interval {lean}`Set.Ici n`. -/
@[to_additive /-- Split the term at {lean}`n` off a sum over the closed upper interval
{lean}`Set.Ici n`. -/]
theorem Multipliable.tprod_Ici_eq_mul {ι α : Type*} [PartialOrder ι] [CommMonoid α]
    [TopologicalSpace α] [ContinuousMul α] [T2Space α] {f : ι → α} {n : ι}
    (hf : Multipliable fun m : Set.Ioi n ↦ f m) :
    ∏' m : Set.Ici n, f m = f n * ∏' m : Set.Ioi n, f m := by
  rw [← Set.insert_Ioi, ← Set.singleton_union, Multipliable.tprod_union_of_disjoint
    (Set.disjoint_singleton_left.2 (lt_irrefl _)) .of_finite hf, tprod_singleton]

/-- If {lean}`n` is not maximal, split off the first factor {lean}`f (n + 1)` of the product over
{lean}`Set.Ioi n` whenever the remaining tail is multipliable. -/
@[to_additive (dont_translate := ι) /-- If {lean}`n` is not maximal, split off the first term
{lean}`f (n + 1)` of the sum over {lean}`Set.Ioi n` whenever the remaining tail is summable. -/]
theorem Multipliable.tprod_Ioi_eq_mul {ι α : Type*} [PartialOrder ι] [Add ι] [One ι]
    [SuccAddOrder ι] [CommMonoid α] [TopologicalSpace α] [ContinuousMul α] [T2Space α]
    {f : ι → α} {n : ι} (hf : Multipliable fun m : Set.Ioi (n + 1) ↦ f m) (hn : ¬ IsMax n) :
    ∏' m : Set.Ioi n, f m = f (n + 1) * ∏' m : Set.Ioi (n + 1), f m := by
  rw [← Order.Ici_succ_of_not_isMax hn, Order.succ_eq_add_one, hf.tprod_Ici_eq_mul]

open Filter Topology in
/-- *Two-sided partial products over a locally finite linear order.* If the partial products
$`\prod_{a < j \le c} f j` converge to {lean}`v` as $`a \to -\infty` and the partial products
$`\prod_{c < j \le b} f j` converge to {lean}`w` as $`b \to \infty`, then the partial products
$`\prod_{a < j \le b} f j` converge to $`v \cdot w` as $`a \to -\infty` and $`b \to \infty`. -/
@[to_additive sum_Ioc_prod_atBot_atTop /-- *Two-sided partial sums over a locally finite linear
order.* If the partial sums $`\sum_{a < j \le c} f j` converge to {lean}`v` as $`a \to -\infty` and
the partial sums $`\sum_{c < j \le b} f j` converge to {lean}`w` as $`b \to \infty`, then the
partial sums $`\sum_{a < j \le b} f j` converge to $`v + w` as $`a \to -\infty` and $`b \to \infty`.
-/]
theorem Filter.Tendsto.prod_Ioc_prod_atBot_atTop {ι M : Type*} [LinearOrder ι]
    [LocallyFiniteOrder ι] [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] {f : ι → M}
    {c : ι} {v w : M}
    (hlow : Tendsto (fun a : ι ↦ ∏ j ∈ Finset.Ioc a c, f j) atBot (𝓝 v))
    (hhigh : Tendsto (fun b : ι ↦ ∏ j ∈ Finset.Ioc c b, f j) atTop (𝓝 w)) :
    Tendsto (fun ab : ι × ι ↦ ∏ j ∈ Finset.Ioc ab.1 ab.2, f j) (atBot ×ˢ atTop) (𝓝 (v * w)) := by
  refine ((hlow.comp tendsto_fst).mul (hhigh.comp tendsto_snd)).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot c),
    tendsto_snd.eventually (eventually_ge_atTop c)] with ab ha hb
  rw [Function.comp_apply, Function.comp_apply, ← Finset.prod_union
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc ha hb]

open Filter Set Topology in
/-- Let {lean}`s` be a monotone family of sets, each meeting the multiplicative support of {lean}`f`
in a finite set, which together cover that support. If {lean}`f` has product {lean}`a`, then the
finite products $`\prod_{x \in s(i)} f(x)` tend to {lean}`a`. -/
@[to_additive /-- Let {lean}`s` be a monotone family of sets, each meeting the support of {lean}`f`
in a finite set, which together cover that support. If {lean}`f` has sum {lean}`a`, then the finite
sums $`\sum_{x \in s(i)} f(x)` tend to {lean}`a`. -/]
theorem HasProd.tendsto_finprod_mem {ι α M : Type*} [Preorder ι] [CommMonoid M]
    [TopologicalSpace M] {f : α → M} {a : M} (hf : HasProd f a) {s : ι → Set α}
    (hs : Monotone s) (hfin : ∀ i, (s i ∩ mulSupport f).Finite)
    (hcover : mulSupport f ⊆ ⋃ i, s i) :
    Tendsto (fun i ↦ ∏ᶠ x ∈ s i, f x) atTop (𝓝 a) := by
  classical
  -- Pass to the subtype `mulSupport f`, on which the truncations `s i` become finsets
  -- exhausting the index type.
  let t (i : ι) : Finset (mulSupport f) := (hfin i).toFinset.subtype (· ∈ mulSupport f)
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun i j hij x hx ↦ ?_) fun x ↦ ?_
    · simp only [t, Finset.mem_subtype, Finite.mem_toFinset] at hx ⊢
      exact ⟨hs hij hx.1, hx.2⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover x.property)
      exact ⟨i, by simp [t, hi, x.property]⟩
  refine ((hasProd_subtype_mulSupport.2 hf).comp ht).congr fun i ↦ ?_
  rw [finprod_mem_eq_prod_of_inter_mulSupport_eq _ (t := (hfin i).toFinset)
    (by rw [Finite.coe_toFinset, inter_assoc, inter_self])]
  exact Finset.prod_subtype_of_mem f fun x hx ↦ ((Finite.mem_toFinset _).1 hx).2
