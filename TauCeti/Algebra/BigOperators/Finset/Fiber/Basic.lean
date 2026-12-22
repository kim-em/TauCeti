/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# Regrouping a finite sum by the fibres of a map

A sum (or product) over a finite type can be taken fibrewise along any map out of it: sum over
the values the map actually takes, and within each value over the indices sent there.

Mathlib's {name}`Fintype.sum_fiberwise` says this with the outer sum ranging over the whole
codomain, which needs the codomain finite. The version here indexes the outer sum by the _image_
instead, so it applies to a map into an arbitrary type — the situation whenever the codomain is a
quotient or a subtype with no finiteness available.

Regrouping along the coordinate projections of a finite dependent product turns a sum whose
summand is weighted by a sum of coordinate functions into a sum of one-coordinate sums against
the fibrewise masses; this is the algebraic core of multi-marginal linear programming.

Fibres over values the map does not take are empty, so a property holding at $`0` (or $`1`) and
for the fibre sums over the range holds for the fibre sum over every value of the codomain.

## Main results

* {forward}`TauCeti.prod_eq_prod_image_fiber`, {forward}`TauCeti.sum_eq_sum_image_fiber`:
  $`\prod_i F(i)` is the product, over the values $`g` takes, of the products of $`F` over the
  fibres of $`g`.
* {forward}`Equiv.prod_fiber_eq`, {forward}`Equiv.sum_fiber_eq`: taking a product or sum over a
  fibre of an equivalence selects its unique term.
* {forward}`TauCeti.prod_pow_card_filter_eq_prod_comp`,
  {forward}`TauCeti.sum_card_filter_nsmul_eq_sum_comp`: for $`g` mapping $`s` into $`t`,
  $`\prod_{i \in s} f(g(i))` is the product over $`j \in t` of $`f(j)` raised to the size of the
  fibre of $`g` over $`j`.
* {forward}`TauCeti.sum_smul_eq_sum_smul_sum_filter`: a linear combination
  $`\sum_{i \in s} c(i) \cdot v(i)` is the sum, over the coefficients $`a` in any $`t` containing
  them, of $`a` times the sum of the $`v(i)` with coefficient $`a`.
* {forward}`TauCeti.sum_sum_filter_mul_eq_sum_mul_comp`: for $`g` mapping $`s` into $`t`, weighting
  the sums of $`f` over the fibres of $`g` by $`w` and summing over $`t` gives
  $`\sum_{i \in s} f(i) \cdot w(g(i))`.
* {forward}`TauCeti.sum_sum_eval_mul`: summing $`\left(\sum_i \varphi(i, z(i))\right) \cdot f(z)`
  over a finite dependent product regroups, coordinate by coordinate, into
  $`\sum_i \sum_a \varphi(i, a) \cdot \sum_{z : z(i) = a} f(z)`.
* {forward}`TauCeti.sum_sum_mul_apply_eq_sum_sum_sum_ite_mul`: a double sum of
  $`w(x, y) \cdot f(T(x, y), S(x, y))` is the double sum over $`(t, s)` of the weight of the fibre
  of $`(T, S)` over $`(t, s)` times $`f(t, s)`.
* {forward}`TauCeti.prod_filter_eq_apply_of_injective`,
  {forward}`TauCeti.sum_filter_eq_apply_of_injective`: along an injective map the fibre product
  (sum) at the value of $`j` is just $`F(j)`.
* {forward}`TauCeti.lt_sum_filter_eq_apply_of_injective`: a strict lower bound for $`F` bounds every
  fibre sum of an injective map.
* {forward}`TauCeti.forall_prod_filter_eq_of_forall_apply`,
  {forward}`TauCeti.forall_sum_filter_eq_of_forall_apply`: a property holding at the unit and at
  fibre products over the range holds at every fibre product; for instance a lower bound $`c \le 0`
  on the fibre sums over the range bounds every fibre sum.
* {forward}`Finset.card_filter_apply_eq_sum_card_filter`: counting elements $`e \in s` satisfying
  $`P(f(e), e)` splits fiberwise along $`f` over any $`t` containing the relevant image values.
* {forward}`Finset.sum_sum_ite_eq_sum_card_filter_sq`: the ordered pairs of elements of $`s` with
  the same image under $`f` number $`\sum_a m_a^2`, where $`m_a` is the number of elements of $`s`
  that $`f` sends to $`a` and $`a` ranges over any finite set that contains the image of $`s`.
* {forward}`Finset.card_sq_le_card_mul_card_filter_eq`: Cauchy–Schwarz over the fibres; if $`f` maps
  $`s` into $`t`, then $`|s|^2 \le |t| \cdot |\{p \in s \times s \mid f(p_1) = f(p_2)\}|`.
* {forward}`TauCeti.sum_mul_eq_zero_iff_const_on_fibers`: a function $`g : \sigma \to R` is
  orthogonal to every vector with vanishing fibre sums along $`b` if and only if $`g` is constant on
  each fibre of $`b`.
-/

public section

namespace TauCeti

open Finset

/-- Taking a product over a fibre of an equivalence selects the unique term in that fibre. -/
@[to_additive (attr := simp)
  /-- Taking a sum over a fibre of an equivalence selects the unique term in that fibre. -/]
theorem _root_.Equiv.prod_fiber_eq {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [CommMonoid M] (e : ι ≃ κ) (b : ι → M) (j : κ) :
    ∏ i with e i = j, b i = b (e.symm j) := by
  classical
  simp only [← e.eq_symm_apply]
  rw [filter_eq' univ (e.symm j)]
  simp

/-- *A finite product is the product over the values actually taken of the products over their
fibres.* Multiplying {lean}`F` over all of {lean}`ι` is multiplying, over each $`k` in the image of
{lean}`g`, the contribution of the indices {lean}`g` sends to $`k`.

The outer index is {lean}`Finset.univ.image g` rather than all of {lean}`κ`, so no finiteness of
{lean}`κ` is needed; that is the difference from {name}`Fintype.prod_fiberwise`. -/
@[to_additive /-- *A finite sum is the sum over the values actually taken of the sums over their
fibres.* Summing {lean}`F` over all of {lean}`ι` is summing, over each $`k` in the image of
{lean}`g`, the contribution of the indices {lean}`g` sends to $`k`.

The outer index is {lean}`Finset.univ.image g` rather than all of {lean}`κ`, so no finiteness of
{lean}`κ` is needed; that is the difference from {name}`Fintype.sum_fiberwise`. -/]
theorem prod_eq_prod_image_fiber {ι κ M : Type*} [Fintype ι] [DecidableEq κ] [CommMonoid M]
    (g : ι → κ) (F : ι → M) :
    ∏ i, F i = ∏ k ∈ univ.image g, ∏ i : {i // g i = k}, F i := by
  rw [← prod_fiberwise_of_maps_to (g := g) fun i _ ↦ mem_image_of_mem _ (mem_univ i)]
  exact prod_congr rfl fun k _ ↦ prod_subtype _ (by simp) _

/-- *A product of values along a map, counted by fibres.* If {lean}`g` maps {lean}`s` into
{lean}`t`, then {lean}`∏ i ∈ s, f (g i)` is the product over $`j \in t` of $`f(j)` raised to the
number of $`i \in s` that {lean}`g` sends to $`j`. Unlike {name}`Finset.prod_comp`, the outer index
is any {lean}`t` containing the image. -/
@[to_additive sum_card_filter_nsmul_eq_sum_comp /-- *A sum of values along a map, counted by
fibres.* If {lean}`g` maps {lean}`s` into {lean}`t`, then {lean}`∑ i ∈ s, f (g i)` is the sum over
$`j \in t` of $`f(j)` taken as many times as there are $`i \in s` that {lean}`g` sends to $`j`.
Unlike {name}`Finset.sum_comp`, the outer index is any {lean}`t` containing the image. -/]
theorem prod_pow_card_filter_eq_prod_comp {ι κ M : Type*} [DecidableEq κ] [CommMonoid M]
    {s : Finset ι} {t : Finset κ} {g : ι → κ} (h : ∀ i ∈ s, g i ∈ t) (f : κ → M) :
    ∏ j ∈ t, f j ^ #{i ∈ s | g i = j} = ∏ i ∈ s, f (g i) := by
  simp_rw [← prod_const]
  exact prod_fiberwise_of_maps_to' h f

/-- *Grouping a linear combination by its coefficients.* If {lean}`c` maps {lean}`s` into {lean}`t`,
then {lean}`∑ i ∈ s, c i • v i` is the sum over $`a \in t` of $`a` times the sum of the $`v(i)` with
coefficient $`a`. -/
theorem sum_smul_eq_sum_smul_sum_filter {ι R M : Type*} [DecidableEq R] [Monoid R]
    [AddCommMonoid M] [DistribMulAction R M] {s : Finset ι} {t : Finset R} {c : ι → R}
    (h : ∀ i ∈ s, c i ∈ t) (v : ι → M) :
    ∑ i ∈ s, c i • v i = ∑ a ∈ t, a • ∑ i ∈ s with c i = a, v i := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [smul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]

/-- *Weighting fibre sums by a function on the codomain.* If {lean}`g` maps {lean}`s` into
{lean}`t`, then the sum over $`j \in t` of the sum of {lean}`f` over the fibre of {lean}`g` at $`j`,
times $`w(j)`, is {lean}`∑ i ∈ s, f i * w (g i)`. -/
theorem sum_sum_filter_mul_eq_sum_mul_comp {ι κ R : Type*} [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] {s : Finset ι} {t : Finset κ} {g : ι → κ}
    (h : ∀ i ∈ s, g i ∈ t) (f : ι → R) (w : κ → R) :
    ∑ j ∈ t, (∑ i ∈ s with g i = j, f i) * w j = ∑ i ∈ s, f i * w (g i) := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]

/-- *Regrouping a product-indexed sum by coordinates.* Summing {lean}`f` against a weight that is a
sum of one-coordinate functions is the same as summing, for each coordinate $`i` and each value $`a`
there, the value $`\varphi i a` against the mass {lean}`f` puts on the fibre $`\{z \mid z(i) = a\}`.
-/
theorem sum_sum_eval_mul {ι : Type*} {X : ι → Type*} {R : Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [NonUnitalNonAssocSemiring R]
    (φ : ∀ i, X i → R) (f : (∀ i, X i) → R) :
    ∑ z : ∀ i, X i, (∑ i, φ i (z i)) * f z =
      ∑ i, ∑ a, φ i a * ∑ z with z i = a, f z := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fiberwise univ (Function.eval i) fun z ↦ φ i (z i) * f z]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun z hz ↦ by rw [(mem_filter.1 hz).2]

/-- *Regrouping a weighted double sum by the values of two maps.* A double sum of
$`w(x, y) \cdot f(T(x, y), S(x, y))` is the double sum over $`(t, s)` of the total weight {lean}`w`
of the pairs $`(x, y)` with $`T(x, y) = t` and $`S(x, y) = s` times $`f(t, s)`. -/
theorem sum_sum_mul_apply_eq_sum_sum_sum_ite_mul {ι κ α β R : Type*} [Fintype ι] [Fintype κ]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [NonUnitalNonAssocSemiring R]
    (w : ι → κ → R) (T : ι → κ → α) (S : ι → κ → β) (f : α → β → R) :
    ∑ x, ∑ y, w x y * f (T x y) (S x y) =
      ∑ t, ∑ s, (∑ x, ∑ y, if T x y = t ∧ S x y = s then w x y else 0) * f t s := by
  simp only [sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm_cycle]
  refine sum_congr rfl fun y _ ↦ ?_
  simp [ite_and]

/-- Along an injective map the fibre above the value at {lean}`j` is the singleton
{lean}`({j} : Finset ι)`, so the product of {lean}`F` over it is {lean}`F j`. -/
@[to_additive (attr := simp) /-- Along an injective map the fibre above the value at {lean}`j` is
the singleton {lean}`({j} : Finset ι)`, so the sum of {lean}`F` over it is {lean}`F j`. -/]
theorem prod_filter_eq_apply_of_injective {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [CommMonoid M] {g : ι → κ} (hg : Function.Injective g) (F : ι → M) (j : ι) :
    ∏ i with g i = g j, F i = F j := by
  have hfilter : univ.filter (fun i ↦ g i = g j) = {j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact hg.eq_iff
  rw [hfilter, prod_singleton]

/-- Along an injective map every fibre sum at a value of {lean}`g` is a value of {lean}`F`, so a
strict lower bound for {lean}`F` is a strict lower bound for all those fibre sums. -/
theorem lt_sum_filter_eq_apply_of_injective {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [AddCommMonoid M] [Preorder M] {g : ι → κ} (hg : Function.Injective g) {F : ι → M} {c : M}
    (h : ∀ j, c < F j) (j : ι) : c < ∑ i with g i = g j, F i := by
  rw [sum_filter_eq_apply_of_injective hg F j]
  exact h j

/-- A property holding at one and at every fibre product over the range holds at every fibre
product, since fibres outside the range are empty. -/
@[to_additive /-- A property holding at zero and at every fibre sum over the range holds at every
fibre sum, since fibres outside the range are empty. -/]
theorem forall_prod_filter_eq_of_forall_apply {ι κ M : Type*} [Fintype ι] [DecidableEq κ]
    [CommMonoid M] {g : ι → κ} {F : ι → M} {p : M → Prop} (unit : p 1)
    (h : ∀ j, p (∏ i with g i = g j, F i)) (k : κ) :
    p (∏ i with g i = k, F i) := by
  by_cases hk : k ∈ Set.range g
  · obtain ⟨j, rfl⟩ := hk
    exact h j
  · rwa [prod_eq_one fun i hi ↦ (hk ⟨i, (mem_filter.mp hi).2⟩).elim]

/-- Partitioning {lean}`s` along $`f : \iota \to \kappa` splits the count of elements $`e \in s`
satisfying $`P(f(e), e)` into a sum over any {lean}`t : Finset κ` containing $`f(e)` on those
elements.
-/
theorem _root_.Finset.card_filter_apply_eq_sum_card_filter {ι κ : Type*} [DecidableEq κ]
    {f : ι → κ} {s : Finset ι} {t : Finset κ} (P : κ → ι → Prop) [∀ c e, Decidable (P c e)]
    (h : ∀ e ∈ s, P (f e) e → f e ∈ t) :
    #{e ∈ s | P (f e) e} = ∑ c ∈ t, #{e ∈ s | f e = c ∧ P c e} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) fun e he ↦
    h e (mem_filter.1 he).1 (mem_filter.1 he).2]
  refine sum_congr rfl fun c _ ↦ congrArg card (ext fun e ↦ ?_)
  simp only [mem_filter]
  exact ⟨fun ⟨⟨he, hP⟩, hf⟩ ↦ ⟨he, hf, hf ▸ hP⟩, fun ⟨he, hf, hP⟩ ↦ ⟨⟨he, hf.symm ▸ hP⟩, hf⟩⟩

/-- The ordered pairs of elements of {lean}`s` with the same image under {lean}`f` number
$`\sum_{a \in t} m_a^2`, where $`m_a` is the number of elements of {lean}`s` that {lean}`f` sends to
$`a`, for any {lean}`t : Finset κ` that contains the image of {lean}`s`. -/
theorem _root_.Finset.sum_sum_ite_eq_sum_card_filter_sq {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) {t : Finset κ} (h : ∀ x ∈ s, f x ∈ t) :
    ∑ x ∈ s, ∑ y ∈ s, (if f x = f y then 1 else 0) = ∑ a ∈ t, #{x ∈ s | f x = a} ^ 2 := by
  have hrow (x) (_ : x ∈ s) :
      ∑ y ∈ s, (if f x = f y then 1 else 0) = #{y ∈ s | f y = f x} := by
    rw [sum_boole, Nat.cast_id]
    exact congr_arg card (filter_congr fun _ _ ↦ eq_comm)
  rw [sum_congr rfl hrow]
  simpa only [nsmul_eq_mul, Nat.cast_id, sq] using
    (TauCeti.sum_card_filter_nsmul_eq_sum_comp h fun a ↦ #{y ∈ s | f y = a}).symm

/-- *Cauchy–Schwarz over the fibres.* If {lean}`f` maps {lean}`s` into {lean}`t`, then
{lean}`#s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2}`. -/
theorem _root_.Finset.card_sq_le_card_mul_card_filter_eq {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (f : ι → κ) {t : Finset κ} (h : ∀ x ∈ s, f x ∈ t) :
    #s ^ 2 ≤ #t * #{p ∈ s ×ˢ s | f p.1 = f p.2} := by
  rw [card_filter, sum_product, sum_sum_ite_eq_sum_card_filter_sq s f h,
    card_eq_sum_card_fiberwise h]
  exact sq_sum_le_card_mul_sum_sq

/-- A function $`g : \sigma \to R` is orthogonal to every vector whose fibre sums along {lean}`b`
vanish if and only if {lean}`g` is constant on each fibre of {lean}`b`. -/
theorem sum_mul_eq_zero_iff_const_on_fibers {σ ι R : Type*} [Fintype σ] [DecidableEq ι] [Ring R]
    (b : σ → ι) (g : σ → R) :
    (∀ d : σ → R, (∀ j, ∑ k with b k = b j, d k = 0) → ∑ j, d j * g j = 0) ↔
      ∀ j k, b j = b k → g j = g k := by
  classical
  constructor
  · intro h j k hjk
    by_cases hne : j = k
    · rw [hne]
    · let d : σ → R := fun l ↦ (if l = j then (1 : R) else 0) - (if l = k then 1 else 0)
      have hd : ∀ l, ∑ m with b m = b l, d m = 0 := by
        intro l
        simp only [d, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, hjk]
        split_ifs <;> simp
      have hsum := h d hd
      simp only [d, sub_mul, one_mul, zero_mul, ite_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
        ↓reduceIte] at hsum
      exact sub_eq_zero.mp hsum
  · intro hconst d hd
    rw [← sum_fiberwise_of_maps_to (g := b) (fun j _ ↦ mem_image_of_mem b (mem_univ j))]
    refine sum_eq_zero fun c hc ↦ ?_
    obtain ⟨j₀, -, rfl⟩ := mem_image.mp hc
    calc ∑ k with b k = b j₀, d k * g k
        = ∑ k with b k = b j₀, d k * g j₀ :=
          sum_congr rfl fun k hk ↦ by rw [hconst k j₀ (mem_filter.mp hk).2]
      _ = (∑ k with b k = b j₀, d k) * g j₀ := by rw [← sum_mul]
      _ = 0 := by rw [hd j₀, zero_mul]

end TauCeti
