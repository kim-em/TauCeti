/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Relation
import scripts.DocRoles

set_option doc.verso true

/-!
# Rooted trees for the order theory of Runge–Kutta methods

The Taylor expansions of the exact flow of $`y' = f(y)` and of one Runge–Kutta step are indexed by
unordered rooted trees, the _Butcher trees_. Each tree $`t` carries its order $`|t|` (the number of
vertices), its density $`\gamma(t)` and its symmetry $`\sigma(t)`; the exact flow has the
coefficients $`1/\gamma`, and the B-series of a method divides by $`\sigma`.

A tree is built recursively as $`[t_1, \ldots, t_m]`, a root with the subtrees $`t_1, \ldots, t_m`
attached to it, where the order of the subtrees does not matter. This file realizes that as follows.

* {forward}`TauCeti.OrderedTree` is the inductive type of finite trees whose children are ordered:
  {forward (full := TauCeti.OrderedTree.node)}`OrderedTree.node` $`m` $`ch` with $`ch` of type
  {forward_lean (ns := TauCeti)}`Fin m → OrderedTree`. This indexing is the one an elementary
  differential $`f^{(m)}(y)(F(t_1)(y), \ldots, F(t_m)(y))` evaluates on.
* {forward}`TauCeti.OrderedTree.Swap` reorders the children of one vertex, and
  {forward}`TauCeti.ButcherTree` is the quotient
  {forward_lean (ns := TauCeti.OrderedTree.Swap)}`Quot OrderedTree.Swap`.
* The order, density, symmetry and ordered weight are defined by recursion on ordered trees:
  $`|[t_1, \ldots, t_m]| = 1 + \sum_i |t_i|`,
  $`\gamma([t_1, \ldots, t_m]) = |t| \gamma(t_1) \cdots \gamma(t_m)`,
  $`\sigma([t_1, \ldots, t_m]) = \sigma(t_1) \cdots \sigma(t_m) \mu_1! \mu_2! \cdots` with $`\mu`
  the multiplicities of equal subtrees, and the ordered weight is the product over the vertices of
  the factorials of their numbers of children. On a Butcher tree each is evaluated on the
  representative {forward (full := TauCeti.ButcherTree.out)}`ButcherTree.out`.

## Main declarations

* {forward}`TauCeti.ButcherTree.mk`, {forward}`TauCeti.ButcherTree.out`: the tree of an ordered
  tree, and a chosen representative.
* {forward}`TauCeti.ButcherTree.node`: the tree $`[t_1, \ldots, t_m]` of a multiset of trees, and
  {forward}`TauCeti.ButcherTree.children`, its inverse.
* {forward}`TauCeti.ButcherTree.order`, {forward}`TauCeti.ButcherTree.density`,
  {forward}`TauCeti.ButcherTree.symmetry`, {forward}`TauCeti.ButcherTree.orderedWeight`.

## Main results

* {forward}`TauCeti.ButcherTree.order_mk`, {forward}`TauCeti.ButcherTree.density_mk`,
  {forward}`TauCeti.ButcherTree.symmetry_mk`, {forward}`TauCeti.ButcherTree.orderedWeight_mk`: the
  four tree functions do not depend on the representative.
* {forward}`TauCeti.ButcherTree.mk_node`: the tree of
  {forward (full := TauCeti.OrderedTree.node)}`OrderedTree.node` $`m` $`ch` depends only on the
  multiset of the trees of the children, and {forward}`TauCeti.ButcherTree.node_injective`,
  {forward}`TauCeti.ButcherTree.node_children`: every tree is $`[t_1, \ldots, t_m]` for exactly one
  multiset.
* {forward}`TauCeti.ButcherTree.induction_on`: induction over $`[t_1, \ldots, t_m]`.
* {forward}`TauCeti.ButcherTree.order_node`, {forward}`TauCeti.ButcherTree.density_node`,
  {forward}`TauCeti.ButcherTree.symmetry_node`, {forward}`TauCeti.ButcherTree.orderedWeight_node`:
  the recursive formulas on Butcher trees.
* {forward}`TauCeti.ButcherTree.order_eq_one_iff`: the only tree of order one is the single vertex.
* {forward}`TauCeti.ButcherTree.density_dvd_factorial`: $`\gamma(t)` divides $`|t|!`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, _Solving Ordinary Differential Equations I_, 2nd ed.,
  Springer, 1993, Definitions II.2.4–2.5 and II.2.12.
* E. Hairer, C. Lubich and G. Wanner, _Geometric Numerical Integration_, 2nd ed., Springer,
  2006, Definitions III.1.1 and III.1.7, and (1.30)–(1.32).
* J. C. Butcher, _Numerical Methods for Ordinary Differential Equations_, 3rd ed., Wiley, 2016,
  Section 304, Theorem 304A and (304a).
-/

public section

open Finset Function

namespace TauCeti

/-- A finite tree whose children are ordered: a root with $`m` children, numbered by
{forward_lean}`Fin m`. -/
inductive OrderedTree : Type
  | node (m : ℕ) (child : Fin m → OrderedTree)

namespace OrderedTree

/-- The order $`|t|` of an ordered tree, its number of vertices. -/
def order : OrderedTree → ℕ
  | node _ ch => 1 + ∑ i, order (ch i)

/-- The density $`\gamma(t)` of an ordered tree:
$`\gamma([t_1, \ldots, t_m]) = |t| \gamma(t_1) \cdots \gamma(t_m)`. -/
def density : OrderedTree → ℕ
  | node m ch => order (node m ch) * ∏ i, density (ch i)

/-- The ordered weight of an ordered tree: the product over its vertices of the factorials of
their numbers of children. -/
def orderedWeight : OrderedTree → ℕ
  | node m ch => m.factorial * ∏ i, orderedWeight (ch i)

@[simp] theorem order_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).order = 1 + ∑ i, (ch i).order := (rfl)

@[simp] theorem density_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).density = (node m ch).order * ∏ i, (ch i).density := (rfl)

@[simp] theorem orderedWeight_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).orderedWeight = m.factorial * ∏ i, (ch i).orderedWeight := (rfl)

theorem one_le_order (τ : OrderedTree) : 1 ≤ τ.order := by
  cases τ
  simp

/-- The root of an ordered tree has fewer children than the tree has vertices. -/
theorem lt_order_node (m : ℕ) (ch : Fin m → OrderedTree) : m < (node m ch).order := by
  have h : m ≤ ∑ i, (ch i).order := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ one_le_order (ch i)
  rw [order_node]
  omega

/-- Every child of the root of an ordered tree has fewer vertices than the tree. -/
theorem order_child_lt_order_node (m : ℕ) (ch : Fin m → OrderedTree) (i : Fin m) :
    (ch i).order < (node m ch).order := by
  have h : (ch i).order ≤ ∑ k, (ch k).order :=
    Finset.single_le_sum (f := fun k ↦ (ch k).order) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [order_node]
  omega

theorem density_pos (τ : OrderedTree) : 0 < τ.density := by
  induction τ with
  | node m ch ih =>
    rw [density_node]
    exact Nat.mul_pos (one_le_order _) (Finset.prod_pos fun i _ ↦ ih i)

theorem orderedWeight_pos (τ : OrderedTree) : 0 < τ.orderedWeight := by
  induction τ with
  | node m ch ih =>
    exact Nat.mul_pos m.factorial_pos (Finset.prod_pos fun i _ ↦ ih i)

/-- The density divides the factorial of the order. -/
theorem density_dvd_factorial (τ : OrderedTree) : τ.density ∣ τ.order.factorial := by
  induction τ with
  | node m ch ih =>
    rw [density_node, order_node, add_comm, Nat.factorial_succ]
    exact Nat.mul_dvd_mul_left _ ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ih i).trans
      (Nat.prod_factorial_dvd_factorial_sum _ _))

/-- One reordering step: permute the children of the root, or reorder inside one child. -/
inductive Swap : OrderedTree → OrderedTree → Prop
  | perm {m : ℕ} (ch : Fin m → OrderedTree) (e : Equiv.Perm (Fin m)) :
      Swap (node m ch) (node m (ch ∘ e))
  | child {m : ℕ} (ch : Fin m → OrderedTree) (i : Fin m) {τ : OrderedTree} (h : Swap (ch i) τ) :
      Swap (node m ch) (node m (Function.update ch i τ))

end OrderedTree

/-- A rooted tree in the sense of Butcher: an ordered tree up to reordering of the children of
its vertices. -/
def ButcherTree : Type := Quot OrderedTree.Swap

namespace ButcherTree

/-- The rooted tree of an ordered tree. -/
def mk (τ : OrderedTree) : ButcherTree := Quot.mk _ τ

/-- A chosen ordered representative of a rooted tree. -/
noncomputable def out (t : ButcherTree) : OrderedTree := Quot.out t

/-- Equality of rooted trees is decided classically; it lets the symmetry count equal subtrees
with {name}`Multiset.count`. -/
noncomputable instance : DecidableEq ButcherTree := Classical.decEq _

@[simp] theorem mk_out (t : ButcherTree) : mk t.out = t := Quot.out_eq t

theorem mk_surjective : Function.Surjective mk := fun t ↦ ⟨t.out, mk_out t⟩

theorem mk_eq_mk_iff {τ τ' : OrderedTree} :
    mk τ = mk τ' ↔ Relation.EqvGen OrderedTree.Swap τ τ' :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

end ButcherTree

theorem OrderedTree.Swap.mk_eq {τ τ' : OrderedTree} (h : Swap τ τ') :
    ButcherTree.mk τ = ButcherTree.mk τ' :=
  Quot.sound h

namespace OrderedTree

/-- The trees of the children of an ordered tree, as a multiset. -/
def childMultiset : OrderedTree → Multiset ButcherTree
  | node _ ch => (List.ofFn fun i ↦ ButcherTree.mk (ch i) : Multiset ButcherTree)

@[simp] theorem childMultiset_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).childMultiset = (List.ofFn fun i ↦ ButcherTree.mk (ch i) : Multiset _) := (rfl)

/-- The symmetry $`\sigma(t)` of an ordered tree:
$`\sigma([t_1, \ldots, t_m]) = \sigma(t_1) \cdots \sigma(t_m) \mu_1! \mu_2! \cdots`, with $`\mu` the
multiplicities of the trees of the children. -/
noncomputable def symmetry : OrderedTree → ℕ
  | node m ch => (∏ i, symmetry (ch i)) *
      ∏ u ∈ (node m ch).childMultiset.toFinset, ((node m ch).childMultiset.count u).factorial

@[simp] theorem symmetry_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).symmetry = (∏ i, (ch i).symmetry) *
      ∏ u ∈ (node m ch).childMultiset.toFinset, ((node m ch).childMultiset.count u).factorial :=
  (rfl)

theorem symmetry_pos (τ : OrderedTree) : 0 < τ.symmetry := by
  induction τ with
  | node m ch ih =>
    rw [symmetry_node]
    exact Nat.mul_pos (Finset.prod_pos fun i _ ↦ ih i)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)

namespace Swap

variable {τ τ' : OrderedTree}

theorem childMultiset_eq (h : Swap τ τ') : τ.childMultiset = τ'.childMultiset := by
  cases h with
  | perm ch e =>
    simp only [childMultiset_node, ← Fin.univ_val_map]
    conv_lhs => rw [← Multiset.map_univ_val_equiv e]
    rw [Multiset.map_map]
    rfl
  | child ch i h =>
    simp only [childMultiset_node, apply_update (fun _ ↦ ButcherTree.mk), ← h.mk_eq,
      update_eq_self]

theorem order_eq (h : Swap τ τ') : τ.order = τ'.order := by
  induction h with
  | perm ch e => simp [Equiv.sum_comp e fun i ↦ (ch i).order]
  | child ch i _ ih => simp only [order_node, apply_update (fun _ ↦ order), ← ih, update_eq_self]

theorem density_eq (h : Swap τ τ') : τ.density = τ'.density := by
  induction h with
  | perm ch e =>
    rw [density_node, density_node, (Swap.perm ch e).order_eq]
    simp [Equiv.prod_comp e fun i ↦ (ch i).density]
  | child ch i h ih =>
    rw [density_node, density_node, (Swap.child ch i h).order_eq]
    simp only [apply_update (fun _ ↦ density), ← ih, update_eq_self]

theorem orderedWeight_eq (h : Swap τ τ') : τ.orderedWeight = τ'.orderedWeight := by
  induction h with
  | perm ch e => simp [Equiv.prod_comp e fun i ↦ (ch i).orderedWeight]
  | child ch i _ ih =>
    simp only [orderedWeight_node, apply_update (fun _ ↦ orderedWeight), ← ih, update_eq_self]

theorem symmetry_eq (h : Swap τ τ') : τ.symmetry = τ'.symmetry := by
  induction h with
  | perm ch e =>
    rw [symmetry_node, symmetry_node, (Swap.perm ch e).childMultiset_eq]
    simp [Equiv.prod_comp e fun i ↦ (ch i).symmetry]
  | child ch i h ih =>
    rw [symmetry_node, symmetry_node, (Swap.child ch i h).childMultiset_eq]
    simp only [apply_update (fun _ ↦ symmetry), ← ih, update_eq_self]

end Swap

end OrderedTree

namespace ButcherTree

open OrderedTree

/-- A function on ordered trees that is invariant under {name}`Swap` takes the same value on every
representative: {lean}`g (mk τ).out = g τ`. -/
theorem apply_out_mk_of_swap {β : Type*} (g : OrderedTree → β)
    (hg : ∀ τ τ', Swap τ τ' → g τ = g τ') (τ : OrderedTree) : g (mk τ).out = g τ := by
  simpa only [mk, Quot.lift_mk] using congrArg (Quot.lift g hg) (mk_out (mk τ))

/-- The order $`|t|` of a rooted tree, its number of vertices. -/
noncomputable def order (t : ButcherTree) : ℕ := t.out.order

/-- The order of a representative is the order of its rooted tree. -/
@[simp] theorem order_out (t : ButcherTree) : t.out.order = t.order := (rfl)

/-- The density $`\gamma(t)` of a rooted tree. -/
noncomputable def density (t : ButcherTree) : ℕ := t.out.density

/-- The symmetry $`\sigma(t)` of a rooted tree. -/
noncomputable def symmetry (t : ButcherTree) : ℕ := t.out.symmetry

/-- The ordered weight of a rooted tree, the product over its vertices of the factorials of
their numbers of children. -/
noncomputable def orderedWeight (t : ButcherTree) : ℕ := t.out.orderedWeight

/-- The trees $`t_1, \ldots, t_m` of the children of the root of $`[t_1, \ldots, t_m]`. -/
noncomputable def children (t : ButcherTree) : Multiset ButcherTree := t.out.childMultiset

/-- The order of the rooted tree of {lean}`τ` is the order of {lean}`τ`. -/
@[simp] theorem order_mk (τ : OrderedTree) : (mk τ).order = τ.order :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.order_eq) τ

/-- The density of the rooted tree of {lean}`τ` is the density of {lean}`τ`. -/
@[simp] theorem density_mk (τ : OrderedTree) : (mk τ).density = τ.density :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.density_eq) τ

/-- The symmetry of the rooted tree of {lean}`τ` is the symmetry of {lean}`τ`. -/
@[simp] theorem symmetry_mk (τ : OrderedTree) : (mk τ).symmetry = τ.symmetry :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.symmetry_eq) τ

/-- The ordered weight of the rooted tree of {lean}`τ` is the ordered weight of {lean}`τ`. -/
@[simp] theorem orderedWeight_mk (τ : OrderedTree) : (mk τ).orderedWeight = τ.orderedWeight :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.orderedWeight_eq) τ

/-- The children of the rooted tree of {lean}`τ` are the trees of the children of {lean}`τ`. -/
@[simp] theorem children_mk (τ : OrderedTree) : (mk τ).children = τ.childMultiset :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.childMultiset_eq) τ

/-- Replacing one child by an equivalent ordered tree does not change the rooted tree. -/
private theorem mk_node_update {m : ℕ} (ch : Fin m → OrderedTree) (i : Fin m)
    {τ τ' : OrderedTree} (h : mk τ = mk τ') :
    mk (.node m (Function.update ch i τ)) = mk (.node m (Function.update ch i τ')) := by
  have hg (a b : OrderedTree) (hab : Swap a b) :
      mk (.node m (Function.update ch i a)) = mk (.node m (Function.update ch i b)) := by
    simpa using (Swap.child (Function.update ch i a) i (by simpa using hab)).mk_eq
  simpa only [mk, Quot.lift_mk] using congrArg (Quot.lift _ hg) h

/-- Replacing every child by an equivalent ordered tree does not change the rooted tree. -/
private theorem mk_node_congr {m : ℕ} {ch ch' : Fin m → OrderedTree}
    (h : ∀ i, mk (ch i) = mk (ch' i)) : mk (.node m ch) = mk (.node m ch') := by
  suffices ∀ S : Finset (Fin m),
      mk (.node m ch) = mk (.node m fun i ↦ if i ∈ S then ch' i else ch i) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [ih]
    have hfun : (fun i ↦ if i ∈ insert a S then ch' i else ch i) =
        Function.update (fun i ↦ if i ∈ S then ch' i else ch i) a (ch' a) := by
      funext i
      rcases eq_or_ne i a with rfl | hi <;> simp [*]
    have ha' : mk ((fun i ↦ if i ∈ S then ch' i else ch i) a) = mk (ch' a) := by
      simpa [ha] using h a
    rw [hfun, ← mk_node_update _ a ha', Function.update_eq_self]

/-- Two ordered trees whose children have the same multiset of rooted trees give the same rooted
tree. -/
private theorem mk_node_eq_of_childMultiset_eq {m m' : ℕ} {ch : Fin m → OrderedTree}
    {ch' : Fin m' → OrderedTree}
    (h : (node m ch).childMultiset = (node m' ch').childMultiset) :
    mk (.node m ch) = mk (.node m' ch') := by
  simp only [childMultiset_node, ← Fin.univ_val_map] at h
  obtain rfl : m = m' := by simpa using congrArg Multiset.card h
  have hcard (u : ButcherTree) :
      Fintype.card {i // mk (ch i) = u} = Fintype.card {i // mk (ch' i) = u} := by
    have := congrArg (Multiset.count u) h
    simp only [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
      at this ⊢
    simpa only [eq_comm] using this
  let e : Fin m ≃ Fin m :=
    Equiv.ofFiberEquiv (f := fun i ↦ mk (ch i)) (g := fun i ↦ mk (ch' i))
      fun u ↦ Fintype.equivOfCardEq (hcard u)
  have he (i : Fin m) : mk (ch' (e i)) = mk (ch i) := 
    Equiv.ofFiberEquiv_map (f := fun i ↦ mk (ch i)) (g := fun i ↦ mk (ch' i)) _ i
  exact (mk_node_congr fun i ↦ (he i).symm).trans (Swap.perm ch' e).mk_eq.symm

/-- The rooted tree $`[t_1, \ldots, t_m]` with root children $`t_1, \ldots, t_m`. -/
noncomputable def node (s : Multiset ButcherTree) : ButcherTree :=
  mk (.node s.toList.length fun i ↦ (s.toList.get i).out)

private theorem childMultiset_node_out (s : Multiset ButcherTree) :
    (OrderedTree.node s.toList.length fun i ↦ (s.toList.get i).out).childMultiset = s := by
  simp only [childMultiset_node, mk_out]
  rw [List.ofFn_get, Multiset.coe_toList]

/-- The rooted tree of {lean}`OrderedTree.node m ch` is $`[mk (ch 0), \ldots, mk (ch (m - 1))]`, so
it depends only on the multiset of the trees of the children. -/
@[simp] theorem mk_node (m : ℕ) (ch : Fin m → OrderedTree) :
    mk (.node m ch) = node (List.ofFn fun i ↦ mk (ch i) : Multiset ButcherTree) := by
  rw [node]
  exact mk_node_eq_of_childMultiset_eq (by rw [childMultiset_node_out, childMultiset_node])

/-- The children of $`[t_1, \ldots, t_m]` are $`t_1, \ldots, t_m`: {name}`children` is a left
inverse of {name}`node`. -/
@[simp] theorem children_node (s : Multiset ButcherTree) : (node s).children = s := by
  rw [node, children_mk, childMultiset_node_out]

/-- Every rooted tree is $`[t_1, \ldots, t_m]` for its children $`t_1, \ldots, t_m`:
{name}`children` is a right inverse of {name}`node`. -/
@[simp] theorem node_children (t : ButcherTree) : node t.children = t := by
  obtain ⟨⟨m, ch⟩, rfl⟩ := mk_surjective t
  simp

/-- {name}`node` is injective: $`[t_1, \ldots, t_m]` determines the multiset $`t_1, \ldots, t_m`. -/
theorem node_injective : Function.Injective node :=
  Function.LeftInverse.injective children_node

/-- Two rooted trees $`[t_1, \ldots, t_m]` are equal exactly when their multisets of children are.
-/
@[simp] theorem node_inj {s s' : Multiset ButcherTree} : node s = node s' ↔ s = s' :=
  node_injective.eq_iff

/-- Every multiset of rooted trees is the multiset of the trees of the children of an ordered
tree. -/
theorem exists_eq_childMultiset (s : Multiset ButcherTree) :
    ∃ (m : ℕ) (ch : Fin m → OrderedTree),
      (List.ofFn fun i ↦ mk (ch i) : Multiset ButcherTree) = s :=
  ⟨_, _, childMultiset_node_out s⟩

/-- Induction on rooted trees: a property that holds for $`[t_1, \ldots, t_m]` whenever it holds for
$`t_1, \ldots, t_m` holds for every rooted tree. -/
@[elab_as_elim]
theorem induction_on {p : ButcherTree → Prop} (t : ButcherTree)
    (h : ∀ s, (∀ u ∈ s, p u) → p (node s)) : p t := by
  obtain ⟨τ, rfl⟩ := mk_surjective t
  induction τ with
  | node m ch ih =>
    rw [mk_node]
    exact h _ fun u hu ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hu)
      exact ih i

/-- The order of $`[t_1, \ldots, t_m]` is $`1 + |t_1| + \cdots + |t_m|`. -/
@[simp] theorem order_node (s : Multiset ButcherTree) : (node s).order = 1 + (s.map order).sum := by
  obtain ⟨m, ch, rfl⟩ := exists_eq_childMultiset s
  simp [← mk_node, Finset.sum_eq_multiset_sum, comp_def]

/-- The density of $`[t_1, \ldots, t_m]` is $`|[t_1, \ldots, t_m]| \gamma(t_1) \cdots \gamma(t_m)`.
-/
@[simp] theorem density_node (s : Multiset ButcherTree) :
    (node s).density = (node s).order * (s.map density).prod := by
  obtain ⟨m, ch, rfl⟩ := exists_eq_childMultiset s
  simp [← mk_node, Finset.prod_eq_multiset_prod, comp_def]

/-- The symmetry of $`[t_1, \ldots, t_m]` is $`\sigma(t_1) \cdots \sigma(t_m) \prod_u \mu_u!`, where
$`\mu_u` is the number of children equal to $`u`. -/
@[simp] theorem symmetry_node (s : Multiset ButcherTree) :
    (node s).symmetry = (s.map symmetry).prod * ∏ u ∈ s.toFinset, (s.count u).factorial := by
  obtain ⟨m, ch, rfl⟩ := exists_eq_childMultiset s
  simp [← mk_node, Finset.prod_eq_multiset_prod, comp_def]

/-- The ordered weight of $`[t_1, \ldots, t_m]` is $`m!` times the ordered weights of
$`t_1, \ldots, t_m`. -/
@[simp] theorem orderedWeight_node (s : Multiset ButcherTree) :
    (node s).orderedWeight = (Multiset.card s).factorial * (s.map orderedWeight).prod := by
  obtain ⟨m, ch, rfl⟩ := exists_eq_childMultiset s
  simp [← mk_node, Finset.prod_eq_multiset_prod, comp_def]

theorem one_le_order (t : ButcherTree) : 1 ≤ t.order := t.out.one_le_order

theorem density_pos (t : ButcherTree) : 0 < t.density := t.out.density_pos

theorem symmetry_pos (t : ButcherTree) : 0 < t.symmetry := t.out.symmetry_pos

theorem orderedWeight_pos (t : ButcherTree) : 0 < t.orderedWeight := t.out.orderedWeight_pos

/-- The density of a rooted tree divides the factorial of its order. -/
theorem density_dvd_factorial (t : ButcherTree) : t.density ∣ t.order.factorial :=
  t.out.density_dvd_factorial

/-- The only rooted tree of order one is the single vertex $`\bullet`. -/
theorem order_eq_one_iff {t : ButcherTree} : t.order = 1 ↔ t = node 0 := by
  constructor
  · intro h
    rw [← node_children t, order_node, add_eq_left, Multiset.sum_eq_zero_iff] at h
    rw [← node_children t, node_inj]
    refine Multiset.eq_zero_of_forall_notMem fun u hu ↦ ?_
    have := h _ (Multiset.mem_map_of_mem order hu)
    have := one_le_order u
    omega
  · rintro rfl
    simp [order_node]

end ButcherTree

end TauCeti
