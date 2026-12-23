/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Basic
public import TauCeti.Combinatorics.ButcherTree.BushyTall
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary weights of a Runge–Kutta method

For a Butcher tableau $`(A, b, c)` with $`s` stages, the _stage weights_ of a tree are defined by
recursion over the children of the root,
$`\Phi_j([t_1, \ldots, t_m]) = \prod_k \sum_l a_{jl} \Phi_l(t_k)`, so that $`\Phi_j(\cdot) = 1`, and
the _elementary weight_ is $`\Phi(t) = \sum_j b_j \Phi_j(t)`. They are the coefficients of the
B-series of one Runge–Kutta step, to be compared with the coefficients $`1/\gamma(t)` of the exact
flow.

The weights are defined on ordered trees, whose children are indexed by {forward_lean}`Fin m`, and
do not change when the children of a vertex are reordered; so they descend to Butcher trees.

## Main declarations

* {forward_lean}`TauCeti.OrderedTree.stageWeight T τ j`: the stage weight $`\Phi_j(\tau)`.
* {forward_lean}`TauCeti.OrderedTree.weight T τ`: the elementary weight
  $`\Phi(\tau) = \sum_j b_j \Phi_j(\tau)`.
* {forward_lean}`TauCeti.ButcherTree.weight T t`: the elementary weight of a Butcher tree, evaluated
  on its representative.
* {forward_lean}`TauCeti.ButcherTableau.rkCoeff T`: the B-series coefficients of one step, $`1` at
  the empty tree and $`\Phi(t)` at a tree $`t`.

## Main results

* {forward}`TauCeti.OrderedTree.stageWeight_node`, {forward}`TauCeti.OrderedTree.weight_def`: the
  defining recursions, and {forward}`TauCeti.OrderedTree.stageWeight_node_zero`,
  {forward}`TauCeti.OrderedTree.weight_node_zero`: $`\Phi_j(\cdot) = 1` and
  $`\Phi(\cdot) = \sum_j b_j`.
* {forward}`TauCeti.OrderedTree.Swap.stageWeight_eq`, {forward}`TauCeti.OrderedTree.Swap.weight_eq`:
  reordering the children of a vertex does not change the weights.
* {forward}`TauCeti.ButcherTree.weight_mk_eq`, {forward}`TauCeti.ButcherTree.stageWeight_out_mk`,
  {forward}`TauCeti.ButcherTree.weight_mk`: the elementary weight and the stage weights of the
  representative of $`mk \tau` are those of $`\tau`.
* {forward}`TauCeti.ButcherTree.stageWeight_out_node`, {forward}`TauCeti.ButcherTree.weight_node`:
  the weight recursions over the multiset of children of a Butcher tree.
* {forward}`TauCeti.OrderedTree.stageWeight_congr`, {forward}`TauCeti.OrderedTree.weight_congr`,
  {forward}`TauCeti.ButcherTree.weight_congr`: the weights depend on $`A` and $`b` only, not on
  $`c`.
* {forward}`TauCeti.ButcherTree.weight_bushy`, {forward}`TauCeti.ButcherTree.weight_tall`: the bushy
  tree with $`q` leaves has the weight $`\sum_j b_j \left(\sum_l a_{jl}\right)^q`, and the tall tree
  with $`k` edges the weight $`b^T A^k 𝟙`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, _Solving Ordinary Differential Equations I_, 2nd ed.,
  Springer, 1993, Definition II.2.9, p. 151.
* E. Hairer, C. Lubich and G. Wanner, _Geometric Numerical Integration_, 2nd ed., Springer,
  2006, (1.13)–(1.16), p. 55.
-/

public section

open Finset
open scoped Matrix

namespace TauCeti

namespace OrderedTree

variable {s : ℕ} (T : ButcherTableau s)

/-- The stage weights $`\Phi_j([t_1, \ldots, t_m]) = \prod_k \sum_l a_{jl} \Phi_l(t_k)` of an
ordered tree for the Butcher tableau {lean}`T`; at the single vertex the product is empty and
$`\Phi_j(\cdot) = 1`. -/
def stageWeight : OrderedTree → Fin s → ℝ
  | .node _ ch, j => ∏ k, ∑ l, T.A j l * stageWeight (ch k) l

/-- The elementary weight $`\Phi(\tau) = \sum_j b_j \Phi_j(\tau)` of an ordered tree for the Butcher
tableau {lean}`T`. -/
def weight (τ : OrderedTree) : ℝ :=
  ∑ j, T.b j * τ.stageWeight T j

/-- The recursion defining the stage weights:
$`\Phi_j([t_1, \ldots, t_m]) = \prod_k \sum_l a_{jl} \Phi_l(t_k)`. -/
@[simp]
theorem stageWeight_node (m : ℕ) (ch : Fin m → OrderedTree) (j : Fin s) :
    (node m ch).stageWeight T j = ∏ k, ∑ l, T.A j l * (ch k).stageWeight T l := by
  rw [stageWeight]

/-- Unfolds {name}`TauCeti.OrderedTree.weight`: $`\Phi(\tau) = \sum_j b_j \Phi_j(\tau)`. -/
theorem weight_def (τ : OrderedTree) : τ.weight T = ∑ j, T.b j * τ.stageWeight T j :=
  (rfl)

/-- The stage weights of the single vertex are $`1`. -/
theorem stageWeight_node_zero (ch : Fin 0 → OrderedTree) (j : Fin s) :
    (node 0 ch).stageWeight T j = 1 := by
  simp

/-- The elementary weight of the single vertex is $`\sum_j b_j`. -/
@[simp]
theorem weight_node_zero (ch : Fin 0 → OrderedTree) : (node 0 ch).weight T = ∑ j, T.b j := by
  simp [weight_def]

/-- The stage weights depend on the matrix $`A` of the tableau only. -/
theorem stageWeight_congr {s : ℕ} {T T' : ButcherTableau s} (hA : T.A = T'.A)
    (τ : OrderedTree) : τ.stageWeight T = τ.stageWeight T' := by
  induction τ with
  | node m ch ih =>
    funext j
    simp only [stageWeight_node, hA, ih]

/-- The elementary weight depends on the matrix $`A` and the weights $`b` of the tableau only. -/
theorem weight_congr {s : ℕ} {T T' : ButcherTableau s} (hA : T.A = T'.A) (hb : T.b = T'.b)
    (τ : OrderedTree) : τ.weight T = τ.weight T' := by
  rw [weight_def, weight_def, stageWeight_congr hA, hb]

namespace Swap

variable {T} {τ τ' : OrderedTree}

/-- Reordering the children of a vertex does not change the stage weights. -/
theorem stageWeight_eq (h : Swap τ τ') : τ.stageWeight T = τ'.stageWeight T := by
  induction h with
  | perm ch e =>
    funext j
    simp [Equiv.prod_comp e fun k ↦ ∑ l, T.A j l * (ch k).stageWeight T l]
  | child ch i _ ih =>
    funext j
    simp only [stageWeight_node, Function.apply_update (fun _ ↦ stageWeight T), ← ih,
      Function.update_eq_self]

/-- Reordering the children of a vertex does not change the elementary weight. -/
theorem weight_eq (h : Swap τ τ') : τ.weight T = τ'.weight T := by
  rw [weight_def, weight_def, h.stageWeight_eq]

end Swap

end OrderedTree

namespace ButcherTree

open OrderedTree

/-- The elementary weight $`\Phi(t)` of a rooted tree for the Butcher tableau {lean}`T`, evaluated
on the representative {lean}`t.out`. -/
noncomputable def weight {s : ℕ} (T : ButcherTableau s) (t : ButcherTree) : ℝ := t.out.weight T

/-- Unfolds {name}`TauCeti.ButcherTree.weight` to the weight of the representative. -/
theorem weight_def {s : ℕ} (T : ButcherTableau s) (t : ButcherTree) :
    t.weight T = t.out.weight T :=
  (rfl)

/-- The elementary weight of the class {lean}`mk τ` is the elementary weight of {lean}`τ`. -/
@[simp]
theorem weight_mk_eq {s : ℕ} (T : ButcherTableau s) (τ : OrderedTree) :
    (ButcherTree.mk τ).weight T = τ.weight T :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.weight_eq) τ

/-- The stage weights of the representative of {lean}`mk τ` are those of {lean}`τ`. -/
@[simp]
theorem stageWeight_out_mk {s : ℕ} (T : ButcherTableau s) (τ : OrderedTree) :
    (ButcherTree.mk τ).out.stageWeight T = τ.stageWeight T :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.stageWeight_eq) τ

/-- The elementary weight and the stage weights do not depend on the representative: those of
the representative of {lean}`mk τ` are those of {lean}`τ`. -/
theorem weight_mk {s : ℕ} (T : ButcherTableau s) (τ : OrderedTree) :
    (ButcherTree.mk τ).weight T = τ.weight T ∧
      (ButcherTree.mk τ).out.stageWeight T = τ.stageWeight T :=
  ⟨weight_mk_eq T τ, stageWeight_out_mk T τ⟩

/-- The stage weight of a rooted tree is the product of the contributions of its children. -/
@[simp]
theorem stageWeight_out_node {s : ℕ} (T : ButcherTableau s) (ts : Multiset ButcherTree)
    (j : Fin s) : (node ts).out.stageWeight T j =
      (ts.map fun t ↦ ∑ l, T.A j l * t.out.stageWeight T l).prod := by
  obtain ⟨⟨m, ch⟩, h⟩ := mk_surjective (node ts)
  have hs := congrArg children h
  simp only [children_mk, childMultiset_node, children_node] at hs
  rw [← hs, ← mk_node, stageWeight_out_mk, OrderedTree.stageWeight_node]
  simp [Finset.prod_eq_multiset_prod, Function.comp_def]

/-- The elementary weight of a rooted tree is the weighted sum of its stage weights,
each expressed as a product over its children. -/
@[simp]
theorem weight_node {s : ℕ} (T : ButcherTableau s) (ts : Multiset ButcherTree) :
    (node ts).weight T =
      ∑ j, T.b j * (ts.map fun t ↦ ∑ l, T.A j l * t.out.stageWeight T l).prod := by
  simp only [weight_def, OrderedTree.weight_def, stageWeight_out_node]

/-- The elementary weight of a rooted tree depends on the matrix $`A` and the weights $`b` of the
tableau only. -/
theorem weight_congr {s : ℕ} {T T' : ButcherTableau s} (hA : T.A = T'.A) (hb : T.b = T'.b)
    (t : ButcherTree) : t.weight T = t.weight T' := by
  rw [weight_def, weight_def, OrderedTree.weight_congr hA hb]

/-- The stage weights of the bushy tree with {lean}`q` leaves below the root are the {lean}`q`-th
powers of the row sums of $`A`. -/
@[simp]
theorem stageWeight_out_bushy {s : ℕ} (T : ButcherTableau s) (q : ℕ) (j : Fin s) :
    (bushy q).out.stageWeight T j = (∑ l, T.A j l) ^ q := by
  simp [bushy_def]

/-- The elementary weight of the bushy tree with {lean}`q` leaves below the root is
{lean}`∑ j, T.b j * (∑ l, T.A j l) ^ q`. -/
@[simp]
theorem weight_bushy {s : ℕ} (T : ButcherTableau s) (q : ℕ) :
    (bushy q).weight T = ∑ j, T.b j * (∑ l, T.A j l) ^ q := by
  simp only [weight_def, OrderedTree.weight_def, stageWeight_out_bushy]

/-- The stage weights of the tall tree with {lean}`k` edges are the entries of $`A^k 𝟙`. -/
@[simp]
theorem stageWeight_out_tall {s : ℕ} (T : ButcherTableau s) (k : ℕ) :
    (tall k).out.stageWeight T = T.A ^ k *ᵥ fun _ ↦ 1 := by
  induction k with
  | zero =>
    funext j
    simp
  | succ k ih =>
    funext j
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp [tall_succ, ih, Matrix.mulVec_apply_eq_sum]

/-- The elementary weight of the tall tree with {lean}`k` edges is $`b^T A^k 𝟙`. -/
@[simp]
theorem weight_tall {s : ℕ} (T : ButcherTableau s) (k : ℕ) :
    (tall k).weight T = T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) := by
  simp only [weight_def, OrderedTree.weight_def, stageWeight_out_tall, dotProduct]

end ButcherTree

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The B-series coefficients of one Runge–Kutta step: $`1` at the empty tree and the elementary
weight $`\Phi(t)` at a tree $`t`. -/
noncomputable def rkCoeff : Option ButcherTree → ℝ
  | none => 1
  | some t => t.weight T

/-- The coefficient of the empty tree is $`1`. -/
@[simp]
theorem rkCoeff_none : T.rkCoeff none = 1 :=
  (rfl)

/-- The coefficient of a tree is its elementary weight. -/
@[simp]
theorem rkCoeff_some (t : ButcherTree) : T.rkCoeff (some t) = t.weight T :=
  (rfl)

end ButcherTableau

end TauCeti
