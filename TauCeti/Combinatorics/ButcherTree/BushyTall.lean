/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bushy and tall trees

Two families of rooted trees carry the simplest order conditions of a Runge–Kutta method.

* The _bushy tree_ $`[\bullet, \ldots, \bullet]` is a root with $`q` leaves. It has order $`q + 1`
  and density $`q + 1`; its order condition is
  $`\sum b_j \left(\sum_l a_{jl}\right)^q = 1 / (q + 1)`. Under the row-sum condition
  $`c = A \mathbb{1}`, this is the quadrature condition $`\sum b_i c_i^q = 1 / (q + 1)`.
* The _tall tree_ $`[[\cdots[\bullet]\cdots]]` is a path. The tall tree with $`k` edges has order
  $`k + 1` and density $`(k + 1)!`; its order condition is $`b^T A^k 𝟙 = 1 / (k + 1)!`.

Both families are indexed by the number of edges, so that every index gives a tree: the single
vertex is {forward_lean (ns := TauCeti.ButcherTree)}`bushy 0 = tall 0`, and
{forward_lean (ns := TauCeti.ButcherTree)}`bushy 1 = tall 1` is the tree $`[\bullet]` with two
vertices.

## Main declarations

* {forward_lean}`TauCeti.ButcherTree.bushy q`: the root with $`q` leaves.
* {forward_lean}`TauCeti.ButcherTree.tall k`: the path with $`k` edges.

## Main results

* {forward}`TauCeti.ButcherTree.order_bushy`, {forward}`TauCeti.ButcherTree.density_bushy`:
  $`|\operatorname{bushy}(q)| = q + 1` and $`\gamma(\operatorname{bushy}(q)) = q + 1`.
* {forward}`TauCeti.ButcherTree.order_tall`, {forward}`TauCeti.ButcherTree.density_tall`:
  $`|\operatorname{tall}(k)| = k + 1` and $`\gamma(\operatorname{tall}(k)) = (k + 1)!`.
* {forward}`TauCeti.ButcherTree.order_eq_two_iff`: the only tree of order two is
  {forward_lean (ns := TauCeti.ButcherTree)}`tall 1`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, _Solving Ordinary Differential Equations I_, 2nd ed.,
  Springer, 1993, Section II.7, p. 208.
* J. C. Butcher, _Numerical Methods for Ordinary Differential Equations_, 3rd ed., Wiley, 2016,
  proof of Theorem 324A, p. 200.
-/

public section

namespace TauCeti

namespace ButcherTree

/-- The bushy tree $`[\bullet, \ldots, \bullet]`: a root with {lean}`q` children, all of them
leaves. It has $`q + 1` vertices. -/
noncomputable def bushy (q : ℕ) : ButcherTree := node (Multiset.replicate q (node 0))

/-- Unfolds {name}`TauCeti.ButcherTree.bushy`. -/
theorem bushy_def (q : ℕ) : bushy q = node (Multiset.replicate q (node 0)) := (rfl)

/-- The tall tree $`[[\cdots[\bullet]\cdots]]`: the path with $`k` edges, rooted at one end. It has
$`k + 1` vertices. -/
noncomputable def tall : ℕ → ButcherTree
  | 0 => node 0
  | k + 1 => node {tall k}

/-- The tall tree without edges is the single vertex. -/
@[simp]
theorem tall_zero : tall 0 = node 0 := by
  rw [tall]

/-- The tall tree with $`k + 1` edges is a root with the one child {lean}`tall k`. -/
theorem tall_succ (k : ℕ) : tall (k + 1) = node {tall k} := by
  rw [tall]

/-- The bushy tree without leaves below the root is the single vertex. -/
@[simp]
theorem bushy_zero : bushy 0 = node 0 := by
  rw [bushy_def, Multiset.replicate_zero]

/-- The bushy tree with one leaf below the root is the tall tree with one edge. -/
theorem bushy_one : bushy 1 = tall 1 := by
  rw [bushy_def, Multiset.replicate_one, tall_succ, tall_zero]

/-- The bushy tree with {lean}`q` leaves below the root has $`q + 1` vertices. -/
@[simp]
theorem order_bushy (q : ℕ) : (bushy q).order = q + 1 := by
  simp [bushy_def, add_comm]

/-- The density of the bushy tree with {lean}`q` leaves below the root is $`q + 1`. -/
@[simp]
theorem density_bushy (q : ℕ) : (bushy q).density = q + 1 := by
  rw [bushy_def, density_node, ← bushy_def, order_bushy]
  simp

/-- The tall tree with {lean}`k` edges has $`k + 1` vertices. -/
@[simp]
theorem order_tall (k : ℕ) : (tall k).order = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tall_succ, order_node, Multiset.map_singleton, Multiset.sum_singleton, ih, add_comm]

/-- The density of the tall tree with {lean}`k` edges is $`(k + 1)!`. -/
@[simp]
theorem density_tall (k : ℕ) : (tall k).density = (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tall_succ, density_node, ← tall_succ, order_tall, Multiset.map_singleton,
      Multiset.prod_singleton, ih, ← Nat.factorial_succ]

/-- The only rooted tree of order two is the tall tree $`[\bullet]`. -/
theorem order_eq_two_iff {t : ButcherTree} : t.order = 2 ↔ t = tall 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, order_tall]⟩
  rw [← node_children t, order_node] at h
  have hsum : (t.children.map order).sum = 1 := by omega
  -- The orders of the children are at least `1` and add up to `1`: there is one child.
  have hcard : (t.children.map order).card • 1 ≤ (t.children.map order).sum :=
    Multiset.card_nsmul_le_sum fun x hx ↦ by
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hx
      exact one_le_order u
  rw [Multiset.card_map] at hcard
  have hne : t.children ≠ 0 := fun h0 ↦ by simp [h0] at hsum
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.1
    (le_antisymm (by simpa [hsum] using hcard) (Multiset.card_pos.2 hne))
  rw [hu, Multiset.map_singleton, Multiset.sum_singleton, order_eq_one_iff] at hsum
  rw [← node_children t, hu, hsum, tall_succ, tall_zero]

end ButcherTree

end TauCeti
