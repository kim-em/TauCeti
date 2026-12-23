/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.Symmetric
public import TauCeti.Combinatorics.ButcherTree.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary differentials

For a vector field $`f : E \to E` and a rooted tree $`t`, the _elementary differential_ $`F(t)(y)`
is defined by recursion over the children of the root,
$`F([t_1, \ldots, t_m])(y) = f^{(m)}(y)(F(t_1)(y), \ldots, F(t_m)(y))`, so that
$`F(\cdot)(y) = f(y)` and $`F([\cdot])(y) = f'(y) f(y)`. The elementary differentials are the
vectors in the B-series $`\sum_t h^{|t|} a(t) F(t)(y) / \sigma(t)` of the exact flow of $`y' = f(y)`
and of one step of a Runge–Kutta method.

The definition is made on ordered trees, whose children are indexed by {forward_lean}`Fin m`, with
Mathlib's {name}`iteratedFDeriv`. Reordering the children of a vertex with $`m` children permutes
the arguments of the $`m`-th derivative of $`f`, which is symmetric when $`f` is $`m` times
continuously differentiable at $`y`; a vertex of a tree $`\tau` has at most $`|\tau| - 1` children.
So for $`f` of class $`C^{|\tau| - 1}` at $`y` the elementary differential of $`\tau` depends only
on the Butcher tree of $`\tau`.

The base field is any nontrivially normed field $`\mathbb{k}`. As in Mathlib's
{name}`minSmoothness`, the regularity $`C^{|\tau| - 1}` suffices over $`\mathbb{R}` and
$`\mathbb{C}`, and analyticity is assumed over other fields.

## Main declarations

* {forward}`TauCeti.OrderedTree.differential` 𝕜 f y τ: the elementary differential $`F(\tau)(y)` of
  an ordered tree.
* {forward}`TauCeti.ButcherTree.differential` 𝕜 f t y: the elementary differential of a Butcher
  tree, evaluated on its representative.

## Main results

* {forward}`TauCeti.OrderedTree.differential_node`: the defining recursion, with
  {forward}`TauCeti.OrderedTree.differential_node_zero` and
  {forward}`TauCeti.OrderedTree.differential_node_one` for $`F(\cdot)(y) = f(y)` and
  $`F([\tau])(y) = f'(y) F(\tau)(y)`.
* {forward}`TauCeti.OrderedTree.Swap.differential_eq`: reordering the children of a vertex of
  $`\tau` does not change the elementary differential at a point where $`f` is of class
  $`C^{|\tau| - 1}`.
* {forward}`TauCeti.ButcherTree.differential_mk_of_minSmoothness_le`,
  {forward}`TauCeti.ButcherTree.differential_mk`: the elementary differential of the Butcher tree of
  $`\tau` is that of $`\tau`, at a point where $`f` is of class $`C^{|\tau| - 1}`.
* {forward}`TauCeti.ButcherTree.differential_node_ofFn`,
  {forward}`TauCeti.ButcherTree.differential_node_zero`,
  {forward}`TauCeti.ButcherTree.differential_node_singleton`: the recursion on Butcher trees,
  $`F(\cdot)(y) = f(y)` with no regularity assumption, and $`F([t])(y) = f'(y) F(t)(y)`.

## References

* E. Hairer, C. Lubich and G. Wanner, _Geometric Numerical Integration_, 2nd ed., Springer,
  2006, Definition III.1.2, p. 53.
* J. C. Butcher, _Numerical Methods for Ordinary Differential Equations_, 3rd ed., Wiley, 2016,
  Definition 310A, p. 164.
-/

public section

open scoped ContDiff

namespace TauCeti

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : E → E} {y : E}

namespace OrderedTree

/-- The elementary differential
$`F([t_1, \ldots, t_m])(y) = f^{(m)}(y)(F(t_1)(y), \ldots, F(t_m)(y))` of an ordered tree for the
vector field {lean}`f`, with $`\operatorname{iteratedFDeriv}(\mathbb{k}, m, f, y)` for
$`f^{(m)}(y)`. At the single vertex it is {lean}`f y`. No regularity of {lean}`f` is assumed: where
{lean}`f` is not $`m` times differentiable, {name}`iteratedFDeriv` takes its junk values. -/
noncomputable def differential (f : E → E) (y : E) : OrderedTree → E
  | .node m ch => iteratedFDeriv 𝕜 m f y fun i ↦ differential f y (ch i)

/-- The recursion defining the elementary differentials:
$`F([t_1, \ldots, t_m])(y) = f^{(m)}(y)(F(t_1)(y), \ldots, F(t_m)(y))`. -/
@[simp]
theorem differential_node (f : E → E) (y : E) (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).differential 𝕜 f y =
      iteratedFDeriv 𝕜 m f y fun i ↦ (ch i).differential 𝕜 f y := by
  rw [differential]

/-- The elementary differential of the single vertex is the vector field: $`F(\cdot)(y) = f(y)`. -/
theorem differential_node_zero (f : E → E) (y : E) (ch : Fin 0 → OrderedTree) :
    (node 0 ch).differential 𝕜 f y = f y := by
  rw [differential_node, iteratedFDeriv_zero_apply]

/-- The elementary differential of a root with one child: $`F([\tau])(y) = f'(y) F(\tau)(y)`. -/
theorem differential_node_one (f : E → E) (y : E) (ch : Fin 1 → OrderedTree) :
    (node 1 ch).differential 𝕜 f y = fderiv 𝕜 f y ((ch 0).differential 𝕜 f y) := by
  rw [differential_node, iteratedFDeriv_one_apply]

namespace Swap

variable {𝕜} {τ τ' : OrderedTree}

/-- Reordering the children of a vertex of {lean}`τ` does not change the elementary differential at
a point where the vector field is of class $`C^{|\tau| - 1}` (analytic if the field is not
$`\mathbb{R}` or $`\mathbb{C}`). -/
theorem differential_eq {n : ℕ∞ω} (h : Swap τ τ') (hf : ContDiffAt 𝕜 n f y)
    (hn : minSmoothness 𝕜 ((τ.order - 1 : ℕ) : ℕ∞ω) ≤ n) :
    τ.differential 𝕜 f y = τ'.differential 𝕜 f y := by
  induction h with
  | perm ch e =>
    have hm : minSmoothness 𝕜 ((_ : ℕ) : ℕ∞ω) ≤ n :=
      (minSmoothness_monotone (Nat.cast_le.2 (Nat.le_sub_one_of_lt (lt_order_node _ ch)))).trans hn
    rw [differential_node, differential_node]
    -- The arguments `fun i ↦ ((ch ∘ e) i).differential 𝕜 f y` of the permuted tree are, by
    -- definition of `∘`, the arguments of the original tree composed with `e`.
    exact (hf.iteratedFDeriv_comp_perm_of_minSmoothness_le hm
      (fun i ↦ (ch i).differential 𝕜 f y) e).symm
  | child ch i _ ih =>
    have hi := ih ((minSmoothness_monotone (Nat.cast_le.2 (Nat.sub_le_sub_right
      (order_child_lt_order_node _ ch i).le 1))).trans hn)
    simp only [differential_node, Function.apply_update (fun _ ↦ differential 𝕜 f y), ← hi,
      Function.update_eq_self]

end Swap

end OrderedTree

namespace ButcherTree

open OrderedTree

/-- The elementary differential $`F(t)(y)` of a rooted tree for the vector field {lean}`f`,
evaluated on the representative {lean}`t.out`. -/
noncomputable def differential (f : E → E) (t : ButcherTree) (y : E) : E :=
  t.out.differential 𝕜 f y

/-- Unfolds {name}`TauCeti.ButcherTree.differential` to the elementary differential of the
representative. -/
theorem differential_def (f : E → E) (t : ButcherTree) (y : E) :
    t.differential 𝕜 f y = t.out.differential 𝕜 f y :=
  (rfl)

variable {𝕜}

/-- The elementary differential of the rooted tree of {lean}`τ` is that of {lean}`τ`, at a point
where the vector field is of class $`C^n` with
{lean}`minSmoothness 𝕜 ((τ.order - 1 : ℕ) : ℕ∞ω) ≤ n`: of class $`C^{|\tau| - 1}` over $`\mathbb{R}`
or $`\mathbb{C}`, and analytic over other fields. -/
theorem differential_mk_of_minSmoothness_le {n : ℕ∞ω} (τ : OrderedTree)
    (hf : ContDiffAt 𝕜 n f y) (hn : minSmoothness 𝕜 ((τ.order - 1 : ℕ) : ℕ∞ω) ≤ n) :
    (mk τ).differential 𝕜 f y = τ.differential 𝕜 f y := by
  classical
  -- The elementary differential, set to `0` on the trees that are too large for the regularity
  -- of `f`, is invariant under `Swap` on all ordered trees.
  have h := apply_out_mk_of_swap
    (fun σ : OrderedTree ↦
      if minSmoothness 𝕜 ((σ.order - 1 : ℕ) : ℕ∞ω) ≤ n then σ.differential 𝕜 f y else 0)
    (fun σ σ' hσ ↦ by
      rw [← hσ.order_eq]
      split_ifs with hc
      exacts [hσ.differential_eq hf hc, rfl]) τ
  simp only [order_out, order_mk, hn, ↓reduceIte] at h
  rw [differential_def, h]

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, the elementary differential of the rooted tree of {lean}`τ`
is that of {lean}`τ`, at a point where the vector field is of class $`C^{|\tau| - 1}`: it does not
depend on the representative. -/
@[simp]
theorem differential_mk [IsRCLikeNormedField 𝕜] (τ : OrderedTree)
    (hf : ContDiffAt 𝕜 ((τ.order - 1 : ℕ) : ℕ∞ω) f y) :
    (mk τ).differential 𝕜 f y = τ.differential 𝕜 f y :=
  differential_mk_of_minSmoothness_le τ hf minSmoothness_of_isRCLikeNormedField.le

/-- The elementary differential of a root with an indexed family of children is the iterated
derivative applied to their elementary differentials, at a point where the vector field is
smooth enough for the whole tree. -/
@[simp]
theorem differential_node_ofFn (m : ℕ) (ts : Fin m → ButcherTree)
    (hf : ContDiffAt 𝕜 (minSmoothness 𝕜 (∑ i, ((ts i).order : ℕ∞ω))) f y) :
    (node (List.ofFn ts : Multiset ButcherTree)).differential 𝕜 f y =
      iteratedFDeriv 𝕜 m f y fun i ↦ (ts i).differential 𝕜 f y := by
  have hf' : ContDiffAt 𝕜
      (minSmoothness 𝕜
        (((OrderedTree.node m fun i ↦ (ts i).out).order - 1 : ℕ) : ℕ∞ω)) f y := by
    simpa only [OrderedTree.order_node, Nat.add_sub_cancel_left, Nat.cast_sum, order_out] using hf
  have h := differential_mk_of_minSmoothness_le
    (OrderedTree.node m fun i ↦ (ts i).out) hf' le_rfl
  simpa only [mk_node, mk_out, OrderedTree.differential_node, differential_def] using h

/-- The elementary differential of the single-vertex rooted tree is the vector field:
$`F(\cdot)(y) = f(y)`, with no regularity assumption on {lean}`f`. -/
@[simp]
theorem differential_node_zero : (node 0 : ButcherTree).differential 𝕜 f y = f y := by
  have ho : (node 0 : ButcherTree).out.order = 1 := by
    rw [order_out, order_node, Multiset.map_zero, Multiset.sum_zero, add_zero]
  rw [differential_def]
  generalize (node 0 : ButcherTree).out = τ at ho ⊢
  cases τ with
  | node m ch =>
    -- A root of an ordered tree of order `1` has no children.
    obtain rfl : m = 0 := by
      have := lt_order_node m ch
      omega
    exact OrderedTree.differential_node_zero 𝕜 f y ch

/-- The elementary differential of a root with one child: $`F([t])(y) = f'(y) F(t)(y)`, at a point
where the vector field is of class $`C^n` with $`\operatorname{minSmoothness}(\Bbbk, |t|) \le n`. -/
@[simp]
theorem differential_node_singleton (t : ButcherTree)
    (hf : ContDiffAt 𝕜 (minSmoothness 𝕜 (t.order : ℕ∞ω)) f y) :
    (node {t}).differential 𝕜 f y = fderiv 𝕜 f y (t.differential 𝕜 f y) := by
  have h := differential_node_ofFn 1 (fun _ ↦ t)
    (by simpa only [Finset.univ_unique, Finset.sum_singleton] using hf)
  simpa only [List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton,
    iteratedFDeriv_one_apply] using h

end ButcherTree

end TauCeti
