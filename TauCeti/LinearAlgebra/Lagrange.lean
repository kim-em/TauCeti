/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.Order.Ring.Abs
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrange residue sums and derivative signs of nodal polynomials

For a finite family of distinct nodes $`x : \iota \to K`, the nodal polynomial
$`\operatorname{nodal}(\operatorname{univ}, x) = \prod_j (X - C(x(j)))` is the monic polynomial with
simple roots $`x(j)`. Its derivative at a node $`x(i)` evaluates to
$`\prod_{j \in \operatorname{univ} \setminus \{i\}} (x(i) - x(j))`.

Mathlib's {name}`Lagrange.coeff_eq_sum` is the residue-sum identity for $`F / p` with
$`\deg F < \deg p`. This file records the shifted identity over a field for
$`F / ((X - C(c)) \cdot p)`, its partial-fraction form for a further nodal polynomial $`q` with
nodes disjoint from those of $`p`, and the coefficient identity with the residues of $`q F / (p q)`.
Over a domain $`p'` and $`p_i = \operatorname{nodal}(s \setminus \{i\}, x)` do not vanish at a node
$`x(i)` distinct from the others, and over any commutative ring $`p(c) = (c - x i) p_i(c)`. Over any
commutative ring it writes $`(-1)^{\#s} p(c)` and the signed values $`\pm p'(x i)` at nodes
$`x : \operatorname{Fin}(M) \to K` as products of differences whose factors are nonnegative for
ordered nodes. In a strictly ordered commutative ring it records the signs of $`p` above and below
all the nodes and the alternating signs of $`p'(x(i))` when the nodes are strictly monotone or
antitone. In any linearly ordered commutative ring it states these signs, for non-strict
inequalities and monotone or antitone nodes, as formulas for $`|p(c)|`, $`|p'(x(i))|` and
$`|p'(x(i)) q(x(i))|`, and bounds $`p` and $`p'` from the distances to the nodes. For the nodes
$`Q^i`, $`0 \le i < n`, in a commutative ring it computes $`p(0)` and $`p'(1)`, the values that give
the order of $`\operatorname{GL}_n` over a field with $`Q` elements. For nodes $`v 0, \ldots, v n`
symmetric about $`0` the nodal polynomial is even or odd according to the parity of the number
$`n + 1` of nodes. Over a field a Lagrange basis polynomial vanishes exactly when another label
names the same node, and adding its own label to the nodes does not change it. Mapping coefficients
along a ring homomorphism maps the nodes of nodal and Lagrange basis polynomials, so interpolation
at real nodes can be computed over $`\mathbb{C}`. Over a field the interpolant $`q` of the Cauchy
kernel $`x \mapsto (x - z)^{-1}` at nodes other than $`z` satisfies $`(X - z) q = 1 - p / p(z)`,
which gives its interpolation error exactly.

## Main results

* {forward}`Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal`: for $`x` injective on $`s`,
  $`\deg F < \#s`, and $`c \notin x '' s`,
  $`\sum_{i \in s} F(x(i)) / ((x(i) - c) \cdot \operatorname{derivative}(\operatorname{nodal}(s, x))(x(i))) = -(F(c) / \operatorname{nodal}(s, x)(c))`.
* {forward}`Lagrange.sum_eval_nodal_erase_mul_div_eval_derivative_mul_eval_nodal`: for a second
  family of nodes $`y` on $`t`, none equal to a node $`x(i)`, $`j \in t` and $`\deg F < \#s`,
  $`\sum_{i \in s} q_j(x(i)) F(x(i)) / (p'(x(i)) q(x(i))) = -(F(y(j)) / p(y(j)))`, where
  $`q = \operatorname{nodal}(t, y)` and $`q_j = \operatorname{nodal}(t \setminus \{j\}, y)`.
* {forward}`Lagrange.sum_eval_nodal_mul_div_eval_derivative_mul_eval_nodal`: for such a second
  family of nodes and $`\deg F < \#s`,
  $`\sum_{i \in s} q(x(i)) F(x(i)) / (p'(x(i)) q(x(i))) = \operatorname{coeff}(F, \#s - 1)`.
* {forward}`Lagrange.eval_derivative_nodal_ne_zero` and
  {forward}`Lagrange.eval_nodal_eq_mul_eval_nodal_erase`: $`p'(x i) \ne 0` when $`x(i)` differs from
  the other nodes, and $`p(c) = (c - x i) p_i(c)`.
* {forward}`Lagrange.natDegree_nodal_erase` and {forward}`Lagrange.eval_nodal_erase_ne_zero`: $`p_i`
  has degree $`\#s - 1`, and $`p_i(x i) \ne 0` when $`x(i)` differs from the other nodes.
* {forward}`Lagrange.eval_derivative_derivative_nodal`: at a node distinct from the others,
  $`p''(x(i)) = 2 p'(x(i)) \sum_{j \in s \setminus \{i\}} (x(i) - x(j))^{-1}`.
* {forward}`Lagrange.neg_one_pow_card_mul_eval_nodal_eq_prod`,
  {forward}`Lagrange.neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio` and
  {forward}`Lagrange.neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio`: the sign
  factorisations $`(-1)^{\#s} p(c) = \prod_{i \in s} (v(i) - c)` and
  $`(-1)^i p'(x i) = \prod_{j > i} (x i - x j) \prod_{j < i} (x j - x i)`, with its mirror image.
* {forward}`Lagrange.eval_nodal_pos_of_forall_lt` and
  {forward}`Lagrange.neg_one_pow_card_mul_eval_nodal_pos_of_forall_gt`: the sign of the nodal
  polynomial above and below all the nodes; {forward}`Lagrange.abs_eval_nodal_of_forall_ge` is the
  second as a formula for $`|p(c)|`, for $`c` at or below all the nodes.
* {forward}`Lagrange.eval_nodal_nonneg_of_forall_le`: in an ordered commutative ring, the nodal
  polynomial is nonnegative at and above all the nodes.
* {forward}`Lagrange.pow_card_le_abs_eval_nodal`, {forward}`Lagrange.abs_eval_nodal_le` and
  {forward}`Lagrange.pow_card_sub_one_le_abs_eval_derivative_nodal`: bounds for $`p` and $`p'` from
  the distances to the nodes.
* {forward}`Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictAnti` and
  {forward}`Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono`: positivity of
  $`(-1)^i \cdot \operatorname{derivative}(\operatorname{nodal}(\operatorname{univ}, x))(x(i))` and
  $`(-1)^{M - 1 - i} \cdot \operatorname{derivative}(\operatorname{nodal}(\operatorname{univ}, x))(x(i))`
  for strictly decreasing or increasing nodes $`x : \operatorname{Fin}(M) \to K`;
  {forward}`Lagrange.abs_eval_derivative_nodal_of_antitone` and
  {forward}`Lagrange.abs_eval_derivative_nodal_of_monotone` state them as formulas for $`|p'(x(i))|`
  for decreasing or increasing nodes, and
  {forward}`Lagrange.abs_eval_derivative_nodal_mul_eval_nodal_of_antitone` combines the first with
  the sign of a second nodal polynomial $`q` whose nodes lie at or above $`x(i)`, as a formula for
  $`|p'(x(i)) q(x(i))|`.
* {forward}`Lagrange.basis_eq_zero_iff`: over a field, $`\operatorname{basis}(s, v, i) = 0` exactly
  when some $`j \in s`, $`j \ne i`, has $`v(j) = v(i)`.
* {forward}`Lagrange.basis_insert_self`: adding the label $`i` to $`s` leaves
  $`\operatorname{basis}(s, v, i)` unchanged.
* {forward}`Lagrange.map_nodal` and {forward}`Lagrange.map_basis`: mapping coefficients along a ring
  homomorphism maps the nodes.
* {forward}`Lagrange.eval_map_nodal` and {forward}`Lagrange.eval_map_basis`: with the nodes mapped,
  the value at the image of a point is the image of the value.
* {forward}`Lagrange.eval_basis_id_self` and {forward}`Lagrange.eval_basis_id_of_ne`:
  {name}`Lagrange.eval_basis_self` and {name}`Lagrange.eval_basis_of_ne` for nodes
  $`s : \operatorname{Finset}(F)` taken as themselves, stated at $`\mu` rather than $`id \mu` so
  that they rewrite.
* {forward}`Lagrange.X_sub_C_mul_interpolate_inv_sub`: for $`v` injective on $`s` and $`z` not a
  node,
  $`(X - C(z)) \cdot \operatorname{interpolate}(s, v, i \mapsto (v(i) - z)^{-1}) = 1 - C(p(z)^{-1}) \cdot p`.
* {forward}`Lagrange.interpolate_pow_card`: for $`v` injective on $`s`,
  $`\operatorname{interpolate}(s, v, i \mapsto v(i)^{\#s}) = X^{\#s} - p`, so interpolating
  $`x \mapsto x^{\#s}` at the nodes errs by exactly the nodal polynomial.
* {forward}`Lagrange.modByMonic_nodal_eq_interpolate`: for $`v` injective on $`s`, the remainder
  $`f \bmod \operatorname{nodal}(s, v)` is the interpolant of $`f` at the nodes.
* {forward}`Lagrange.eval_nodal_range_pow_at_zero` and
  {forward}`Lagrange.eval_derivative_nodal_range_pow_at_one`: for
  $`p = \prod_{0 \le i < n} (X - Q^i)`, $`p(0) = (-1)^n Q^{\binom{n}{2}}`, and for $`n = m + 1`,
  $`p'(1) = (-1)^m \prod_{0 \le i < m} (Q^{i + 1} - 1)`.
* {forward}`Lagrange.eval_nodal_range_at_neg_of_symm`: for nodes $`v 0, \ldots, v n` symmetric about
  $`0` ($`v(n - j) = -v(j)`), $`p(-c) = (-1)^{n + 1} p(c)`.
* {forward}`Lagrange.sum_aeval_basis_mul_algebraMap_eval` and
  {forward}`Lagrange.sum_aeval_basis_mul_algebraMap_pow`: evaluating the Lagrange interpolation
  identity at an element $`t` of a $`K`-algebra $`A`, and its monomial specialization
  $`\sum_{i \in s} \operatorname{aeval}(t, \operatorname{basis}(s, x, i)) \cdot \operatorname{algebraMap}(K, A, x(i))^j = t^j`
  for $`j < \#s`, and its coefficients {forward}`Lagrange.sum_coeff_basis_mul_pow`: the coefficients
  of the Lagrange basis invert the Vandermonde matrix of the nodes, on both sides
  ({forward}`Lagrange.sum_range_coeff_basis_mul_pow`).
* {forward}`Lagrange.coeff_basis_card_sub_one` and
  {forward}`Lagrange.coeff_interpolate_card_sub_one`: the coefficient of $`X^{\#s - 1}` of a
  Lagrange basis polynomial is its nodal weight, and that of the interpolant is
  $`\sum_{i \in s} r(i) \cdot \operatorname{nodalWeight}(s, v, i)`; no injectivity of the nodes is
  needed.
* {forward}`Lagrange.nodalWeight_univ_succ` and {forward}`Lagrange.nodalWeight_univ_castSucc`: the
  nodal weights of nodes $`x : \operatorname{Fin}(n + 2) \to F` in terms of those of
  {forward_lean}`Fin.tail x` and of {forward_lean}`Fin.init x`.

## References

* S. Bossoney and M. Troyanov, _A direct approach to Hermite interpolation_, arXiv:2607.17998,
  eqs. (4.3)–(4.4): the interpolation error of a Cauchy kernel.
* J.-L. Lagrange, _Leçons élémentaires sur les mathématiques_ (1795), Lecture V (Lagrange
  interpolation and residue identities).
* L. Alpöge, the source's lemma of the same name as
  {forward}`Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal` in
  [src/Lib/General/Algebra/ResidueSums.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/dba5aded4bf7/src/Lib/General/Algebra/ResidueSums.lean),
  {url}`https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7`.
* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0),
  [src/New/Appendix/DiscreteSeries/StationaryPosition.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/StationaryPosition.lean):
  the signs and bounds of nodal polynomials generalise the source's positivity lemma for the signed
  nodal polynomial at opposite nodes, its positivity lemma for the nodal polynomial at opposite
  nodes, its upper bound on the absolute value of the nodal polynomial and
  [`New.DiscreteSeries.one_le_abs_derivative_nodal`][StatPos-287], the factorisation
  [`New.DiscreteSeries.eval_nodal_eq_mul_erase`][StatPos-79], and the residue sum with
  a second family of nodes the computation of
  [`New.DiscreteSeries.AreOppositeNodes.alternatingSignForm_polyVec_nodal_erase`][StatPos-212].
* The same repository (commit 72fead1, Apache 2.0, Copyright 2026 Anthropic, PBC),
  [src/Lib/General/Combinatorics.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Combinatorics.lean):
  {forward}`Lagrange.sum_aeval_basis_mul_algebraMap_eval` and
  {forward}`Lagrange.sum_aeval_basis_mul_algebraMap_pow` are adapted from the source's lemma on sums
  of evaluated Lagrange basis polynomials times powers of the nodes.

[StatPos-79]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/StationaryPosition.lean#L79
[StatPos-212]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/StationaryPosition.lean#L212
[StatPos-287]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/StationaryPosition.lean#L287
-/

public section

noncomputable section

open Finset Polynomial

namespace Lagrange

section Ring

variable {ι R : Type*} [CommRing R] {s : Finset ι} {v : ι → R}

/-- Splitting off the node {lean}`v i`: $`p(c) = (c - v i) p_i(c)` for
$`p = \operatorname{nodal}(s, v)` and $`p_i = \operatorname{nodal}(s \setminus \{i\}, v)`. -/
theorem eval_nodal_eq_mul_eval_nodal_erase [DecidableEq ι] {i : ι} (hi : i ∈ s) (c : R) :
    (nodal s v).eval c = (c - v i) * (nodal (s.erase i) v).eval c := by
  rw [nodal_eq_mul_nodal_erase hi, eval_mul, eval_sub, eval_X, eval_C]

/-- The nodal polynomial of the other nodes does not vanish at a node {lean}`v i` that differs from
the other nodes. -/
theorem eval_nodal_erase_ne_zero [Nontrivial R] [NoZeroDivisors R] [DecidableEq ι] {i : ι}
    (hv : ∀ j ∈ s, j ≠ i → v i ≠ v j) : (nodal (s.erase i) v).eval (v i) ≠ 0 :=
  eval_nodal_not_at_node fun j hj ↦ hv j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

/-- The derivative of the nodal polynomial does not vanish at a node {lean}`v i` that differs from
the other nodes. -/
theorem eval_derivative_nodal_ne_zero [Nontrivial R] [NoZeroDivisors R] {i : ι} (hi : i ∈ s)
    (hv : ∀ j ∈ s, j ≠ i → v i ≠ v j) : (derivative (nodal s v)).eval (v i) ≠ 0 := by
  classical
  rw [eval_nodal_derivative_eval_node_eq hi]
  exact eval_nodal_erase_ne_zero hv

/-- Removing one node lowers the degree of the nodal polynomial by one. -/
theorem natDegree_nodal_erase [Nontrivial R] [DecidableEq ι] {i : ι} (hi : i ∈ s) :
    (nodal (s.erase i) v).natDegree = #s - 1 := by
  rw [natDegree_nodal, card_erase_of_mem hi]

end Ring

section Residues

variable {ι K : Type*} [Field K] {s : Finset ι} {x : ι → K} {F : K[X]}

/-- At a node distinct from the others, the second derivative of the nodal polynomial is
twice its first derivative times the sum of the reciprocal differences from that node.
This is the identity used in Stieltjes' electrostatic argument (Szegő,
_Orthogonal Polynomials_, §6.7). -/
theorem eval_derivative_derivative_nodal [DecidableEq ι] {i : ι} (hi : i ∈ s)
    (hx : ∀ j ∈ s, j ≠ i → x i ≠ x j) :
    (derivative (derivative (nodal s x))).eval (x i) =
      2 * (derivative (nodal s x)).eval (x i) * ∑ j ∈ s.erase i, (x i - x j)⁻¹ := by
  calc
    _ = 2 * (derivative (nodal (s.erase i) x)).eval (x i) := by
      rw [nodal_eq_mul_nodal_erase hi]
      simp only [derivative_mul, map_add, map_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, two_mul]
    _ = _ := by
      rw [eval_nodal_derivative_eval_node_eq hi, mul_assoc]
      congr 1
      rw [derivative_nodal, eval_finsetSum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hne := sub_ne_zero.mpr (hx j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
      rw [eval_nodal_eq_mul_eval_nodal_erase hj, mul_right_comm, mul_inv_cancel₀ hne, one_mul]

/-- For nodes $`x : \iota \to K` injective on {lean}`s : Finset ι`, {lean}`F` with
{lean}`F.degree < #s`, and {lean}`c` not a node in {lean}`s`, the sum of residues
$`F(x(i)) / ((x(i) - c) \cdot p'(x(i)))` over $`i \in s` equals $`-F(c) / p(c)`. -/
theorem sum_eval_div_sub_mul_eval_derivative_nodal (hx : Set.InjOn x s) {c : K}
    (hc : ∀ i ∈ s, c ≠ x i) (hdeg : F.degree < #s) :
    ∑ i ∈ s, F.eval (x i) / ((x i - c) * (derivative (nodal s x)).eval (x i)) =
      -(F.eval c / (nodal s x).eval c) := by
  classical
  have hval : F.eval c = (nodal s x).eval c *
      ∑ i ∈ s, nodalWeight s x i * (c - x i)⁻¹ * F.eval (x i) := by
    rw [← eval_interpolate_not_at_node _ hc, ← eq_interpolate hx hdeg]
  rw [hval, mul_div_cancel_left₀ _ (eval_nodal_not_at_node hc), ← sum_neg_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [nodalWeight_eq_eval_derivative_nodal hi, div_eq_mul_inv, ← neg_sub c (x i),
    neg_mul, inv_neg, mul_inv]
  ring

/-- For nodes $`x : \iota \to K` injective on {lean}`s`, a second family of nodes
$`y : \kappa \to K` on {lean}`t : Finset κ` none of which is a node $`x(i)`, $`j \in t` and
{lean}`F` with {lean}`F.degree < #s`, the sum over $`i \in s` of
$`q_j(x i) F(x i) / (p'(x i) q(x i))` is $`-(F(y(j)) / p(y(j)))`, where
$`p = \operatorname{nodal}(s, x)`, $`q = \operatorname{nodal}(t, y)` and
$`q_j = \operatorname{nodal}(t \setminus \{j\}, y)`: as $`q = (X - y j) q_j`, these are the residues
of $`F / ((X - y(j)) p)` at the nodes $`x(i)`. -/
theorem sum_eval_nodal_erase_mul_div_eval_derivative_mul_eval_nodal {κ : Type*} [DecidableEq κ]
    {t : Finset κ} {y : κ → K} {j : κ} (hx : Set.InjOn x s) (hxy : ∀ i ∈ s, ∀ k ∈ t, x i ≠ y k)
    (hj : j ∈ t) (hdeg : F.degree < #s) :
    ∑ i ∈ s, (nodal (t.erase j) y).eval (x i) * F.eval (x i) /
        ((derivative (nodal s x)).eval (x i) * (nodal t y).eval (x i)) =
      -(F.eval (y j) / (nodal s x).eval (y j)) := by
  rw [← sum_eval_div_sub_mul_eval_derivative_nodal hx (fun i hi ↦ (hxy i hi j hj).symm) hdeg]
  refine sum_congr rfl fun i hi ↦ ?_
  have hq : (nodal (t.erase j) y).eval (x i) ≠ 0 :=
    eval_nodal_not_at_node fun k hk ↦ hxy i hi k (mem_of_mem_erase hk)
  have hsub : x i - y j ≠ 0 := sub_ne_zero.2 (hxy i hi j hj)
  rw [eval_nodal_eq_mul_eval_nodal_erase hj]
  field_simp

/-- For nodes $`x : \iota \to K` injective on {lean}`s`, a second family of nodes
$`y : \kappa \to K` on {lean}`t : Finset κ` none of which is a node $`x(i)`, and {lean}`F` with
{lean}`F.degree < #s`, the sum over $`i \in s` of $`q(x(i)) F(x(i)) / (p'(x(i)) q(x(i)))` is the
coefficient of $`X^{\#s - 1}` in {lean}`F`, where $`p = \operatorname{nodal}(s, x)` and
$`q = \operatorname{nodal}(t, y)`: the factor $`q(x(i))` cancels, leaving the residue sum of
{name}`Lagrange.coeff_eq_sum`. -/
theorem sum_eval_nodal_mul_div_eval_derivative_mul_eval_nodal {κ : Type*} {t : Finset κ}
    {y : κ → K} (hx : Set.InjOn x s) (hxy : ∀ i ∈ s, ∀ k ∈ t, x i ≠ y k)
    (hdeg : F.degree < #s) :
    ∑ i ∈ s, (nodal t y).eval (x i) * F.eval (x i) /
        ((derivative (nodal s x)).eval (x i) * (nodal t y).eval (x i)) =
      F.coeff (#s - 1) := by
  classical
  rw [coeff_eq_sum hx hdeg]
  refine sum_congr rfl fun i hi ↦ ?_
  have hq : (nodal t y).eval (x i) ≠ 0 := eval_nodal_not_at_node fun k hk ↦ hxy i hi k hk
  rw [eval_nodal_derivative_eval_node_eq hi, eval_nodal (s := s.erase i)]
  field_simp

end Residues

section Signs

variable {K : Type*} [CommRing K] {M : ℕ} {x : Fin M → K}

/-- The sign split of $`p'(x(i))` adapted to decreasing nodes {lean}`x : Fin M → K`:
$`(-1)^i p'(x(i)) = \prod_{j > i} (x(i) - x(j)) \cdot \prod_{j < i} (x(j) - x(i))`, where every
factor is nonnegative when {lean}`x` is antitone. -/
theorem neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio (i : Fin M) :
    (-1 : K) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) =
      (∏ j ∈ Ioi i, (x i - x j)) * ∏ j ∈ Iio i, (x j - x i) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal,
    Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio i (fun j ↦ x i - x j), ← Fin.card_Iio,
    mul_left_comm, ← prod_neg]
  simp_rw [neg_sub]

/-- The sign split of $`p'(x(i))` adapted to increasing nodes {lean}`x : Fin M → K`:
$`(-1)^{M - 1 - i} p'(x(i)) = \prod_{j > i} (x(j) - x(i)) \cdot \prod_{j < i} (x(i) - x(j))`, where
every factor is nonnegative when {lean}`x` is monotone. -/
theorem neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio (i : Fin M) :
    (-1 : K) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) =
      (∏ j ∈ Ioi i, (x j - x i)) * ∏ j ∈ Iio i, (x i - x j) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal,
    Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio i (fun j ↦ x i - x j), ← Fin.card_Ioi,
    ← mul_assoc, ← prod_neg]
  simp_rw [neg_sub]

variable {ι : Type*} {s : Finset ι} {v : ι → K} {c : K}

/-- The sign of the nodal polynomial at {lean}`c`: $`(-1)^{\#s} p(c) = \prod_{i \in s} (v(i) - c)`.
-/
theorem neg_one_pow_card_mul_eval_nodal_eq_prod (s : Finset ι) (v : ι → K) (c : K) :
    (-1 : K) ^ #s * (nodal s v).eval c = ∏ i ∈ s, (v i - c) := by
  rw [eval_nodal, ← prod_const, ← prod_mul_distrib]
  simp_rw [neg_one_mul, neg_sub]

section IsStrictOrderedRing

variable [PartialOrder K] [IsStrictOrderedRing K]

/-- For strictly decreasing nodes $`x(0) > x(1) > \cdots`,
$`(-1)^i \cdot \operatorname{derivative}(\operatorname{nodal}(\operatorname{univ}, x))(x(i))` is
positive. -/
theorem neg_one_pow_mul_eval_derivative_nodal_pos_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1 : K) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  rw [neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- For strictly increasing nodes $`x(0) < \cdots < x(M - 1)`,
{lean}`(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)` is positive. -/
theorem neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1 : K) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  rw [neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- At a point {lean}`c` above all the nodes, the nodal polynomial $`\prod_{i \in s} (X - v(i))` is
positive.
-/
theorem eval_nodal_pos_of_forall_lt (hc : ∀ i ∈ s, v i < c) : 0 < (nodal s v).eval c := by
  rw [eval_nodal]
  exact prod_pos fun i hi ↦ sub_pos.2 (hc i hi)

/-- At a point {lean}`c` below all the nodes, the nodal polynomial $`\prod_{i \in s} (X - v(i))` has
the sign {lean}`(-1) ^ #s`. -/
theorem neg_one_pow_card_mul_eval_nodal_pos_of_forall_gt (hc : ∀ i ∈ s, c < v i) :
    0 < (-1 : K) ^ #s * (nodal s v).eval c := by
  rw [neg_one_pow_card_mul_eval_nodal_eq_prod]
  exact prod_pos fun i hi ↦ sub_pos.2 (hc i hi)

end IsStrictOrderedRing

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K]

/-- At a point {lean}`c` at or above all the nodes, the nodal polynomial
$`\prod_{i \in s} (X - v(i))` is nonnegative. -/
theorem eval_nodal_nonneg_of_forall_le (hc : ∀ i ∈ s, v i ≤ c) : 0 ≤ (nodal s v).eval c := by
  rw [eval_nodal]
  exact prod_nonneg fun i hi ↦ sub_nonneg.2 (hc i hi)

end PartialOrder

section IsOrderedRing

variable [LinearOrder K] [IsOrderedRing K]

/-- For decreasing nodes, {lean}`|(derivative (nodal univ x)).eval (x i)|` is
$`(-1)^i \cdot \operatorname{derivative}(\operatorname{nodal}(\operatorname{univ}, x))(x(i))`. -/
theorem abs_eval_derivative_nodal_of_antitone (hx : Antitone x) (i : Fin M) :
    |(derivative (nodal univ x)).eval (x i)| =
      (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  refine TauCeti.abs_eq_mul_of_abs_eq_one (abs_neg_one_pow _) ?_
  rw [neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_nonneg (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Ioi.1 hj).le))
    (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Iio.1 hj).le))

/-- For increasing nodes, {lean}`|(derivative (nodal univ x)).eval (x i)|` is
{lean}`(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)`. -/
theorem abs_eval_derivative_nodal_of_monotone (hx : Monotone x) (i : Fin M) :
    |(derivative (nodal univ x)).eval (x i)| =
      (-1) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  refine TauCeti.abs_eq_mul_of_abs_eq_one (abs_neg_one_pow _) ?_
  rw [neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_nonneg (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Ioi.1 hj).le))
    (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Iio.1 hj).le))

/-- At a point {lean}`c` at or below all the nodes,
{lean}`|(nodal s v).eval c| = (-1) ^ #s * (nodal s v).eval c`. -/
theorem abs_eval_nodal_of_forall_ge (hc : ∀ i ∈ s, c ≤ v i) :
    |(nodal s v).eval c| = (-1) ^ #s * (nodal s v).eval c := by
  refine TauCeti.abs_eq_mul_of_abs_eq_one (abs_neg_one_pow _) ?_
  rw [neg_one_pow_card_mul_eval_nodal_eq_prod]
  exact prod_nonneg fun i hi ↦ sub_nonneg.2 (hc i hi)

/-- For decreasing nodes {lean}`x` and nodes {lean}`v` on {lean}`s` at or above {lean}`x i`,
$`|p'(x(i)) q(x(i))| = (-1)^i p'(x(i)) ((-1)^{\#s} q(x(i)))`, where
$`p = \operatorname{nodal}(\operatorname{univ}, x)` and $`q = \operatorname{nodal}(s, v)`. -/
theorem abs_eval_derivative_nodal_mul_eval_nodal_of_antitone (hx : Antitone x) {i : Fin M}
    (hc : ∀ j ∈ s, x i ≤ v j) :
    |(derivative (nodal univ x)).eval (x i) * (nodal s v).eval (x i)| =
      (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) *
        ((-1) ^ #s * (nodal s v).eval (x i)) := by
  rw [abs_mul, abs_eval_derivative_nodal_of_antitone hx i, abs_eval_nodal_of_forall_ge hc]

/-- If every node is at distance at least $`D \ge 0` from {lean}`c`, the nodal polynomial has
modulus at least {lean}`D ^ #s` at {lean}`c`. -/
theorem pow_card_le_abs_eval_nodal {D : K} (hD : 0 ≤ D) (hc : ∀ i ∈ s, D ≤ |c - v i|) :
    D ^ #s ≤ |(nodal s v).eval c| := by
  rw [eval_nodal, ← prod_const]
  exact (prod_le_prod₀ (fun _ _ ↦ hD) hc).trans_eq (map_prod (absHom (α := K)) _ _).symm

/-- If every node is at distance at most {lean}`D` from {lean}`c`, the nodal polynomial has modulus
at most {lean}`D ^ #s` at {lean}`c`. -/
theorem abs_eval_nodal_le {D : K} (hc : ∀ i ∈ s, |c - v i| ≤ D) :
    |(nodal s v).eval c| ≤ D ^ #s := by
  rw [eval_nodal, ← prod_const]
  exact (map_prod (absHom (α := K)) _ _).trans_le (prod_le_prod₀ (fun i _ ↦ abs_nonneg _) hc)

/-- If the other nodes are at distance at least $`D \ge 0` from the node {lean}`v i`, the derivative
of the nodal polynomial has modulus at least {lean}`D ^ (#s - 1)` at {lean}`v i`. -/
theorem pow_card_sub_one_le_abs_eval_derivative_nodal {D : K} (hD : 0 ≤ D) {i : ι} (hi : i ∈ s)
    (hv : ∀ j ∈ s, j ≠ i → D ≤ |v i - v j|) :
    D ^ (#s - 1) ≤ |(derivative (nodal s v)).eval (v i)| := by
  classical
  rw [eval_nodal_derivative_eval_node_eq hi, ← card_erase_of_mem hi]
  exact pow_card_le_abs_eval_nodal hD fun j hj ↦ hv j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

end IsOrderedRing

end Signs

section PowNodes

variable {R : Type*} [CommRing R]

/-- The nodal polynomial $`\prod_{0 \le i < n} (X - Q^i)` at the powers of {lean}`Q` takes the value
$`(-1)^n Q^{\binom{n}{2}}` at $`0`. -/
theorem eval_nodal_range_pow_at_zero (Q : R) (n : ℕ) :
    (nodal (range n) fun i ↦ Q ^ i).eval 0 = (-1) ^ n * Q ^ n.choose 2 := by
  rw [eval_nodal]
  calc ∏ i ∈ range n, (0 - Q ^ i) = ∏ i ∈ range n, ((-1) * Q ^ i) :=
        prod_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id,
        Nat.choose_two_right]

/-- The derivative of the nodal polynomial $`\prod_{0 \le i \le n} (X - Q^i)` at the powers of
{lean}`Q` takes the value $`(-1)^n \prod_{0 \le i < n} (Q^{i + 1} - 1)` at the node $`1 = Q^0`. -/
theorem eval_derivative_nodal_range_pow_at_one (Q : R) (n : ℕ) :
    (derivative (nodal (range (n + 1)) fun i ↦ Q ^ i)).eval 1 =
      (-1) ^ n * ∏ i ∈ range n, (Q ^ (i + 1) - 1) := by
  have h := eval_nodal_derivative_eval_node_eq (s := range (n + 1)) (v := fun i ↦ Q ^ i)
    (mem_range.2 n.succ_pos)
  rw [pow_zero] at h
  rw [h, eval_nodal, range_add_one', erase_insert (by simp), prod_map]
  calc ∏ i ∈ range n, (1 - Q ^ (i + 1)) = ∏ i ∈ range n, ((-1) * (Q ^ (i + 1) - 1)) :=
        prod_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

end PowNodes

section Symmetric

variable {R : Type*} [CommRing R]

/-- For nodes $`v 0, \ldots, v n` symmetric about $`0`, that is $`v(n - j) = -v(j)`, the nodal
polynomial $`p = \prod_{0 \le j \le n} (X - v j)` satisfies $`p(-c) = (-1)^{n + 1} p(c)`: it is even
when the number $`n + 1` of nodes is even and odd when it is odd. -/
theorem eval_nodal_range_at_neg_of_symm {n : ℕ} {v : ℕ → R} (hv : ∀ j ≤ n, v (n - j) = -v j)
    (c : R) :
    (nodal (range (n + 1)) v).eval (-c) = (-1) ^ (n + 1) * (nodal (range (n + 1)) v).eval c := by
  have hreflect : ∏ j ∈ range (n + 1), (c - v (n - j)) = ∏ j ∈ range (n + 1), (c - v j) := by
    simpa using prod_range_reflect (fun j ↦ c - v j) (n + 1)
  have hneg := prod_neg (s := range (n + 1)) fun j ↦ c - v (n - j)
  rw [card_range] at hneg
  rw [eval_nodal, eval_nodal, ← hreflect, ← hneg]
  exact prod_congr rfl fun j hj ↦ by rw [hv j (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring

end Symmetric

section Map

/-- Mapping a nodal polynomial along a ring homomorphism maps its nodes. -/
@[simp]
theorem map_nodal {ι R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : Finset ι)
    (v : ι → R) : (nodal s v).map f = nodal s fun i ↦ f (v i) := by
  simp [nodal_eq, Polynomial.map_prod]

/-- Evaluating a nodal polynomial with nodes mapped along a ring homomorphism at the image of a
point gives the image of its value there. -/
theorem eval_map_nodal {ι R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : Finset ι)
    (v : ι → R) (x : R) : (nodal s fun i ↦ f (v i)).eval (f x) = f ((nodal s v).eval x) := by
  rw [← map_nodal, eval_map_apply]

variable {F K : Type*} [Field F] [Field K] (f : F →+* K)

/-- Mapping a Lagrange basis divisor along a ring homomorphism of fields maps its two points. -/
@[simp]
theorem map_basisDivisor (x y : F) : (basisDivisor x y).map f = basisDivisor (f x) (f y) := by
  simp [basisDivisor]

/-- Mapping a Lagrange basis polynomial along a ring homomorphism of fields maps its nodes. -/
@[simp]
theorem map_basis {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → F) (i : ι) :
    (Lagrange.basis s v i).map f = Lagrange.basis s (fun i ↦ f (v i)) i := by
  simp [Lagrange.basis, Polynomial.map_prod, map_basisDivisor]

/-- Evaluating a Lagrange basis polynomial with nodes mapped along a ring homomorphism of fields at
the image of a point gives the image of its value there. -/
theorem eval_map_basis {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → F) (i : ι) (x : F) :
    (Lagrange.basis s (fun i ↦ f (v i)) i).eval (f x) = f ((Lagrange.basis s v i).eval x) := by
  rw [← map_basis, eval_map_apply]

end Map

section Basis

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F} {i : ι}

/-- A Lagrange basis polynomial {lean}`Lagrange.basis s v i` vanishes exactly when another label of
{lean}`s` names the same point as {lean}`i`. -/
theorem basis_eq_zero_iff : Lagrange.basis s v i = 0 ↔ ∃ j ∈ s, j ≠ i ∧ v j = v i := by
  simp only [Lagrange.basis, Finset.prod_eq_zero_iff, mem_erase, basisDivisor_eq_zero_iff]
  exact ⟨fun ⟨j, ⟨hji, hj⟩, h⟩ ↦ ⟨j, hj, hji, h.symm⟩, fun ⟨j, hj, hji, h⟩ ↦ ⟨j, ⟨hji, hj⟩, h.symm⟩⟩

/-- Adding the label {lean}`i` to {lean}`s` does not change the Lagrange basis polynomial at
{lean}`i`. -/
@[simp]
theorem basis_insert_self (s : Finset ι) (v : ι → F) (i : ι) :
    Lagrange.basis (insert i s) v i = Lagrange.basis s v i := by
  rw [Lagrange.basis, Lagrange.basis, erase_insert_eq_erase]

end Basis

section IdNodes

variable {F : Type*} [Field F] [DecidableEq F] {s : Finset F} {μ ν : F}

/-- The Lagrange basis polynomial of a node takes the value $`1` there:
{name}`Lagrange.eval_basis_self` for the identity node map, stated at {lean}`μ` rather than
{lean}`id μ` so that it rewrites. -/
@[simp]
theorem eval_basis_id_self (hμ : μ ∈ s) : (Lagrange.basis s id μ).eval μ = 1 :=
  eval_basis_self (Set.injOn_id _) hμ

/-- The Lagrange basis polynomial of a node vanishes at the other nodes:
{name}`Lagrange.eval_basis_of_ne` for the identity node map, stated at {lean}`ν` rather than
{lean}`id ν` so that it rewrites. -/
@[simp]
theorem eval_basis_id_of_ne (h : μ ≠ ν) (hν : ν ∈ s) : (Lagrange.basis s id μ).eval ν = 0 :=
  eval_basis_of_ne (v := id) h hν

/-- The value of the Lagrange basis polynomial of {lean}`μ` at a node {lean}`ν`: $`1` if
$`\nu = \mu` and $`0` otherwise. -/
theorem eval_basis_id_of_mem (hν : ν ∈ s) :
    (Lagrange.basis s id μ).eval ν = if ν = μ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact eval_basis_id_self hν
  · exact eval_basis_id_of_ne (Ne.symm h) hν

end IdNodes

section Interpolate

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-- Interpolation of the Cauchy kernel: for nodes $`v(i)` distinct on {lean}`s` and a point
{lean}`z` that is not a node, the interpolant $`p` of $`x \mapsto (x - z)^{-1}` satisfies
$`(X - z) p = 1 - \omega / \omega(z)`, where $`\omega = \operatorname{nodal}(s, v)` is the node
polynomial. Evaluated at $`x \ne z`, this is the exact interpolation error
$`(x - z)^{-1} - p(x) = \omega(x) / (\omega(z) (x - z))`. -/
theorem X_sub_C_mul_interpolate_inv_sub (hv : Set.InjOn v s) {z : F} (hz : ∀ i ∈ s, v i ≠ z) :
    (X - C z) * interpolate s v (fun i ↦ (v i - z)⁻¹) =
      1 - C ((nodal s v).eval z)⁻¹ * nodal s v := by
  set R := 1 - C ((nodal s v).eval z)⁻¹ * nodal s v
  have hω : (nodal s v).eval z ≠ 0 := eval_nodal_not_at_node fun i hi ↦ (hz i hi).symm
  have hR : R.IsRoot z := by simp [R, hω]
  rw [← mul_divByMonic_eq_iff_isRoot.mpr hR]
  congr 1
  refine (eq_interpolate_of_eval_eq _ hv ?_ fun i hi ↦ ?_).symm
  · rcases eq_or_ne R 0 with hR0 | hR0
    · simp [hR0]
    refine (degree_divByMonic_lt _ _ hR0 (by simp)).trans_le ?_
    refine (degree_sub_le _ _).trans (max_le (degree_one_le.trans (by simp)) ?_)
    rw [degree_C_mul (inv_ne_zero hω), degree_nodal]
  · have h := congrArg (eval (v i)) (mul_divByMonic_eq_iff_isRoot.mpr hR)
    simp only [eval_mul, eval_sub, eval_X, eval_C, R, eval_one, eval_nodal_at_node hi, mul_zero,
      sub_zero] at h
    exact eq_inv_of_mul_eq_one_right h

/-- The interpolant of $`x \mapsto x^{\#s}` at {lean}`#s` distinct nodes is
{lean}`X ^ #s - nodal s v`: interpolating the monomial of degree {lean}`#s` errs by exactly the node
polynomial. -/
theorem interpolate_pow_card (hv : Set.InjOn v s) :
    interpolate s v (fun i ↦ v i ^ #s) = X ^ #s - nodal s v := by
  refine (eq_interpolate_of_eval_eq _ hv ?_ fun i hi ↦ ?_).symm
  · refine (degree_sub_lt_left (by simp) (pow_ne_zero _ X_ne_zero) ?_).trans_eq (degree_X_pow _)
    rw [leadingCoeff_X_pow, nodal_monic.leadingCoeff]
  · simp [eval_nodal_at_node hi]

/-- The remainder of {lean}`f` modulo the node polynomial is the interpolant of {lean}`f` at the
nodes. -/
theorem modByMonic_nodal_eq_interpolate (hv : Set.InjOn v s) (f : F[X]) :
    f %ₘ nodal s v = interpolate s v fun i ↦ f.eval (v i) := by
  refine eq_interpolate_of_eval_eq _ hv ((degree_modByMonic_lt _ nodal_monic).trans_eq
    degree_nodal) fun i hi ↦ ?_
  conv_rhs => rw [← modByMonic_add_div f (nodal s v)]
  rw [eval_add, eval_mul, eval_nodal_at_node hi, zero_mul, add_zero]

end Interpolate

section Aeval

/-- Evaluating the Lagrange interpolation identity at an element {lean}`t` of a {lean}`K`-algebra
{lean}`A`: for $`x : \iota \to K` injective on {lean}`s` and $`f : K[X]` of degree less than
{lean}`#s`,
{lean}`∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (f.eval (x i)) = aeval t f`. -/
theorem sum_aeval_basis_mul_algebraMap_eval {ι K A : Type*} [DecidableEq ι] [Field K]
    [CommSemiring A] [Algebra K A] {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s) {f : K[X]}
    (hf : f.degree < #s) (t : A) :
    ∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (f.eval (x i)) = aeval t f := by
  have h := congrArg (aeval t) (eq_interpolate hx hf).symm
  simpa [Lagrange.interpolate_apply, mul_comm] using h

/-- At distinct nodes, each coefficient of a polynomial of degree less than the number
of nodes is the weighted sum of its values. The weights are the corresponding coefficients
of the Lagrange basis polynomials. -/
theorem sum_coeff_basis_mul_eval {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {x : ι → K} (hx : Set.InjOn x s) {f : K[X]} (hf : f.degree < #s) (k : ℕ) :
    ∑ i ∈ s, (Lagrange.basis s x i).coeff k * f.eval (x i) = f.coeff k := by
  have h := congrArg (fun p : K[X] ↦ p.coeff k) (sum_aeval_basis_mul_algebraMap_eval hx hf X)
  simpa only [aeval_X_left_apply, algebraMap_eq, finsetSum_coeff, coeff_mul_C] using h

/-- Specializing {name}`Lagrange.sum_aeval_basis_mul_algebraMap_eval` to $`f = X^j`
({lean}`j < #s`):
{lean}`∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (x i) ^ j = t ^ j`. -/
theorem sum_aeval_basis_mul_algebraMap_pow {ι K A : Type*} [DecidableEq ι] [Field K]
    [CommSemiring A] [Algebra K A] {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s) (t : A)
    {j : ℕ} (hj : j < #s) :
    ∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (x i) ^ j = t ^ j := by
  have h := sum_aeval_basis_mul_algebraMap_eval (A := A) (f := (X : K[X]) ^ j)
    hx (by simpa [degree_X_pow] using hj) t
  simpa [map_pow] using h

/-- *The Lagrange coefficients invert the Vandermonde matrix.* For nodes distinct on {lean}`s` and
{lean}`m < #s`,
$`\sum_{i \in s} \operatorname{coeff}(\operatorname{basis}(s, x, i), n) \cdot x(i)^m` is $`1` if
$`n = m` and $`0` otherwise: these are the coefficients of
$`\sum_{i \in s} \operatorname{basis}(s, x, i) \cdot C(x(i))^m = X^m`. -/
theorem sum_coeff_basis_mul_pow {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {x : ι → K} (hx : Set.InjOn x s) {m : ℕ} (hm : m < #s) (n : ℕ) :
    ∑ i ∈ s, (Lagrange.basis s x i).coeff n * x i ^ m = if n = m then 1 else 0 := by
  simpa only [eval_pow, eval_X, coeff_X_pow] using
    sum_coeff_basis_mul_eval hx (f := (X : K[X]) ^ m) (by simpa [degree_X_pow] using hm) n

/-- *The Lagrange coefficients are a right inverse of the Vandermonde matrix.* For nodes distinct on
{lean}`s` and $`i, j \in s`,
$`\sum_{n < \#s} \operatorname{coeff}(\operatorname{basis}(s, x, j), n) \cdot x(i)^n` is $`1` if
$`i = j` and $`0` otherwise: it is the value of $`\operatorname{basis}(s, x, j)` at {lean}`x i`. -/
theorem sum_range_coeff_basis_mul_pow {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {x : ι → K} (hx : Set.InjOn x s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ∑ n ∈ range #s, (Lagrange.basis s x j).coeff n * x i ^ n = if i = j then 1 else 0 := by
  have hdeg : (Lagrange.basis s x j).natDegree < #s := by
    rw [natDegree_basis hx hj]
    exact Nat.sub_lt (card_pos.2 ⟨j, hj⟩) one_pos
  rw [← eval_eq_sum_range' hdeg]
  split_ifs with hij
  · rw [hij, eval_basis_self hx hj]
  · exact eval_basis_of_ne (Ne.symm hij) hi

end Aeval

section NodalWeight

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-- The coefficient of $`X^{\#s - 1}` of a Lagrange basis polynomial is its nodal weight. For
nodes that are not distinct both sides can vanish, and no injectivity is assumed. -/
theorem coeff_basis_card_sub_one {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (#s - 1) = nodalWeight s v i := by
  rw [basis_eq_prod_sub_inv_mul_nodal_div hi, ← nodal_erase_eq_nodal_div hi, coeff_C_mul,
    ← card_erase_of_mem hi, ← natDegree_nodal (s := s.erase i) (v := v),
    nodal_monic.coeff_natDegree, mul_one]

/-- The coefficient of $`X^{\#s - 1}` of the Lagrange interpolant is the sum of the values
multiplied by the nodal weights. -/
theorem coeff_interpolate_card_sub_one (r : ι → F) :
    (interpolate s v r).coeff (#s - 1) = ∑ i ∈ s, r i * nodalWeight s v i := by
  rw [interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun i hi ↦ by rw [coeff_C_mul, coeff_basis_card_sub_one hi]

/-- The nodal weight of a node other than the first, in terms of the nodal weights of the nodes
without the first. -/
theorem nodalWeight_univ_succ {n : ℕ} (x : Fin (n + 2) → F) (i : Fin (n + 1)) :
    nodalWeight univ x i.succ = (x i.succ - x 0)⁻¹ * nodalWeight univ (Fin.tail x) i := by
  simp only [nodalWeight, ← filter_ne' univ, prod_filter]
  rw [Fin.prod_univ_succ]
  simp [Fin.tail, (Fin.succ_ne_zero i).symm]

/-- The nodal weight of a node other than the last, in terms of the nodal weights of the nodes
without the last. -/
theorem nodalWeight_univ_castSucc {n : ℕ} (x : Fin (n + 2) → F) (i : Fin (n + 1)) :
    nodalWeight univ x i.castSucc =
      (x i.castSucc - x (Fin.last (n + 1)))⁻¹ * nodalWeight univ (Fin.init x) i := by
  simp only [nodalWeight, ← filter_ne' univ, prod_filter]
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp [Fin.init, (Fin.castSucc_lt_last i).ne']

end NodalWeight

end Lagrange
