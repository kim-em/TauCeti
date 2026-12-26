/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Vieta's formulas for indexed families of roots

Mathlib reads the coefficients of a product of linear factors off the elementary symmetric functions
of the multiset of its roots ({name}`Multiset.prod_X_sub_C_coeff`). Here the roots are a family
$`x : \sigma \to S` indexed by a finite type and the elementary symmetric functions are the values
of {name}`MvPolynomial.esymm`: the $`k`-th elementary symmetric polynomial at $`x` is $`(-1)^k`
times the coefficient of $`\prod_i (X - C(x(i)))` in degree $`\operatorname{card} \sigma - k`.

Over a domain, a monic polynomial whose degree is the size of a finite set $`s` and whose roots,
with multiplicity, are the values of $`x` on $`s` is the product $`\prod_{i \in s} (X - C(x(i)))`.
When $`s` is all of a finite type $`\sigma` this is the product above, so the same formula computes
its coefficients.

## Main results

* {forward}`MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C`: the elementary symmetric polynomials at
  $`x` are the signed coefficients of $`\prod_i (X - C(x(i)))`.
* {forward}`MvPolynomial.prod_X_sub_C_coeff`: over $`R[X_j : j \in \sigma]`, the coefficient of
  $`T^k` in $`\prod_j (T - X_j)` is $`(-1)^{|\sigma| - k} e_{|\sigma| - k}`; its constant
  coefficient is $`(-1)^{|\sigma|} \prod_j X_j` ({forward}`MvPolynomial.prod_X_sub_C_coeff_zero`).
* {forward}`Polynomial.eq_prod_X_sub_C_of_monic_of_roots_eq`: a monic polynomial whose roots are
  listed by $`x` on a finite set $`s` is the product of the linear factors $`X - C(x(i))` over $`s`.
* {forward}`Polynomial.eq_prod_X_sub_C_of_monic_of_isRoot`: the same when the values of $`x` on $`s`
  are distinct roots, as many as the degree.
* {forward}`Polynomial.coeff_reverse_eq_esymm_roots_of_card`: for a polynomial with as many roots as
  its degree, the coefficient $`a_k` of $`X^{n-k}`, extended by $`0` for $`k > n`, is
  $`a_0 (-1)^k e_k(\operatorname{roots})`.

Evaluated at a point $`v`, the product $`P(v) = \prod_{w \in s} (v - w)` of a multiset $`s` of $`m`
elements is $`v^m + \sum_{j=1}^m (-1)^j e_j(s) v^{m-j}`, its derivative is
$`P'(v) = \sum_{w \in s} \prod_{u \in s \setminus w} (v - u)`, and at a root $`v \in s` this is
$`P'(v) = \prod_{w \in s \setminus v} (v - w)`. Two further identities express a combination of the
coefficients of $`P` with the weights $`(-1)^{j-1} v^{m-j}` through $`P(v)` and the Lagrange
products $`\prod_{u \in s \setminus w} (v - u)`, the first being Euler's identity
$`\sum (-1)^{j-1} j e_j(s) v^{m-j} = v P'(v) - m P(v)`. This is how first-order equations for the
coefficients of $`P` become equations for $`P` along a curve, and, at a root, for its simple roots.

* {forward}`Multiset.prod_map_sub_eq_pow_add_sum_esymm`:
  $`\prod_{w \in s} (v - w) = v^m + \sum (-1)^j e_j(s) v^{m-j}`.
* {forward}`Multiset.pow_add_sum_eq_prod_map_sub`: if $`c_j = e_j(s)` for $`1 \le j \le m`, then
  $`v^m + \sum (-1)^j c_j v^{m-j} = \prod_{w \in s} (v - w)`.
* {forward}`Multiset.prod_map_sub_eq_zero_iff`: over a domain, $`v` is a root of
  $`\prod_{w \in s} (W - w)` exactly when $`v \in s`.
* {forward}`Multiset.mem_of_pow_add_sum_eq_zero`: over a domain, a root of
  $`W^m + \sum (-1)^j c_j W^{m-j}` with $`c_j = e_j(s)` lies in $`s`.
* {forward}`Multiset.eq_zero_of_mem_of_forall_esymm_eq_zero`: over a reduced ring, a multiset whose
  elementary symmetric functions of positive degree vanish consists of zeros.
* {forward}`Multiset.eval_derivative_prod_X_sub_C_eq_sum_esymm`: the derivative of the polynomial
  $`\prod_{w \in s} (X - w)` at $`v` is $`m v^{m-1} + \sum (-1)^j (m - j) e_j(s) v^{m-j-1}`.
* {forward}`Multiset.sum_map_prod_map_sub_erase_eq_sum_esymm`: the derivative in product form,
  $`\sum_{w \in s} \prod_{u \in s \setminus w} (v - u) = m v^{m-1} + \sum (-1)^j (m - j) e_j(s) v^{m-j-1}`.
* {forward}`Multiset.prod_map_sub_erase_eq_sum_esymm`: the derivative at a root,
  $`\prod_{w \in s \setminus v} (v - w) = m v^{m-1} + \sum (-1)^j (m - j) e_j(s) v^{m-j-1}`.
* {forward}`Multiset.mul_pow_add_sum_eq_prod_map_sub_erase`: the same with $`c_j = e_j(s)`,
  $`m v^{m-1} + \sum (-1)^j (m - j) c_j v^{m-j-1} = \prod_{w \in s \setminus v} (v - w)`.
* {forward}`Multiset.sum_map_prod_map_sub_erase_of_mem`: at a root, the two forms of the derivative
  agree,
  $`\sum_{w \in s} \prod_{u \in s \setminus w} (v - u) = \prod_{u \in s \setminus v} (v - u)`.
* {forward}`Multiset.prod_map_sub_erase_ne_zero`: it is nonzero at a simple root of a multiset over
  a domain.
* {forward}`Multiset.sum_mul_esymm_eq_mul_sum_sub_mul_prod`: Euler's identity,
  $`\sum (-1)^{j-1} v^{m-j} j e_j(s) = v P'(v) - m P(v)`.
* {forward}`Multiset.sum_mul_sum_map_mul_esymm_erase_eq_sum_map`: for any weights $`f`,
  $`\sum (-1)^{j-1} v^{m-j} \sum_{w \in s} f(w) e_{j-1}(s \setminus w) = \sum_{w \in s} f(w) \prod_{u \in s \setminus w} (v - u)`.
* {forward}`Multiset.sum_map_mul_prod_map_sub_erase`: at a root $`v \in s`, such a weighted sum is
  $`f(v) \prod_{u \in s \setminus v} (v - u)`.

The weighted sums $`\sum_{w \in s} f(w) e_k(s \setminus w)` change in a simple way when an element
$`a` is adjoined to $`s`: the new term $`f(a) e_k(s)` appears, and every old term gains
$`a f(w) e_{k-1}(s \setminus w)` ({forward}`Multiset.sum_map_mul_esymm_erase_cons`).
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommRing S] [Algebra R S]

/-- *Vieta's formulas for an indexed family of roots*: the {lean}`k`-th elementary symmetric
polynomial, evaluated at $`x : \sigma \to S`, is $`(-1)^k` times the coefficient of the monic
polynomial $`\prod_i (X - C(x(i)))` in degree $`\operatorname{card} \sigma - k`. -/
theorem aeval_esymm_eq_coeff_prod_X_sub_C (x : σ → S) {k : ℕ} (hk : k ≤ Fintype.card σ) :
    aeval x (esymm σ R k) =
      (-1) ^ k * (∏ i, (Polynomial.X - Polynomial.C (x i))).coeff (Fintype.card σ - k) := by
  rw [aeval_esymm_eq_multiset_esymm, Finset.prod_eq_multiset_prod,
    ← Function.comp_def (fun t => Polynomial.X - Polynomial.C t) x, ← Multiset.map_map,
    Multiset.prod_X_sub_C_coeff _ (by simp)]
  simp [Nat.sub_sub_self hk]

end MvPolynomial

namespace MvPolynomial

variable (R σ : Type*) [CommRing R] [Fintype σ]

/-- *Vieta's formulas* for {name}`MvPolynomial`: for $`k \le |\sigma|`, the coefficient of $`T^k` in
$`\prod_j (T - X_j)` is $`(-1)^{|\sigma| - k} e_{|\sigma| - k}`. -/
theorem prod_X_sub_C_coeff {k : ℕ} (hk : k ≤ Fintype.card σ) :
    (∏ j : σ, (Polynomial.X - Polynomial.C (X j : MvPolynomial σ R))).coeff k =
      (-1) ^ (Fintype.card σ - k) * esymm σ R (Fintype.card σ - k) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (X : σ → MvPolynomial σ R)) (k := k) (by simpa using hk)
  rw [Multiset.map_map, Function.comp_def, Multiset.card_map, ← Finset.card_def,
    Finset.card_univ] at h
  rw [esymm_eq_multiset_esymm, Finset.prod_eq_multiset_prod, ← h]

/-- The constant coefficient of $`\prod_j (T - X_j)` is $`(-1)^{|\sigma|} \prod_j X_j`. -/
theorem prod_X_sub_C_coeff_zero :
    (∏ j : σ, (Polynomial.X - Polynomial.C (X j : MvPolynomial σ R))).coeff 0 =
      (-1) ^ Fintype.card σ * ∏ j : σ, X j := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp [Finset.prod_neg]

end MvPolynomial

namespace Polynomial

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- A monic polynomial of degree {lean}`s.card` whose roots, with multiplicity, are listed by
{lean}`x` on the finite set {lean}`s` is the product of the linear factors $`X - C(x(i))` over
{lean}`s`. -/
theorem eq_prod_X_sub_C_of_monic_of_roots_eq {f : R[X]} {s : Finset σ} {x : σ → R}
    (hf : f.Monic) (hdeg : f.natDegree = s.card) (hroots : f.roots = s.val.map x) :
    f = ∏ i ∈ s, (X - C (x i)) := by
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf (by simp [hroots, hdeg]), hroots,
    Multiset.map_map, Function.comp_def, Finset.prod_map_val]

/-- A monic polynomial of degree {lean}`s.card` with {lean}`s.card` distinct roots, listed by
{lean}`x` on the finite set {lean}`s`, is the product of the linear factors $`X - C(x(i))` over
{lean}`s`. -/
theorem eq_prod_X_sub_C_of_monic_of_isRoot {f : R[X]} {s : Finset σ} {x : σ → R}
    (hf : f.Monic) (hdeg : f.natDegree = s.card) (hx : Set.InjOn x s)
    (hroot : ∀ i ∈ s, f.IsRoot (x i)) : f = ∏ i ∈ s, (X - C (x i)) := by
  refine eq_prod_X_sub_C_of_monic_of_roots_eq hf hdeg (Multiset.eq_of_le_of_card_le ?_ ?_).symm
  · refine (Multiset.le_iff_subset (s.nodup.map_on hx)).mpr fun y hy ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
    exact (mem_roots hf.ne_zero).mpr (hroot i hi)
  · simpa [hdeg] using card_roots' f

/-- *Vieta's formulas, indexed from the leading term.* If
$`p = a_0 X^n + a_1 X^{n-1} + \cdots + a_n` has $`n` roots with multiplicity, then for every
{lean}`k` the coefficient $`a_k =` {lean}`p.reverse.coeff k` (which is $`0` for $`k > n`) is
$`a_0 \cdot (-1)^k \cdot e_k(\operatorname{roots}(p))`. -/
theorem coeff_reverse_eq_esymm_roots_of_card {p : R[X]}
    (hroots : Multiset.card p.roots = p.natDegree) (k : ℕ) :
    p.reverse.coeff k = p.leadingCoeff * (-1) ^ k * p.roots.esymm k := by
  rw [coeff_reverse]
  rcases le_or_gt k p.natDegree with hk | hk
  · rw [revAt_le hk, coeff_eq_esymm_roots_of_card hroots (Nat.sub_le _ _), Nat.sub_sub_self hk]
  · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt hk,
      Multiset.esymm_of_card_lt (hroots ▸ hk), mul_zero]

end Polynomial

namespace Multiset

variable {R : Type*} [CommRing R] {s : Multiset R} {v : R} {m : ℕ}

/-- *Vieta's formula, evaluated.* $`\prod_{w \in s} (v - w) = \sum_{i=0}^m (-1)^i e_i(s) v^{m-i}`,
where $`m` is the cardinality of {lean}`s`. -/
theorem prod_map_sub_eq_sum_esymm (s : Multiset R) (v : R) :
    (s.map fun w ↦ v - w).prod =
      ∑ i ∈ Finset.range (card s + 1), (-1) ^ i * s.esymm i * v ^ (card s - i) := by
  have h := congrArg (Polynomial.eval v) (prod_X_sub_X_eq_sum_esymm s)
  simp only [Polynomial.eval_multiset_prod, map_map, Function.comp_def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- *Vieta's formula, evaluated*, with the leading term separated:
$`\prod_{w \in s} (v - w) = v^m + \sum_{j=1}^m (-1)^j e_j(s) v^{m-j}` for a multiset of {lean}`m`
elements. -/
theorem prod_map_sub_eq_pow_add_sum_esymm (hs : card s = m) (v : R) :
    (s.map fun w ↦ v - w).prod =
      v ^ m + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * v ^ (m - j) := by
  rw [prod_map_sub_eq_sum_esymm, hs, Finset.sum_range_succ', Finset.sum_Icc_one_eq_sum_range]
  simp [add_comm]

/-- If $`c_j = e_j(s)` for $`1 \le j \le m`, where {lean}`s` has {lean}`m` elements, then
$`v^m + \sum_{j=1}^m (-1)^j c_j v^{m-j} = \prod_{w \in s} (v - w)`: a polynomial whose coefficients
are the elementary symmetric functions of {lean}`s` is the product of its linear factors. -/
theorem pow_add_sum_eq_prod_map_sub (hs : card s = m) {c : ℕ → R}
    (hc : ∀ j ∈ Finset.Icc 1 m, c j = s.esymm j) (v : R) :
    v ^ m + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * c j * v ^ (m - j) = (s.map fun w ↦ v - w).prod := by
  rw [prod_map_sub_eq_pow_add_sum_esymm hs]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj])

/-- Over a domain, {lean}`v` is a root of $`\prod_{w \in s} (W - w)` exactly when $`v \in s`. -/
theorem prod_map_sub_eq_zero_iff [IsDomain R] : (s.map fun w ↦ v - w).prod = 0 ↔ v ∈ s := by
  simp [prod_eq_zero_iff, sub_eq_zero]

/-- Over a domain, a root {lean}`v` of $`W^m + \sum_{j=1}^m (-1)^j c_j W^{m-j}`, where
$`c_j = e_j(s)` for $`1 \le j \le m` and {lean}`s` has {lean}`m` elements, lies in {lean}`s`. -/
theorem mem_of_pow_add_sum_eq_zero [IsDomain R] (hs : card s = m) {c : ℕ → R}
    (hc : ∀ j ∈ Finset.Icc 1 m, c j = s.esymm j)
    (h : v ^ m + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * c j * v ^ (m - j) = 0) : v ∈ s := by
  rw [pow_add_sum_eq_prod_map_sub hs hc] at h
  exact prod_map_sub_eq_zero_iff.1 h

/-- Over a reduced ring, if the elementary symmetric functions of positive degree of {lean}`s`
vanish, then every element of {lean}`s` is $`0`: it is a root of $`\prod_{w \in s} (W - w) = W^m`.
-/
theorem eq_zero_of_mem_of_forall_esymm_eq_zero [IsReduced R] (h : ∀ j, j ≠ 0 → s.esymm j = 0)
    (hv : v ∈ s) : v = 0 := by
  have hP := prod_map_sub_eq_pow_add_sum_esymm (s := s) rfl v
  rw [prod_eq_zero (mem_map.2 ⟨v, hv, sub_self v⟩), Finset.sum_eq_zero fun j hj ↦ by
    rw [h j (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hj).1), mul_zero, zero_mul],
    add_zero] at hP
  exact IsNilpotent.eq_zero ⟨_, hP.symm⟩

/-- The derivative of $`\prod_{w \in s} (W - w)` at $`W = v`, read off the coefficients
$`(-1)^j e_j(s)` of the product. -/
theorem eval_derivative_prod_X_sub_C_eq_sum_esymm (hs : card s = m) (v : R) :
    Polynomial.eval v (Polynomial.derivative (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod) =
      m * v ^ (m - 1) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1)) := by
  rw [prod_X_sub_X_eq_sum_esymm s, hs]
  simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_neg, Polynomial.derivative_one, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  rw [Finset.sum_range_succ', Finset.sum_Icc_one_eq_sum_range]
  rw [esymm_zero]
  rw [add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

variable [DecidableEq R]

/-- *The derivative at a root.* If $`v \in s` and {lean}`s` has {lean}`m` elements, the derivative
$`m v^{m-1} + \sum_{j=1}^m (-1)^j (m - j) e_j(s) v^{m-j-1}` of $`\prod_{w \in s} (W - w)` at
$`W = v` is $`\prod_{w \in s \setminus v} (v - w)`. -/
theorem prod_map_sub_erase_eq_sum_esymm (hs : card s = m) (hv : v ∈ s) :
    ((s.erase v).map fun w ↦ v - w).prod =
      m * v ^ (m - 1) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1)) := by
  rw [← Polynomial.eval_multiset_prod_X_sub_C_derivative hv,
    eval_derivative_prod_X_sub_C_eq_sum_esymm hs]

/-- If $`c_j = e_j(s)` for $`1 \le j \le m`, where {lean}`s` has {lean}`m` elements, and $`v \in s`,
the derivative $`m v^{m-1} + \sum_{j=1}^m (-1)^j (m - j) c_j v^{m-j-1}` of
$`W^m + \sum_{j=1}^m (-1)^j c_j W^{m-j}` at $`W = v` is $`\prod_{w \in s \setminus v} (v - w)`. -/
theorem mul_pow_add_sum_eq_prod_map_sub_erase (hs : card s = m) {c : ℕ → R}
    (hc : ∀ j ∈ Finset.Icc 1 m, c j = s.esymm j) (hv : v ∈ s) :
    m * v ^ (m - 1) + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * c j * ((m - j : ℕ) * v ^ (m - j - 1)) =
      ((s.erase v).map fun w ↦ v - w).prod := by
  rw [prod_map_sub_erase_eq_sum_esymm hs hv]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj])

/-- *The derivative at any point.* If {lean}`s` has {lean}`m` elements, the derivative
$`\sum_{w \in s} \prod_{u \in s \setminus w} (v - u)` of $`\prod_{w \in s} (W - w)` at $`W = v` is
$`m v^{m-1} + \sum_{j=1}^m (-1)^j (m - j) e_j(s) v^{m-j-1}`. -/
theorem sum_map_prod_map_sub_erase_eq_sum_esymm (hs : card s = m) (v : R) :
    (s.map fun w ↦ ((s.erase w).map fun u ↦ v - u).prod).sum =
      m * v ^ (m - 1) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1)) := by
  rw [← eval_derivative_prod_X_sub_C_eq_sum_esymm hs, Polynomial.derivative_prod]
  simp [Polynomial.eval_multisetSum, Polynomial.eval_multiset_prod]

/-- At a simple root {lean}`v` of $`\prod_{w \in s} (W - w)`, over a domain, the derivative
$`\prod_{w \in s \setminus v} (v - w)` is nonzero. -/
theorem prod_map_sub_erase_ne_zero [IsDomain R] (hv : s.count v = 1) :
    ((s.erase v).map fun w ↦ v - w).prod ≠ 0 := by
  have hnot : v ∉ s.erase v := by
    rw [← count_eq_zero, count_erase_self, hv]
  refine prod_ne_zero fun h ↦ ?_
  obtain ⟨w, hw, hw0⟩ := mem_map.1 h
  rw [sub_eq_zero] at hw0
  subst hw0
  exact hnot hw

/-- At a root $`v \in s`, a weighted sum $`\sum_{w \in s} f(w) \prod_{u \in s \setminus w} (v - u)`
of the Lagrange products reduces to its terms with $`w = v`: every other product contains the factor
$`v - v`. -/
theorem sum_map_mul_prod_map_sub_erase (f : R → R) (hv : v ∈ s) :
    (s.map fun w ↦ f w * ((s.erase w).map fun u ↦ v - u).prod).sum =
      f v * ((s.erase v).map fun u ↦ v - u).prod := by
  rw [← sum_map_erase hv, add_eq_left]
  refine sum_eq_zero fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
  -- `v` still lies in `s ∖ w`: either `w ≠ v`, or `w = v` occurs twice in `s`.
  have hvw : v ∈ s.erase w := by
    by_cases h : w = v
    · subst h
      exact hw
    · exact (mem_erase_of_ne (Ne.symm h)).2 hv
  rw [prod_eq_zero (mem_map.2 ⟨v, hvw, sub_self v⟩), mul_zero]

/-- *The derivative at a root, as a sum.* At a root $`v \in s`, the derivative
$`\sum_{w \in s} \prod_{u \in s \setminus w} (v - u)` of $`\prod_{w \in s} (W - w)` is
$`\prod_{u \in s \setminus v} (v - u)`. -/
theorem sum_map_prod_map_sub_erase_of_mem (hv : v ∈ s) :
    (s.map fun w ↦ ((s.erase w).map fun u ↦ v - u).prod).sum =
      ((s.erase v).map fun u ↦ v - u).prod := by
  simpa using sum_map_mul_prod_map_sub_erase (fun _ ↦ (1 : R)) hv

/-- *Euler's identity.* If {lean}`s` has {lean}`m` elements, then for every {lean}`v`,
$`\sum_{j=1}^m (-1)^{j-1} v^{m-j} j e_j(s) = v P'(v) - m P(v)`, where
$`P = \prod_{w \in s} (W - w)`, so that $`P(v) = \prod_{w \in s} (v - w)` and
$`P'(v) = \sum_{w \in s} \prod_{u \in s \setminus w} (v - u)`. -/
theorem sum_mul_esymm_eq_mul_sum_sub_mul_prod (hs : card s = m) (v : R) :
    ∑ j ∈ Finset.Icc 1 m, (-1) ^ (j - 1) * v ^ (m - j) * (j * s.esymm j) =
      v * (s.map fun w ↦ ((s.erase w).map fun u ↦ v - u).prod).sum -
        m * (s.map fun w ↦ v - w).prod := by
  rw [sum_map_prod_map_sub_erase_eq_sum_esymm hs, prod_map_sub_eq_pow_add_sum_esymm hs, mul_add,
    Finset.mul_sum, mul_add, Finset.mul_sum]
  -- `v · (m - j) v^(m-j-1) = (m - j) v^(m-j)`, and the terms with `m` cancel.
  have hterm : ∀ j ∈ Finset.Icc 1 m, v * ((-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1))) =
      m * ((-1) ^ j * s.esymm j * v ^ (m - j)) -
        (-1) ^ (j - 1) * v ^ (m - j) * (j * s.esymm j) * (-1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsign : ((-1 : R) ^ j) = (-1) ^ (j - 1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel hj.1]
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have hpow : v * v ^ (m - j - 1) = v ^ (m - j) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m - j)]
      rw [Nat.cast_sub hj.2, hsign]
      linear_combination ((-1) ^ (j - 1) * (-1) * s.esymm j * (m - j)) * hpow
    · have hjm : j = m := le_antisymm hj.2 hjm
      subst hjm
      rw [Nat.sub_self, hsign]
      simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hm : v * ((m : R) * v ^ (m - 1)) = m * v ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]
  linear_combination -hm

/-- For any weights {lean}`f` and any {lean}`v`, with {lean}`s` of {lean}`m` elements,
$`\sum_{j=1}^m (-1)^{j-1} v^{m-j} \sum_{w \in s} f(w) e_{j-1}(s \setminus w)` is the weighted sum
$`\sum_{w \in s} f(w) \prod_{u \in s \setminus w} (v - u)` of the Lagrange products, each expanded
by Vieta's formula. -/
theorem sum_mul_sum_map_mul_esymm_erase_eq_sum_map (hs : card s = m) (f : R → R) (v : R) :
    ∑ j ∈ Finset.Icc 1 m, (-1) ^ (j - 1) * v ^ (m - j) *
        (s.map fun w ↦ f w * (s.erase w).esymm (j - 1)).sum =
      (s.map fun w ↦ f w * ((s.erase w).map fun u ↦ v - u).prod).sum := by
  simp_rw [← sum_map_mul_left]
  rw [← sum_map_sum]
  refine congrArg sum (map_congr rfl fun w hw ↦ ?_)
  have hm : 1 ≤ m := hs ▸ card_pos_iff_exists_mem.2 ⟨w, hw⟩
  have hcard : card (s.erase w) = m - 1 := by
    rw [card_erase_of_mem hw, hs, Nat.pred_eq_sub_one]
  rw [prod_map_sub_eq_sum_esymm, hcard, Nat.sub_add_cancel hm, Finset.mul_sum,
    Finset.sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub, add_comm 1 i]
  ring

end Multiset

namespace Multiset

variable {R : Type*} [CommSemiring R] [DecidableEq R]

/-- *Adjoining an element to the weighted sums of the erased elementary symmetric functions.* For
any weights {lean}`f`,
$`\sum_{w \in a :: s} f(w) e_{k+1}((a :: s) \setminus w) = f(a) e_{k+1}(s) + \sum_{w \in s} f(w) e_{k+1}(s \setminus w) + a \sum_{w \in s} f(w) e_k(s \setminus w)`.
-/
theorem sum_map_mul_esymm_erase_cons (f : R → R) (a : R) (s : Multiset R) (k : ℕ) :
    ((a ::ₘ s).map fun w ↦ f w * ((a ::ₘ s).erase w).esymm (k + 1)).sum =
      f a * s.esymm (k + 1) + (s.map fun w ↦ f w * (s.erase w).esymm (k + 1)).sum +
        a * (s.map fun w ↦ f w * (s.erase w).esymm k).sum := by
  -- for `w ∈ s`, erasing `w` from `a :: s` keeps `a`, so `esymm_cons` splits off `a`
  have h : (s.map fun w ↦ f w * ((a ::ₘ s).erase w).esymm (k + 1)) =
      s.map fun w ↦ f w * (s.erase w).esymm (k + 1) + a * (f w * (s.erase w).esymm k) :=
    map_congr rfl fun w hw ↦ by rw [erase_cons_tail_of_mem hw, Multiset.esymm_cons]; ring
  rw [map_cons, sum_cons, erase_cons_head, h, sum_map_add, sum_map_mul_left, add_assoc]

end Multiset
