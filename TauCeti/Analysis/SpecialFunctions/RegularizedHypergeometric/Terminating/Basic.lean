/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# Reversal of terminating generalized hypergeometric series

For lists $`a = (a_1, \ldots, a_p)` and $`b = (b_1, \ldots, b_q)` of parameters in a field of
characteristic zero (for example $`\mathbb{Q}`, $`\mathbb{R}` or $`\mathbb{C}`), write
$`(a)_k = (a_1)_k \cdots (a_p)_k` for the product of rising factorials. Reversing the order of
summation, $`k \mapsto m - k`, in a terminating series gives (DLMF 16.2.3)

$`\sum_{k \le m} (-m)_k (a)_k/((b)_k k!) z^k = ((a)_m (-z)^m/(b)_m) \sum_{k \le m} (-m)_k (1 - m - b)_k/((1 - m - a)_k k!) ((-1)^{p+q}/z)^k`,

for $`z \ne 0`, $`(b)_m \ne 0` and $`(1 - m - a)_m \ne 0`, and likewise every partial sum of a
series (DLMF 16.2.4):

$`\sum_{k \le m} (a)_k/((b)_k k!) z^k = ((a)_m z^m/((b)_m m!)) \sum_{k \le m} (-m)_k (1)_k (1 - m - b)_k/((1 - m - a)_k k!) ((-1)^{p+q+1}/z)^k`.

The statements here are identities of finite sums. Over $`\mathbb{C}`, when moreover no lower
parameter $`b_i` is a nonpositive integer, the left side of 16.2.3 is Mathlib's series
{name (scope := "Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric")}`Complex.regularizedHGFun`
with upper parameters $`\{-m\} + a` and lower parameters $`b`, multiplied by
$`\Gamma(b_1) \cdots \Gamma(b_q)`
({name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic")}`Complex.prod_map_Gamma_mul_regularizedHGFun_neg_natCast_cons`);
without that restriction a factor $`\Gamma(b_i)` may be the junk value $`0` while the finite sum is
not (for $`m = 1`, $`a = []`, $`b = [-2]` and $`z = 1` the sum is $`3/2`). The hypothesis on
$`1 - m - a` is equivalent to $`(a)_m \ne 0`, and with the one on $`b` it makes every denominator
nonzero.

## Main definitions

* {forward}`List.terminatingSum` applied to $`a`, $`b` and $`n`: the finite sum
  $`\sum_{k \le n} (a)_k/((b)_k k!)`. When $`-n` is among the upper parameters $`a` and the lower
  Pochhammer factors are nonzero, it is the value at $`1` of the terminating series.

## Main results

* {forward}`List.terminatingSum_reverse_16_2_3`: DLMF 16.2.3.
* {forward}`List.partialSum_reverse_16_2_4`: DLMF 16.2.4.
* {forward}`List.terminatingSum_neg_natCast_cons_mul_prod`: a terminating sum with upper parameter
  $`-n`, multiplied by $`(b)_n`, as a sum without denominators.

## Implementation notes

The term-by-term comparison uses the reflection $`(x)_j (1 - m - x)_{m-j} = (-1)^{m-j} (x)_m`
({name}`TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub`) and
$`(-m)_j = (-1)^j j! C(m, j)`. The proof is adapted from
the source's truncated-series inversion lemma and
the source's partial-sum inversion lemma in
the file DLMF/GeneralizedHypergeometric/Basic/SeriesProperties.lean of B. Braams' lean-DLMF
(Apache-2.0).

## References

* NIST _Digital Library of Mathematical Functions_, 16.2.3–16.2.4,
  {url}`https://dlmf.nist.gov/16.2`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace List

variable {K : Type*} [Field K] [CharZero K]

/-- *Reversal of a terminating series* (DLMF 16.2.3), for lists {lean}`a` and {lean}`b` of any
lengths $`p` and $`q` over a field of characteristic zero: if $`(b)_m \ne 0`, $`(1 - m - a)_m \ne 0`
and $`z \ne 0`, then
$`\sum_{k \le m} (-m)_k (a)_k/((b)_k k!) z^k = ((a)_m (-z)^m/(b)_m) \sum_{k \le m} (-m)_k (1 - m - b)_k/((1 - m - a)_k k!) ((-1)^{p+q}/z)^k`.
-/
theorem terminatingSum_reverse_16_2_3 (a b : List K) (m : ℕ)
    (hb : (b.map fun x => (ascPochhammer K m).eval x).prod ≠ 0)
    (ha : (a.map fun x => (ascPochhammer K m).eval (1 - (m : K) - x)).prod ≠ 0) {z : K}
    (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (m + 1), (ascPochhammer K k).eval (-(m : K)) *
          (a.map fun x => (ascPochhammer K k).eval x).prod /
        ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K)) * z ^ k =
      (a.map fun x => (ascPochhammer K m).eval x).prod * (-z) ^ m /
          (b.map fun x => (ascPochhammer K m).eval x).prod *
        ∑ k ∈ Finset.range (m + 1), (ascPochhammer K k).eval (-(m : K)) *
            (b.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod /
          ((a.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod * (k ! : K)) *
            ((-1) ^ (a.length + b.length) / z) ^ k := by
  have hσ (r : ℕ) : ((-1 : K) ^ r) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  -- For `j ≤ m` and a list `l` with `(l)ₘ ≠ 0`: `(l)ₘ = (−1)^{(m−j)|l|} (l)ⱼ (1 − m − l)ₘ₋ⱼ`,
  -- and both factors on the right are nonzero.
  have split (l : List K) (hl : (l.map fun x => (ascPochhammer K m).eval x).prod ≠ 0) {j : ℕ}
      (hj : j ≤ m) :
      (l.map fun x => (ascPochhammer K m).eval x).prod =
          (-1) ^ ((m - j) * l.length) * ((l.map fun x => (ascPochhammer K j).eval x).prod *
            (l.map fun x => (ascPochhammer K (m - j)).eval (1 - (m : K) - x)).prod) ∧
        (l.map fun x => (ascPochhammer K j).eval x).prod ≠ 0 ∧
        (l.map fun x => (ascPochhammer K (m - j)).eval (1 - (m : K) - x)).prod ≠ 0 := by
    have h := prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub l hj
    have h0 := h ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hl
    refine ⟨?_, left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩
    rw [h, ← mul_assoc, ← sq, hσ, one_mul]
  -- `(a)ₘ ≠ 0` follows from `(1 − m − a)ₘ ≠ 0`: the case `j = 0` of the reflection.
  have hA : (a.map fun x => (ascPochhammer K m).eval x).prod ≠ 0 := by
    have h := prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub a
      (Nat.zero_le m)
    simp only [ascPochhammer_zero, eval_one, List.map_const', List.prod_replicate, one_pow,
      one_mul, Nat.sub_zero] at h
    exact right_ne_zero_of_mul (h ▸ ha)
  rw [Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hidx : m + 1 - 1 - j = m - j := by omega
  rw [hidx, TauCeti.ascPochhammer_eval_neg_natCast, TauCeti.ascPochhammer_eval_neg_natCast,
    Nat.choose_symm hjm]
  obtain ⟨hA', hAj, hAn⟩ := split a hA hjm
  obtain ⟨hB', hBj, hBn⟩ := split b hb hjm
  have hc (k : ℕ) : (k ! : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  set n := m - j
  have hpm : (-1 : K) ^ m = (-1) ^ j * (-1) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hzm : z ^ m = z ^ j * z ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  -- the sign and power bookkeeping of the reversed term
  have hsign : ((-1 : K) ^ (a.length + b.length) / z) ^ n =
      (-1) ^ (n * a.length) * (-1) ^ (n * b.length) / z ^ n := by
    ring
  rw [neg_pow z, hpm, hzm, hsign, hA', hB']
  field_simp [hAj, hAn, hBj, hBn, hc]
  simp only [hσ, mul_one]

/-- *Reversal of a partial sum* (DLMF 16.2.4), for lists {lean}`a` and {lean}`b` of any lengths $`p`
and $`q` over a field of characteristic zero: if $`(b)_m \ne 0`, $`(1 - m - a)_m \ne 0` and
$`z \ne 0`, then $`\sum_{k \le m} (a)_k/((b)_k k!) z^k = ((a)_m z^m/((b)_m m!)) S`, where
$`S = \sum_{k \le m} (-m)_k (1)_k (1 - m - b)_k/((1 - m - a)_k k!) ((-1)^{p+q+1}/z)^k`. The right
side is the displayed prefactor times the finite sum $`S`, taken only over $`0 \le k \le m`; $`S` is
the terminating hypergeometric sum $`{}_{q+2}F_p(-m, 1, 1 - m - b; 1 - m - a; (-1)^{p+q+1}/z)`. -/
theorem partialSum_reverse_16_2_4 (a b : List K) (m : ℕ)
    (hb : (b.map fun x => (ascPochhammer K m).eval x).prod ≠ 0)
    (ha : (a.map fun x => (ascPochhammer K m).eval (1 - (m : K) - x)).prod ≠ 0) {z : K}
    (hz : z ≠ 0) :
    ∑ k ∈ Finset.range (m + 1), (a.map fun x => (ascPochhammer K k).eval x).prod /
        ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K)) * z ^ k =
      (a.map fun x => (ascPochhammer K m).eval x).prod * z ^ m /
          ((b.map fun x => (ascPochhammer K m).eval x).prod * (m ! : K)) *
        ∑ k ∈ Finset.range (m + 1),
            (ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval 1 *
            (b.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod /
          ((a.map fun x => (ascPochhammer K k).eval (1 - (m : K) - x)).prod * (k ! : K)) *
            ((-1) ^ (a.length + b.length + 1) / z) ^ k := by
  have hm (k : ℕ) (hk : k ≤ m) : (ascPochhammer K k).eval (-(m : K)) ≠ 0 :=
    TauCeti.ascPochhammer_eval_neg_natCast_ne_zero hk
  have h := terminatingSum_reverse_16_2_3 a (-(m : K) :: b) m
    (by simpa only [List.map_cons, List.prod_cons] using mul_ne_zero (hm m le_rfl) hb) ha hz
  simp only [List.map_cons, List.prod_cons, List.length_cons] at h
  have hone : (1 : K) - m - -m = 1 := by ring
  rw [hone, ← add_assoc] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_assoc (ascPochhammer K k |>.eval (-(m : K))), mul_div_mul_left _ _
      (hm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
  · rw [TauCeti.ascPochhammer_eval_neg_natCast (R := K) m m, Nat.choose_self, neg_pow z]
    simp only [mul_assoc]
    field_simp
    ring

end List

namespace List

/-! ### Terminating sums as finite sums -/

variable {K : Type*} [DivisionRing K]

/-- The terminating sum $`\sum_{k \le n} (a)_k/((b)_k k!)` for lists {lean}`a` and {lean}`b` of
parameters, where $`(a)_k` is the product of the rising factorials $`(a_i)_k` over the list. When
one upper parameter is $`-n`, this is the value at $`1` of the terminating generalized
hypergeometric series; the sum is cut off at {lean}`n` in every case, and a term whose denominator
vanishes has the value $`0`. -/
def terminatingSum (a b : List K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n + 1),
    (a.map fun x => (ascPochhammer K k).eval x).prod /
      ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K))

/-- The defining formula of {name}`List.terminatingSum`. -/
theorem terminatingSum_def (a b : List K) (n : ℕ) :
    terminatingSum a b n = ∑ k ∈ Finset.range (n + 1),
      (a.map fun x => (ascPochhammer K k).eval x).prod /
        ((b.map fun x => (ascPochhammer K k).eval x).prod * (k ! : K)) := (rfl)

/-- The terminating sum cut off at $`0` is its constant term $`1`. -/
@[simp]
theorem terminatingSum_zero (a b : List K) : terminatingSum a b 0 = 1 := by
  simp [terminatingSum]

/-- The terminating sum cut off at $`n + 1` adds the term of index $`n + 1`. -/
theorem terminatingSum_succ (a b : List K) (n : ℕ) :
    terminatingSum a b (n + 1) = terminatingSum a b n +
      (a.map fun x => (ascPochhammer K (n + 1)).eval x).prod /
        ((b.map fun x => (ascPochhammer K (n + 1)).eval x).prod * ((n + 1)! : K)) :=
  Finset.sum_range_succ _ _

/-- *Clearing the lower parameters* of a terminating sum with upper parameter $`-n`: over a field of
characteristic zero, if $`(b)_n \ne 0`, then
$`(\sum_{j \le n} (-n)_j (a)_j/((b)_j j!)) (b)_n = \sum_{j \le n} (-1)^j C(n, j) (a)_j (b + j)_{n-j}`,
where $`(b + j)_{n-j}` is the product of the $`(b_i + j)_{n-j}` over the list {lean}`b`. -/
theorem terminatingSum_neg_natCast_cons_mul_prod {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (a b : List K) (hb : (b.map fun x => (ascPochhammer K n).eval x).prod ≠ 0) :
    terminatingSum (-(n : K) :: a) b n * (b.map fun x => (ascPochhammer K n).eval x).prod =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (n.choose j : K) *
        (a.map fun x => (ascPochhammer K j).eval x).prod *
          (b.map fun x => (ascPochhammer K (n - j)).eval (x + (j : K))).prod := by
  rw [terminatingSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  -- `(b)ₙ = (b)ⱼ (b + j)ₙ₋ⱼ` factor by factor
  have hsplit : (b.map fun x => (ascPochhammer K n).eval x).prod =
      (b.map fun x => (ascPochhammer K j).eval x).prod *
        (b.map fun x => (ascPochhammer K (n - j)).eval (x + (j : K))).prod := by
    rw [← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [← TauCeti.ascPochhammer_add_eval, Nat.add_sub_cancel' hjn]
  have hbj := left_ne_zero_of_mul (hsplit ▸ hb)
  have hfac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [map_cons, prod_cons, TauCeti.ascPochhammer_eval_neg_natCast, hsplit]
  field_simp

end List
