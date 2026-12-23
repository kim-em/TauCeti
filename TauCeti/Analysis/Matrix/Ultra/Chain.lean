/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Ultra.Mul
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Matrix.MulVec.Chain
import scripts.DocRoles

set_option doc.verso true

/-!
# Ultrametric bounds along finite chains of matrix kernels

Let $`A(j) : \operatorname{Matrix}(I(j + 1), I(j), R)` be a chain of rectangular matrices over a
possibly non-unital, non-associative semiring, with finite index types that may change from stage to
stage. The first $`n` stages are composed using {name}`LinearMap.compUpTo` with
{name}`Matrix.mulVecBilin` taken over {lean}`ℕ`. After applying a coefficient homomorphism $`f`
(a non-unital ring homomorphism from $`R`) to an ultrametric ring $`S`, entry bounds
$`\|f (A j i k)\| \le B j` multiply along the chain, with no factor for the sizes of
the intermediate index types ({forward}`IsUltrametricDist.norm_comp_compUpTo_mulVecBilin_le`).
The source $`R` need not carry a norm.

A finite combination of such chains with coefficients of norm at most one obeys the same bound as
its summands ({forward}`IsUltrametricDist.norm_map_sum_mul_compUpTo_mulVecBilin_apply_le`). If
moreover the input coordinates have norm at most one and the kernel entries are bounded by $`p^r j`,
the combination is bounded by $`p^{\sum_{j < n} r(j)}`
({forward}`IsUltrametricDist.norm_map_sum_mul_compUpTo_mulVecBilin_apply_le_rpow`). For a chain of
class sums, the indices at each stage are pairs of a class representative and a coefficient
coordinate.

## Provenance

Adapted from Tau Ceti PR #49183 by sqrt-of-2. The class-sum application is
the source's chain-combination gauge lemma in
[New/UpperBound/Divisibility/ChainValuation.lean][ChainValuation] of
[grh-lean](https://github.com/lsernau/grh-lean) at revision [72fead1][grhlean-72fead1] (Apache 2.0,
Copyright 2026 Anthropic, PBC).

[ChainValuation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Finset
open scoped Matrix

namespace IsUltrametricDist

variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalSeminormedRing S]
  [IsUltrametricDist S] {I : ℕ → Type*} [∀ j, Fintype (I j)]

/-- *Ultrametric bound along a matrix chain.* If the input coordinates have norm at most {lean}`C`
and the entries of the $`j`-th matrix have norm at most $`B(j)` after {lean}`f`, then the output of
the first {lean}`n` stages has sup norm at most {lean}`(∏ j < n, B j) * C` after {lean}`f`. Only the
matrices before stage {lean}`n` are constrained. -/
theorem norm_comp_compUpTo_mulVecBilin_le (f : R →ₙ+* S) (A : ∀ j, Matrix (I (j + 1)) (I j) R)
    {v : I 0 → R} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, ‖f (v i)‖ ≤ C) {B : ℕ → ℝ}
    {n : ℕ} (hB : ∀ j < n, 0 ≤ B j) (hA : ∀ j < n, ∀ i k, ‖f (A j i k)‖ ≤ B j) :
    ‖f ∘ LinearMap.compUpTo (fun j ↦ (A j).mulVecBilin ℕ ℕ) n v‖ ≤
      (∏ j ∈ range n, B j) * C := by
  induction n with
  | zero =>
    rw [LinearMap.compUpTo_zero_apply, range_zero, prod_empty, one_mul]
    exact (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ by simpa only [Function.comp_apply] using hv i
  | succ n ih =>
    rw [f.map_compUpTo_mulVecBilin, LinearMap.compUpTo_succ_apply, Matrix.mulVecBilin_apply,
      ← f.map_compUpTo_mulVecBilin A n v]
    rw [prod_range_succ, mul_right_comm, mul_comm _ (B n)]
    refine (Matrix.norm_mulVec_le_of_norm_le (hB n n.lt_succ_self) (fun i k ↦ ?_) _).trans
      (mul_le_mul_of_nonneg_left (ih (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))
        fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)) (hB n n.lt_succ_self))
    simpa only [Matrix.map_apply] using hA n n.lt_succ_self i k

/-- A combination of matrix chains with coefficients of norm at most one after {lean}`f` has the
same coordinate bound {lean}`(∏ j < n, B j) * C` as its summands. The chains may differ from summand
to summand, as long as they share the index types and the bounds. -/
theorem norm_map_sum_mul_compUpTo_mulVecBilin_apply_le {X : Type*} (f : R →ₙ+* S)
    (A : X → ∀ j, Matrix (I (j + 1)) (I j) R) (t : Finset X) {c : X → R}
    (hc : ∀ x ∈ t, ‖f (c x)‖ ≤ 1) {v : X → I 0 → R} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x ∈ t, ∀ i, ‖f (v x i)‖ ≤ C) {B : ℕ → ℝ} {n : ℕ} (hB : ∀ j < n, 0 ≤ B j)
    (hA : ∀ x ∈ t, ∀ j < n, ∀ i k, ‖f (A x j i k)‖ ≤ B j) (i : I n) :
    ‖f (∑ x ∈ t, c x * LinearMap.compUpTo (fun j ↦ (A x j).mulVecBilin ℕ ℕ) n (v x) i)‖ ≤
      (∏ j ∈ range n, B j) * C := by
  rw [map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (prod_nonneg fun j hj ↦ hB j (mem_range.1 hj)) hC) fun x hx ↦ ?_
  have hchain := (norm_le_pi_norm _ i).trans
    (norm_comp_compUpTo_mulVecBilin_le f (A x) hC (hv x hx) hB (hA x hx))
  rw [map_mul, ← one_mul ((∏ j ∈ range n, B j) * C)]
  exact norm_mul_le_of_le (hc x hx) hchain

/-- For coefficients and input coordinates of norm at most one after {lean}`f`, entry bounds
$`p^r j` on the kernels give the bound {lean}`p ^ ∑ j < n, r j` on the combined chain. The
exponents may have either sign. -/
theorem norm_map_sum_mul_compUpTo_mulVecBilin_apply_le_rpow {X : Type*} (f : R →ₙ+* S)
    (A : X → ∀ j, Matrix (I (j + 1)) (I j) R) (t : Finset X) {c : X → R}
    (hc : ∀ x ∈ t, ‖f (c x)‖ ≤ 1) {v : X → I 0 → R} (hv : ∀ x ∈ t, ∀ i, ‖f (v x i)‖ ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) {r : ℕ → ℝ} {n : ℕ}
    (hA : ∀ x ∈ t, ∀ j < n, ∀ i k, ‖f (A x j i k)‖ ≤ p ^ r j) (i : I n) :
    ‖f (∑ x ∈ t, c x * LinearMap.compUpTo (fun j ↦ (A x j).mulVecBilin ℕ ℕ) n (v x) i)‖ ≤
      p ^ ∑ j ∈ range n, r j := by
  refine (norm_map_sum_mul_compUpTo_mulVecBilin_apply_le f A t hc zero_le_one hv
    (fun j _ ↦ Real.rpow_nonneg hp (r j)) hA i).trans ?_
  rw [mul_one]
  exact Real.prod_rpow_le_rpow_sum hp r _

end IsUltrametricDist
