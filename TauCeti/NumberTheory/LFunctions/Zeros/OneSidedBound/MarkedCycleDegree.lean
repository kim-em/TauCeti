/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.LargeDegree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CycleBounds

set_option doc.verso true

/-!
# Large degree at marked primes of a theta chain

For a Frobenius cycle at a marked prime, the chain length supplies a lower bound on the logarithm of
the residue size. The upper bounds on the cycle length and on the step exponent keep the defect
budget small. Together the bounds give the {name}`TauCeti.FrobeniusCycle.IsLargeDegree` hypothesis
for the edge Hecke operator at the jet order $`x \cdot b`.

The scale comparison is that of the source's lemma comparing scales for large degree in
[grh/src/New/UpperBound/Divisibility/MarkOperator.lean][MarkOperator] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ([72fead1][grhlean-72fead1]).

[MarkOperator]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Real

namespace TauCeti.FrobeniusCycle

/-- The cutoff, chain length, rank and cycle size at a marked prime satisfy the large-degree
condition with parabolic rank {lean}`Nat.clog T.p m` and tolerance $`1 / (m^2 f)`. The hypothesis
{lean}`m ≤ T.e * N` bounds the logarithmic residue size from below, and $`N \le f` bounds the number
of letters by {lean}`f`, which is the number of infinite places in the marked-prime application. -/
theorem isLargeDegree_of_chain_scales {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R]
    {N : ℕ} (T : FrobeniusCycle W R N) {x x₁ b m k f : ℕ}
    (hcut : x ^ 235 ≤ x₁) (hsmall : log (x₁ : ℝ) ^ 6 ≤ log b) (hlarge : log (b : ℝ) ^ 8 ≤ x)
    (hm : x ≤ m ^ 2) (hm' : m ^ 2 ≤ 4 * x) (hk : x ^ 3 ≤ k) (hk' : k ≤ x ^ 6)
    (hf : f ≤ x ^ 12) (hN : N ≤ f) (hp : 3 ≤ T.p) (hp' : T.p ≤ x₁)
    (he : T.e ≤ Nat.clog T.p m) (hlen : m ≤ T.e * N) :
    T.IsLargeDegree k (x * b) (Nat.clog T.p m) (1 / ((m : ℝ) ^ 2 * f)) := by
  have hx₁ : 1 < x₁ := by omega
  have hx₁R : 1 < (x₁ : ℝ) := by exact_mod_cast hx₁
  have hlogb : 0 < log (b : ℝ) := (pow_pos (log_pos hx₁R) 6).trans_le hsmall
  have hb : 0 < b := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hlogb
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨hr, hrk, hθ, hn, hbound⟩ := OneSidedBound.frobenius_cycle_degree_bounds
    (by exact_mod_cast hcut) hbR hsmall hlarge (by exact_mod_cast hm) (by exact_mod_cast hm')
    (by exact_mod_cast hk) (by exact_mod_cast hk') (by exact_mod_cast hf) hN hp
    (by exact_mod_cast hp') he hlen
  have hq : (T.q : ℝ) = (T.p : ℝ) ^ (T.e * N) := by
    rw [q_def, P_def, ← pow_mul, Nat.cast_pow]
  have hnR : ((x : ℝ) * b) ^ 4 ≤ T.q := hq ▸ hn
  refine ⟨hr, hrk, hθ.1, hθ.2, ?_, ?_⟩
  · exact_mod_cast hnR
  · simpa only [hq, P_def, Nat.cast_pow, Nat.cast_mul] using hbound

end TauCeti.FrobeniusCycle
