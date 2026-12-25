/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes
import TauCeti.NumberTheory.PrimeCounting
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic sum of the prime gains of a theta chain

The chain gain combines the local sums at the long rows with $`k` copies of the local sums at the
direction weights, for each of $`m` lifts. Multiplication by $`2 \log p` restores the weight
$`\operatorname{primeWeight}(d, 1)` on powers of $`p`. Summing over primes cancels these weighted
sums from the direction jet costs and the long-row contribution to the exponent. When every cap is
at least $`y / (A + 1)`, the cutoff at $`A` in the local sum at a place can be dropped
({forward (full := TauCeti.OneSidedBound.placeLocalPrimeSum_eq_localPrimeSum)}`placeLocalPrimeSum_eq_localPrimeSum`),
as in the local prime sum without cutoff, the source's definition of the local prime sum in
[src/New/UpperBound/Size/ShortColumns.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/New/UpperBound/Size/ShortColumns.lean)
of grh-lean.

The normalization and identities are those of [New.Data.gain][ShortColumns-83],
[New.Data.two\_mul\_sum\_gain\_mul\_log][ArchimedeanSize-146] and
[New.Data.mainAmount\_sub\_add\_two\_mul\_sum\_gain][ArchimedeanSize-178] in lsernau/grh-lean,
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1].

[ShortColumns-83]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L83
[ArchimedeanSize-146]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L146
[ArchimedeanSize-178]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L178
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Finset

namespace TauCeti.OneSidedBound

variable {ι : Type*} (d : ℕ) [Fact d.Prime]

/-- The local sum at prime {lean}`p` for order {lean}`y` at place {lean}`σ`. A power
$`n = p^e \le A` contributes $`\max(y / n - \kappa(\operatorname{next}(n, \sigma)), 0)` when
$`e \ge 1`, with weight $`(1 - \chi(n)) / 2`, where $`\chi` is the Legendre symbol modulo {lean}`d`.
-/
noncomputable def placeLocalPrimeSum (A : ℕ) (κ : ι → ℝ) (next : ℕ → ι → ι)
    (y : ℝ) (σ : ι) (p : ℕ) : ℝ :=
  localPrimeSum d p (fun n ↦ if n ≤ A then max (y / n - κ (next n σ)) 0 else 0)

/-- Express the local sum at a place using the cutoff on its kernel. -/
theorem placeLocalPrimeSum_def (A : ℕ) (κ : ι → ℝ) (next : ℕ → ι → ι)
    (y : ℝ) (σ : ι) (p : ℕ) :
    placeLocalPrimeSum d A κ next y σ p =
      localPrimeSum d p (fun n ↦ if n ≤ A then max (y / n - κ (next n σ)) 0 else 0) := (rfl)

variable {A : ℕ} {κ : ι → ℝ} {next : ℕ → ι → ι} {y : ℝ} {σ : ι}

/-- The cutoff in the place sum can be dropped if the normalized order is at most the
cap at every positive power of {lean}`p` beyond {lean}`A`. This recovers the uncapped sum of
[New.Data.localPrimeSum][ShortColumns-72] in grh-lean.

[ShortColumns-72]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L72
-/
theorem placeLocalPrimeSum_eq_localPrimeSum_of_forall_div_le {p : ℕ}
    (hκ : ∀ e > 0, A < p ^ e → y / (p ^ e : ℕ) ≤ κ (next (p ^ e) σ)) :
    placeLocalPrimeSum d A κ next y σ p =
      localPrimeSum d p (fun n ↦ max (y / n - κ (next n σ)) 0) := by
  rw [placeLocalPrimeSum_def]
  exact localPrimeSum_ite_le_eq fun e he hA ↦ max_eq_right (sub_nonpos.mpr (hκ e he hA))

/-- The local sum at a place is nonnegative because its kernel uses positive parts. -/
theorem placeLocalPrimeSum_nonneg (p : ℕ) : 0 ≤ placeLocalPrimeSum d A κ next y σ p := by
  rw [placeLocalPrimeSum_def]
  exact localPrimeSum_nonneg fun _ _ ↦ ite_nonneg (le_max_right _ _) le_rfl

/-- The local sum at a place is zero when the Legendre symbol at {lean}`p` is $`1`. -/
@[simp] theorem placeLocalPrimeSum_eq_zero_of_legendreSym_eq_one {p : ℕ}
    (hp : legendreSym d p = 1) : placeLocalPrimeSum d A κ next y σ p = 0 := by
  rw [placeLocalPrimeSum_def, localPrimeSum_eq_zero_of_legendreSym_eq_one hp]

/-- The local sum vanishes if every positive power of {lean}`p` up to {lean}`A` has normalized
order at most the cap at the corresponding successor place. -/
theorem placeLocalPrimeSum_eq_zero_of_forall_div_le {p : ℕ}
    (hκ : ∀ e > 0, p ^ e ≤ A → y / (p ^ e : ℕ) ≤ κ (next (p ^ e) σ)) :
    placeLocalPrimeSum d A κ next y σ p = 0 := by
  rw [placeLocalPrimeSum_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact localPrimeSum_zero _
  · refine localPrimeSum_eq_zero_of_lt_prime hp fun e he _ ↦ ?_
    by_cases hA : p ^ e ≤ A
    · rw [ite_eq_left hA, max_eq_right (sub_nonpos.mpr (hκ e he hA))]
    · exact ite_eq_right hA

/-- At $`p \ge X`, the local sum vanishes if the order is at most $`X \cdot W` and the
caps at positive powers of {lean}`p` up to {lean}`A` are at least $`W \ge 0`. -/
theorem placeLocalPrimeSum_eq_zero_of_le {X W : ℝ} {p : ℕ} (hXp : X ≤ p)
    (hW : 0 ≤ W) (hy : y ≤ X * W) (hκ : ∀ e > 0, p ^ e ≤ A → W ≤ κ (next (p ^ e) σ)) :
    placeLocalPrimeSum d A κ next y σ p = 0 := by
  refine placeLocalPrimeSum_eq_zero_of_forall_div_le d fun e he hA ↦ ?_
  refine le_trans ?_ (hκ e he hA)
  have hpe : X ≤ (p ^ e : ℕ) := hXp.trans (Nat.cast_le.mpr (Nat.le_self_pow he.ne' p))
  rcases Nat.eq_zero_or_pos (p ^ e) with hzero | hpos
  · simpa only [hzero, Nat.cast_zero, div_zero] using hW
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hpos), mul_comm W]
    exact hy.trans (mul_le_mul_of_nonneg_right hpe hW)

/-- If every cap is at least $`y / (A + 1)` for an order $`y \ge 0`, the cutoff at {lean}`A` in the
local sum at a place is not needed: past {lean}`A` the kernel
$`\max(y / n - \kappa(\operatorname{next}(n, \sigma)), 0)` vanishes. -/
theorem placeLocalPrimeSum_eq_localPrimeSum (hy : 0 ≤ y) (hκ : ∀ τ, y / (A + 1) ≤ κ τ)
    (p : ℕ) : placeLocalPrimeSum d A κ next y σ p =
      localPrimeSum d p (fun n ↦ max (y / n - κ (next n σ)) 0) := by
  refine placeLocalPrimeSum_eq_localPrimeSum_of_forall_div_le d fun e _ he ↦ ?_
  have hA : (A : ℝ) + 1 ≤ (p ^ e : ℕ) := by exact_mod_cast Nat.succ_le_of_lt he
  exact (div_le_div_of_nonneg_left hy (by positivity) hA).trans (hκ _)

/-- If every cap is at least $`y / (A + 1)` for an order $`y \ge 0`, then $`2 \log p` times the
local sum at a place without cutoff is the sum of the terms of the Legendre-weighted von Mangoldt
sum at that place at the positive powers of {lean}`p` up to {lean}`A`. -/
theorem two_mul_log_mul_localPrimeSum_max_eq_sum_Icc {p : ℕ} (hp : p.Prime) (hy : 0 ≤ y)
    (hκ : ∀ τ, y / (A + 1) ≤ κ τ) :
    (2 * Real.log p) * localPrimeSum d p (fun n ↦ max (y / n - κ (next n σ)) 0) =
      ∑ e ∈ Icc 1 (Nat.log p A),
        primeWeight d 1 (p ^ e) * max (y / (p ^ e : ℕ) - κ (next (p ^ e) σ)) 0 := by
  rw [← placeLocalPrimeSum_eq_localPrimeSum d hy hκ, placeLocalPrimeSum_def]
  exact two_mul_log_mul_localPrimeSum_ite_le_eq_sum_primeWeight d hp _

/-- Regroup the Legendre-weighted von Mangoldt sum at a place by prime, for any order {lean}`y`. -/
theorem sum_primeWeight_mul_max_eq_sum_placeLocalPrimeSum :
    ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (y / n - κ (next n σ)) 0 =
      ∑ p ∈ Nat.primesLE A, (2 * Real.log p) * placeLocalPrimeSum d A κ next y σ p := by
  simp only [placeLocalPrimeSum_def]
  rw [← sum_vonMangoldt_mul_one_sub_legendreSym_eq_sum_localPrimeSum d (N := A) (A := A)
    le_rfl (fun n hn _ ↦ ite_eq_right (not_le.mpr hn))]
  exact sum_congr rfl fun n hn ↦ by rw [ite_eq_left (mem_Icc.mp hn).2, primeWeight_one]

/-- Only primes below {lean}`U` are needed in the prime decomposition at a place when the order is
at most $`U \cdot W` and the caps at indices from {lean}`U` to {lean}`A` are at least $`W \ge 0`.
This is the cutoff step in the source's decomposition of the prime sum into local prime sums in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sum_primeWeight_mul_max_eq_sum_primesBelow_placeLocalPrimeSum {U : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hy : y ≤ U * W) (hκ : ∀ n ∈ Icc U A, W ≤ κ (next n σ)) :
    ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (y / n - κ (next n σ)) 0 =
      ∑ p ∈ Nat.primesBelow U, (2 * Real.log p) * placeLocalPrimeSum d A κ next y σ p := by
  rw [sum_primeWeight_mul_max_eq_sum_placeLocalPrimeSum]
  calc
    _ = ∑ p ∈ (Nat.primesLE A).filter (· < U),
        (2 * Real.log p) * placeLocalPrimeSum d A κ next y σ p := by
      symm
      refine sum_subset (filter_subset _ _) fun p hp hpS ↦ ?_
      have hU : U ≤ p := le_of_not_gt fun h ↦ hpS (mem_filter.mpr ⟨hp, h⟩)
      have hzero : placeLocalPrimeSum d A κ next y σ p = 0 :=
        placeLocalPrimeSum_eq_zero_of_le d (Nat.cast_le.mpr hU) hW hy fun e he hA ↦
          hκ _ (mem_Icc.mpr ⟨hU.trans (Nat.le_self_pow he.ne' p), hA⟩)
      rw [hzero, mul_zero]
    _ = _ := by
      rw [Nat.primesLE_filter_lt_eq_primesBelow_min A U]
      refine sum_subset (Nat.primesBelow_mono (min_le_right _ _)) fun p hp hpS ↦ ?_
      obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hp
      have hA : A < p := lt_of_not_ge fun h ↦ hpS
        (Nat.mem_primesBelow.mpr ⟨lt_min (Nat.lt_succ_of_le h) hlt, hprime⟩)
      have hzero : placeLocalPrimeSum d A κ next y σ p = 0 :=
        placeLocalPrimeSum_eq_zero_of_forall_div_le d fun e he hle ↦
          ((hA.trans_le (Nat.le_self_pow he.ne' p)).not_ge hle).elim
      rw [hzero, mul_zero]

variable [Fintype ι]

/-- The total of the local prime sums at the direction places, taking order $`\kappa \sigma` at
$`\sigma`. -/
noncomputable def localPrimeSumTotal (A : ℕ) (κ : ι → ℝ) (next : ℕ → ι → ι) (p : ℕ) : ℝ :=
  ∑ σ, placeLocalPrimeSum d A κ next (κ σ) σ p

/-- Expand the total over direction places. -/
theorem localPrimeSumTotal_def (A : ℕ) (κ : ι → ℝ) (next : ℕ → ι → ι) (p : ℕ) :
    localPrimeSumTotal d A κ next p = ∑ σ, placeLocalPrimeSum d A κ next (κ σ) σ p := (rfl)

/-- The total of the local prime sums at the direction places is nonnegative. -/
theorem localPrimeSumTotal_nonneg (p : ℕ) : 0 ≤ localPrimeSumTotal d A κ next p := by
  rw [localPrimeSumTotal_def]
  exact sum_nonneg fun _ _ ↦ placeLocalPrimeSum_nonneg d p

/-- The total over direction places is zero when the Legendre symbol at {lean}`p` is $`1`. -/
@[simp] theorem localPrimeSumTotal_eq_zero_of_legendreSym_eq_one {p : ℕ}
    (hp : legendreSym d p = 1) : localPrimeSumTotal d A κ next p = 0 := by
  simp only [localPrimeSumTotal_def, placeLocalPrimeSum_eq_zero_of_legendreSym_eq_one d hp,
    sum_const_zero]

/-- If the caps are nonnegative and each is at least $`1 / (A + 1)` times every other, the total
$`S_p` needs no cutoff: it is the sum over the places $`\sigma` of the local sums without cutoff at
the order $`\kappa \sigma`. -/
theorem localPrimeSumTotal_eq_sum_localPrimeSum (hκ₀ : ∀ σ, 0 ≤ κ σ)
    (hκ : ∀ σ τ, κ σ / (A + 1) ≤ κ τ) (p : ℕ) :
    localPrimeSumTotal d A κ next p =
      ∑ σ, localPrimeSum d p (fun n ↦ max (κ σ / n - κ (next n σ)) 0) := by
  rw [localPrimeSumTotal_def]
  exact sum_congr rfl fun σ _ ↦ placeLocalPrimeSum_eq_localPrimeSum d (hκ₀ σ) (hκ σ) p

/-- The gain at {lean}`p` for {lean}`m` lifts, each with an order-{lean}`a` row at every place in
{lean}`S` and {lean}`k` direction rows of order $`\kappa \sigma` at every $`\sigma`. Each row uses
{name}`placeLocalPrimeSum`: the positive parts on powers up to {lean}`A` carry the Legendre
half-weight $`(1 - \chi(p^e)) / 2`. -/
noncomputable def chainPrimeGain (A m k : ℕ) (S : Finset ι) (a : ℝ)
    (κ : ι → ℝ) (next : ℕ → ι → ι) (p : ℕ) : ℝ :=
  (m : ℝ) * ((∑ σ ∈ S, placeLocalPrimeSum d A κ next a σ p) +
    (k : ℝ) * localPrimeSumTotal d A κ next p)

/-- Expand a chain gain in terms of the contributions from the long rows and the directions. -/
theorem chainPrimeGain_def (A m k : ℕ) (S : Finset ι) (a : ℝ)
    (κ : ι → ℝ) (next : ℕ → ι → ι) (p : ℕ) :
    chainPrimeGain d A m k S a κ next p =
      (m : ℝ) * ((∑ σ ∈ S, placeLocalPrimeSum d A κ next a σ p) +
        (k : ℝ) * localPrimeSumTotal d A κ next p) := (rfl)

variable {m k : ℕ} {S : Finset ι} {a : ℝ}

/-- The gain is nonnegative: it adds local sums with natural multiplicities. -/
theorem chainPrimeGain_nonneg (p : ℕ) : 0 ≤ chainPrimeGain d A m k S a κ next p := by
  rw [chainPrimeGain_def]
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (sum_nonneg fun _ _ ↦ placeLocalPrimeSum_nonneg d p)
    (mul_nonneg (Nat.cast_nonneg _) (localPrimeSumTotal_nonneg d p)))

/-- A split prime contributes no gain, since its local prime sums vanish. -/
@[simp] theorem chainPrimeGain_eq_zero_of_legendreSym_eq_one {p : ℕ} (hp : legendreSym d p = 1) :
    chainPrimeGain d A m k S a κ next p = 0 := by
  simp only [chainPrimeGain_def, placeLocalPrimeSum_eq_zero_of_legendreSym_eq_one d hp,
    localPrimeSumTotal_eq_zero_of_legendreSym_eq_one d hp, sum_const_zero, mul_zero, add_zero]

/-- A uniform lower bound on the weights forces the positive parts in the gain to vanish
at primes at or above the second cutoff {lean}`X`. -/
theorem chainPrimeGain_eq_zero_of_le {X : ℝ} {p : ℕ} (hXp : X ≤ p)
    (hX : 0 < X) (ha : 0 ≤ a) (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) :
    chainPrimeGain d A m k S a κ next p = 0 := by
  have haW : a ≤ X * (a / X) := by
    rw [mul_comm X, div_mul_cancel₀ a hX.ne']
  have hzero (y : ℝ) (hy : y ≤ a) (σ : ι) :
      placeLocalPrimeSum d A κ next y σ p = 0 :=
    placeLocalPrimeSum_eq_zero_of_le d hXp (div_nonneg ha hX.le) (hy.trans haW) fun _ _ _ ↦ hκ _
  have hdir (σ : ι) : placeLocalPrimeSum d A κ next (κ σ) σ p = 0 :=
    hzero (κ σ) (hκ' σ) σ
  simp only [chainPrimeGain_def, localPrimeSumTotal_def, hzero a le_rfl, hdir,
    sum_const_zero, mul_zero, add_zero]

/-- With positive cutoff {lean}`X`, nonnegative order {lean}`a`, and weights between $`a / X` and
{lean}`a`, no gain occurs at a split prime or at a prime at or above {lean}`X`. -/
theorem chainPrimeGain_eq_zero_of_not_lt_and_legendreSym_ne_one {X : ℝ} {p : ℕ}
    (hp : ¬ ((p : ℝ) < X ∧ legendreSym d p ≠ 1))
    (hX : 0 < X) (ha : 0 ≤ a) (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) :
    chainPrimeGain d A m k S a κ next p = 0 := by
  simp only [not_and_or, not_lt, not_ne_iff] at hp
  rcases hp with hle | hsplit
  · exact chainPrimeGain_eq_zero_of_le d hle hX ha hκ hκ'
  · exact chainPrimeGain_eq_zero_of_legendreSym_eq_one d hsplit

/-- With $`0 < X`, $`0 \le a`, and weights between $`a / X` and {lean}`a`, the gain vanishes outside
{lean}`smallNonsplitPrimes d X`, for any prime-power truncation and partner map. -/
theorem chainPrimeGain_eq_zero_of_notMem_smallNonsplitPrimes {X : ℕ} {p : Nat.Primes}
    (hp : p ∉ smallNonsplitPrimes d X)
    (hX : 0 < X) (ha : 0 ≤ a) (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) :
    chainPrimeGain d A m k S a κ next p.val = 0 := by
  refine chainPrimeGain_eq_zero_of_not_lt_and_legendreSym_ne_one d ?_ (Nat.cast_pos.mpr hX)
    ha hκ hκ'
  exact fun h ↦ hp (mem_smallNonsplitPrimes.mpr ⟨Nat.cast_lt.mp h.1, h.2⟩)

/-- Twice the log-weighted sum of the gains restores the two {lean}`primeWeight d 1` sums.
Only primes up to {lean}`A`, the cutoff for their powers, are required. -/
theorem two_mul_sum_chainPrimeGain_mul_log :
    2 * (∑ p ∈ Nat.primesLE A, chainPrimeGain d A m k S a κ next p * Real.log p) =
      (m : ℝ) * ((∑ σ ∈ S, ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (a / n - κ (next n σ)) 0) +
        (k : ℝ) * ∑ σ, ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (κ σ / n - κ (next n σ)) 0) := by
  calc
    _ = (m : ℝ) * ∑ p ∈ Nat.primesLE A,
        ((∑ σ ∈ S, (2 * Real.log p) * placeLocalPrimeSum d A κ next a σ p) +
          (k : ℝ) * ∑ σ, (2 * Real.log p) * placeLocalPrimeSum d A κ next (κ σ) σ p) := by
      conv_lhs => rw [mul_sum]
      conv_rhs => rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [chainPrimeGain_def, localPrimeSumTotal_def, ← mul_sum]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum (a := (k : ℝ)), sum_comm (s := Nat.primesLE A),
        sum_primeWeight_mul_max_eq_sum_placeLocalPrimeSum]

/-- Only nonsplit primes strictly below {lean}`X` are needed to recover the {lean}`primeWeight d 1`
sums when all the weights lie between $`a / X` and {lean}`a`. -/
theorem two_mul_sum_smallNonsplit_chainPrimeGain_mul_log {X : ℝ} (hX : 0 < X) (ha : 0 ≤ a)
    (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) :
    2 * (∑ p ∈ (Nat.primesLE A).filter (fun p : ℕ ↦ (p : ℝ) < X ∧ legendreSym d p ≠ 1),
      chainPrimeGain d A m k S a κ next p * Real.log p) =
    (m : ℝ) * ((∑ σ ∈ S, ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (a / n - κ (next n σ)) 0) +
      (k : ℝ) * ∑ σ, ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (κ σ / n - κ (next n σ)) 0) := by
  classical
  rw [sum_filter_of_ne (fun p _ hp ↦ ?_), two_mul_sum_chainPrimeGain_mul_log]
  by_contra hnot
  exact hp (by
    rw [chainPrimeGain_eq_zero_of_not_lt_and_legendreSym_ne_one d hnot hX ha hκ hκ', zero_mul])

/-- For $`0 < X`, $`0 \le a` and $`a / X \le \kappa \sigma \le a`, the doubled log-weighted gain
over nonsplit primes below {lean}`X` cancels the weighted prime sums subtracted from the direction
jet costs and from the long-row term. The remaining exponent is the $`m \cdot k`-scaled sum of the
jet costs plus {lean}`m` times {lean}`expected` for each place in {lean}`S`. -/
theorem mul_sum_sub_sub_add_two_mul_sum_chainPrimeGain_eq {X : ℝ} (hX : 0 < X) (ha : 0 ≤ a)
    (hκ : ∀ σ, a / X ≤ κ σ) (hκ' : ∀ σ, κ σ ≤ a) (jet : ι → ℝ) (expected : ℝ) :
    (m : ℝ) * k * (∑ σ, (jet σ -
        ∑ n ∈ Icc 1 A, primeWeight d 1 n * max (κ σ / n - κ (next n σ)) 0)) -
      (m : ℝ) * (∑ σ ∈ S, ((∑ n ∈ Icc 1 A, primeWeight d 1 n * max (a / n - κ (next n σ)) 0) -
        expected)) +
      2 * (∑ p ∈ (Nat.primesLE A).filter (fun p : ℕ ↦ (p : ℝ) < X ∧ legendreSym d p ≠ 1),
        chainPrimeGain d A m k S a κ next p * Real.log p) =
    (m : ℝ) * S.card * expected + (m : ℝ) * k * ∑ σ, jet σ := by
  simp only [two_mul_sum_smallNonsplit_chainPrimeGain_mul_log d hX ha hκ hκ',
    sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

end TauCeti.OneSidedBound
