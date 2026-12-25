/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum

set_option doc.verso true

/-!
# Jet costs after capped prime sums

When the caps limit the prime sum at jet order $`j` to a cutoff $`X \ge 1`, the logarithmic
scale pays for the prime-sum rate $`4 \log X` and leaves at least $`j \log b`. For example,
if $`0 < x \le X` and $`j \le a`, the two cutoff weights $`a / x` and $`a / X` both suffice.
The upper bound uses the factorial estimate for $`j \le b^2` and $`c \le 23 \log b`.

The estimates follow the source's prime-sum upper bound and the source's interval bound on the jet
size minus the prime sum in [grh/src/New/Reduction/PrimeSums.lean][PrimeSums] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision [72fead1][grhlean-72fead1].

[PrimeSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- For cutoff $`X \ge 1` and caps at least $`j / X` at the shifted places in the sum,
the remaining cost is at least $`j \log b` if $`\log b + 4 \log X \le c`. It is at most
$`25 j \log b` if $`j \le b^2` and $`c \le 23 \log b`. -/
theorem jetSize_sub_placePrimeSum_mem_Icc (P : Parameters) {s N : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {X b c : ℝ} {j : ℕ} (τ : (ZMod (P.q₁ s))ˣ)
    (hX : 1 ≤ X) (hcap : ∀ n ∈ Finset.Icc 1 N, (j : ℝ) ≤ X * κ (P.placeOfInt s (-(n : ℤ)) * τ))
    (hj : (j : ℝ) ≤ b ^ 2) (hc₁ : log b + 4 * log X ≤ c) (hc₂ : c ≤ 23 * log b) :
    jetSize c j - P.placePrimeSum s N κ j τ ∈ Icc (j * log b) (25 * j * log b) := by
  obtain ⟨h₀, h₁⟩ := P.placePrimeSum_mem_Icc τ (Nat.cast_nonneg j) hX le_rfl hcap
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [hc₁]) (Nat.cast_nonneg j)).trans
      (mul_sub_le_jetSize_sub h₁),
    (sub_le_self _ h₀).trans (jetSize_le_twentyFive_mul_log hj hc₂)⟩

end TauCeti.OneSidedBound.Parameters
