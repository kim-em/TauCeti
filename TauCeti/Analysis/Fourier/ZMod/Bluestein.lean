/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Bluestein's chirp reduction of the discrete Fourier transform

The chirp of length $`N` is $`\chi(t) = \exp(-\pi(i, t^2) / N)` for $`t \in \mathbb{Z}`, a square
root of $`t \mapsto w^{t^2}` with $`w = \exp(-2\pi i / N)` the kernel of {name}`ZMod.dft`. From
$`2 j k = j^2 + k^2 - (k - j)^2` the kernel factors as
$`w^{jk} = \chi(k) \chi(j) \operatorname{conj}(\chi(k - j))`, so the transform
$`\hat{a}_k = \sum_j a_j w^{jk}` is the chirp times the sum
$`\sum_j a_j \chi(j) \operatorname{conj}(\chi(k - j))`, a convolution of the chirp-modulated data
with the conjugate chirp.

That convolution is not cyclic of length $`N`: the chirp is $`2N`-periodic, not $`N`-periodic, when
$`N` is odd. Bluestein's algorithm embeds it in a cyclic convolution of any length $`M` with
$`2N \le M + 2`: the data $`a_t \chi(t)` is padded by zeros from $`N` to $`M`, and the conjugate
chirp is laid out at the indices $`t < N` and wrapped around to the indices $`t > M - N`. Since $`M`
is free, it can be chosen a power of two, so that the transform of an arbitrary length is computed
by radix-2 transforms of length $`M`.

## Main definitions

* {forward_lean}`TauCeti.chirp N t`: the chirp $`\exp(-\pi(i, t^2) / N)`.

## Main results

* {forward}`TauCeti.chirp_mul_chirp_mul_starRingEnd_chirp_sub`: the factorization
  $`\chi(k) \chi(j) \operatorname{conj}(\chi(k - j)) = w^{jk}` of the kernel of the transform.
* {forward}`TauCeti.dft_eq_chirp_mul_sum`: *the chirp identity*
  $`\hat{a}_k = \chi(k) \sum_j a_j \chi(j) \operatorname{conj}(\chi(k - j))`.
* {forward}`TauCeti.dft_eq_chirp_mul_addRingConvolution`: *Bluestein's reduction*, the values of the
  transform at $`k < N` as the chirp times a cyclic convolution of length $`M \ge 2N - 2`.

## References

* G. Plonka, D. Potts, G. Steidl, M. Tasche, _Numerical Fourier Analysis_, Birkhäuser, 2018,
  §5.3.4, (5.44)–(5.45) and Algorithm 5.21.
* L. I. Bluestein, *A linear filtering approach to the computation of discrete Fourier
  transform*, IEEE Transactions on Audio and Electroacoustics 18 (1970), 451–455.
-/

public section

noncomputable section

open Complex Finset Real
open scoped DiscreteConvolution ComplexConjugate

namespace TauCeti

/-- The chirp $`t \mapsto \exp(-\pi i t^2 / N)` of length {lean}`N`, a square root of
$`t \mapsto w^{t^2}` with $`w = \exp(-2\pi i / N)` the kernel of {name}`ZMod.dft`
({forward}`TauCeti.chirp_sq`). -/
def chirp (N : ℕ) (t : ℤ) : ℂ :=
  cexp (-(π * I * (t : ℂ) ^ 2 / N))

theorem chirp_def (N : ℕ) (t : ℤ) : chirp N t = cexp (-(π * I * (t : ℂ) ^ 2 / N)) := by
  rw [chirp]

@[simp]
theorem chirp_zero (N : ℕ) : chirp N 0 = 1 := by
  simp [chirp]

@[simp]
theorem chirp_neg (N : ℕ) (t : ℤ) : chirp N (-t) = chirp N t := by
  simp [chirp]

@[simp]
theorem norm_chirp (N : ℕ) (t : ℤ) : ‖chirp N t‖ = 1 := by
  rw [chirp, norm_exp]
  simp [div_eq_mul_inv, ← ofReal_intCast, ← ofReal_natCast, ← ofReal_pow, ← ofReal_inv]

/-- The conjugate of the chirp is its inverse. -/
theorem starRingEnd_chirp (N : ℕ) (t : ℤ) : conj (chirp N t) = (chirp N t)⁻¹ := by
  rw [chirp, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_neg, map_div₀, map_mul, map_pow, conj_ofReal, conj_I, map_intCast, map_natCast]
  ring

/-- The chirp is a square root of $`t \mapsto w^{t^2}`, where $`w^m = \operatorname{stdAddChar}(-m)`
(with {name}`ZMod.stdAddChar`) is the kernel of {name}`ZMod.dft`. -/
theorem chirp_sq (N : ℕ) [NeZero N] (t : ℤ) :
    chirp N t ^ 2 = ZMod.stdAddChar (-((t ^ 2 : ℤ) : ZMod N)) := by
  rw [← Int.cast_neg, ZMod.stdAddChar_coe, chirp, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- *The chirp factorization of the Fourier kernel*:
$`\chi(k) \chi(j) \operatorname{conj}(\chi(k - j)) = w^{jk}`, where
$`w^m = \operatorname{stdAddChar}(-m)` (with {name}`ZMod.stdAddChar`), from
$`2 j k = j^2 + k^2 - (k - j)^2`. -/
theorem chirp_mul_chirp_mul_starRingEnd_chirp_sub (N : ℕ) [NeZero N] (j k : ℤ) :
    chirp N k * chirp N j * conj (chirp N (k - j)) =
      ZMod.stdAddChar (-((j * k : ℤ) : ZMod N)) := by
  rw [← Int.cast_neg, ZMod.stdAddChar_coe, starRingEnd_chirp, chirp, chirp, chirp,
    ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- *The chirp identity* $`\hat{a}_k = \chi(k) \sum_j a_j \chi(j) \operatorname{conj}(\chi(k - j))`,
with the indices read through their representatives in $`[0, N)`. -/
theorem dft_eq_chirp_mul_sum {N : ℕ} [NeZero N] (a : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft a k = chirp N k.val *
      ∑ j : ZMod N, a j * chirp N j.val * conj (chirp N ((k.val : ℤ) - j.val)) := by
  rw [ZMod.dft_apply, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hjk : -(j * k) = -((j.val * k.val : ℤ) : ZMod N) := by
    push_cast
    simp
  rw [smul_eq_mul, hjk, ← chirp_mul_chirp_mul_starRingEnd_chirp_sub]
  ring

/-- The wrapped conjugate chirp of Bluestein's reduction, read at the residue modulo {lean}`M` of an
index difference $`-N < s < N`, is $`\operatorname{conj}(\chi(s))`. For $`s < 0` the residue is
$`M + s`, which lies in the wrapped range $`t > M - N`, or at $`M + s = N - 1 = -s` when
$`M = 2N - 2`. -/
private theorem bluesteinKernel_intCast {N M : ℕ} [NeZero M] (hM : 2 * N ≤ M + 2) (hNM : N ≤ M)
    (s : ℤ) (hs₁ : -(N : ℤ) < s) (hs₂ : s < N) :
    (if (s : ZMod M).val < N then conj (chirp N (s : ZMod M).val)
      else if M < N + (s : ZMod M).val then conj (chirp N (M - (s : ZMod M).val : ℕ)) else 0) =
      conj (chirp N s) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · have hv : (n : ZMod M).val = n := ZMod.val_natCast_of_lt (by omega)
    simp only [Int.cast_natCast, hv, show n < N by omega, ↓reduceIte]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show 0 < N by omega]
  have hv : ((-(n : ℤ) : ℤ) : ZMod M).val = M - n := by
    have hn0 : (n : ZMod M) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ by have := Nat.le_of_dvd hn hd; omega
    rw [Int.cast_neg, Int.cast_natCast, ZMod.neg_val]
    simp only [hn0, ↓reduceIte]
    rw [ZMod.val_natCast_of_lt (by omega)]
  simp only [hv, chirp_neg]
  split_ifs with h₁ h₂
  · rw [show M - n = n by omega]
  · rw [show M - (M - n) = n by omega]
  · omega

/-- *Bluestein's reduction.* For {lean}`M` with $`2N \le M + 2` and $`k < N`, the transform
{forward_lean}`âₖ` is $`\chi(k)` times the value at {lean}`k` of the cyclic convolution of length
{lean}`M` of
* $`b`, the data $`a_t \chi(t)` for $`t < N`, padded by zeros, and
* $`h`, the conjugate chirp $`\operatorname{conj}(\chi(t))` for $`t < N` and
  $`\operatorname{conj}(\chi(M - t))` for $`t > M - N`, and zero in between.

For $`j, k < N` the index $`k - j` modulo {lean}`M` falls into one of the two ranges of $`h`, where
$`h` is $`\operatorname{conj}(\chi(k - j))` since the chirp is even; the two ranges meet only at
$`t = N - 1` when $`M = 2N - 2`, where both values agree. -/
theorem dft_eq_chirp_mul_addRingConvolution {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 * N ≤ M + 2)
    (a : ZMod N → ℂ) (k : ℕ) (hk : k < N) :
    let b : ZMod M → ℂ := fun t ↦ if t.val < N then a (t.val : ZMod N) * chirp N t.val else 0
    let h : ZMod M → ℂ := fun t ↦
      if t.val < N then conj (chirp N t.val)
      else if M < N + t.val then conj (chirp N (M - t.val : ℕ)) else 0
    ZMod.dft a (k : ZMod N) = chirp N k * (b ⋆ᵣ₊ h) (k : ZMod M) := by
  intro b h
  have hNM : N ≤ M := by have := NeZero.ne N; have := NeZero.ne M; omega
  have hlhs : ZMod.dft a (k : ZMod N) =
      chirp N k * ∑ t ∈ range N, a t * chirp N t * conj (chirp N ((k : ℤ) - t)) := by
    rw [dft_eq_chirp_mul_sum, ZMod.val_natCast_of_lt hk,
      ← ZMod.sum_val_eq_sum_range fun t ↦ a t * chirp N t * conj (chirp N ((k : ℤ) - t))]
    simp only [ZMod.natCast_zmod_val]
  rw [hlhs, DiscreteConvolution.addRingConvolution_eq_tsum_neg_add, tsum_fintype]
  congr 1
  calc ∑ t ∈ range N, a t * chirp N t * conj (chirp N ((k : ℤ) - t))
      = ∑ t ∈ range M,
          if t < N then a t * chirp N t * conj (chirp N ((k : ℤ) - t)) else 0 := by
        rw [← sum_filter]
        congr 1
        ext t
        simp only [mem_range, mem_filter]
        omega
    _ = ∑ y : ZMod M, b y * h (-y + k) := by
        rw [← ZMod.sum_val_eq_sum_range]
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y.val < N
        · have hdiff : -y + (k : ZMod M) = (((k : ℤ) - y.val : ℤ) : ZMod M) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            ring
          simp only [b, h, hy, ↓reduceIte]
          rw [hdiff, bluesteinKernel_intCast hM hNM ((k : ℤ) - y.val) (by omega) (by omega)]
        · simp only [b, hy, ↓reduceIte, zero_mul]

end TauCeti
