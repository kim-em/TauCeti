/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing of $`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))` at integral and half-integral
degree

When $`\tau - n` is a natural number $`q`, the factor $`A_t(-\theta)^{\tau-n}` of the integrand of
$`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))` is a polynomial of degree $`q` in
$`e^{-i\theta}`, while $`A_t(\theta)^{\tau+n}` has only nonnegative frequencies; hence the matrix
elements $`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))` vanish for every natural $`k > q`.
Symmetrically, they vanish for $`m = n - k` when $`\tau + n` is a natural number $`q < k`. At the
degree $`\mathcal{l} = N/2`, $`N \in \mathbb{N}`, with weights $`m, n \in \mathcal{l} + \mathbb{Z}`,
both apply when $`|n| \le \mathcal{l}`, and
$`\mathfrak{P}^{\mathcal{l}}_{mn}(\operatorname{cosh}(t)) = 0` whenever
$`|n| \le \mathcal{l} < |m|`.

## Main declarations

* {forward}`TauCeti.SU11.boostMatrixElement_add_natCast_eq_zero`:
  $`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) = 0` when $`\tau - n = q \in \mathbb{N}` and
  $`q < k`.
* {forward}`TauCeti.SU11.boostMatrixElement_sub_natCast_eq_zero`:
  $`\mathfrak{P}^{\tau}_{n-k,n}(\operatorname{cosh}(t)) = 0` when $`\tau + n = q \in \mathbb{N}` and
  $`q < k`.
* {forward}`TauCeti.SU11.boostMatrixElement_eq_zero_of_lt`: for $`\mathcal{l} = N/2` and
  $`m, n \in \mathcal{l} + \mathbb{Z}`,
  $`\mathfrak{P}^{\mathcal{l}}_{mn}(\operatorname{cosh}(t)) = 0` when $`|n| \le \mathcal{l} < |m|`.

## Implementation notes

The first vanishing is read off from the hypergeometric form
{name}`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`, whose prefactor
{forward_lean}`Ring.multichoose (-q) k` is zero for $`q < k`; the second follows from the first by
the sign reversal $`\mathfrak{P}^{\tau}_{-m,-n} = \mathfrak{P}^{\tau}_{mn}`
({name}`TauCeti.SU11.boostMatrixElement_neg_neg`).

The vanishing at half-integral degree is also formalized, under the same name, in B. Braams,
[bjbraams/lean-SFVK](https://github.com/bjbraams/lean-SFVK)
({url}`https://github.com/bjbraams/lean-SFVK`, file SFVK/SU11/MatrixElementSpecialFunctions.lean,
{forward (full := TauCeti.SU11.boostMatrixElement_eq_zero_of_lt)}`boostMatrixElement_eq_zero_of_lt`),
through a Laurent expansion of the matrix element; the reduction of the weights $`N/2 + a`,
$`N/2 + b` to natural shifts is adapted from there.

## References

* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.5.6 (1)–(4), pp. 320–321, and §6.5.3 (4), p. 314.
-/

public section

noncomputable section

open Complex

namespace TauCeti.SU11

/-- *Vanishing above a natural $`\tau - n`.* If $`\tau - n` is a natural number {lean}`q`, then
$`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) = 0` for every natural $`k > q` and every real
{lean}`t`. -/
theorem boostMatrixElement_add_natCast_eq_zero {τ : ℂ} {n : ℝ} {q k : ℕ}
    (hq : τ - n = q) (hk : q < k) (t : ℝ) :
    boostMatrixElement τ (n + k) n t = 0 := by
  have hmult : Ring.multichoose (-(τ - n)) k = 0 := by
    have h := Ring.map_multichoose (Int.castRingHom ℂ) (-(q : ℤ)) k
    rw [Ring.multichoose_neg_of_lt q k hk, map_zero] at h
    rw [hq, h, map_neg, map_natCast]
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric, hmult, zero_mul, zero_mul,
    mul_zero]

/-- *Vanishing below a natural $`\tau + n`.* If $`\tau + n` is a natural number {lean}`q`, then
$`\mathfrak{P}^{\tau}_{n-k,n}(\operatorname{cosh}(t)) = 0` for every natural $`k > q` and every real
{lean}`t`. -/
theorem boostMatrixElement_sub_natCast_eq_zero {τ : ℂ} {n : ℝ} {q k : ℕ}
    (hq : τ + n = q) (hk : q < k) (t : ℝ) :
    boostMatrixElement τ (n - k) n t = 0 := by
  have h := boostMatrixElement_neg_neg τ (-n) k t
  rw [Int.cast_natCast, neg_neg, neg_add, neg_neg, ← sub_eq_add_neg] at h
  rw [h]
  exact boostMatrixElement_add_natCast_eq_zero (q := q) (by push_cast; rw [sub_neg_eq_add, hq]) hk t

/-- *Vanishing at integral and half-integral degree.* For $`\mathcal{l} = N/2` with
$`N \in \mathbb{N}` and weights $`m = \mathcal{l} + a`, $`n = \mathcal{l} + b` with
$`a, b \in \mathbb{Z}`, $`\mathfrak{P}^{\mathcal{l}}_{mn}(\operatorname{cosh}(t)) = 0` whenever
$`|n| \le \mathcal{l} < |m|`. -/
theorem boostMatrixElement_eq_zero_of_lt (N : ℕ) (a b : ℤ) (t : ℝ)
    (hn : |(N / 2 + b : ℝ)| ≤ N / 2) (hm : (N / 2 : ℝ) < |(N / 2 + a : ℝ)|) :
    boostMatrixElement ((N : ℂ) / 2) (N / 2 + a) (N / 2 + b) t = 0 := by
  have hb : -(N : ℤ) ≤ b ∧ b ≤ 0 := by
    rw [abs_le] at hn
    exact ⟨by exact_mod_cast (by linarith : -(N : ℝ) ≤ b),
      by exact_mod_cast (by linarith : (b : ℝ) ≤ 0)⟩
  -- Write `n = ℓ + b` with `b = -q` and `N = p + q` for natural `p`, `q`.
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, b = -q := ⟨(-b).toNat, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, N = p + q := ⟨N - q, by omega⟩
  rcases lt_abs.mp hm with ha | ha
  · -- `m > ℓ`: then `m = n + k` with `k > q = τ - n`.
    have ha' : 0 < a := by exact_mod_cast (by push_cast at ha; linarith : (0 : ℝ) < a)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -q + k := ⟨(a + q).toNat, by omega⟩
    have hm' : ((p + q : ℕ) / 2 + (-q + k : ℤ) : ℝ) = (p + q : ℕ) / 2 + (-q : ℤ) + k := by
      push_cast
      ring
    rw [hm']
    exact boostMatrixElement_add_natCast_eq_zero (q := q) (by push_cast; ring) (by omega) t
  · -- `m < -ℓ`: then `m = n - k` with `k > p = τ + n`.
    have ha' : a < -(p + q : ℕ) := by exact_mod_cast (by linarith : (a : ℝ) < -(p + q : ℕ))
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -q - k := ⟨(-q - a).toNat, by omega⟩
    have hm' : ((p + q : ℕ) / 2 + (-q - k : ℤ) : ℝ) = (p + q : ℕ) / 2 + (-q : ℤ) - k := by
      push_cast
      ring
    rw [hm']
    exact boostMatrixElement_sub_natCast_eq_zero (q := p) (by push_cast; ring) (by omega) t

end TauCeti.SU11
