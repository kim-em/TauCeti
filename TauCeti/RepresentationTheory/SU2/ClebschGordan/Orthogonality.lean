/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Ladder
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import TauCeti.RepresentationTheory.SU2.ClebschGordan.SpecialValues

set_option doc.verso true

/-!
# Orthogonality of the Clebsch–Gordan coefficients

The Clebsch–Gordan coefficients $`(j_1 m_1 j_2 m_2 | j_1 j_2 j m)`
({name}`TauCeti.SU2.clebschGordan`) are the entries of the real change of basis between the
product basis $`e_{m_1} \otimes e_{m_2}` of the tensor product of the representations of spins
$`j_1` and $`j_2` of $`\mathrm{SU}(2)` and its coupled basis $`w_{jm}`.
Both bases are orthonormal, so this matrix is orthogonal. This file proves the two resulting
orthogonality relations for the coefficients given by Racah's formula, in the conventions of
Edmonds \[Edmonds\]:

* {forward}`TauCeti.SU2.sum_clebschGordan_mul_clebschGordan`: orthogonality in the coupled indices
  \[Edmonds, (3.5.4)\],
  $`\sum_{m_1 m_2} (j_1 m_1 j_2 m_2 | j m) (j_1 m_1 j_2 m_2 | j' m') = \delta_{j j'} \delta_{m m'}`
  for an admissible triple $`(j_1, j_2, j)`; it says that the coupled vectors are orthonormal.
* {forward}`TauCeti.SU2.sum_clebschGordan_mul_clebschGordan_right`: orthogonality in the product
  indices \[Edmonds, (3.5.3)\],
  $`\sum_{j m} (j_1 m_1 j_2 m_2 | j m) (j_1 m_1' j_2 m_2' | j m) = \delta_{m_1 m_1'} \delta_{m_2 m_2'}`.
* {forward}`TauCeti.SU2.sum_clebschGordan_mul_raising`: the raising operator is adjoint to the
  lowering operator, which maps the coefficients $`c_{j, m+1}` to
  $`\sqrt{(j + m + 1)(j - m)} c_{jm}`, against any vector $`F`.
* {forward}`TauCeti.SU2.sum_mul_clebschGordan_mul_eq_of_raising`: a vector of weight $`j` killed
  by raising is determined by its component along the top coefficients $`(j_1 m_1 j_2 m_2 | j j)`,
  read at $`m_1 = j_1`.

Spins and magnetic quantum numbers are encoded by natural numbers as in
{module}`TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic`: $`j = d / 2` and $`m = i - d / 2`.

## Implementation notes

The orthogonality in the coupled indices is proved from the recursions of
{module}`TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion`, without the representation
theory of $`\mathrm{SU}(2)`. Read the coefficients of spin $`j` and weight $`m` as a vector
$`c_{jm}` indexed by $`(m_1, m_2)`. The lowering recursion says that the lowering operator $`J_-`
of the tensor product maps $`c_{j, m+1}` to $`\sqrt{(j + m + 1)(j - m)} c_{jm}`, and the raising
recursion, together with its boundary cases at the lowest weights $`m_1 = -j_1` and
$`m_2 = -j_2`, says that the transpose of $`J_-`, the raising operator, maps $`c_{jm}` back to
$`\sqrt{(j + m + 1)(j - m)} c_{j, m+1}`. Comparing $`\langle c_{jm}, J_- c_{j', m'+1} \rangle`
with $`\langle J_+ c_{jm}, c_{j', m'+1} \rangle` shows that the inner products of equal weight
$`m = m'` are multiplied by the different eigenvalues $`j (j + 1) - m (m + 1)` and
$`j' (j' + 1) - m (m + 1)` of $`J_- J_+`, so they vanish for $`j \ne j'`, and that the norm of
$`c_{jm}` does not depend on $`m`. At the top weight $`m = j` a single term contributes to Racah's
sum \[Edmonds, (3.6.5)\], and the squared norm is $`1` by the upper-index Vandermonde convolution
{name}`Nat.sum_antidiagonal_choose_add_mul_choose_add`.

The orthogonality in the product indices follows because the matrix of coefficients is square,
by the dimension count {name}`TauCeti.SU2.sum_isTriad_succ`, so its orthonormal rows make
orthonormal columns.

## References

* \[Edmonds\] A. R. Edmonds, _Angular Momentum in Quantum Mechanics_, Princeton University Press,
  1957, §§3.5–3.6. Equation numbers and pages refer to the 1957 printing.
* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §8.1.2, (10)–(11).

The statements of the two orthogonality relations follow the prior formalization lean-SFVK of
B. J. Braams ({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0), commit
[2a512fe][SFVK-commit], file [SFVK/ClebschGordan/Coefficients.lean][SFVK-file], where they are
stated without proof.

[SFVK-commit]: https://github.com/bjbraams/lean-SFVK/commit/2a512fe0a4ca428354d567c630a2df45d4d2f742
[SFVK-file]: https://github.com/bjbraams/lean-SFVK/blob/2a512fe0a4ca428354d567c630a2df45d4d2f742/SFVK/ClebschGordan/Coefficients.lean
-/

public section

namespace TauCeti.SU2

open Finset

/-! # The ladder operators on the coefficients -/

/-- *Raising is adjoint to lowering*: against any vector {lean}`F` on the box
$`[0, x] \times [0, y]`, the coefficients of weight $`m` paired with $`J_+ F` are the lowered
coefficients $`\sqrt{(j + m)(j - m + 1)}` times those of weight $`m - 1`, paired with {lean}`F`; at
$`m = -j` both sides are $`0`. -/
theorem sum_clebschGordan_mul_raising (x y g l : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ q ∈ range (x + 1), ∑ r ∈ range (y + 1), clebschGordan x y g q r l *
        (Real.sqrt ((q * (x + 1 - q) : ℕ) : ℝ) * F (q - 1) r +
          Real.sqrt ((r * (y + 1 - r) : ℕ) : ℝ) * F q (r - 1)) =
      Real.sqrt ((l * (g + 1 - l) : ℕ) : ℝ) *
        ∑ q ∈ range (x + 1), ∑ r ∈ range (y + 1), clebschGordan x y g q r (l - 1) * F q r := by
  have h₁ : ∑ q ∈ range (x + 1), ∑ r ∈ range (y + 1), clebschGordan x y g q r l *
      (Real.sqrt ((q * (x + 1 - q) : ℕ) : ℝ) * F (q - 1) r) =
        ∑ q ∈ range (x + 1), ∑ r ∈ range (y + 1), F q r *
          (Real.sqrt (((q + 1) * (x - q) : ℕ) : ℝ) * clebschGordan x y g (q + 1) r l) := by
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_mul_sqrt_mul_succ x (fun q ↦ F q r) (fun q ↦ clebschGordan x y g q r l)]
    exact sum_congr rfl fun q _ ↦ by ring
  have h₂ : ∑ q ∈ range (x + 1), ∑ r ∈ range (y + 1), clebschGordan x y g q r l *
      (Real.sqrt ((r * (y + 1 - r) : ℕ) : ℝ) * F q (r - 1)) =
        ∑ q ∈ range (x + 1), ∑ r ∈ range (y + 1), F q r *
          (Real.sqrt (((r + 1) * (y - r) : ℕ) : ℝ) * clebschGordan x y g q (r + 1) l) := by
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sum_mul_sqrt_mul_succ y (fun r ↦ F q r) (fun r ↦ clebschGordan x y g q r l)]
    exact sum_congr rfl fun r _ ↦ by ring
  simp only [mul_add, sum_add_distrib]
  rw [h₁, h₂, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← mul_add, ← clebschGordan_lowering_truncated]
  ring

/-- The ladder step: $`\sqrt{(j' + m' + 1)(j' - m')} \langle c_{jm}, c_{j'm'} \rangle` equals
$`\sqrt{(j + m + 1)(j - m)} \langle c_{j,m+1}, c_{j',m'+1} \rangle`, for all indices. -/
private theorem sqrt_mul_sum_clebschGordan_mul (d₁ d₂ d d' i i' : ℕ) :
    Real.sqrt (((i' + 1) * (d' - i') : ℕ) : ℝ) *
        ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
          clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' =
      Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) *
        ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
          clebschGordan d₁ d₂ d i₁ i₂ (i + 1) * clebschGordan d₁ d₂ d' i₁ i₂ (i' + 1) := by
  have h := sum_clebschGordan_mul_raising d₁ d₂ d' (i' + 1) fun q r ↦ clebschGordan d₁ d₂ d q r i
  simp only [← clebschGordan_raising_truncated, Nat.add_sub_cancel, Nat.add_sub_add_right] at h
  simp only [mul_comm (clebschGordan d₁ d₂ d _ _ _), ← h, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The ladder step applied in both orders: the inner product $`\langle c_{jm}, c_{j'm'} \rangle` is
annihilated by the difference of the eigenvalues $`(j' + m' + 1)(j' - m')` and $`(j + m + 1)(j - m)`
of $`J_- J_+`. -/
private theorem sub_mul_sum_clebschGordan_mul (d₁ d₂ d d' i i' : ℕ) :
    ((((i' + 1) * (d' - i') : ℕ) : ℝ) - (((i + 1) * (d - i) : ℕ) : ℝ)) *
        ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
          clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' = 0 := by
  have h₁ := sqrt_mul_sum_clebschGordan_mul d₁ d₂ d d' i i'
  have h₂ := sqrt_mul_sum_clebschGordan_mul d₁ d₂ d' d i' i
  simp only [mul_comm (clebschGordan d₁ d₂ d' _ _ _)] at h₂
  have hA := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((i + 1) * (d - i)))
  have hA' := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((i' + 1) * (d' - i')))
  linear_combination Real.sqrt (((i' + 1) * (d' - i') : ℕ) : ℝ) * h₁ -
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * h₂ -
    (∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i') * hA' +
    (∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i') * hA

/-! # Orthogonality in the coupled indices -/

/-- Coefficients of different weights $`m = i - d / 2` and $`m' = i' - d' / 2` are orthogonal. -/
private theorem sum_clebschGordan_mul_clebschGordan_of_ne {d₁ d₂ d d' i i' : ℕ}
    (hm : 2 * i + d' ≠ 2 * i' + d) :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' = 0 :=
  sum_eq_zero fun i₁ _ ↦ sum_eq_zero fun i₂ _ ↦ by
    by_cases hm₁ : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
    · rw [clebschGordan_eq_zero_of_ne (i := i') (by omega), mul_zero]
    · rw [clebschGordan_eq_zero_of_ne hm₁, zero_mul]

/-- Coefficients of different spins $`j \ne j'` are orthogonal. -/
private theorem sum_clebschGordan_mul_clebschGordan_of_ne_left {d₁ d₂ d d' i i' : ℕ}
    (hd : d ≠ d') :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' = 0 := by
  by_cases hr : i ≤ d ∧ i' ≤ d'
  swap
  · -- Out of range every term vanishes.
    rcases not_and_or.1 hr with h | h <;> simp [clebschGordan_eq_zero_of_lt (not_le.1 h)]
  obtain ⟨hi, hi'⟩ := hr
  by_cases hm : 2 * i + d' = 2 * i' + d
  · -- At equal weights the two eigenvalues `j (j + 1) - m (m + 1)` differ.
    refine (mul_eq_zero.1 (sub_mul_sum_clebschGordan_mul d₁ d₂ d d' i i')).resolve_left
      (sub_ne_zero.2 fun heq ↦ hd ?_)
    exact (eq_and_eq_of_succ_mul_sub_eq hi hi' hm (Nat.cast_inj.1 heq).symm).1
  · exact sum_clebschGordan_mul_clebschGordan_of_ne hm

/-- At the top weight, the coefficients of the admissible triple $`(a + L, b + L, a + b)` have
squared norm $`1`. -/
private theorem sum_mul_self_clebschGordan_top (a b L : ℕ) :
    ∑ i₁ ∈ range (a + L + 1), ∑ i₂ ∈ range (b + L + 1),
      clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b) *
        clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b) = 1 := by
  -- The nonzero coefficients sit at `(a + i, b + j)` with `i + j = L`.
  calc _ = ∑ ij ∈ antidiagonal L,
        clebschGordan (a + L) (b + L) (a + b) (a + ij.1) (b + ij.2) (a + b) *
          clebschGordan (a + L) (b + L) (a + b) (a + ij.1) (b + ij.2) (a + b) := by
        rw [← sum_product' (range (a + L + 1)) (range (b + L + 1)) fun i₁ i₂ ↦
          clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b) *
            clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b)]
        refine (sum_of_injOn (fun ij : ℕ × ℕ ↦ (a + ij.1, b + ij.2)) ?_ ?_ ?_
          fun _ _ ↦ rfl).symm
        · intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          exact Prod.ext (by omega) (by omega)
        · intro x hx
          simp only [mem_coe, mem_antidiagonal] at hx
          simp only [mem_coe, mem_product, mem_range]
          omega
        · intro x hx hnot
          rw [mem_product, mem_range, mem_range] at hx
          rw [clebschGordan_eq_zero_of_ne fun hm ↦ hnot ⟨(x.1 - a, x.2 - b), ?_, ?_⟩, zero_mul]
          · rw [mem_coe, mem_antidiagonal]; omega
          · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    _ = ((a + b + 1).factorial * L.factorial / (a + b + 1 + L).factorial : ℝ) *
          ((a + b + 1 + L).choose (a + b + 1) : ℕ) := by
        rw [sum_congr rfl fun ij hij ↦ mul_self_clebschGordan_top (mem_antidiagonal.1 hij),
          ← mul_sum, ← Nat.cast_sum,
          Nat.sum_antidiagonal_choose_add_mul_choose_add, add_right_comm a b 1]
    _ = 1 := by
        rw [Nat.cast_add_choose]
        field_simp

/-- The squared norm of the coefficients of spin $`j` and weight $`m` does not depend on $`m`: it is
the squared norm at the top weight $`m = j`. -/
private theorem sum_mul_self_clebschGordan_eq_top {d₁ d₂ d : ℕ} (k : ℕ) {i : ℕ}
    (hk : i + k = d) :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d i₁ i₂ i =
      ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ d * clebschGordan d₁ d₂ d i₁ i₂ d := by
  induction k generalizing i with
  | zero => rw [← hk, add_zero]
  | succ k ih =>
    rw [← ih (i := i + 1) (by omega)]
    exact mul_left_cancel₀ (sqrt_succ_mul_sub_pos (p := i) (n := d) (by omega)).ne'
      (sqrt_mul_sum_clebschGordan_mul d₁ d₂ d d i i)

/-- *Orthogonality in the coupled indices* \[Edmonds, (3.5.4)\]: for an admissible triple
$`(j_1, j_2, j)` and $`|m| \le j`,
$`\sum_{m_1 m_2} (j_1 m_1 j_2 m_2 | j_1 j_2 j m) (j_1 m_1 j_2 m_2 | j_1 j_2 j' m') = \delta_{j j'} \delta_{m m'}`.
-/
theorem sum_clebschGordan_mul_clebschGordan {d₁ d₂ d d' i i' : ℕ} (h : IsTriad d₁ d₂ d)
    (hi : i ≤ d) :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' =
      if d = d' ∧ i = i' then 1 else 0 := by
  split_ifs with hdi
  · obtain ⟨rfl, rfl⟩ := hdi
    rw [sum_mul_self_clebschGordan_eq_top (d - i) (Nat.add_sub_cancel' hi)]
    obtain ⟨hle, h₁, h₂, r, hr⟩ := isTriad_iff.1 h
    obtain ⟨L, a, b, rfl, rfl, rfl⟩ : ∃ L a b, d₁ = a + L ∧ d₂ = b + L ∧ d = a + b :=
      ⟨(d₁ + d₂ - d) / 2, d₁ - (d₁ + d₂ - d) / 2, d₂ - (d₁ + d₂ - d) / 2, by omega, by omega,
        by omega⟩
    exact sum_mul_self_clebschGordan_top a b L
  · by_cases hi' : i' ≤ d'
    · by_cases hd : d = d'
      · exact sum_clebschGordan_mul_clebschGordan_of_ne fun hm ↦ hdi ⟨hd, by omega⟩
      · exact sum_clebschGordan_mul_clebschGordan_of_ne_left hd
    · exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
        rw [clebschGordan_eq_zero_of_lt (not_le.1 hi'), mul_zero]

/-! # Highest-weight vectors -/

/-- *A highest-weight vector at the top of the first spin*: let {lean}`Y` on the box
$`[0, d_1] \times [0, d_2]` be killed by raising,
$`\sqrt{p (d_1 + 1 - p)} Y(p - 1, l) + \sqrt{l (d_2 + 1 - l)} Y(p, l - 1) = 0`, and vanish unless
$`m_2 \le j_2` and $`m_1 + m_2 = j`. Its component along the top coefficients
$`(j_1 m_1 j_2 m_2 | j j)`, times the coefficient at $`m_1 = j_1`, is {lean}`Y` at $`m_1 = j_1`.
With an inadmissible triple $`(j_1, j_2, j)` both sides are $`0`. -/
theorem sum_mul_clebschGordan_mul_eq_of_raising {d₁ d₂ d : ℕ} {Y : ℕ → ℕ → ℝ}
    (hY : ∀ p l, Real.sqrt ((p * (d₁ + 1 - p) : ℕ) : ℝ) * Y (p - 1) l +
      Real.sqrt ((l * (d₂ + 1 - l) : ℕ) : ℝ) * Y p (l - 1) = 0)
    (hw : ∀ p l, Y p l ≠ 0 → l ≤ d₂ ∧ 2 * d + d₁ + d₂ = 2 * p + 2 * l + d) :
    (∑ p ∈ range (d₁ + 1), ∑ l ∈ range (d₂ + 1), Y p l * clebschGordan d₁ d₂ d p l d) *
      clebschGordan d₁ d₂ d d₁ ((d + d₂ - d₁) / 2) d = Y d₁ ((d + d₂ - d₁) / 2) := by
  have hY' : ∀ p l, Real.sqrt (((p + 1) * (d₁ - p) : ℕ) : ℝ) * Y p (l + 1) +
      Real.sqrt (((l + 1) * (d₂ - l) : ℕ) : ℝ) * Y (p + 1) l = 0 := fun p l ↦ by
    simpa only [Nat.add_sub_cancel, Nat.add_sub_add_right] using hY (p + 1) (l + 1)
  by_cases h : IsTriad d₁ d₂ d
  · have := isTriad_iff_mod_two.1 h
    refine sum_mul_mul_eq_of_ladder hY' (clebschGordan_raising_top d₁ d₂ d) (fun p l _ hc ↦ ?_)
      (by rw [sum_clebschGordan_mul_clebschGordan h le_rfl]; simp)
    have := weight_eq_of_clebschGordan_ne_zero hc
    omega
  rw [clebschGordan_eq_zero_of_not_isTriad h, mul_zero, eq_comm]
  rw [isTriad_iff_mod_two] at h
  by_cases hm : d₁ + d < d₂ ∧ (d₁ + d₂ + d) % 2 = 0
  · -- Raising kills `Y` at the bottom of the first spin, and the zero propagates to its top.
    have h₀ := hY 0 ((d + d₂ + d₁) / 2 + 1)
    simp only [zero_mul, Nat.cast_zero, Real.sqrt_zero, zero_add, Nat.add_sub_cancel,
      Nat.add_sub_add_right] at h₀
    have := eq_zero_of_ladder hY'
      ((mul_eq_zero.1 h₀).resolve_left (sqrt_succ_mul_sub_pos (by omega)).ne') (by omega)
      (by omega) d₁ le_rfl
    rwa [show (d + d₂ + d₁) / 2 - d₁ = (d + d₂ - d₁) / 2 by omega] at this
  -- Otherwise the top of the first spin is off the support of `Y`.
  by_contra hne
  have := hw _ _ hne
  omega

/-! # Orthogonality in the product indices -/

/-- *Orthogonality in the product indices* \[Edmonds, (3.5.3)\]: for $`|m_1| \le j_1`
and $`|m_2| \le j_2`,
$`\sum_{j m} (j_1 m_1 j_2 m_2 | j_1 j_2 j m) (j_1 m_1' j_2 m_2' | j_1 j_2 j m) = \delta_{m_1 m_1'} \delta_{m_2 m_2'}`,
the sum over all $`j \le j_1 + j_2` and $`|m| \le j`. -/
theorem sum_clebschGordan_mul_clebschGordan_right {d₁ d₂ i₁ i₂ i₁' i₂' : ℕ} (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) :
    ∑ d ∈ range (d₁ + d₂ + 1), ∑ i ∈ range (d + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d i₁' i₂' i =
      if i₁ = i₁' ∧ i₂ = i₂' then 1 else 0 := by
  by_cases h' : i₁' ≤ d₁ ∧ i₂' ≤ d₂
  swap
  · -- Out of range, both sides vanish.
    rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun d _ ↦ sum_eq_zero fun i _ ↦ ?_
    rcases not_and_or.1 h' with h' | h'
    · rw [clebschGordan_eq_zero_of_lt_left (not_le.1 h'), mul_zero]
    · rw [clebschGordan_eq_zero_of_lt_right (not_le.1 h'), mul_zero]
  -- The matrix with rows the admissible `(j, m)` and columns the `(m₁, m₂)` is square, and its
  -- rows are orthonormal, so its columns are orthonormal.
  let S : Finset (Σ _ : ℕ, ℕ) :=
    ((range (d₁ + d₂ + 1)).filter (IsTriad d₁ d₂)).sigma fun d ↦ range (d + 1)
  let B : Finset (ℕ × ℕ) := range (d₁ + 1) ×ˢ range (d₂ + 1)
  let M : Matrix S B ℝ := Matrix.of fun x y ↦
    clebschGordan d₁ d₂ x.val.fst y.val.1 y.val.2 x.val.snd
  have hcard : Fintype.card S = Fintype.card B := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sigma, card_product]
    simp only [card_range]
    exact sum_isTriad_succ d₁ d₂
  have hM : M * M.transpose = 1 := by
    ext ⟨⟨d, i⟩, hx⟩ ⟨⟨d', i'⟩, hy⟩
    simp only [S, mem_sigma, mem_filter, mem_range] at hx hy
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [sum_coe_sort B (fun z ↦ clebschGordan d₁ d₂ d z.1 z.2 i *
      clebschGordan d₁ d₂ d' z.1 z.2 i'), sum_product,
      sum_clebschGordan_mul_clebschGordan hx.1.2 (by omega)]
    simp
  have hM' := congrFun (congrFun ((Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).1 hM)
    ⟨(i₁, i₂), by simp only [B, mem_product, mem_range]; omega⟩)
    ⟨(i₁', i₂'), by simp only [B, mem_product, mem_range]; omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hM'
  simp only [Matrix.transpose_apply, M, Matrix.of_apply] at hM'
  rw [sum_coe_sort S (fun x ↦ clebschGordan d₁ d₂ x.1 i₁ i₂ x.2 *
    clebschGordan d₁ d₂ x.1 i₁' i₂' x.2), sum_sigma, sum_filter] at hM'
  rw [← sum_congr rfl fun d _ ↦ ?_]
  · convert hM' using 1
    simp [Prod.ext_iff]
  · split_ifs with hd
    · rfl
    · exact (sum_eq_zero fun i _ ↦ by
        rw [clebschGordan_eq_zero_of_not_isTriad hd, zero_mul]).symm

end TauCeti.SU2
