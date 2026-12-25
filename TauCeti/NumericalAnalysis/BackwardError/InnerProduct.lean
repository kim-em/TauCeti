/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.SumTree
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# Rounding errors in inner products and matrix products

A computed inner product of $`x, y \colon \operatorname{Fin}(n) \to \mathbb{R}` rounds the $`n`
products $`x_i y_i` and adds them on a summation tree, in any order. Under the standard model of
floating-point arithmetic with unit roundoff $`u` and $`n u < 1`, the computed value is
$`\sum_i x_i y_i (1 + \theta_i)` with $`|\theta_i| \le \gamma_n`, where
$`\gamma_n = n u / (1 - n u)`: one rounding for the product and at most $`n - 1` for the additions.
This gives the backward and forward error bounds for inner products, and, entry by entry, for
matrix-vector and matrix products.

## Main definitions

* {forward}`TauCeti.IsComputedDot` applied to $`\mathrm{rnd}`, $`u`, $`x`, $`y`, $`s`: $`s` is a
  computed inner product of $`x` and $`y`.
* {forward}`TauCeti.IsComputedMulVec` applied to $`\mathrm{rnd}`, $`u`, $`A`, $`x`, $`y`: $`y` is a
  computed product $`A x`.
* {forward}`TauCeti.IsComputedMul` applied to $`\mathrm{rnd}`, $`u`, $`A`, $`B`, $`C`: $`C` is a
  computed product $`A B`.

## Main results

* {forward}`TauCeti.IsComputedDot.exists_eq_sum_mul_one_add`: $`s = \sum_i x_i y_i (1 + \theta_i)`
  with $`|\theta_i| \le \gamma_n`.
* {forward}`TauCeti.IsComputedDot.exists_eq_sum_mul_perturbed`: *backward error*,
  $`s = (x + \Delta x)^\top y = x^\top (y + \Delta y)` with $`|\Delta x| \le \gamma_n |x|` and
  $`|\Delta y| \le \gamma_n |y|`.
* {forward}`TauCeti.IsComputedDot.abs_sub_le`: *forward error*,
  $`|s - x^\top y| \le \gamma_n |x|^\top |y|`.
* {forward}`TauCeti.IsComputedMulVec.exists_eq`: $`y = (A + \Delta A) x` with
  $`|\Delta A| \le \gamma_n |A|`, and $`|y - A x| \le \gamma_n |A| |x|`.
* {forward}`TauCeti.IsComputedMul.abs_sub_le`: each column of $`C` is $`(A + \Delta A) b_j` with
  $`|\Delta A| \le \gamma_n |A|`, and $`|A B - C| \le \gamma_n |A| |B|` entrywise.
* {forward}`TauCeti.IsComputedMul.norm_sub_le_linfty`,
  {forward}`TauCeti.IsComputedMul.norm_sub_le_frobenius`: $`\|A B - C\| \le \gamma_n \|A\| \|B\|` in
  the $`\infty`-norm, in the $`1`-norm (stated for the transposes) and in the Frobenius norm.

The bound does not hold in the spectral norm, which is not monotone in the entrywise absolute
value.

## Formal sources

Prior formalization: B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), Apache-2.0,
commit [609a366][leanNASC-609a366], [NASC/FloatingPoint/RoundingError.lean][RoundingError], proves
the one-sided inner-product backward error (the source's perturbed dot-product lemma)
and entrywise matrix-product forward error
([NASC.SumTree.abs\_mul\_apply\_sub\_eval\_le][RoundingError-441]). The proofs
here use the computed-product predicates above rather than porting those scripts: they construct
relative perturbations using {name}`FreeAddMagma.exists_roundedEval_eq_sum_mul` in
{module}`TauCeti.NumericalAnalysis.FloatingPoint.SumTree` and compose rounding factors using
{name}`TauCeti.hasRelativeError_mul_of_roundingGamma` in
{module}`TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error`.

## References

* N. J. Higham, _Accuracy and Stability of Numerical Algorithms_, 1st ed., SIAM, 1996,
  (3.4)–(3.5), p. 69, (3.10)–(3.11), p. 76, and (3.12) with the following display, p. 78.

[leanNASC-609a366]: https://github.com/bjbraams/lean-NASC/tree/609a3666274affdcb167952718103215fe94431e
[RoundingError]: https://github.com/bjbraams/lean-NASC/blob/609a3666274affdcb167952718103215fe94431e/NASC/FloatingPoint/RoundingError.lean
[RoundingError-441]: https://github.com/bjbraams/lean-NASC/blob/609a3666274affdcb167952718103215fe94431e/NASC/FloatingPoint/RoundingError.lean#L441
-/

public section

open Matrix

namespace TauCeti

variable {rnd : ℝ → ℝ} {u s : ℝ} {m n p : ℕ}

/-- {lean}`s` is a computed inner product of {lean}`x` and {lean}`y` under the standard model with
unit roundoff {lean}`u`: the products $`x_i y_i` are rounded with relative error at most {lean}`u`
and added on a summation tree whose leaves are $`0, \ldots, n - 1` in some order, each addition with
relative error at most {lean}`u`. The empty inner product is $`0`. -/
def IsComputedDot (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) : Prop :=
  (n = 0 ∧ s = 0) ∨ ∃ t : FreeAddMagma (Fin n), t.leaves.Perm (List.finRange n) ∧
    (∀ i, HasRelativeError u (x i * y i) (rnd (x i * y i))) ∧
    t.HasStableEvaluation rnd (fun i ↦ rnd (x i * y i)) u ∧
    s = t.roundedEval rnd (fun i ↦ rnd (x i * y i))

/-- {lean}`y` is a computed product $`A x`: every entry is a computed inner product of a row of
{lean}`A` with {lean}`x`. -/
def IsComputedMulVec (rnd : ℝ → ℝ) (u : ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ i, IsComputedDot rnd u (A i) x (y i)

/-- {lean}`C` is a computed product $`A B`: every entry is a computed inner product of a row of
{lean}`A` with a column of {lean}`B`. -/
def IsComputedMul (rnd : ℝ → ℝ) (u : ℝ) {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ i j, IsComputedDot rnd u (A i) (Bᵀ j) (C i j)

/-- Unfolding {name}`IsComputedDot`. -/
theorem isComputedDot_iff {x y : Fin n → ℝ} :
    IsComputedDot rnd u x y s ↔ (n = 0 ∧ s = 0) ∨ ∃ t : FreeAddMagma (Fin n),
      t.leaves.Perm (List.finRange n) ∧ (∀ i, HasRelativeError u (x i * y i) (rnd (x i * y i))) ∧
      t.HasStableEvaluation rnd (fun i ↦ rnd (x i * y i)) u ∧
      s = t.roundedEval rnd (fun i ↦ rnd (x i * y i)) := Iff.rfl

/-- Unfolding {name}`IsComputedMulVec`. -/
theorem isComputedMulVec_iff {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} :
    IsComputedMulVec rnd u A x y ↔ ∀ i, IsComputedDot rnd u (A i) x (y i) := Iff.rfl

/-- Unfolding {name}`IsComputedMul`. -/
theorem isComputedMul_iff {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin m) (Fin p) ℝ} :
    IsComputedMul rnd u A B C ↔ ∀ i j, IsComputedDot rnd u (A i) (Bᵀ j) (C i j) := Iff.rfl

/-- The empty inner product is computed as $`0`. -/
theorem isComputedDot_zero (rnd : ℝ → ℝ) (u : ℝ) (x y : Fin 0 → ℝ) :
    IsComputedDot rnd u x y 0 :=
  isComputedDot_iff.2 (.inl ⟨rfl, rfl⟩)

/-- Each column of a computed matrix product is a computed matrix-vector product. -/
theorem IsComputedMul.isComputedMulVec {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin m) (Fin p) ℝ} (h : IsComputedMul rnd u A B C)
    (j : Fin p) : IsComputedMulVec rnd u A (Bᵀ j) (Cᵀ j) :=
  fun i ↦ h i j

namespace IsComputedDot

variable {x y : Fin n → ℝ}

/-- A nonempty computed inner product has a nonnegative unit roundoff. -/
theorem nonneg (h : IsComputedDot rnd u x y s) (hn : n ≠ 0) : 0 ≤ u := by
  rcases isComputedDot_iff.1 h with ⟨rfl, -⟩ | ⟨t, -, hprod, -⟩
  · exact absurd rfl hn
  · exact (hprod ⟨0, Nat.pos_of_ne_zero hn⟩).nonneg

/-- *Relative perturbation form of a computed inner product.* For $`n u < 1` the computed inner
product is $`\sum_i x_i y_i (1 + \theta_i)` with $`|\theta_i| \le \gamma_n`: the rounding of the
product contributes one factor $`1 + \delta` and the at most $`n - 1` additions above a leaf
contribute a factor within $`\gamma_{n-1}` of $`1`. -/
theorem exists_eq_sum_mul_one_add (h : IsComputedDot rnd u x y s) (hn : (n : ℝ) * u < 1) :
    ∃ θ : Fin n → ℝ, (∀ i, |θ i| ≤ roundingGamma u n) ∧ s = ∑ i, x i * y i * (1 + θ i) := by
  rcases isComputedDot_iff.1 h with ⟨rfl, rfl⟩ | ⟨t, hperm, hprod, hstable, rfl⟩
  · exact ⟨0, fun i ↦ i.elim0, by simp⟩
  have hn1 : 1 + (n - 1) = n := by
    have := t.depth_lt_length
    rw [← FreeAddMagma.length_leaves, hperm.length_eq, List.length_finRange] at this
    omega
  have hu : 0 ≤ u := h.nonneg (by omega)
  have hn' : ((n - 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le (Nat.sub_le n 1) hn
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hn
  obtain ⟨hdepth, ε, heval, hε⟩ := t.exists_roundedEval_eq_sum_mul hperm hn' hstable
  choose δ hδ hδeq using hprod
  have hθ (i : Fin n) : HasRelativeError (roundingGamma u n) 1 ((1 + δ i) * (1 + ε i)) := by
    have := hasRelativeError_mul_of_roundingGamma (u := u) (k := 1) (j := n - 1)
      (by rwa [hn1]) ((hδ i).trans (le_roundingGamma_one hu1))
      ((hε i).trans (roundingGamma_mono hu hdepth hn'))
    rwa [hn1] at this
  choose θ hθ hθeq using hθ
  refine ⟨θ, hθ, heval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [hδeq i, mul_assoc, hθeq i, one_mul]

/-- *Backward error of an inner product.* For $`n u < 1` the computed inner product is the exact
inner product $`(x + \Delta x)^\top y` with $`|\Delta x| \le \gamma_n |x|`, and also
$`x^\top (y + \Delta y)` with $`|\Delta y| \le \gamma_n |y|`, for every order of the additions. -/
theorem exists_eq_sum_mul_perturbed (h : IsComputedDot rnd u x y s) (hn : (n : ℝ) * u < 1) :
    (∃ Δx : Fin n → ℝ, (∀ i, |Δx i| ≤ roundingGamma u n * |x i|) ∧
        s = ∑ i, (x i + Δx i) * y i) ∧
      ∃ Δy : Fin n → ℝ, (∀ i, |Δy i| ≤ roundingGamma u n * |y i|) ∧
        s = ∑ i, x i * (y i + Δy i) := by
  obtain ⟨θ, hθ, rfl⟩ := h.exists_eq_sum_mul_one_add hn
  refine ⟨⟨fun i ↦ x i * θ i, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ by ring⟩,
    fun i ↦ y i * θ i, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ by ring⟩
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)

/-- *Forward error of an inner product.* For $`n u < 1`,
$`|s - x^\top y| \le \gamma_n |x|^\top |y|`. -/
theorem abs_sub_le (h : IsComputedDot rnd u x y s) (hn : (n : ℝ) * u < 1) :
    |s - ∑ i, x i * y i| ≤ roundingGamma u n * ∑ i, |x i| * |y i| := by
  obtain ⟨θ, hθ, rfl⟩ := h.exists_eq_sum_mul_one_add hn
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hterm : x i * y i * (1 + θ i) - x i * y i = θ i * (x i * y i) := by ring
  rw [hterm, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ i) (by positivity)

end IsComputedDot

/-- *Backward and forward error of a matrix-vector product.* For $`n u < 1` the computed product is
$`(A + \Delta A) x` with $`|\Delta A| \le \gamma_n |A|` entrywise, and
$`|y - A x| \le \gamma_n |A| |x|`. -/
theorem IsComputedMulVec.exists_eq {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    {y : Fin m → ℝ} (h : IsComputedMulVec rnd u A x y) (hn : (n : ℝ) * u < 1) :
    (∃ ΔA : Matrix (Fin m) (Fin n) ℝ, y = (A + ΔA) *ᵥ x ∧
        ∀ i j, |ΔA i j| ≤ roundingGamma u n * |A i j|) ∧
      ∀ i, |y i - (A *ᵥ x) i| ≤ roundingGamma u n * (A.map abs *ᵥ |x|) i := by
  refine ⟨?_, fun i ↦ ?_⟩
  · choose Δ hΔ hΔeq using fun i ↦ ((h i).exists_eq_sum_mul_perturbed hn).1
    refine ⟨Matrix.of Δ, funext fun i ↦ ?_, hΔ⟩
    simp only [hΔeq i, mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply]
  · simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.abs_apply] using (h i).abs_sub_le hn

namespace IsComputedMul

variable {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin m) (Fin p) ℝ}

/-- *Entrywise error of a matrix product.* For $`n u < 1` each computed column is
$`(A + \Delta A) b_j` with $`|\Delta A| \le \gamma_n |A|` entrywise, the perturbation depending on
the column, and $`|A B - C| \le \gamma_n |A| |B|` entrywise. -/
theorem abs_sub_le (h : IsComputedMul rnd u A B C) (hn : (n : ℝ) * u < 1) :
    (∀ j, ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, Cᵀ j = (A + ΔA) *ᵥ Bᵀ j ∧
        ∀ i k, |ΔA i k| ≤ roundingGamma u n * |A i k|) ∧
      ∀ i j, |(A * B) i j - C i j| ≤ roundingGamma u n * (A.map abs * B.map abs) i j := by
  refine ⟨fun j ↦ ((h.isComputedMulVec j).exists_eq hn).1, fun i j ↦ ?_⟩
  rw [abs_sub_comm]
  simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply] using
    (h i j).abs_sub_le hn

/-- The constant $`\gamma_n` of a computed matrix product with at least one entry is nonnegative. -/
private theorem roundingGamma_nonneg (h : IsComputedMul rnd u A B C) (hn : (n : ℝ) * u < 1)
    (hm : Nonempty (Fin m)) (hp : Nonempty (Fin p)) : 0 ≤ roundingGamma u n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [roundingGamma_zero]
  · exact TauCeti.roundingGamma_nonneg ((h hm.some hp.some).nonneg h0.ne') hn

end IsComputedMul

section LinftyNorm

open scoped Matrix.Norms.Operator

/-- *Error of a matrix product in the $`\infty`- and $`1`-norms.* For $`n u < 1`,
$`\|A B - C\| \le \gamma_n \|A\| \|B\|` in the $`\infty`-norm, the maximal absolute row sum, and the
same bound holds for the transposes, which is the bound in the $`1`-norm, the maximal absolute
column sum. -/
theorem IsComputedMul.norm_sub_le_linfty {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin m) (Fin p) ℝ} (h : IsComputedMul rnd u A B C)
    (hn : (n : ℝ) * u < 1) :
    ‖A * B - C‖ ≤ roundingGamma u n * ‖A‖ * ‖B‖ ∧
      ‖(A * B - C)ᵀ‖ ≤ roundingGamma u n * ‖Aᵀ‖ * ‖Bᵀ‖ := by
  have hent := (h.abs_sub_le hn).2
  refine ⟨linfty_opNorm_le_of_abs_le_mul_map_abs (h.roundingGamma_nonneg hn) hent, ?_⟩
  rw [mul_right_comm]
  refine linfty_opNorm_le_of_abs_le_mul_map_abs
    (fun hp hm ↦ h.roundingGamma_nonneg hn hm hp) fun j i ↦ ?_
  simpa only [Matrix.transpose_map, ← Matrix.transpose_mul, Matrix.transpose_apply,
    Matrix.sub_apply] using hent i j

end LinftyNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- *Error of a matrix product in the Frobenius norm.* For $`n u < 1`,
$`\|A B - C\| \le \gamma_n \|A\| \|B\|` in the Frobenius norm. -/
theorem IsComputedMul.norm_sub_le_frobenius {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin m) (Fin p) ℝ} (h : IsComputedMul rnd u A B C)
    (hn : (n : ℝ) * u < 1) :
    ‖A * B - C‖ ≤ roundingGamma u n * ‖A‖ * ‖B‖ :=
  frobenius_norm_le_of_abs_le_mul_map_abs (h.roundingGamma_nonneg hn) (h.abs_sub_le hn).2

end FrobeniusNorm

end TauCeti
