/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.NumericalAnalysis.BackwardError.Residual
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Backward error of LU factorization

{forward (full := TauCeti.IsRoundedLU)}`IsRoundedLU` models Doolittle's formulas for an
$`m \times n` matrix $`A`, $`n \le m`, with separately rounded products and inner sums in any order.
If the pivots used as divisors are nonzero, $`0 \le u` and $`n u < 1`, the computed factors satisfy
$`|\hat{L} \hat{U} - A| \le \gamma_n |\hat{L}| |\hat{U}|` entrywise. For Gaussian elimination with
row pivoting, the bound applies when the factors satisfy
{forward (full := TauCeti.IsRoundedLU)}`IsRoundedLU` for the row-permuted matrix. Each entry of
$`\hat{L} \hat{U} - A` is the error of one computed residual
({forward_lean (ns := TauCeti.IsRoundedLU)}`IsComputedResidual`) or residual quotient
({forward_lean (ns := TauCeti.IsRoundedLU)}`IsComputedResidualQuotient`).

## Main definitions

* {forward}`TauCeti.IsRoundedLU` applied to $`rnd`, $`u`, $`hnm`, $`A`, $`L`, $`U`: $`L`, $`U` are
  computed LU factors of $`A`.

## Main results

* {forward}`TauCeti.IsRoundedLU.abs_residual_le`:
  $`|\hat{L} \hat{U} - A| \le \gamma_n |\hat{L}| |\hat{U}|` if the pivots used as divisors are
  nonzero and $`n u < 1`.
* {forward}`TauCeti.exists_backwardError_of_factors`: *composition of backward errors*, if
  $`|L U - A| \le \alpha |L| |U|`, $`(L + \Delta L) y = b` with $`|\Delta L| \le \beta |L|` and
  $`(U + \Delta U) x = y` with $`|\Delta U| \le \gamma |U|`, then $`(A + \Delta A) x = b` with
  $`|\Delta A| \le (\alpha + \beta + \gamma + \beta \gamma) |L| |U|`.
* {forward}`TauCeti.IsRoundedLU.abs_mul_abs_le`: for nonnegative factors, nonzero pivots used as
  divisors and $`n u < 1/2`, $`|\hat{L}| |\hat{U}| \le |A| / (1 - \gamma_n)`.

## References

* N. J. Higham, _Accuracy and Stability of Numerical Algorithms_, 1st ed., SIAM, 1996,
  Theorem 9.3, p. 175 (the residual bound), proof of Theorem 9.4, p. 175 (the composition), and
  (9.8), p. 176 (nonnegative factors).
* J. W. Demmel, _Applied Numerical Linear Algebra_, SIAM, 1997, § 2.4.2, pp. 46–48.

The residual bound has the shape of the source's residual bound for rounded elimination in
the file NASC/DirectMethods/BackwardError.lean of B. Braams, lean-NASC
({url}`https://github.com/bjbraams/lean-NASC`), which treats a fixed summation order.
-/

public section

noncomputable section

namespace TauCeti

open Matrix

/-- {lean}`L`, {lean}`U` are computed LU factors of the $`m \times n` matrix {lean}`A`, $`n \le m`,
by Doolittle's formulas with the inner sums in any order: {lean}`L` is unit lower trapezoidal,
{lean}`U` upper triangular, $`u_{ij}` ($`i \le j`) a computed residual
$`a_{ij} - \sum_{p<i} l_{ip} u_{pj}`, and $`l_{ij}` ($`j < i`) a computed residual quotient
$`(a_{ij} - \sum_{p<j} l_{ip} u_{pj}) / u_{jj}`. -/
def IsRoundedLU (rnd : ℝ → ℝ) (u : ℝ) {m n : ℕ} (hnm : n ≤ m) (A L : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ (i : Fin m) (j : Fin n), (i : ℕ) < j → L i j = 0) ∧
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) = j → L i j = 1) ∧ U.IsUpperTriangular ∧
    (∀ i j : Fin n, i ≤ j → IsComputedResidual rnd u (A (Fin.castLE hnm i) j)
      (fun p : Fin i ↦ L (Fin.castLE hnm i) (Fin.castLE i.isLt.le p))
      (fun p ↦ U (Fin.castLE i.isLt.le p) j) (U i j)) ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → IsComputedResidualQuotient rnd u (A i j)
      (fun p : Fin j ↦ L i (Fin.castLE j.isLt.le p)) (fun p ↦ U (Fin.castLE j.isLt.le p) j)
      (U j j) (L i j)

/-- The triangular structure and entrywise rounding conditions for computed LU factors. -/
theorem isRoundedLU_iff {rnd : ℝ → ℝ} {u : ℝ} {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} :
    IsRoundedLU rnd u hnm A L U ↔
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) < j → L i j = 0) ∧
        (∀ (i : Fin m) (j : Fin n), (i : ℕ) = j → L i j = 1) ∧ U.IsUpperTriangular ∧
        (∀ i j : Fin n, i ≤ j → IsComputedResidual rnd u (A (Fin.castLE hnm i) j)
          (fun p : Fin i ↦ L (Fin.castLE hnm i) (Fin.castLE i.isLt.le p))
          (fun p ↦ U (Fin.castLE i.isLt.le p) j) (U i j)) ∧
        ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → IsComputedResidualQuotient rnd u (A i j)
          (fun p : Fin j ↦ L i (Fin.castLE j.isLt.le p)) (fun p ↦ U (Fin.castLE j.isLt.le p) j)
          (U j j) (L i j) := Iff.rfl

/-- *Backward error of LU factorization.* If the pivots used as divisors are nonzero and $`n u < 1`,
computed LU factors satisfy $`|\hat{L} \hat{U} - A| \le \gamma_n |\hat{L}| |\hat{U}|` entrywise. -/
theorem IsRoundedLU.abs_residual_le {rnd : ℝ → ℝ} {u : ℝ} {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsRoundedLU rnd u hnm A L U) (hpiv : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → U j j ≠ 0)
    (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1) :
    ∀ i j, |(L * U) i j - A i j| ≤ roundingGamma u n * (L.map abs * U.map abs) i j := by
  obtain ⟨hL0, hL1, hU, hres, hquot⟩ := h
  intro i j
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rcases le_or_gt (i : ℕ) j with hij | hji
  · -- On and above the diagonal, `U i j` is a computed residual.
    obtain ⟨i, rfl⟩ : ∃ i' : Fin n, Fin.castLE hnm i' = i :=
      ⟨⟨i, hij.trans_lt j.isLt⟩, Fin.ext (Fin.val_castLE _ _)⟩
    rw [Fin.val_castLE] at hij
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ :=
      (hres i j (Fin.le_def.2 hij)).exists_eq (natCast_mul_lt_one_of_le i.isLt.le hn)
    refine (abs_sum_mul_sub_le i (fun p hp ↦ ?_) hθ₀ hθ ?_).trans
      (mul_le_mul_of_nonneg_right (roundingGamma_mono hu i.isLt.le hn)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    · rw [hL0 _ _ (by rw [Fin.val_castLE]; exact Fin.lt_def.1 hp), zero_mul]
    · rwa [hL1 _ _ (Fin.val_castLE _ _), one_mul]
  · -- Below the diagonal, `L i j` is a computed residual quotient by the pivot `U j j`.
    obtain ⟨θ₀, θ, hθ₀, hθ, heq⟩ := (hquot i j hji).exists_eq (hpiv i j hji)
      (natCast_mul_lt_one_of_le (Nat.succ_le_of_lt j.isLt) hn)
    refine (abs_sum_mul_sub_le j (fun p hp ↦ ?_) hθ₀ hθ ?_).trans
      (mul_le_mul_of_nonneg_right (roundingGamma_mono hu (Nat.succ_le_of_lt j.isLt) hn)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    · rw [hU hp, mul_zero]
    · rwa [mul_comm (L i j)]

/-- *Composition of backward errors.* If $`|L U - A| \le \alpha |L| |U|`, $`(L + \Delta L) y = b`
with $`|\Delta L| \le \beta |L|`, and $`(U + \Delta U) x = y` with $`|\Delta U| \le \gamma |U|`,
then $`(A + \Delta A) x = b` with
$`|\Delta A| \le (\alpha + \beta + \gamma + \beta \gamma) |L| |U|`. -/
theorem exists_backwardError_of_factors {l m o : Type*} [Fintype m] [Fintype o]
    {A : Matrix l o ℝ} {L ΔL : Matrix l m ℝ} {U ΔU : Matrix m o ℝ} {b : l → ℝ} {y : m → ℝ}
    {x : o → ℝ} {α β γ : ℝ}
    (hLU : ∀ i j, |(L * U) i j - A i j| ≤ α * (L.map abs * U.map abs) i j)
    (hL : (L + ΔL) *ᵥ y = b) (hΔL : ∀ i j, |ΔL i j| ≤ β * |L i j|)
    (hU : (U + ΔU) *ᵥ x = y) (hΔU : ∀ i j, |ΔU i j| ≤ γ * |U i j|) :
    ∃ ΔA : Matrix l o ℝ, (A + ΔA) *ᵥ x = b ∧
      ∀ i j, |ΔA i j| ≤ (α + β + γ + β * γ) * (L.map abs * U.map abs) i j := by
  refine ⟨L * U - A + L * ΔU + ΔL * U + ΔL * ΔU, ?_, fun i j ↦ ?_⟩
  · have hA : A + (L * U - A + L * ΔU + ΔL * U + ΔL * ΔU) = (L + ΔL) * (U + ΔU) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hA, ← Matrix.mulVec_mulVec, hU, hL]
  · -- Each product of a factor and a perturbation is bounded through `|L| |U|`.
    have hprod {s t : ℝ} {X : Matrix l m ℝ} {Y : Matrix m o ℝ}
        (hX : ∀ p, |X i p| ≤ s * |L i p|) (hY : ∀ p, |Y p j| ≤ t * |U p j|) :
        |(X * Y) i j| ≤ s * t * (L.map abs * U.map abs) i j := by
      have h := Matrix.abs_mul_apply_le_mul_apply (P := s • L.map abs) (Q := t • U.map abs)
        (fun p ↦ by rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; exact hX p)
        (fun p ↦ by rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; exact hY p)
      rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul] at h
    have h₁ := hprod (s := 1) (fun p ↦ (one_mul _).ge) (hΔU · j)
    have h₂ := hprod (t := 1) (hΔL i) fun p ↦ (one_mul _).ge
    have h₃ := hprod (hΔL i) (hΔU · j)
    simp only [Matrix.add_apply, Matrix.sub_apply]
    linarith [hLU i j, abs_add_le ((L * U) i j - A i j + (L * ΔU) i j + (ΔL * U) i j)
      ((ΔL * ΔU) i j), abs_add_le ((L * U) i j - A i j + (L * ΔU) i j) ((ΔL * U) i j),
      abs_add_le ((L * U) i j - A i j) ((L * ΔU) i j)]

/-- *Nonnegative factors.* If computed LU factors are nonnegative, the pivots used as divisors
are nonzero and $`n u < 1/2`, then $`|\hat{L}| |\hat{U}| \le |A| / (1 - \gamma_n)` entrywise. -/
theorem IsRoundedLU.abs_mul_abs_le {rnd : ℝ → ℝ} {u : ℝ} {m n : ℕ} {hnm : n ≤ m}
    {A L : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (h : IsRoundedLU rnd u hnm A L U) (hpiv : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → U j j ≠ 0)
    (hL : ∀ i j, 0 ≤ L i j) (hU : ∀ i j, 0 ≤ U i j) (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1 / 2) :
    ∀ i j, (L.map abs * U.map abs) i j ≤ |A i j| / (1 - roundingGamma u n) := by
  intro i j
  have hγ : roundingGamma u n < 1 := by
    rw [roundingGamma_def, div_lt_one (by linarith)]
    linarith
  have habs : L.map abs * U.map abs = L * U := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, abs_of_nonneg (hL _ _), abs_of_nonneg (hU _ _)]
  have hres := h.abs_residual_le hpiv hu (by linarith) i j
  rw [habs] at hres ⊢
  rw [le_div_iff₀ (by linarith)]
  linarith [le_abs_self ((L * U) i j - A i j), abs_sub_abs_le_abs_sub ((L * U) i j) (A i j),
    le_abs_self ((L * U) i j)]

end TauCeti
