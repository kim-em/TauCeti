/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.ODE.LinearMultistep.Order
import TauCeti.LinearAlgebra.Lagrange
import scripts.DocRoles

set_option doc.verso true

/-!
# Backward differentiation formulas

The $`k`-step backward differentiation formula {forward_lean}`TauCeti.bdf k` sets the derivative at
the last node $`k` of the interpolant of the values at the nodes $`0, \ldots, k` equal to the field
there. Its state coefficient $`\alpha j` is the derivative at $`k` of the Lagrange basis polynomial
of the node $`j`, and its field coefficients are $`\beta k = 1` and $`\beta j = 0` for $`j < k`.

## Main definitions

* {forward}`TauCeti.bdf`: the $`k`-step backward differentiation formula.

## Main statements

* {forward}`TauCeti.sum_bdf_α_mul_eval`: for a real polynomial $`P` of degree at most $`k`,
  $`\sum_j \alpha(j) P(j) = P'(k)`.
* {forward}`TauCeti.bdf_orderConditions`: {forward_lean (ns := TauCeti)}`bdf k` satisfies the order
  conditions up to $`k` and not up to $`k + 1`.
* {forward}`TauCeti.bdf_one`: {forward_lean (ns := TauCeti)}`bdf 1` is the implicit Euler method,
  $`\alpha = (-1, 1)` and $`\beta = (0, 1)`.
* {forward}`TauCeti.bdf_two`: {forward_lean (ns := TauCeti)}`bdf 2` has $`\alpha = (1/2, -2, 3/2)`
  and $`\beta = (0, 0, 1)`.
* {forward}`TauCeti.sigma_bdf`: the field polynomial of {forward_lean (ns := TauCeti)}`bdf k` is
  $`X^k`.

## References

* D. Mirzaei, _Lecture notes: numerical solution of ODEs_, arXiv:2412.19959v1, 2024,
  Section 6.3.
* E. Süli, _Numerical solution of ordinary differential equations_, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, Section 4.2 and Table 3.
-/

public section

open Polynomial

namespace TauCeti

open LinearMultistepMethod

/-- The {lean}`k`-step backward differentiation formula: $`\alpha j` is the derivative at {lean}`k`
of the Lagrange basis polynomial of the node $`j` for the nodes $`0, \ldots, k`, and {name}`β` is
$`1` at the last index and $`0` elsewhere. The normalisation is $`\beta k = 1`, not $`\alpha k = 1`.
-/
noncomputable def bdf (k : ℕ) : LinearMultistepMethod k where
  α j := (derivative (Lagrange.basis (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ))).eval
    (k : ℝ)
  β j := if (j : ℕ) = k then 1 else 0

variable {k : ℕ}

/-- The state coefficient $`\alpha j` of {lean}`bdf k` is the derivative at {lean}`k` of the
Lagrange basis polynomial of the node {lean}`j` for the nodes $`0, \ldots, k`. -/
theorem bdf_α (j : Fin (k + 1)) :
    (bdf k).α j =
      (derivative (Lagrange.basis (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ))).eval
        (k : ℝ) :=
  (rfl)

/-- The field coefficients of {lean}`bdf k` are $`1` at the last index and $`0` elsewhere. -/
@[simp] theorem bdf_β (j : Fin (k + 1)) : (bdf k).β j = if (j : ℕ) = k then 1 else 0 :=
  (rfl)

/-- The state coefficients of {lean}`bdf k` give the derivative at {lean}`k` of each real polynomial
of degree at most {lean}`k` from its values at $`0, \ldots, k`. -/
theorem sum_bdf_α_mul_eval {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    ∑ j : Fin (k + 1), (bdf k).α j * P.eval ((j : ℕ) : ℝ) = (derivative P).eval (k : ℝ) := by
  have hvs : Set.InjOn (fun i : ℕ ↦ (i : ℝ)) (Finset.range (k + 1) : Set ℕ) :=
    Nat.cast_injective.injOn
  have hdeg : P.degree < (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast k.lt_succ_self)
  -- differentiate the Lagrange interpolation formula for `P` and evaluate at `k`
  have h := congrArg (fun Q ↦ (derivative Q).eval (k : ℝ)) (Lagrange.eq_interpolate hvs hdeg)
  simp only [Lagrange.interpolate_apply, derivative_sum, derivative_C_mul, eval_finsetSum,
    eval_mul, eval_C] at h
  rw [h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [bdf_α, mul_comm]

/-- Summing against the field coefficients of {lean}`bdf k` gives the value at the last index. -/
theorem sum_bdf_β_mul (g : Fin (k + 1) → ℝ) : ∑ j, (bdf k).β j * g j = g (Fin.last k) := by
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro j _ hj
    rw [bdf_β, ite_eq_right fun h ↦ hj (Fin.ext (h.trans (Fin.val_last k).symm)), zero_mul]
  · simp

/-- The field polynomial of {lean}`bdf k` is $`X^k`. -/
@[simp] theorem sigma_bdf : (bdf k).sigma = X ^ k :=
  Polynomial.funext fun x ↦ by rw [sigma_eval, sum_bdf_β_mul, Fin.val_last, eval_pow, eval_X]

/-- *Order of the backward differentiation formulas.* The {lean}`k`-step backward differentiation
formula has order exactly {lean}`k`: it satisfies the order conditions up to {lean}`k` and not up to
$`k + 1`. -/
theorem bdf_orderConditions (k : ℕ) :
    (bdf k).OrderConditions k ∧ ¬ (bdf k).OrderConditions (k + 1) := by
  simp only [orderConditions_iff_forall_natDegree_le, sum_bdf_β_mul, Fin.val_last]
  refine ⟨fun P hP ↦ sum_bdf_α_mul_eval hP, fun h ↦ ?_⟩
  -- the nodal polynomial of `0, ..., k` vanishes at the nodes, but its derivative does not
  -- vanish at `k`
  have hω := h (Lagrange.nodal (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ)))
    (Lagrange.natDegree_nodal.trans_le (Finset.card_range (k + 1)).le)
  have h0 (j : Fin (k + 1)) :
      (Lagrange.nodal (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ))).eval ((j : ℕ) : ℝ) = 0 :=
    Lagrange.eval_nodal_at_node (Finset.mem_range.2 j.isLt)
  have hk := Lagrange.eval_derivative_nodal_ne_zero (v := fun i : ℕ ↦ (i : ℝ))
    (Finset.mem_range.2 k.lt_succ_self) fun j _ hj ↦ Nat.cast_injective.ne hj.symm
  simp only [h0, mul_zero, Finset.sum_const_zero] at hω
  exact hk hω.symm

/-- The one-step backward differentiation formula is the implicit Euler method:
$`\alpha = (-1, 1)` and $`\beta = (0, 1)`. -/
theorem bdf_one : bdf 1 = ⟨![-1, 1], ![0, 1]⟩ := by
  have h1 := sum_bdf_α_mul_eval (k := 1) (P := 1)
    (natDegree_one.trans_le zero_le_one)
  have hX := sum_bdf_α_mul_eval (k := 1) (P := X) natDegree_X_le
  rw [Fin.sum_univ_two] at h1 hX
  simp only [eval_one, mul_one, derivative_one, eval_zero, eval_X, derivative_X, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add] at h1 hX
  refine LinearMultistepMethod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp only [Matrix.cons_val_zero]
    linarith
  · simpa using hX
  · simp
  · simp

/-- The two-step backward differentiation formula has $`\alpha = (1/2, -2, 3/2)` and
$`\beta = (0, 0, 1)`. -/
theorem bdf_two : bdf 2 = ⟨![1 / 2, -2, 3 / 2], ![0, 0, 1]⟩ := by
  have h1 := sum_bdf_α_mul_eval (k := 2) (P := 1) (natDegree_one.trans_le (Nat.zero_le 2))
  have hX := sum_bdf_α_mul_eval (k := 2) (P := X) (natDegree_X_le.trans one_le_two)
  have hX2 := sum_bdf_α_mul_eval (k := 2) (P := X ^ 2) (natDegree_X_pow_le 2)
  rw [Fin.sum_univ_three] at h1 hX hX2
  simp only [eval_one, mul_one, derivative_one, eval_zero, eval_X, derivative_X, eval_pow,
    derivative_X_pow, eval_mul, eval_C, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, Nat.reduceSub, pow_one] at h1 hX hX2
  refine LinearMultistepMethod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linear_combination h1 - 3 / 2 * hX + 1 / 2 * hX2
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * hX - hX2
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    linear_combination (hX2 - hX) / 2
  all_goals simp

end TauCeti
