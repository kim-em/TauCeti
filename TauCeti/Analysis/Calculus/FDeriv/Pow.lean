/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of a power in a normed algebra

In a normed algebra $`\mathbb{A}` over a nontrivially normed field $`\mathbb{k}`, the derivative of
$`w \mapsto w^n` at $`x` is $`v \mapsto \sum_{j < n} x^j v x^{n-1-j}`
({forward}`TauCeti.fderiv_pow_ring_apply`), so its operator norm is at most $`n \|x\|^{n-1}`
({forward}`TauCeti.norm_fderiv_pow_le`). The algebra need not be commutative or complete, and the
bound does not need $`\|1\| = 1`. With $`\mathbb{k} = \mathbb{R}` and $`\mathbb{A} = \mathbb{C}`
this bounds the real derivative of a complex power.
-/

public section

open Finset

namespace TauCeti

variable {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The derivative of $`w \mapsto w^n` at {lean}`x` in a normed algebra is
$`v \mapsto \sum_{j < n} x^j v x^{n-1-j}`. -/
theorem fderiv_pow_ring_apply (n : ℕ) (x v : 𝔸) :
    fderiv 𝕜 (fun w : 𝔸 ↦ w ^ n) x v = ∑ j ∈ range n, x ^ j * v * x ^ (n - 1 - j) := by
  rw [fderiv_pow_ring', ← sum_range_reflect]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Nat.pred_eq_sub_one, mul_assoc]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [Nat.sub_sub_self (by omega : j ≤ n - 1)]

/-- The derivative of $`w \mapsto w^n` at {lean}`z` in a normed algebra has norm at most
$`n \|z\|^{n-1}`, also when $`\|1\| \ne 1`. -/
theorem norm_fderiv_pow_le (n : ℕ) (z : 𝔸) :
    ‖fderiv 𝕜 (fun w : 𝔸 ↦ w ^ n) z‖ ≤ n * ‖z‖ ^ (n - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_pow_ring_apply]
  have hterm : ∀ j ∈ range n, ‖z ^ j * v * z ^ (n - 1 - j)‖ ≤ ‖z‖ ^ (n - 1) * ‖v‖ := by
    intro j hj
    rw [mem_range] at hj
    -- The bound `‖v * zʲ‖ ≤ ‖v‖ * ‖z‖ʲ` in the opposite ring bounds the left factor.
    have hleft : ‖z ^ j * v‖ ≤ ‖v‖ * ‖z‖ ^ j := by
      simpa only [← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.norm_op] using
        norm_mul_pow_le (MulOpposite.op v) (MulOpposite.op z) j
    calc ‖z ^ j * v * z ^ (n - 1 - j)‖ ≤ ‖z ^ j * v‖ * ‖z‖ ^ (n - 1 - j) := norm_mul_pow_le _ _ _
      _ ≤ ‖v‖ * ‖z‖ ^ j * ‖z‖ ^ (n - 1 - j) := by gcongr
      _ = ‖z‖ ^ (n - 1) * ‖v‖ := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : j ≤ n - 1), mul_comm]
  calc ‖∑ j ∈ range n, z ^ j * v * z ^ (n - 1 - j)‖ ≤ ∑ _j ∈ range n, ‖z‖ ^ (n - 1) * ‖v‖ :=
        norm_sum_le_of_le _ hterm
    _ = n * ‖z‖ ^ (n - 1) * ‖v‖ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- The derivative of the term $`c y^n` has norm at most $`n \|c\| \|x\|^{n-1}`. -/
theorem norm_smul_fderiv_pow_le (c : 𝕜) (n : ℕ) (x : 𝔸) :
    ‖c • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ n) x‖ ≤ (n : ℝ) * ‖c‖ * ‖x‖ ^ (n - 1) := by
  rw [norm_smul, mul_comm (n : ℝ), mul_assoc]
  gcongr
  exact norm_fderiv_pow_le n x

end TauCeti
