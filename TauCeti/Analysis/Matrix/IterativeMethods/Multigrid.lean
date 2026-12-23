/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The multigrid cycle and its error recursion

The multigrid method replaces the exact coarse solve of the two-grid method by $`\gamma` recursive
cycles on the coarse level started from $`0`. On a
{forward_lean (ns := TauCeti.LevelHierarchy)}`LevelHierarchy`, one cycle at level $`\mathcal{l}` for
$`A_{\mathcal{l}} x = b` from $`x` is an exact solve at the coarsest level $`0`, and at a fine level
$`\mathcal{l} + 1`: $`\nu_1` pre-smoothing steps, restriction of the residual, $`\gamma` cycles at
level $`\mathcal{l}` from $`0` on the restricted residual equation, prolongation of the resulting
correction, and $`\nu_2` post-smoothing steps. With $`\gamma = 1` this is the V-cycle and with
$`\gamma = 2` the W-cycle.

The multigrid iteration matrix is defined by the recursion $`M_0 = 0` and
$`M_{\mathcal{l}+1} = S^{\nu}_2 (I - p_{\mathcal{l}} (I - M_{\mathcal{l}}^{\gamma}) A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1}) S^{\nu}_1`.
This file proves that it is the error propagation matrix of the cycle: if the fine level matrices
are invertible, one cycle maps the error $`x - A_{\mathcal{l}}^{-1} b` to
$`M_{\mathcal{l}} (x - A_{\mathcal{l}}^{-1} b)`. It also writes $`M_{\mathcal{l}+1}` as the two-grid
matrix plus a perturbation through the coarse iteration matrix, the identity behind the convergence
proof of the W-cycle ($`\gamma \ge 2`) by perturbation of the two-grid bound.

Everything here is algebraic. The smoothing steps make sense over any ring, and the cycle over any
commutative ring; $`A^{-1}` is Mathlib's {name}`Matrix.inv`, which is $`0` at a singular matrix.

## Main definitions

* {forward}`TauCeti.LevelHierarchy.smooth`: $`\nu` smoothing steps
  $`x \mapsto x + N_{\mathcal{l}} (b - A_{\mathcal{l}} x)` at level $`\mathcal{l}`.
* {forward}`TauCeti.LevelHierarchy.multigridMatrix`: the multigrid iteration matrix
  $`M_{\mathcal{l}}` with $`\nu_1` pre- and $`\nu_2` post-smoothing steps and $`\gamma` coarse
  cycles.
* {forward}`TauCeti.LevelHierarchy.multigridIterate`: the result of one multigrid cycle at level
  $`\mathcal{l}`.

## Main results

* {forward}`TauCeti.LevelHierarchy.smooth_sub_eq`: $`\nu` smoothing steps map the error with respect
  to any exact solution by $`S_{\mathcal{l}}^{\nu}`.
* {forward}`TauCeti.LevelHierarchy.multigridMatrix_succ_eq_twoGridMatrix_add`:
  $`M_{\mathcal{l}+1} = M^{\mathrm{TG}}(\nu_1, \nu_2) + S^{\nu_2} p_{\mathcal{l}} M_{\mathcal{l}}^{\gamma} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1} S^{\nu_1}`.
* {forward}`TauCeti.LevelHierarchy.multigridMatrix_one`: with at least one coarse cycle, the
  multigrid matrix at level $`1` is the two-grid matrix.
* {forward}`TauCeti.LevelHierarchy.multigridIterate_sub_eq`: *the error recursion*. If every fine
  level matrix is invertible, one cycle maps the error $`x - A_{\mathcal{l}}^{-1} b` to
  $`M_{\mathcal{l}} (x - A_{\mathcal{l}}^{-1} b)`.
* {forward}`TauCeti.LevelHierarchy.iterate_multigridIterate_sub_eq`: $`k` cycles map it to
  $`M_{\mathcal{l}}^k (x - A_{\mathcal{l}}^{-1} b)`.

## References

* Wolfgang Hackbusch, _Iterative Solution of Large Sparse Systems of Equations_, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: (11.42a,b) and Theorem 11.19, p. 286.
* Susanne C. Brenner, L. Ridgway Scott, _The Mathematical Theory of Finite Element Methods_,
  third edition, Texts in Applied Mathematics 15, Springer, 2008: the kth level iteration of
  §6.3, p. 160.
-/

public section

open Matrix

namespace TauCeti

namespace LevelHierarchy

section Ring

variable {R : Type*} [Ring R] (H : LevelHierarchy R)

/-- {lean}`ν` steps of the smoother $`x \mapsto x + N_{\mathcal{l}} (b - A_{\mathcal{l}} x)` at
level {lean}`ℓ`, started from {lean}`x`. -/
def smooth (ℓ ν : ℕ) (b x : Fin (H.size ℓ) → R) : Fin (H.size ℓ) → R :=
  (fun y ↦ y + H.N ℓ *ᵥ (b - H.A ℓ *ᵥ y))^[ν] x

@[simp]
theorem smooth_zero (ℓ : ℕ) (b x : Fin (H.size ℓ) → R) : H.smooth ℓ 0 b x = x := (rfl)

theorem smooth_succ (ℓ ν : ℕ) (b x : Fin (H.size ℓ) → R) :
    H.smooth ℓ (ν + 1) b x =
      H.smooth ℓ ν b x + H.N ℓ *ᵥ (b - H.A ℓ *ᵥ H.smooth ℓ ν b x) :=
  Function.iterate_succ_apply' _ _ _

/-- {lean}`ν` smoothing steps map the error with respect to an exact solution {lean}`z` of
$`A_{\mathcal{l}} z = b` by the smoothing iteration matrix:
$`\operatorname{smooth}(\mathcal{l}, \nu, b, x) - z = S_{\mathcal{l}}^{\nu} (x - z)`. -/
theorem smooth_sub_eq (ℓ ν : ℕ) {b z : Fin (H.size ℓ) → R} (hz : H.A ℓ *ᵥ z = b)
    (x : Fin (H.size ℓ) → R) : H.smooth ℓ ν b x - z = H.smoother ℓ ^ ν *ᵥ (x - z) := by
  -- One smoothing step multiplies the error by `S_ℓ`.
  refine Matrix.iterate_sub_eq_pow_mulVec (fun y ↦ ?_) ν x
  simp only [smoother_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, hz]
  abel

end Ring

section CommRing

variable {R : Type*} [CommRing R] (H : LevelHierarchy R)

/-- The multigrid iteration matrix (Hackbusch, (11.42a,b)) with {lean}`ν₁` pre-smoothing steps,
{lean}`ν₂` post-smoothing steps and {lean}`γ` coarse cycles: $`M_0 = 0`, since the coarsest level is
solved exactly, and
$`M_{\mathcal{l}+1} = S^{\nu}_2 (I - p_{\mathcal{l}} (I - M_{\mathcal{l}}^{\gamma}) A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1}) S^{\nu}_1`.
-/
noncomputable def multigridMatrix (ν₁ ν₂ γ : ℕ) :
    (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) R
  | 0 => 0
  | ℓ + 1 => H.smoother (ℓ + 1) ^ ν₂ *
      (1 - H.prol ℓ * (1 - multigridMatrix ν₁ ν₂ γ ℓ ^ γ) * (H.A ℓ)⁻¹ * H.restr ℓ *
        H.A (ℓ + 1)) * H.smoother (ℓ + 1) ^ ν₁

@[simp]
theorem multigridMatrix_zero (ν₁ ν₂ γ : ℕ) : H.multigridMatrix ν₁ ν₂ γ 0 = 0 := by
  simp [multigridMatrix]

theorem multigridMatrix_succ (ν₁ ν₂ γ ℓ : ℕ) :
    H.multigridMatrix ν₁ ν₂ γ (ℓ + 1) = H.smoother (ℓ + 1) ^ ν₂ *
      (1 - H.prol ℓ * (1 - H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ) * (H.A ℓ)⁻¹ * H.restr ℓ *
        H.A (ℓ + 1)) * H.smoother (ℓ + 1) ^ ν₁ := by
  simp [multigridMatrix]

/-- The multigrid matrix is the two-grid matrix perturbed through the coarse iteration matrix
(Hackbusch, Theorem 11.19):
$`M_{\mathcal{l}+1} = M^{\mathrm{TG}}(\nu_1, \nu_2) + S^{\nu_2} p_{\mathcal{l}} M_{\mathcal{l}}^{\gamma} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1} S^{\nu_1}`.
-/
theorem multigridMatrix_succ_eq_twoGridMatrix_add (ν₁ ν₂ γ ℓ : ℕ) :
    H.multigridMatrix ν₁ ν₂ γ (ℓ + 1) = H.twoGridMatrix ν₁ ν₂ ℓ +
      H.smoother (ℓ + 1) ^ ν₂ * H.prol ℓ * H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ * (H.A ℓ)⁻¹ *
        H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν₁ := by
  rw [multigridMatrix_succ, twoGridMatrix_def, coarseCorrection_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- With at least one coarse cycle, the multigrid matrix at level $`1` is the two-grid matrix: the
cycles at the coarsest level solve exactly. -/
theorem multigridMatrix_one (ν₁ ν₂ : ℕ) {γ : ℕ} (hγ : γ ≠ 0) :
    H.multigridMatrix ν₁ ν₂ γ 1 = H.twoGridMatrix ν₁ ν₂ 0 := by
  rw [multigridMatrix_succ_eq_twoGridMatrix_add, multigridMatrix_zero, zero_pow hγ]
  simp

/-- One multigrid cycle at level {lean}`ℓ` for $`A_{\mathcal{l}} x = b`, started from $`x`
(Hackbusch, Theorem 11.19; Brenner–Scott, §6.3). At level $`0` it solves exactly. At level
$`\mathcal{l} + 1` it applies {lean}`ν₁` smoothing steps, restricts the residual, runs {lean}`γ`
cycles at level {lean}`ℓ` from $`0` on the restricted residual equation, adds the prolongated
correction and applies {lean}`ν₂` smoothing steps. -/
noncomputable def multigridIterate (ν₁ ν₂ γ : ℕ) :
    (ℓ : ℕ) → (Fin (H.size ℓ) → R) → (Fin (H.size ℓ) → R) → Fin (H.size ℓ) → R
  | 0, b, _ => (H.A 0)⁻¹ *ᵥ b
  | ℓ + 1, b, x =>
    let x₁ := H.smooth (ℓ + 1) ν₁ b x
    let d := H.restr ℓ *ᵥ (b - H.A (ℓ + 1) *ᵥ x₁)
    let e := (fun y ↦ multigridIterate ν₁ ν₂ γ ℓ d y)^[γ] 0
    H.smooth (ℓ + 1) ν₂ b (x₁ + H.prol ℓ *ᵥ e)

@[simp]
theorem multigridIterate_zero (ν₁ ν₂ γ : ℕ) (b x : Fin (H.size 0) → R) :
    H.multigridIterate ν₁ ν₂ γ 0 b x = (H.A 0)⁻¹ *ᵥ b := by
  simp [multigridIterate]

theorem multigridIterate_succ (ν₁ ν₂ γ ℓ : ℕ) (b x : Fin (H.size (ℓ + 1)) → R) :
    H.multigridIterate ν₁ ν₂ γ (ℓ + 1) b x =
      H.smooth (ℓ + 1) ν₂ b (H.smooth (ℓ + 1) ν₁ b x + H.prol ℓ *ᵥ
        (H.multigridIterate ν₁ ν₂ γ ℓ
          (H.restr ℓ *ᵥ (b - H.A (ℓ + 1) *ᵥ H.smooth (ℓ + 1) ν₁ b x)))^[γ] 0) := by
  simp [multigridIterate]

/-- *The error recursion* (Hackbusch, Theorem 11.19). If every fine level matrix is invertible, one
multigrid cycle at level {lean}`ℓ` maps the error $`x - A_{\mathcal{l}}^{-1} b` to
$`M_{\mathcal{l}} (x - A_{\mathcal{l}}^{-1} b)`. At the coarsest level both sides vanish, whether or
not $`A_0` is invertible. -/
theorem multigridIterate_sub_eq (ν₁ ν₂ γ : ℕ) (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1))) (ℓ : ℕ)
    (b x : Fin (H.size ℓ) → R) :
    H.multigridIterate ν₁ ν₂ γ ℓ b x - (H.A ℓ)⁻¹ *ᵥ b =
      H.multigridMatrix ν₁ ν₂ γ ℓ *ᵥ (x - (H.A ℓ)⁻¹ *ᵥ b) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hdet : IsUnit (H.A (ℓ + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit ℓ)
    set z := (H.A (ℓ + 1))⁻¹ *ᵥ b
    have hz : H.A (ℓ + 1) *ᵥ z = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    set x₁ := H.smooth (ℓ + 1) ν₁ b x
    set d := H.restr ℓ *ᵥ (b - H.A (ℓ + 1) *ᵥ x₁)
    -- `γ` coarse cycles from `0` return `(I - M_ℓ^γ) A_ℓ⁻¹ d`.
    have hcoarse : (H.multigridIterate ν₁ ν₂ γ ℓ d)^[γ] 0 =
        (1 - H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ) *ᵥ ((H.A ℓ)⁻¹ *ᵥ d) := by
      have h := Matrix.iterate_sub_eq_pow_mulVec (ih d) γ 0
      rw [zero_sub, Matrix.mulVec_neg, sub_eq_iff_eq_add] at h
      rw [h, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    -- The restricted residual is `-r_ℓ A_{ℓ+1} S^ν₁ (x - z)`.
    have hd : d = -((H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν₁) *ᵥ (x - z)) := by
      have hx₁ : x₁ = z + H.smoother (ℓ + 1) ^ ν₁ *ᵥ (x - z) :=
        eq_add_of_sub_eq' (H.smooth_sub_eq (ℓ + 1) ν₁ hz x)
      simp only [d, hx₁, Matrix.mulVec_add, hz, sub_add_cancel_left, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec]
    -- After the coarse-grid correction the error is `(I - p_ℓ (I - M_ℓ^γ) A_ℓ⁻¹ r_ℓ A_{ℓ+1}) S^ν₁`
    -- applied to `x - z`.
    have hcorr : x₁ + H.prol ℓ *ᵥ (H.multigridIterate ν₁ ν₂ γ ℓ d)^[γ] 0 - z =
        (1 - H.prol ℓ * (1 - H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ) * (H.A ℓ)⁻¹ * H.restr ℓ *
          H.A (ℓ + 1)) *ᵥ (H.smoother (ℓ + 1) ^ ν₁ *ᵥ (x - z)) := by
      rw [hcoarse, hd, add_sub_right_comm, H.smooth_sub_eq (ℓ + 1) ν₁ hz]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← sub_eq_add_neg, ← Matrix.sub_mulVec]
      congr 1
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [multigridIterate_succ, H.smooth_sub_eq (ℓ + 1) ν₂ hz, hcorr, multigridMatrix_succ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- {lean}`k` multigrid cycles at level {lean}`ℓ` map the error $`x - A_{\mathcal{l}}^{-1} b` to
$`M_{\mathcal{l}}^k (x - A_{\mathcal{l}}^{-1} b)`, if every fine level matrix is invertible. -/
theorem iterate_multigridIterate_sub_eq (ν₁ ν₂ γ : ℕ) (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1)))
    (ℓ k : ℕ) (b x : Fin (H.size ℓ) → R) :
    (H.multigridIterate ν₁ ν₂ γ ℓ b)^[k] x - (H.A ℓ)⁻¹ *ᵥ b =
      H.multigridMatrix ν₁ ν₂ γ ℓ ^ k *ᵥ (x - (H.A ℓ)⁻¹ *ᵥ b) :=
  Matrix.iterate_sub_eq_pow_mulVec (H.multigridIterate_sub_eq ν₁ ν₂ γ hunit ℓ b) k x

end CommRing

end LevelHierarchy

end TauCeti
