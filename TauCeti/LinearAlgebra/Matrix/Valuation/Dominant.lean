/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Data.Finset.Max
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuation-diagonally dominant matrices

Over a ring $`R` with a valuation $`v : \operatorname{Valuation}(R, \Gamma_0)`, a matrix
$`A : \operatorname{Matrix}(n, n, R)` is *strictly row-diagonally dominant* if
$`v(A(i, j)) < v(A(i, i))` for all $`i \ne j`. At a maximizing index $`p` of $`v(x(j))`, ultrametric
dominance yields $`v((A x)(p)) = v(A(p, p)) \cdot v(x(p))`
({forward}`Valuation.map_mulVec_of_forall_lt_diag`) and uniform bounds
({forward}`Valuation.mul_le_of_forall_map_mulVec_le`). For $`z \cdot 1 + u` with
$`v(u(i, j)) < v(z)`, this gives shifted-scalar integrality descent
({forward}`Valuation.map_mul_le_of_map_mul_add_mulVec_le`,
{forward}`Valuation.map_le_one_of_map_mul_add_mulVec_le_one`, and
{forward}`Valuation.forall_map_le_one_of_map_mul_add_mulVec_le_one`).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), the file src/Lib/GaloisRep/Main/ThetaLift.lean (the source's lemma on membership in Ô).
-/

public section

open Matrix

namespace Valuation

section ShiftDiag

variable {R Γ₀ n : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [DecidableEq n]

/-- If {lean}`v (u i i) < v z`, then the $`(i, i)` entry of $`z \cdot 1 + u` has valuation
{lean}`v z`. -/
theorem map_smul_one_add_diag (v : Valuation R Γ₀) {z : R} {u : Matrix n n R} {i : n}
    (hu : v (u i i) < v z) : v ((z • (1 : Matrix n n R) + u) i i) = v z := by
  simpa [Matrix.one_apply] using v.map_add_eq_of_lt_left hu

/-- If {lean}`v (u i j) < v z` for all $`i, j`, then $`z \cdot 1 + u` is strictly row-diagonally
dominant. -/
theorem map_smul_one_add_lt_diag (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    (hu : ∀ i j, v (u i j) < v z) {i j : n} (hij : i ≠ j) :
    v ((z • (1 : Matrix n n R) + u) i j) < v ((z • (1 : Matrix n n R) + u) i i) := by
  rw [v.map_smul_one_add_diag (hu i i)]; simpa [Matrix.one_apply, hij] using hu i j

end ShiftDiag

section Ring

variable {R Γ₀ n : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] [Fintype n]

/-- At a row {lean}`p` where {lean}`A` is strictly diagonally dominant and {lean}`x` attains its
maximum valuation, {lean}`v ((A *ᵥ x) p) = v (A p p) * v (x p)`. -/
theorem map_mulVec_of_forall_lt_diag (v : Valuation R Γ₀) {A : Matrix n n R} {x : n → R} {p : n}
    (hdom : ∀ j, j ≠ p → v (A p j) < v (A p p)) (hmax : ∀ j, v (x j) ≤ v (x p)) :
    v ((A *ᵥ x) p) = v (A p p) * v (x p) := by
  classical
  rcases eq_or_ne (v (x p)) 0 with hxp | hxp
  · rw [hxp, mul_zero, mulVec, dotProduct]
    exact le_antisymm (v.map_sum_le fun j _ ↦ by
      rw [map_mul, le_antisymm ((hmax j).trans_eq hxp) zero_le, mul_zero]) zero_le
  · rw [mulVec, dotProduct, ← map_mul]
    refine v.map_sum_eq_of_lt (Finset.mem_univ p) fun j hj ↦ ?_
    rw [map_mul, map_mul]
    exact (mul_le_mul_right (hmax j) _).trans_lt
      (mul_lt_mul_of_pos_right (hdom j (by simpa using hj)) (pos_iff_ne_zero.mpr hxp))

/-- If {lean}`A` is strictly row-diagonally dominant with {lean}`c ≤ v (A i i)` for all {lean}`i`
and {lean}`v ((A *ᵥ x) i) ≤ b` for all {lean}`i`, then {lean}`c * v (x i) ≤ b` for all {lean}`i`. -/
theorem mul_le_of_forall_map_mulVec_le (v : Valuation R Γ₀) {A : Matrix n n R} {x : n → R}
    {c b : Γ₀} (hdom : ∀ i j, i ≠ j → v (A i j) < v (A i i)) (hc : ∀ i, c ≤ v (A i i))
    (hb : ∀ i, v ((A *ᵥ x) i) ≤ b) (i : n) : c * v (x i) ≤ b := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v (x j)) ⟨i, Finset.mem_univ i⟩
  exact ((mul_le_mul_right (hp i (Finset.mem_univ i)) c).trans (mul_le_mul_left (hc p) _)).trans
    ((v.map_mulVec_of_forall_lt_diag (fun j hj ↦ hdom p j hj.symm)
      (fun j ↦ hp j (Finset.mem_univ j))).symm.trans_le (hb p))

/-- If $`v(u(i, j)) < v(z)` for all $`i, j` and {lean}`v (z * x i + (u *ᵥ x) i) ≤ b` for all
{lean}`i`, then {lean}`v (z * x i) ≤ b` for all {lean}`i`. -/
theorem map_mul_le_of_map_mul_add_mulVec_le (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    {x : n → R} {b : Γ₀} (hu : ∀ i j, v (u i j) < v z)
    (hb : ∀ i, v (z * x i + (u *ᵥ x) i) ≤ b) (i : n) : v (z * x i) ≤ b := by
  classical
  rw [map_mul]
  exact v.mul_le_of_forall_map_mulVec_le (A := z • 1 + u)
    (fun _ _ hjk ↦ v.map_smul_one_add_lt_diag hu hjk)
    (fun j ↦ (v.map_smul_one_add_diag (hu j j)).ge)
    (fun j ↦ by simpa [add_mulVec, smul_mulVec, one_mulVec] using hb j) i

/-- If {lean}`1 < v z`, $`v(u(i, j)) \le 1` for all $`i, j`, and
{lean}`v (z * x i + (u *ᵥ x) i) ≤ 1` for all {lean}`i`, then {lean}`v (x i) ≤ 1` for all {lean}`i`.
-/
theorem map_le_one_of_map_mul_add_mulVec_le_one (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    {x : n → R} (hz : 1 < v z) (hu : ∀ i j, v (u i j) ≤ 1)
    (hb : ∀ i, v (z * x i + (u *ᵥ x) i) ≤ 1) (i : n) : v (x i) ≤ 1 :=
  ((one_mul _).symm.trans_le (mul_le_mul_left hz.le _)).trans
    ((map_mul v z (x i)).symm.trans_le
      (v.map_mul_le_of_map_mul_add_mulVec_le (fun j k ↦ (hu j k).trans_lt hz) hb i))

/-- Family-of-valuations integrality descent: if {lean}`v w (x i) ≤ 1` whenever {lean}`v w z ≤ 1`,
and at every {lean}`w` both {lean}`u` and {lean}`z * x i + (u *ᵥ x) i` have valuation $`\le 1`, then
{lean}`v w (x i) ≤ 1` everywhere. -/
theorem forall_map_le_one_of_map_mul_add_mulVec_le_one {ι : Type*} (v : ι → Valuation R Γ₀) {z : R}
    {u : Matrix n n R} {x : n → R} (hsmall : ∀ w, v w z ≤ 1 → ∀ i, v w (x i) ≤ 1)
    (hu : ∀ w i j, v w (u i j) ≤ 1) (hb : ∀ w i, v w (z * x i + (u *ᵥ x) i) ≤ 1)
    (w : ι) (i : n) : v w (x i) ≤ 1 :=
  (le_or_gt (v w z) 1).elim (fun hw ↦ hsmall w hw i)
    (fun hw ↦ (v w).map_le_one_of_map_mul_add_mulVec_le_one hw (hu w) (hb w) i)

end Ring

end Valuation
