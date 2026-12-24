/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.DifferenceQuotient
import Mathlib.Algebra.Order.Sub.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the difference quotients of Friedrichs' scheme

* *Constant coefficients.* For constant $`A^i` and $`B`, the remainder is
  $`R_{\alpha} = -B D_+^{\alpha} v + D_+^{\alpha} g`
  ({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.Examples.friedrichsRemainder_const)}`friedrichsRemainder_const`),
  the translated operator $`P^{(\alpha)}` is $`P`, and $`D_+^{\alpha}` commutes with one step of the
  scheme, the source becoming $`D_+^{\alpha} g`
  ({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.Examples.fwdQuotPow_friedrichsStep_const)}`fwdQuotPow_friedrichsStep_const`).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

variable {n N : ℕ}

/-- *Constant coefficients.* For constant coefficients $`a_i = A_i` and $`b = B`, the remainder of
the differentiated scheme is $`R_{\alpha} = -B D_+^{\alpha} v + D_+^{\alpha} g`. -/
theorem friedrichsRemainder_const (h : ℝ) (α : Fin n → ℕ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (g v : State n N) :
    friedrichsRemainder h α (fun i _ ↦ A i) (fun _ ↦ B) g v =
      -fieldMulVec (fun _ ↦ B) (fwdQuotPow h α v) + fwdQuotPow h α g := by
  have hz (β : Fin n → ℕ) (hβ : β ∈ Finset.Iio α) : α - β ≠ 0 := fun h0 ↦
    (Finset.mem_Iio.1 hβ).not_ge (tsub_eq_zero_iff_le.1 h0)
  rw [friedrichsRemainder_def, Finset.sum_eq_zero fun β hβ ↦ by
    ext j : 1
    simp [hz β hβ]]
  ext j : 1
  simp [translate_apply]

/-- *Constant coefficients.* For constant coefficients, $`D_+^{\alpha}` commutes with one step of
Friedrichs' scheme, the source {lean}`g` becoming $`D_+^{\alpha} g`. -/
theorem fwdQuotPow_friedrichsStep_const (h k : ℝ) (α : Fin n → ℕ)
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin N) ℝ) (g v : State n N) :
    fwdQuotPow h α (friedrichsStep h k (fun i _ ↦ A i) (fun _ ↦ B) g v) =
      friedrichsStep h k (fun i _ ↦ A i) (fun _ ↦ B) (fwdQuotPow h α g) (fwdQuotPow h α v) := by
  have hA : (fun i ↦ translate (fun l ↦ (α l : ℤ)) fun _ ↦ A i) = fun i _ ↦ A i := by
    funext i j
    rw [translate_apply]
  rw [fwdQuotPow_friedrichsStep, friedrichsRemainder_const, friedrichsStep_def, hA,
    neg_add_eq_sub]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
