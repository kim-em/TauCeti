/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.MultiIndexChoose
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete norm of order $`r` on the lattice

For $`r : \mathbb{N}` the discrete norm of order $`r` of a state $`v` is
$`E_r(v) = \Sigma_{|\alpha| \le r} \|D_+^{\alpha} v\|_h`
({forward_lean (ns := TauCeti.SymmetricHyperbolic.LatticeGrid)}`higherGridNorm h r v`), the sum
running over the multi-indices $`\alpha : \operatorname{Fin}(n) \to \mathbb{N}` of order
$`|\alpha| = \Sigma_i \alpha_i \le r` ({forward_lean}`TauCeti.multiIndicesLE (Fin n) r`). It is
nonnegative
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.higherGridNorm_nonneg)}`higherGridNorm_nonneg`),
bounds every difference quotient of order at most $`r`
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_fwdQuotPow_le_higherGridNorm)}`gridNorm_fwdQuotPow_le_higherGridNorm`),
increases with $`r`
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.higherGridNorm_mono)}`higherGridNorm_mono`),
and for $`r = 0` it is the discrete norm
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.higherGridNorm_zero)}`higherGridNorm_zero`).

Reference: F. John, _Partial Differential Equations_, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- The discrete norm of order {lean}`r`, $`E_r(v) = \Sigma_{|\alpha| \le r} \|D_+^{\alpha} v\|_h`.
-/
noncomputable def higherGridNorm (h : ℝ) (r : ℕ) (v : State n N) : ℝ :=
  ∑ α ∈ multiIndicesLE (Fin n) r, gridNorm h (fwdQuotPow h α v)

/-- The defining formula of the discrete norm of order {lean}`r`. -/
theorem higherGridNorm_def (h : ℝ) (r : ℕ) (v : State n N) :
    higherGridNorm h r v = ∑ α ∈ multiIndicesLE (Fin n) r, gridNorm h (fwdQuotPow h α v) := by
  rw [higherGridNorm]

/-- The discrete norm of order {lean}`r` is nonnegative. -/
theorem higherGridNorm_nonneg (h : ℝ) (r : ℕ) (v : State n N) : 0 ≤ higherGridNorm h r v :=
  Finset.sum_nonneg fun _ _ ↦ gridNorm_nonneg h _

/-- Every difference quotient of order at most {lean}`r` is bounded by the discrete norm of order
{lean}`r`. -/
theorem gridNorm_fwdQuotPow_le_higherGridNorm (h : ℝ) {r : ℕ} {α : Fin n → ℕ}
    (hα : ∑ i, α i ≤ r) (v : State n N) : gridNorm h (fwdQuotPow h α v) ≤ higherGridNorm h r v :=
  Finset.single_le_sum (f := fun β ↦ gridNorm h (fwdQuotPow h β v))
    (fun _ _ ↦ gridNorm_nonneg h _) (mem_multiIndicesLE.2 hα)

/-- The discrete norms of increasing order increase. -/
theorem higherGridNorm_mono (h : ℝ) {r r' : ℕ} (hr : r ≤ r') (v : State n N) :
    higherGridNorm h r v ≤ higherGridNorm h r' v := by
  rw [higherGridNorm_def, higherGridNorm_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun α hα ↦ mem_multiIndicesLE.2 ((mem_multiIndicesLE.1 hα).trans hr))
    fun _ _ _ ↦ gridNorm_nonneg h _

/-- The discrete norm of order $`0` is the discrete norm. -/
@[simp] theorem higherGridNorm_zero (h : ℝ) (v : State n N) :
    higherGridNorm h 0 v = gridNorm h v := by
  rw [higherGridNorm_def, multiIndicesLE_zero, Finset.sum_singleton, fwdQuotPow_zero_apply]

end TauCeti.SymmetricHyperbolic.LatticeGrid
