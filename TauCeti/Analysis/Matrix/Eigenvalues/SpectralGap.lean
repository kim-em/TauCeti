/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import scripts.DocRoles

set_option doc.verso true

/-!

# A spectral gap gives exponential decay of the connected correlation

## i. Overview

For a real symmetric matrix $`T` (a transfer matrix) with eigenvalues $`\mu_j` and eigen-coordinates
$`c_j`, the norm of the $`j`-th coordinate of $`x` (via {name}`WithLp.toLp`) in the basis
{name}`Matrix.IsHermitian.eigenvectorBasis` of $`hT`, $`x \cdot T^k x = \sum_j \mu_j^k c_j^2`. If
the vacuum $`i_0` is separated from the rest with $`0 \le \mu_j \le \lambda_1` for $`j \ne i_0`,
then the connected part $`x \cdot T^k x - \mu_{i_0}^k c_{i_0}^2` lies in
$`[0, \lambda_1^k (x \cdot x - c_{i_0}^2)]`. If in addition $`0 < \lambda_1 < \mu_{i_0}`, the
normalized connected part $`(x \cdot T^k x - \mu_{i_0}^k c_{i_0}^2) / \mu_{i_0}^k` is bounded above
by $`\exp(-\Delta(k), x \cdot x)`, with the gap $`\Delta = \log(\mu_{i_0} / \lambda_1)`.

## ii. Key results

- {forward}`Matrix.IsHermitian.connected_bounds` :
  $`0 \le x \cdot T^k x - \mu_{i_0}^k c_{i_0}^2 \le \lambda_1^k (x \cdot x - c_{i_0}^2)`.
- {forward}`Matrix.IsHermitian.connected_le_exp` :
  $`(x \cdot T^k x - \mu_{i_0}^k c_{i_0}^2) / \mu_{i_0}^k \le \exp(-\Delta k)\,(x \cdot x)`.

-/

public section

open Matrix Finset

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

/-- *The connected part is between $`0` and $`\lambda_1^k \|x_\perp\|^2`*: if every eigenvalue other
than the vacuum $`i_0` lies in $`[0, \lambda_1]`, then
$`0 \le x \cdot T^k x - \mu_{i_0}^k c_{i_0}^2 \le \lambda_1^k (x \cdot x - c_{i_0}^2)`. -/
theorem connected_bounds (hT : T.IsHermitian) (i0 : ι) {l1 : ℝ}
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ∧
      x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤
        l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := by
  have hsum : x ⬝ᵥ ((T ^ k) *ᵥ x) -
      hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 =
      ∑ j ∈ univ.erase i0, hT.eigenvalues j ^ k *
        ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j‖ ^ 2 := by
    rw [hT.dotProduct_pow_mulVec_eq_sum k x x]
    simp only [Real.norm_eq_abs, sq_abs, ← sq, Finset.sum_erase_eq_sub (Finset.mem_univ i0)]
  rw [hsum]
  constructor
  · exact sum_nonneg fun j hj ↦
      mul_nonneg (pow_nonneg (hlow j (Finset.ne_of_mem_erase hj)).1 _) (sq_nonneg _)
  · have hpar := hT.eigenvectorBasis.sum_erase_norm_repr_sq_eq (WithLp.toLp 2 x) i0
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      simpa [RCLike.ofReal_real_eq_id] using
        (EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 x)).symm
    rw [hnorm] at hpar
    rw [← hpar, Finset.mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have h := hlow j (Finset.ne_of_mem_erase hj)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 k) (sq_nonneg _)

/-- *The connected correlation decays exponentially with the gap*: if $`0 < \lambda_1 < \mu_{i_0}`
and every other eigenvalue satisfies $`0 \le \mu_j \le \lambda_1` ($`j \ne i_0`), then with
$`\Delta = \log(\mu_{i_0} / \lambda_1)` the connected part of $`x \cdot T^k x`, relative to
$`\mu_{i_0}^k`, is at most $`\exp(-\Delta(k), x \cdot x)`. -/
theorem connected_le_exp (hT : T.IsHermitian) (i0 : ι) {l1 : ℝ} (hl1 : 0 < l1)
    (hgap : l1 < hT.eigenvalues i0)
    (hlow : ∀ j, j ≠ i0 → 0 ≤ hT.eigenvalues j ∧ hT.eigenvalues j ≤ l1) (k : ℕ)
    (x : ι → ℝ) :
    (x ⬝ᵥ ((T ^ k) *ᵥ x) -
        hT.eigenvalues i0 ^ k * ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) /
        hT.eigenvalues i0 ^ k ≤
      Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) * (x ⬝ᵥ x) := by
  have hμ : 0 < hT.eigenvalues i0 := hl1.trans hgap
  have h := (hT.connected_bounds i0 hlow k x).2
  have hxx : x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2 ≤ x ⬝ᵥ x :=
    sub_le_self _ (sq_nonneg _)
  rw [div_le_iff₀ (pow_pos hμ k)]
  have hexp : Real.exp (-(Real.log (hT.eigenvalues i0 / l1) * k)) =
      (l1 / hT.eigenvalues i0) ^ k := by
    rw [← neg_mul, mul_comm, ← Real.log_inv, inv_div, Real.exp_natCast_mul,
      Real.exp_log (div_pos hl1 hμ)]
  rw [hexp]
  calc _ ≤ l1 ^ k * (x ⬝ᵥ x - ‖hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0‖ ^ 2) := h
    _ ≤ l1 ^ k * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hxx (pow_nonneg hl1.le _)
    _ = (l1 / hT.eigenvalues i0) ^ k * (x ⬝ᵥ x) * hT.eigenvalues i0 ^ k := by
        rw [div_pow]; field_simp

end Matrix.IsHermitian
