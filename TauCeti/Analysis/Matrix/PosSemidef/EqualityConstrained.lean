/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.Filter.Extr
import TauCeti.Analysis.Matrix.EqualityConstrained
import TauCeti.LinearAlgebra.Matrix.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Convex quadratics under linear equality constraints

For a real positive semidefinite matrix $`K`, a real matrix $`F` and vectors $`k`, $`f_0`, this file
treats the minimization of the convex quadratic $`v \mapsto v^T K v - 2 v^T k` over the affine set
$`F^T v = f_0`, through the bordered linear system

  $`K w + F \mu = k`, $`F^T w = f_0`

in the unknowns $`w` and the multiplier $`\mu`. No assumption is made on the ranks of $`K` and $`F`.
In statistics this is the system of generalized least squares and of universal kriging.

## Main results

* {forward}`Matrix.PosSemidef.isMinOn_dotProduct_mulVec_sub_iff`: a point $`w` of the affine set
  $`F^T v = f_0` minimizes the quadratic on that set if and only if $`K w + F \mu = k` for some
  $`\mu`.
* {forward}`Matrix.PosSemidef.exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq`: the bordered
  system has a solution whenever $`k` is in the range of $`K` and $`f_0` in the range of $`F^T`.
* {forward}`Matrix.PosSemidef.det_borderedMatrix_ne_zero_iff`: the bordered matrix
  $`[[K, F], [F^T, 0]]` is nonsingular if and only if $`F` has full column rank and
  $`\ker K \cap \ker F^T = 0`; {forward}`Matrix.PosDef.det_borderedMatrix_ne_zero`: this holds for
  positive definite $`K` and $`F` of full column rank.
* {forward}`Matrix.PosDef.isUnit_det_transpose_mul_inv_mul`: $`F^T K^{-1} F` is nonsingular for
  positive definite $`K` and $`F` of full column rank.

The proofs are adapted from the source's BLUP characterization theorem (isBLUP\_iff), the source's
kriging-system existence theorem (exists\_krigingSystem),
{forward (full := Matrix.PosSemidef.det_borderedMatrix_ne_zero_iff)}`det_borderedMatrix_ne_zero_iff`
and the source's positive-definite nonvanishing lemma for the bordered determinant in
[MSSS/Geostatistics/Kriging.lean](https://github.com/bjbraams/lean-MSSS/blob/main/MSSS/Geostatistics/Kriging.lean)
of B. Braams, [bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`), where they are stated for covariance matrices.

The first-order condition follows from {name}`Matrix.isMinOn_dotProduct_mulVec_sub_iff`, the
criterion for an arbitrary square matrix, by symmetry and positive semidefiniteness.

## References

* M. L. Stein, _Interpolation of Spatial Data: Some Theory for Kriging_, Springer Series in
  Statistics, Springer, 1999, §1.5, pp. 7–8.
* J.-P. Chilès, P. Delfiner, _Geostatistics: Modeling Spatial Uncertainty_, 2nd ed., Wiley,
  2012, p. 170 (nonsingularity of the bordered matrix for positive definite $`K`).
-/

public section

open Matrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace PosSemidef

variable {K : Matrix ι ι ℝ}

/-- *First-order condition for a convex quadratic under linear equality constraints*: for a real
positive semidefinite matrix {lean}`K` and a point {lean}`w` of the affine set $`F^T v = f_0`, the
quadratic $`v \mapsto v^T K v - 2 v^T k` is least at {lean}`w` on that set if and only if
$`K w + F \mu = k` for some multiplier $`\mu`. -/
theorem isMinOn_dotProduct_mulVec_sub_iff (hK : K.PosSemidef) (F : Matrix ι κ ℝ) (k : ι → ℝ)
    {f₀ : κ → ℝ} {w : ι → ℝ} (hw : Fᵀ *ᵥ w = f₀) :
    IsMinOn (fun v ↦ v ⬝ᵥ K *ᵥ v - 2 * (v ⬝ᵥ k)) {v | Fᵀ *ᵥ v = f₀} w ↔
      ∃ μ, K *ᵥ w + F *ᵥ μ = k := by
  have hKt : Kᵀ = K := hK.isHermitian.isSymm.eq
  rw [_root_.Matrix.isMinOn_dotProduct_mulVec_sub_iff K F k hw, hKt]
  constructor
  · intro h
    -- the residual `k - K w` is orthogonal to each direction of the affine set
    obtain ⟨μ, hμ⟩ := (mem_range_mulVecLin_iff_forall_vecMul_eq_zero F (k - K *ᵥ w)).2
      fun d hd ↦ by
        have h₁ := (h d (by rwa [mulVec_transpose])).1
        rw [add_mulVec, dotProduct_add] at h₁
        rw [dotProduct_sub]
        linarith
    rw [mulVecLin_apply] at hμ
    exact ⟨μ, by rw [hμ, add_sub_cancel]⟩
  · rintro ⟨μ, hμ⟩ d hd
    have hF : d ⬝ᵥ F *ᵥ μ = 0 := by rw [← dotProduct_transpose_mulVec, hd, dotProduct_zero]
    refine ⟨?_, by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg d⟩
    rw [add_mulVec, dotProduct_add, ← hμ, dotProduct_add, hF]
    ring

/-- The kernel of a symmetric bordered matrix with positive semidefinite leading block consists of
vectors whose components are annihilated separately by {lean}`K`, {lean}`F` and $`F^T`. -/
theorem fromBlocks_mulVec_eq_zero_iff (hK : K.PosSemidef) (F : Matrix ι κ ℝ)
    (u : ι → ℝ) (m : κ → ℝ) :
    fromBlocks K F Fᵀ 0 *ᵥ Sum.elim u m = 0 ↔
      K *ᵥ u = 0 ∧ F *ᵥ m = 0 ∧ Fᵀ *ᵥ u = 0 := by
  constructor
  · intro h
    have hl : K *ᵥ u + F *ᵥ m = 0 := by
      simpa [fromBlocks_mulVec] using congrArg (fun v ↦ v ∘ Sum.inl) h
    have hr : Fᵀ *ᵥ u = 0 := by
      simpa [fromBlocks_mulVec] using congrArg (fun v ↦ v ∘ Sum.inr) h
    have huF : u ⬝ᵥ F *ᵥ m = 0 := by
      rw [← dotProduct_transpose_mulVec, hr, dotProduct_zero]
    have hu : K *ᵥ u = 0 := hK.dotProduct_mulVec_zero_iff.1 (by
      simpa [dotProduct_add, huF] using congrArg (u ⬝ᵥ ·) hl)
    exact ⟨hu, by simpa [hu] using hl, hr⟩
  · rintro ⟨hu, hm, hr⟩
    simp [fromBlocks_mulVec, hu, hm, hr]

/-- *Nonsingularity of the bordered matrix*: for a real positive semidefinite matrix {lean}`K`, the
bordered matrix $`[[K, F], [F^T, 0]]` is nonsingular if and only if {lean}`F` has full column rank
and $`\ker K \cap \ker F^T = 0`. In particular it can be nonsingular for a singular {lean}`K`. -/
theorem det_borderedMatrix_ne_zero_iff [DecidableEq ι] [DecidableEq κ] (hK : K.PosSemidef)
    (F : Matrix ι κ ℝ) :
    (fromBlocks K F Fᵀ 0).det ≠ 0 ↔
      Function.Injective F.mulVec ∧ ∀ v, K *ᵥ v = 0 → Fᵀ *ᵥ v = 0 → v = 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  -- injectivity of `mulVec` is a trivial kernel of the linear map `mulVecLin`
  simp only [← coe_mulVecLin, injective_iff_map_eq_zero]
  simp only [coe_mulVecLin]
  constructor
  · intro h
    refine ⟨fun m hm ↦ ?_, fun u hu hFu ↦ ?_⟩
    · simpa using congrArg (· ∘ Sum.inr) (h (Sum.elim 0 m)
        ((hK.fromBlocks_mulVec_eq_zero_iff F 0 m).2 ⟨mulVec_zero _, hm, mulVec_zero _⟩))
    · simpa using congrArg (· ∘ Sum.inl) (h (Sum.elim u 0)
        ((hK.fromBlocks_mulVec_eq_zero_iff F u 0).2 ⟨hu, mulVec_zero _, hFu⟩))
  · rintro ⟨hF, hker⟩ v hv
    rw [← Sum.elim_comp_inl_inr v] at hv ⊢
    obtain ⟨hu, hm, hr⟩ := (hK.fromBlocks_mulVec_eq_zero_iff F _ _).1 hv
    rw [hker _ hu hr, hF _ hm, Sum.elim_zero_zero]

/-- *Solvability of the bordered system*: for a real positive semidefinite matrix {lean}`K`, the
system $`K w + F \mu = k`, $`F^T w = f_0` has a solution whenever {lean}`k` is in the range of
{lean}`K` and {lean}`f₀` in the range of $`F^T`, whatever the ranks of {lean}`K` and {lean}`F`. -/
theorem exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq (hK : K.PosSemidef)
    (F : Matrix ι κ ℝ) {k : ι → ℝ} {f₀ : κ → ℝ} (hk : ∃ v, K *ᵥ v = k)
    (hf : ∃ w, Fᵀ *ᵥ w = f₀) : ∃ w μ, K *ᵥ w + F *ᵥ μ = k ∧ Fᵀ *ᵥ w = f₀ := by
  obtain ⟨v₀, rfl⟩ := hk
  obtain ⟨w₀, rfl⟩ := hf
  have hKt : Kᵀ = K := hK.isHermitian.isSymm.eq
  -- the right side is orthogonal to the kernel of the symmetric bordered matrix
  obtain ⟨y, hy⟩ := (mem_range_mulVecLin_iff_forall_vecMul_eq_zero (fromBlocks K F Fᵀ 0)
    (Sum.elim (K *ᵥ v₀) (Fᵀ *ᵥ w₀))).2 fun d hd ↦ by
      rw [← mulVec_transpose] at hd
      have hB : (fromBlocks K F Fᵀ 0)ᵀ = fromBlocks K F Fᵀ 0 := by
        simp [fromBlocks_transpose, hKt]
      rw [hB, ← Sum.elim_comp_inl_inr d] at hd
      obtain ⟨hu, hm, _⟩ := (hK.fromBlocks_mulVec_eq_zero_iff F _ _).1 hd
      rw [← Sum.elim_comp_inl_inr d, sumElim_dotProduct_sumElim]
      have horth : (d ∘ Sum.inl) ⬝ᵥ K *ᵥ v₀ = 0 := by
        rw [← dotProduct_transpose_mulVec]
        simp [hKt, hu]
      simp [horth, dotProduct_transpose_mulVec, hm]
  rw [mulVecLin_apply, fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_eq_iff] at hy
  exact ⟨y ∘ Sum.inl, y ∘ Sum.inr, hy⟩

end PosSemidef

/-- The bordered matrix $`[[K, F], [F^T, 0]]` is nonsingular for a real positive definite matrix
{lean}`K` and a matrix {lean}`F` of full column rank. -/
theorem PosDef.det_borderedMatrix_ne_zero [DecidableEq ι] [DecidableEq κ] {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {F : Matrix ι κ ℝ} (hF : Function.Injective F.mulVec) :
    (fromBlocks K F Fᵀ 0).det ≠ 0 :=
  (hK.posSemidef.det_borderedMatrix_ne_zero_iff F).2
    ⟨hF, fun _ hv _ ↦ hK.mulVec_injective (hv.trans (mulVec_zero _).symm)⟩

/-- $`F^T K^{-1} F` is nonsingular for a real positive definite {lean}`K` and a matrix {lean}`F` of
full column rank. -/
theorem PosDef.isUnit_det_transpose_mul_inv_mul [DecidableEq ι] [DecidableEq κ]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) {F : Matrix ι κ ℝ} (hF : Function.Injective F.mulVec) :
    IsUnit (Fᵀ * K⁻¹ * F).det :=
  (isUnit_iff_isUnit_det _).1 (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hK.inv.conjTranspose_mul_mul_same hF).isUnit)

end Matrix
