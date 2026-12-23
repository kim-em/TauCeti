/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Matrix.MatrixFunction
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Resolvent
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Matrix.Block.Resolvent
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm
import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import TauCeti.MeasureTheory.Integral.Circle.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy integral formula for matrix functions

For a function $`f` holomorphic on a disc and continuous on its closure, and a complex matrix $`A`
with its spectrum in the disc, the matrix function $`f(A)` ({name}`TauCeti.matrixFunction`) is the
entrywise contour integral $`(2\pi i)^{-1} \oint f(z) (z I - A)^{-1} \, dz` over the boundary circle
({forward}`TauCeti.matrixFunction_eq_circleIntegral`).

The proof goes through the Jordan form $`A = Z J Z^{-1}`. The resolvent of a Jordan block
$`J_k(\mu)` is the upper triangular Toeplitz matrix of the powers $`(z - \mu{)^{-1}}^{j + 1}`
({name}`TauCeti.inv_smul_one_sub_jordanBlock_apply`), so the Cauchy formula for derivatives gives
the Toeplitz matrix of the jet of $`f` at $`\mu`, which is $`f(J_k(\mu))`
({forward}`TauCeti.circleIntegral_mul_inv_smul_one_sub_jordanBlock`). The resolvent of $`A` is
$`Z (z I - J)^{-1} Z^{-1}`, block by block, and entrywise circle integrals commute with these
operations.

## Main results

* {forward}`TauCeti.circleIntegral_mul_inv_smul_one_sub_jordanBlock`: the Cauchy integral at a
  Jordan block.
* {forward}`TauCeti.matrixFunction_eq_circleIntegral`: the Cauchy integral formula for $`f(A)`.
* {forward}`TauCeti.circleIntegrable_apply`: the entries of a matrix function continuous on a circle
  are integrable on it.
* {forward}`TauCeti.of_circleIntegral_inv_smul_one_sub`,
  {forward}`TauCeti.of_circleIntegral_inv_smul_one_sub_eq_zero`: the circle integral of the
  resolvent $`(z I - A)^{-1}` is $`2\pi i I` when the spectrum of $`A` lies in the disc, and $`0`
  when it lies outside the closed disc.

## References

* N. J. Higham, _Functions of Matrices: Theory and Computation_, SIAM, 2008, Def. 1.11 and
  Thm. 1.12, p. 8.
* W. Hackbusch, _Hierarchical Matrices: Algorithms and Analysis_, Springer, 2015, Lemma 14.8,
  p. 358.
-/

public section

open Matrix Complex Metric Real

namespace TauCeti

section CircleIntegral

/-- Entrywise circle integrals commute with multiplication by constant matrices. -/
theorem of_circleIntegral_mul_mul {l m o p : Type*} [Fintype m] [Fintype o] (Z : Matrix l m ℂ)
    (W : Matrix o p ℂ) {H : ℂ → Matrix m o ℂ} {c : ℂ} {R : ℝ}
    (hH : ∀ a b, CircleIntegrable (fun z ↦ H z a b) c R) :
    (of fun i j ↦ ∮ z in C(c, R), (Z * H z * W) i j) =
      Z * (of fun i j ↦ ∮ z in C(c, R), H z i j) * W := by
  ext i j
  have h : ∀ z, (Z * H z * W) i j = ∑ b, ∑ a, (Z i a * W b j) * H z a b := fun z ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hI : ∀ a b (w : ℂ), CircleIntegrable (fun z ↦ w * H z a b) c R := fun a b w ↦ by
    exact (hH a b).const_smul (a := w)
  simp only [of_apply, h]
  rw [circleIntegral.integral_fun_sum fun b _ ↦ CircleIntegrable.fun_sum _ fun a _ ↦ hI a b _]
  simp only [Matrix.mul_apply, of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [circleIntegral.integral_fun_sum fun a _ ↦ hI a b _]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [circleIntegral.integral_const_mul]; ring

/-- Entrywise circle integrals commute with subtraction. -/
theorem of_circleIntegral_sub {l m : Type*} {F G : ℂ → Matrix l m ℂ} {c : ℂ} {R : ℝ}
    (hF : ∀ i j, CircleIntegrable (fun z ↦ F z i j) c R)
    (hG : ∀ i j, CircleIntegrable (fun z ↦ G z i j) c R) :
    (of fun i j ↦ ∮ z in C(c, R), (F z - G z) i j) =
      (of fun i j ↦ ∮ z in C(c, R), F z i j) - of fun i j ↦ ∮ z in C(c, R), G z i j := by
  ext i j
  simp only [of_apply, Matrix.sub_apply]
  exact circleIntegral.integral_sub (hF i j) (hG i j)

/-- The entries of a matrix-valued function that is continuous on a circle are integrable on it. -/
theorem circleIntegrable_apply {l m : Type*} {F : ℂ → Matrix l m ℂ} {c : ℂ} {R : ℝ}
    (hF : ContinuousOn F (sphere c |R|)) (i : l) (j : m) :
    CircleIntegrable (fun z ↦ F z i j) c R :=
  ((continuous_id.matrix_elem i j).comp_continuousOn hF).circleIntegrable'

/-- Entrywise circle integrals commute with reindexed block diagonal matrices. -/
theorem of_circleIntegral_reindex_blockDiagonal' {ι : Type*} [DecidableEq ι]
    {m : ι → Type*} {n : Type*} (e : (Σ k, m k) ≃ n)
    (H : ℂ → ∀ k, Matrix (m k) (m k) ℂ) (c : ℂ) (R : ℝ) :
    (of fun i j ↦ ∮ z in C(c, R), reindex e e (blockDiagonal' (H z)) i j) =
      reindex e e (blockDiagonal' fun k ↦ of fun i j ↦ ∮ z in C(c, R), H z k i j) := by
  ext i j
  simp only [of_apply, reindex_apply, submatrix_apply, blockDiagonal'_apply]
  by_cases h : (e.symm i).1 = (e.symm j).1
  · simp [h]
  · simp [h, circleIntegral.integral_zero]

/-- On a circle through no eigenvalue, the entries of $`f(z) (z I - J_k(\mu))^{-1}` are integrable
for {lean}`f` continuous on the circle. -/
theorem circleIntegrable_mul_inv_smul_one_sub_jordanBlock_apply {f : ℂ → ℂ} {c μ : ℂ} {R : ℝ}
    {k : ℕ} (hf : ContinuousOn f (sphere c |R|)) (hμ : μ ∉ sphere c |R|) (i j : Fin k) :
    CircleIntegrable
      (fun z ↦ f z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock k μ)⁻¹ i j) c R := by
  simp only [inv_smul_one_sub_jordanBlock_apply]
  refine ContinuousOn.circleIntegrable' (hf.mul ?_)
  split_ifs
  · exact (ContinuousOn.inv₀ (f := fun z ↦ z - μ) (by fun_prop)
      fun z hz h ↦ hμ (sub_eq_zero.1 h ▸ hz)).pow _
  · exact continuousOn_const

/-- *The Cauchy integral at a Jordan block.* For {lean}`f` holomorphic on a disc and continuous on
its closure, and {lean}`μ` in the disc, $`(2\pi i)^{-1} \oint f(z) (z I - J_k(\mu))^{-1} \, dz`
(entrywise) is the Toeplitz matrix of the jet of {lean}`f` at {lean}`μ`, that is $`f(J_k(\mu))`: the
Cauchy formula for derivatives. -/
theorem circleIntegral_mul_inv_smul_one_sub_jordanBlock {f : ℂ → ℂ} {c μ : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hμ : μ ∈ ball c R) (k : ℕ) :
    (2 * π * I)⁻¹ • (of fun i j ↦ ∮ z in C(c, R),
        f z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - jordanBlock k μ)⁻¹ i j) =
      jetToeplitz k fun j ↦ iteratedDeriv j f μ := by
  have hR := pos_of_mem_ball hμ
  have hc : ContinuousOn f (closedBall c R) := by
    simpa [closure_ball c hR.ne'] using hf.continuousOn
  ext i j
  rw [Matrix.smul_apply, of_apply, jetToeplitz_apply, circleIntegral.integral_congr hR.le
    (g := fun z ↦ if i ≤ j then (1 / (z - μ) ^ ((j : ℕ) - i + 1)) • f z else 0) fun z _ ↦ ?_]
  · split_ifs
    · rw [circleIntegral_one_div_sub_pow_smul_of_differentiable_on_off_countable _
        Set.countable_empty hμ hc fun z hz ↦ hf.differentiableAt isOpen_ball hz.1,
        smul_eq_mul, smul_eq_mul]
      field_simp
    · rw [circleIntegral.integral_zero, smul_zero]
  · simp only [inv_smul_one_sub_jordanBlock_apply]
    split_ifs <;> simp [mul_comm]

/-- *The Cauchy integral formula for matrix functions.* Let {lean}`f` be holomorphic on a disc and
continuous on its closure, and let the spectrum of {lean}`A` lie in the disc. Then $`f(A)` is
$`(2\pi i)^{-1}` times the entrywise contour integral of $`f(z) (z I - A)^{-1}` over the boundary
circle.
-/
theorem matrixFunction_eq_circleIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hA : spectrum ℂ A ⊆ ball c R) :
    matrixFunction f A = (2 * π * I)⁻¹ •
      Matrix.of fun i j => ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j := by
  classical
  obtain ⟨p, m, μ, e, Z, hZ, hm, hAJ, hidx⟩ := exists_jordanForm A
  have hμ : ∀ k, μ k ∈ ball c R := fun k ↦ hA <| (jordanIndex_pos_iff A (μ k)).1 <| by
    rw [hidx]
    exact (hm k).trans_le (Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
  -- The eigenvalues are not on the circle of integration.
  have hμ' (k) : μ k ∉ sphere c |R| := by
    rw [abs_of_pos (pos_of_mem_ball (hμ k))]
    exact fun h ↦ (mem_ball.1 (hμ k)).ne (mem_sphere.1 h)
  have hsmul (w : ℂ) (B : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ) :
      w • (Z * reindex e e (blockDiagonal' B) * Z⁻¹) =
        Z * reindex e e (blockDiagonal' (w • B)) * Z⁻¹ := by
    simp [blockDiagonal'_smul, submatrix_smul]
  set H : ℂ → ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ := fun z k ↦
    f z • (z • (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) - jordanBlock (m k) (μ k))⁻¹ with hH_def
  have hint : (of fun i j ↦ ∮ z in C(c, R), f z * (z • (1 : Matrix n n ℂ) - A)⁻¹ i j) =
      of fun i j ↦ ∮ z in C(c, R), (Z * reindex e e (blockDiagonal' (H z)) * Z⁻¹) i j := by
    ext i j
    simp only [of_apply]
    have hR := pos_of_mem_ball (hμ (e.symm i).1)
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [← abs_of_pos hR] at hz
    rw [← smul_eq_mul, ← Matrix.smul_apply, hAJ,
      inv_smul_one_sub_conj_reindex_blockDiagonal' e hZ _ fun k ↦
        isUnit_smul_one_sub_jordanBlock fun h : z = μ k ↦ hμ' k (h ▸ hz),
      hsmul, hH_def, Pi.smul_def]
  have hH : ∀ a b, CircleIntegrable (fun z ↦ reindex e e (blockDiagonal' (H z)) a b) c R := by
    intro a b
    have hR := pos_of_mem_ball (hμ (e.symm a).1)
    simp only [reindex_apply, submatrix_apply, blockDiagonal'_apply]
    by_cases h : (e.symm a).1 = (e.symm b).1
    · simp only [h, ↓reduceDIte]
      have hs : sphere c |R| ⊆ closure (ball c R) := by
        rw [abs_of_pos hR, closure_ball c hR.ne']
        exact sphere_subset_closedBall
      exact circleIntegrable_mul_inv_smul_one_sub_jordanBlock_apply (hf.continuousOn.mono hs)
        (hμ' _) _ _
    · simp only [h, ↓reduceDIte]
      exact circleIntegrable_const 0 c R
  rw [matrixFunction_def, primaryFunction_eq_conj_blockDiagonal A _ m μ e hZ hAJ, hint,
    of_circleIntegral_mul_mul _ _ hH, of_circleIntegral_reindex_blockDiagonal', hsmul]
  refine congrArg (fun B ↦ Z * reindex e e (blockDiagonal' B) * Z⁻¹) ?_
  funext k
  simp only [hH_def, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact (circleIntegral_mul_inv_smul_one_sub_jordanBlock hf (hμ k) (m k)).symm

/-! ### The circle integral of the resolvent -/

section Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The entries of the resolvent $`(z I - A)^{-1}` are analytic at every point outside the spectrum
of {lean}`A`. -/
theorem analyticAt_inv_smul_one_sub_apply {A : Matrix n n ℂ} {z : ℂ} (hz : z ∉ spectrum ℂ A)
    (i j : n) : AnalyticAt ℂ (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A)⁻¹ i j) z := by
  refine AnalyticAt.matrix_inv_apply (fun i j ↦ ?_) ?_ i j
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det] at hz
    exact hz.ne_zero

/-- The resolvent $`z \mapsto (z I - A)^{-1}` is continuous on every set outside the spectrum of
{lean}`A`. -/
theorem continuousOn_inv_smul_one_sub {A : Matrix n n ℂ} {s : Set ℂ}
    (hs : ∀ z ∈ s, z ∉ spectrum ℂ A) :
    ContinuousOn (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - A)⁻¹) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j z hz ↦
    (analyticAt_inv_smul_one_sub_apply (hs z hz) i j).continuousAt.continuousWithinAt

/-- The entrywise integral of the resolvent $`(z I - A)^{-1}` over a circle around the spectrum of
{lean}`A` is $`2\pi i I`. -/
theorem of_circleIntegral_inv_smul_one_sub (A : Matrix n n ℂ) {c : ℂ} {R : ℝ}
    (hA : spectrum ℂ A ⊆ ball c R) :
    (of fun i j ↦ ∮ z in C(c, R), (z • (1 : Matrix n n ℂ) - A)⁻¹ i j) = (2 * π * I : ℂ) • 1 := by
  have h := matrixFunction_eq_circleIntegral A (f := fun _ ↦ 1) diffContOnCl_const hA
  rw [matrixFunction_const, map_one, eq_inv_smul_iff₀ two_pi_I_ne_zero] at h
  simpa only [one_mul] using h.symm

/-- If the spectrum of {lean}`B` lies outside a closed disc, the entrywise integral of the resolvent
$`(z I - B)^{-1}` over the boundary circle is $`0`. -/
theorem of_circleIntegral_inv_smul_one_sub_eq_zero (B : Matrix n n ℂ) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hB : Disjoint (spectrum ℂ B) (closedBall c R)) :
    (of fun i j ↦ ∮ z in C(c, R), (z • (1 : Matrix n n ℂ) - B)⁻¹ i j) = 0 := by
  ext i j
  have h (z) (hz : z ∈ closedBall c R) := analyticAt_inv_smul_one_sub_apply
    (hB.notMem_of_mem_right hz) i j
  exact circleIntegral_eq_zero_of_differentiable_on_off_countable hR Set.countable_empty
    (fun z hz ↦ (h z hz).continuousAt.continuousWithinAt)
    fun z hz ↦ (h z (ball_subset_closedBall hz.1)).differentiableAt

end Resolvent

end CircleIntegral

end TauCeti
