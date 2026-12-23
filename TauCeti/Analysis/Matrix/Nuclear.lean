/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix nuclear-norm trace duality, orthogonal additivity, and low-rank decomposition

Matrix specializations of the operator-level nuclear-norm theory from
{module}`TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Basic`. The nuclear
norm of a rectangular matrix {forward_lean}`(A : Matrix m n 𝕜)` is represented directly as
{name}`TauCeti.UnitarilyInvariantSeminorm.nuclear` 𝕜 ({name}`EuclideanSpace` 𝕜 n)
({name}`EuclideanSpace` 𝕜 m) applied to {name}`Matrix.toEuclideanLin` of $`A`, matching the
convention of {module -checked}`TauCeti.Analysis.Matrix.SingularValues` without introducing a second
definition.

Because the scoped namespace Matrix.Norms.L2Operator and the scoped namespace Matrix.Norms.Frobenius
provide competing scoped {name}`Norm` instances on {forward_lean}`Matrix m n 𝕜`, trace-duality
theorem statements open the scoped namespace Matrix.Norms.L2Operator (so $`\|A\|` is the
$`\mathcal{l}^2` operator norm and the Frobenius pairing is written explicitly as
$`\operatorname{tr}(A^H B)` or $`\sum_i \sum_j \overline{A_{ij}} B_{ij}`), whereas low-rank
decomposition theorem statements open the scoped namespace Matrix.Norms.Frobenius (so $`\|\Delta\|`
is the Frobenius norm and Frobenius orthogonality is
$`\langle \Delta_1, \Delta_2 \rangle_{\Bbbk} = 0`).

## Main declarations

* {forward}`Matrix.nuclear_toEuclideanLin_conjTranspose`,
  {forward}`Matrix.nuclear_toEuclideanLin_vecMulVec`: conjugate-transpose invariance and the nuclear
  norm of a rank-one outer product.
* {forward}`Matrix.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear`,
  {forward}`Matrix.norm_trace_conjTranspose_mul_le_nuclear_mul_l2_opNorm`,
  {forward}`Matrix.norm_sum_conj_mul_le_l2_opNorm_mul_nuclear`,
  {forward}`Matrix.abs_sum_mul_le_l2_opNorm_mul_nuclear`: matrix trace duality
  $`\|\operatorname{tr}(A^H B)\| \le \|A\| \, \|B\|_1` and its entrywise and real forms.
* {forward}`Matrix.exists_l2_opNorm_le_one_trace_conjTranspose_mul_eq_nuclear`,
  {forward}`Matrix.exists_nuclear_le_one_trace_conjTranspose_mul_eq_l2_opNorm`: attainment of matrix
  trace duality for both the nuclear norm and the $`\mathcal{l}^2` operator norm.
* {forward}`Matrix.nuclear_toEuclideanLin_add_of_twoSidedOrthogonal`:
  $`\|A + B\|_1 = \|A\|_1 + \|B\|_1` whenever $`A^H B = 0` and $`A B^H = 0`.
* {forward}`Matrix.exists_lowRank_decomposition`:
  Wainwright's low-rank tangent–normal decomposition for matrices of rank at most $`r`.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press,
  2013, Section 7.4.
* M. J. Wainwright, _High-Dimensional Statistics: A Non-Asymptotic Viewpoint_, Cambridge
  University Press, 2019, Section 10.2.1.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix
open TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {m : Type*} [Fintype m]

/-- Taking the conjugate transpose preserves the nuclear norm of a matrix. -/
theorem nuclear_toEuclideanLin_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) :
    nuclear 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n) Aᴴ.toEuclideanLin =
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, nuclear_apply, LinearMap.singularValues_adjoint,
    ← nuclear_apply]

/-- The nuclear norm of a rank-one outer product $`u v^H` is $`\|u\| \cdot \|v\|`. -/
@[simp]
theorem nuclear_toEuclideanLin_vecMulVec (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (vecMulVec u.ofLp (star v.ofLp)).toEuclideanLin = ‖u‖ * ‖v‖ := by
  have h : (vecMulVec u.ofLp (star v.ofLp)).toEuclideanLin =
      (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by
    have hsymm := InnerProductSpace.symm_toEuclideanLin_rankOne u v
    exact ((LinearEquiv.symm_apply_eq toEuclideanLin).mp hsymm).symm
  rw [h, nuclear_rankOne]

/-! ### Trace duality -/

section TraceDuality

open scoped Matrix.Norms.L2Operator

/-- *Matrix trace duality*: $`\|\operatorname{tr}(A^H B)\| \le \|A\| \cdot \|B\|_1`. -/
theorem norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤
      ‖A‖ * nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin := by
  rw [← trace_adjoint_comp_toEuclideanLin, ← opNorm_toEuclideanLin]
  exact norm_trace_adjoint_comp_le_opNorm_mul_nuclear A.toEuclideanLin B.toEuclideanLin

/-- *Matrix trace duality (symmetric form)*:
$`\|\operatorname{tr}(A^H B)\| \le \|A\|_1 \cdot \|B\|`. -/
theorem norm_trace_conjTranspose_mul_le_nuclear_mul_l2_opNorm (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin * ‖B‖ := by
  rw [← trace_adjoint_comp_toEuclideanLin, ← opNorm_toEuclideanLin]
  exact norm_trace_adjoint_comp_le_nuclear_mul_opNorm A.toEuclideanLin B.toEuclideanLin

/-- *Entrywise matrix trace duality*:
$`\left\|\sum_i \sum_j \overline{A_{ij}} B_{ij}\right\| \le \|A\| \cdot \|B\|_1`. -/
theorem norm_sum_conj_mul_le_l2_opNorm_mul_nuclear (A B : Matrix m n 𝕜) :
    ‖∑ i, ∑ j, conj (A i j) * B i j‖ ≤
      ‖A‖ * nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin := by
  have htr : ∑ i, ∑ j, conj (A i j) * B i j = (Aᴴ * B).trace := by
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rw [htr]
  exact norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear A B

/-- *Real entrywise matrix trace duality*:
$`\left|\sum_i \sum_j A_{ij} B_{ij}\right| \le \|A\| \cdot \|B\|_1`. -/
theorem abs_sum_mul_le_l2_opNorm_mul_nuclear (A B : Matrix m n ℝ) :
    |∑ i, ∑ j, A i j * B i j| ≤
      ‖A‖ * nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) B.toEuclideanLin := by
  simpa only [Real.norm_eq_abs, conj_trivial] using
    norm_sum_conj_mul_le_l2_opNorm_mul_nuclear A B

/-- *Attainment of matrix trace duality for the nuclear norm*: every matrix {lean}`B` admits a
matrix $`U` with $`\|U\| \le 1` and $`\operatorname{tr}(U^H B) = \|B\|_1`. -/
theorem exists_l2_opNorm_le_one_trace_conjTranspose_mul_eq_nuclear (B : Matrix m n 𝕜) :
    ∃ U : Matrix m n 𝕜, ‖U‖ ≤ 1 ∧
      (Uᴴ * B).trace =
        (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin : 𝕜) := by
  obtain ⟨Uop, hU_norm, _, _, hU_tr⟩ :=
    exists_opNorm_le_one_trace_adjoint_comp_eq_nuclear B.toEuclideanLin
  refine ⟨toEuclideanLin.symm Uop, ?_, ?_⟩
  · rw [← opNorm_toEuclideanLin, toEuclideanLin.apply_symm_apply]
    exact hU_norm
  · rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin.apply_symm_apply]
    exact hU_tr

/-- *Attainment of matrix trace duality for the $`\mathcal{l}^2` operator norm*: every matrix
{lean}`A` admits a matrix $`B` with $`\|B\|_1 \le 1` and $`\operatorname{tr}(A^H B) = \|A\|`. -/
theorem exists_nuclear_le_one_trace_conjTranspose_mul_eq_l2_opNorm (A : Matrix m n 𝕜) :
    ∃ B : Matrix m n 𝕜,
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin ≤ 1 ∧
      (Aᴴ * B).trace = (‖A‖ : 𝕜) := by
  obtain ⟨Bop, hB_norm, hB_tr⟩ :=
    exists_nuclear_le_one_trace_adjoint_comp_eq_opNorm A.toEuclideanLin
  refine ⟨toEuclideanLin.symm Bop, ?_, ?_⟩
  · rw [toEuclideanLin.apply_symm_apply]
    exact hB_norm
  · rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin.apply_symm_apply, hB_tr,
      opNorm_toEuclideanLin]

end TraceDuality

/-! ### Orthogonal additivity and low-rank decomposition -/

/-- *Orthogonal additivity of the matrix nuclear norm*: if {lean}`Aᴴ * B = 0` and
{lean}`A * Bᴴ = 0`, then $`\|A + B\|_1 = \|A\|_1 + \|B\|_1`. -/
theorem nuclear_toEuclideanLin_add_of_twoSidedOrthogonal {A B : Matrix m n 𝕜}
    (h₁ : Aᴴ * B = 0) (h₂ : A * Bᴴ = 0) :
    nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (A + B).toEuclideanLin =
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin +
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) B.toEuclideanLin := by
  classical
  have h₁' : LinearMap.adjoint A.toEuclideanLin ∘ₗ B.toEuclideanLin = 0 := by
    rw [← toEuclideanLin_conjTranspose_mul, h₁, map_zero]
  have h₂' : A.toEuclideanLin ∘ₗ LinearMap.adjoint B.toEuclideanLin = 0 := by
    rw [← toEuclideanLin_mul_conjTranspose, h₂, map_zero]
  rw [map_add]
  exact nuclear_add_of_twoSidedOrthogonal h₁' h₂'

section LowRankDecomposition

open scoped Matrix.Norms.Frobenius

/-- *Wainwright's low-rank matrix decomposition*: if {lean}`Θ.rank ≤ r`, then every perturbation
{lean}`Δ : Matrix m n 𝕜` decomposes as $`\Delta = \Delta_1 + \Delta_2` where
$`\operatorname{rank}(\Delta_1) \le 2 r`, $`\Theta^H \Delta_2 = 0`, $`\Theta \Delta_2^H = 0`,
$`\langle \Delta_1, \Delta_2 \rangle_{\Bbbk} = 0`,
$`\|\Theta\|_1 + \|\Delta_2\|_1 - \|\Delta_1\|_1 \le \|\Theta + \Delta\|_1`, and
$`\|\Delta_1\|_1 \le \sqrt{2 r} \cdot \|\Delta\|` (Frobenius norm). -/
theorem exists_lowRank_decomposition {r : ℕ} {Θ : Matrix m n 𝕜}
    (hΘ : Θ.rank ≤ r) (Δ : Matrix m n 𝕜) :
    ∃ Δ₁ Δ₂ : Matrix m n 𝕜,
      Δ₁ + Δ₂ = Δ ∧
      Δ₁.rank ≤ 2 * r ∧
      Θᴴ * Δ₂ = 0 ∧
      Θ * Δ₂ᴴ = 0 ∧
      ⟪Δ₁, Δ₂⟫_𝕜 = 0 ∧
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Θ.toEuclideanLin +
          nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Δ₂.toEuclideanLin -
          nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Δ₁.toEuclideanLin ≤
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (Θ + Δ).toEuclideanLin ∧
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) Δ₁.toEuclideanLin ≤
        √(2 * (r : ℝ)) * ‖Δ‖ := by
  classical
  obtain ⟨L₁, L₂, hsum, hrank, h1, h2, htr, hdec, hnuc⟩ :=
    TauCeti.UnitarilyInvariantSeminorm.exists_lowRank_decomposition
      (rank_eq_finrank_range_toEuclideanLin Θ ▸ hΘ) Δ.toEuclideanLin
  refine ⟨toEuclideanLin.symm L₁, toEuclideanLin.symm L₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_add, hsum, toEuclideanLin.symm_apply_apply]
  · rw [rank_eq_finrank_range_toEuclideanLin, LinearEquiv.apply_symm_apply]
    exact hrank
  · apply toEuclideanLin.injective
    rw [toEuclideanLin_conjTranspose_mul, map_zero, LinearEquiv.apply_symm_apply]
    exact h1
  · apply toEuclideanLin.injective
    rw [toEuclideanLin_mul_conjTranspose, map_zero, LinearEquiv.apply_symm_apply]
    exact h2
  · rw [frobenius_inner_eq_trace_conjTranspose_mul, ← trace_adjoint_comp_toEuclideanLin,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact htr
  · rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_add]
    exact hdec
  · rw [LinearEquiv.apply_symm_apply, ← frobenius_toEuclideanLin Δ]
    exact hnuc

end LowRankDecomposition

end Matrix
