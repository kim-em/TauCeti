/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Contracting an endomorphism of $`\mathbb{R}^n` with a matrix

For a real $`n \times n` matrix $`A`, the contraction
$`H \mapsto \sum_{i,j} A_{ij} \langle H e_i, e_j \rangle` of endomorphisms $`H` of $`\mathbb{R}^n`
is a continuous linear functional. Applied to the Hessian of a function $`u`, it is the
non-divergence-form operator $`\sum_{i,j} A_{ij} \partial_i \partial_j u` with constant coefficients
$`A`.

## Main declarations

* {forward}`ContinuousLinearMap.abs_apply_single_single_le`,
  {forward}`ContinuousLinearMap.abs_apply_single_le`: the entries of a bilinear form or a covector
  on {forward_lean}`EuclideanSpace ℝ ι` at standard basis vectors are bounded by its norm.
* {forward}`Matrix.contraction`: the contraction with $`A`, as a continuous linear functional.
* {forward}`Matrix.contraction_add`, {forward}`Matrix.contraction_sub`,
  {forward}`Matrix.contraction_smul`: the contraction is linear in the matrix.
* {forward}`Matrix.contraction_one`: contraction with the identity matrix is the trace.
* {forward}`Matrix.contraction_apply_eq_traceCLM`: the contraction of $`H` with $`A` is the trace of
  $`A \circ H`, for $`A` acting on $`\mathbb{R}^n` ({name}`Matrix.toEuclideanCLM`).
* {forward}`Matrix.abs_contraction_le`: if every entry of $`M` is at most $`\varepsilon` in absolute
  value, then the contraction of $`H` with $`M` is at most $`n^2 \varepsilon \|H\|` in absolute
  value.
* {forward}`Matrix.abs_sum_sum_mul_apply_single_single_le`: the same bound for the contraction
  $`\sum_{i,j} M_{ij} B e_i e_j` of a continuous bilinear form $`B`, such as a second derivative.
* {forward}`Matrix.abs_sum_sum_mul_apply_single_single_le_sum_abs_mul`: if every entry $`B e_i e_j`
  is at most $`L` in absolute value, this contraction with $`A` is at most
  $`\left(\sum_{i,j} |A_{ij}|\right) L`.
* {forward}`Matrix.abs_sum_sum_mul_apply_single_le`: the contraction $`\sum_{i,j} A_{ij} (T e_j)_i`
  of an endomorphism $`T` is at most $`\left(\sum_{i,j} |A_{ij}|\right) \|T\|` in absolute value.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry $`B e_i e_j` of a bilinear form on {lean}`EuclideanSpace ℝ ι` at two vectors of the
standard basis is bounded by its norm. -/
theorem abs_apply_single_single_le (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (i j : ι) : |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖B‖ := by
  simpa using B.le_opNorm₂ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)

/-- An entry $`l e_i` of a covector on {lean}`EuclideanSpace ℝ ι` at a vector of the standard basis
is bounded by its norm. -/
theorem abs_apply_single_le (l : EuclideanSpace ℝ ι →L[ℝ] ℝ) (i : ι) :
    |l (EuclideanSpace.single i 1)| ≤ ‖l‖ := by
  simpa using l.le_opNorm (EuclideanSpace.single i (1 : ℝ))

end ContinuousLinearMap

namespace Matrix

open scoped InnerProductSpace

open TauCeti

variable {n : ℕ}

/-- The contraction $`H \mapsto \sum_{i,j} A_{ij} \langle H e_i, e_j \rangle` of an endomorphism of
$`\mathbb{R}^n` with a matrix {lean}`A`, as a continuous linear functional. -/
def contraction (A : Matrix (Fin n) (Fin n) ℝ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i 1))

/-- {lean}`Matrix.contraction A` evaluates to $`\sum_{i,j} A_{ij} \langle H e_i, e_j \rangle`. -/
@[simp]
theorem contraction_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    contraction A H = ∑ i, ∑ j, A i j *
      ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
  simp [contraction, real_inner_comm]

/-- The contraction is additive in the matrix. -/
@[simp]
theorem contraction_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    contraction (A + B) = contraction A + contraction B := by
  ext H
  simp [add_mul, Finset.sum_add_distrib]

/-- The contraction commutes with subtraction of matrices. -/
@[simp]
theorem contraction_sub (A B : Matrix (Fin n) (Fin n) ℝ) :
    contraction (A - B) = contraction A - contraction B := by
  ext H
  simp [sub_mul, Finset.sum_sub_distrib]

/-- The contraction is homogeneous in the matrix. -/
@[simp]
theorem contraction_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    contraction (c • A) = c • contraction A := by
  ext H
  simp [mul_assoc, Finset.mul_sum]

/-- The contraction of {lean}`H` with {lean}`A` is the trace of the composite $`A \circ H`, where
{lean}`A` acts on $`\mathbb{R}^n` as {lean}`Matrix.toEuclideanCLM (𝕜 := ℝ) A`:
$`\sum_{i,j} A_{ij} \langle H e_i, e_j \rangle = \operatorname{tr}(A \circ H)`.
-/
theorem contraction_apply_eq_traceCLM (A : Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    contraction A H =
      traceCLM ℝ (EuclideanSpace ℝ (Fin n)) (toEuclideanCLM (𝕜 := ℝ) A ∘L H) := by
  rw [contraction_apply, TauCeti.traceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulVec, dotProduct, real_inner_comm,
    EuclideanSpace.inner_single_left]

/-- Contraction with the identity matrix is the trace. -/
theorem contraction_one :
    contraction (1 : Matrix (Fin n) (Fin n) ℝ) = traceCLM ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext H
  rw [contraction_apply_eq_traceCLM]
  simp [Module.End.one_eq_id]

/-- If every entry of {lean}`M` is at most {lean}`ε` in absolute value, then
$`\left|\sum_{i,j} M_{ij} \langle H e_i, e_j \rangle\right| \le n^2 \varepsilon \|H\|`. -/
theorem abs_contraction_le {M : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hM : ∀ i j, |M i j| ≤ ε) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    |contraction M H| ≤ n ^ 2 * ε * ‖H‖ := by
  have h1 : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k => by simp
  rw [contraction_apply]
  calc |∑ i, ∑ j, M i j * ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ|
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε * ‖H‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (hM i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hM i j))
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [h1, mul_one]
        exact (H.le_opNorm_of_le (h1 i).le).trans_eq (mul_one _)
    _ = n ^ 2 * ε * ‖H‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- If every entry of {lean}`M` is at most {lean}`ε` in absolute value, then for a continuous
bilinear form {lean}`B` on {lean}`EuclideanSpace ℝ ι`,
$`\left|\sum_{i,j} M_{ij} B e_i e_j\right| \le (\operatorname{card} \iota)^2 \varepsilon \|B\|`.
Applied to the second derivative of a function, this bounds the principal part
$`\sum_{i,j} M_{ij} \partial_i \partial_j h` of a non-divergence-form operator by the operator norm
of the Hessian. -/
theorem abs_sum_sum_mul_apply_single_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {ε : ℝ} (hM : ∀ i j, |M i j| ≤ ε)
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    |∑ i, ∑ j, M i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      Fintype.card ι ^ 2 * ε * ‖B‖ := by
  calc |∑ i, ∑ j, M i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      ≤ ∑ _i : ι, ∑ _j : ι, ε * ‖B‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hM i j) (B.abs_apply_single_single_le i j) (abs_nonneg _)
          ((abs_nonneg _).trans (hM i j))
    _ = Fintype.card ι ^ 2 * ε * ‖B‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- If the entries $`B e_i e_j` of a continuous bilinear form on {lean}`EuclideanSpace ℝ ι`, such as
a second derivative, are at most {lean}`L` in absolute value, then the contraction
$`\sum_{i,j} A_{ij} B e_i e_j` is at most $`\left(\sum_{i,j} |A_{ij}|\right) L` in absolute value.
-/
theorem abs_sum_sum_mul_apply_single_single_le_sum_abs_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ)
    {B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ} {L : ℝ}
    (hB : ∀ i j, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ L) :
    |∑ i, ∑ j, A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      (∑ i, ∑ j, |A i j|) * L := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB i j) (abs_nonneg _)

/-- For an endomorphism {lean}`T` of {lean}`EuclideanSpace ℝ ι`, the contraction
$`\sum_{i,j} A_{ij} (T e_j)_i`, such as the principal part
$`\sum_{i,j} a^{ij} \partial_i \partial_j u` with {lean}`T` a Hessian operator, is at most
$`\left(\sum_{i,j} |A_{ij}|\right) \|T\|` in absolute value. -/
theorem abs_sum_sum_mul_apply_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    |∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i| ≤ (∑ i, ∑ j, |A i j|) * ‖T‖ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |T (EuclideanSpace.single j 1) i| ≤ ‖T (EuclideanSpace.single j 1)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) i
    _ ≤ ‖T‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp

end Matrix
