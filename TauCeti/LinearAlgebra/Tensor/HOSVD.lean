/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.LinearAlgebra.Tensor.Tucker
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The higher-order singular value decomposition

For a tensor $`T \colon \left(\prod_{i} \operatorname{Fin}(n(i))\right) \to \Bbbk` of order $`d`
over $`\mathbb{R}` or $`\mathbb{C}`, the squared Frobenius distance {name}`TauCeti.sqDist` is the
squared Frobenius norm of the difference of the mode-$`j` unfoldings, for every mode $`j`
({name}`TauCeti.sqDist_eq_frobenius_norm_modeUnfold_sub_sq`). Hence a star projection $`P` acting
along mode $`j` satisfies $`\|T - P \times_j W\|^2 \le \|T - P \times_j T\|^2 + \|T - W\|^2`
({forward}`TauCeti.sqDist_modeApply_le`).

Applying one star projection $`P(j)` along every mode, one mode at a time, gives the error bound of
simultaneous orthogonal projections,
$`\|T - (\bigotimes_j P(j))\, T\|^2 \le \sum_j \|T - P(j) \times_j T\|^2`
({forward}`TauCeti.sqDist_kronApply_le_of_isStarProjection`, and
{forward}`TauCeti.sqDist_kronApply_le` for $`P(j) = U(j)\, U(j)^{\mathsf{H}}` with orthonormal
columns). When the columns of $`U(j)` are eigenvectors of $`T_j T_j^{\mathsf{H}}` for the first
$`r(j)` squared singular values of the unfolding $`T_j`, each term is the squared tail of the
singular values of $`T_j` ({forward}`TauCeti.sqDist_modeApply_mul_conjTranspose_eq_tailSq`), which
is the error bound of the higher-order singular value decomposition,
{forward}`TauCeti.hosvd_projection_error_sq_le`.

By the Eckart–Young–Mirsky theorem, each tail is at most $`\|T - w\|^2` for every tensor $`w` in the
Tucker format $`r`, whose mode-$`j` unfolding has rank at most $`r(j)`, and it vanishes when $`r(j)`
is at least the rank of $`T_j`. Hence the HOSVD is quasi-optimal: its squared error is at most the
number of modes with $`r(j)` below the unfolding rank times the squared error of any tensor in the
Tucker format, {forward}`TauCeti.hosvd_quasi_optimal`.

## Main results

* {forward}`TauCeti.sqDist_modeApply_le`:
  $`\|T - P \times_j W\|^2 \le \|T - P \times_j T\|^2 + \|T - W\|^2` for a star projection $`P`.
* {forward}`TauCeti.sqDist_kronApply_le_of_isStarProjection`,
  {forward}`TauCeti.sqDist_kronApply_le`: simultaneous orthogonal projections,
  $`\|T - (\bigotimes_j P(j))\, T\|^2 \le \sum_j \|T - P(j) \times_j T\|^2`.
* {forward}`TauCeti.sqDist_modeApply_mul_conjTranspose_eq_tailSq`: the error of the projection onto
  leading left singular vectors of the mode-$`j` unfolding is the squared tail of its singular
  values.
* {forward}`TauCeti.hosvd_projection_error_sq_le`: the error of the higher-order singular value
  decomposition is at most the sum over the modes of the squared tails.
* {forward}`TauCeti.tailSq_modeUnfold_le_sqDist`: the squared tail of the mode-$`j` unfolding at
  $`k` is at most the squared distance to any tensor whose mode-$`j` unfolding has rank at most $`k`
  (Eckart–Young).
* {forward}`TauCeti.hosvd_quasi_optimal`: the squared error of the HOSVD is at most the number of
  modes with $`r(j)` below the unfolding rank times the squared distance to any tensor in the Tucker
  format $`r`.

The statements are adapted from B. Braams,
[bjbraams/lean-NASC](https://github.com/bjbraams/lean-NASC)
({url}`https://github.com/bjbraams/lean-NASC`), NASC/LowRankApproximation/Tensors.lean
({forward (full := TauCeti.hosvd_projection_error_sq_le)}`hosvd_projection_error_sq_le` and its
lemmas), here proved through the mode unfoldings and the Frobenius norm of matrices.

## References

* W. Hackbusch, _Tensor Spaces and Numerical Tensor Calculus_, Springer Series in Computational
  Mathematics 42, Springer, 2012: Lemma 4.123(b), p. 141, Theorem 10.3, (10.4b), p. 283, and
  Corollary 10.4, p. 284.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 : Type*} {d : ℕ} {n : Fin d → ℕ}

variable [RCLike 𝕜]

/-- A star projection {lean}`P` acting along mode {lean}`j`: the squared distance from {lean}`T` to
$`P \times_j W` is at most the squared distance from {lean}`T` to $`P \times_j T` plus the squared
distance from {lean}`T` to {lean}`W`. -/
theorem sqDist_modeApply_le (j : Fin d) {P : Matrix (Fin (n j)) (Fin (n j)) 𝕜}
    (hP : IsStarProjection P) (T W : (∀ i, Fin (n i)) → 𝕜) :
    sqDist T (modeApply j P W) ≤ sqDist T (modeApply j P T) + sqDist T W := by
  simp only [sqDist_eq_frobenius_norm_modeUnfold_sub_sq _ _ j, modeUnfold_modeApply]
  exact hP.frobenius_norm_sub_mul_sq_le _ _

/-- *Simultaneous orthogonal projections* (Hackbusch, Lemma 4.123(b)). For one star projection
$`P(j)` per mode, the squared distance from a tensor {lean}`T` to its image under all the $`P(j)` is
at most the sum over the modes of the squared distances from {lean}`T` to its image under a single
$`P(j)`: $`\|T - (\bigotimes_j P(j))\, T\|^2 \le \sum_j \|T - P(j) \times_j T\|^2`. -/
theorem sqDist_kronApply_le_of_isStarProjection (T : (∀ i, Fin (n i)) → 𝕜)
    (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (hP : ∀ j, IsStarProjection (P j)) :
    sqDist T (kronApply P T) ≤ ∑ j, sqDist T (modeApply j (P j) T) := by
  classical
  have key (S : Finset (Fin d)) : sqDist T (kronApply (fun j ↦ if j ∈ S then P j else 1) T) ≤
      ∑ j ∈ S, sqDist T (modeApply j (P j) T) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      -- Apply the projection of the new mode `i` after those of the modes in `S`.
      have hfac : (fun j ↦ if j ∈ insert i S then P j else 1) =
          fun j ↦ Pi.mulSingle (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) 𝕜) i (P i) j *
            (if j ∈ S then P j else 1) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      rw [hfac, ← kronApply_kronApply, kronApply_mulSingle, sum_insert hi]
      exact (sqDist_modeApply_le i (hP i) T _).trans (add_le_add_right ih _)
  simpa using key univ

/-- *Simultaneous orthogonal projections* onto the column spaces of frames $`U(j)` with
orthonormal columns: with $`P(j) = U(j)\, U(j)^{\mathsf{H}}`,
$`\|T - (\bigotimes_j P(j))\, T\|^2 \le \sum_j \|T - P(j) \times_j T\|^2`. -/
theorem sqDist_kronApply_le {r : Fin d → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (hU : ∀ j, (U j)ᴴ * U j = 1) :
    sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T) ≤
      ∑ j, sqDist T (modeApply j (U j * (U j)ᴴ) T) :=
  sqDist_kronApply_le_of_isStarProjection T _ fun j ↦
    (U j).isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one (hU j)

/-- If the columns of {lean}`U` are orthonormal and are eigenvectors of $`T_j T_j^{\mathsf{H}}` for
the first {lean}`r` squared singular values of the mode-{lean}`j` unfolding $`T_j`, then the squared
distance from {lean}`T` to its projection $`(U U^{\mathsf{H}}) \times_j T` is the squared tail
$`\sum_{i \ge r} \sigma_i(T_j)^2`. -/
theorem sqDist_modeApply_mul_conjTranspose_eq_tailSq (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d)
    {r : ℕ} (U : Matrix (Fin (n j)) (Fin r) 𝕜) (hU : Uᴴ * U = 1)
    (hmode : modeUnfold T j * (modeUnfold T j)ᴴ * U =
      U * Matrix.diagonal fun i : Fin r ↦
        (((toEuclideanLin (modeUnfold T j)).singularValues i ^ 2 : ℝ) : 𝕜)) :
    sqDist T (modeApply j (U * Uᴴ) T) = tailSq (modeUnfold T j) r := by
  rw [sqDist_eq_frobenius_norm_modeUnfold_sub_sq _ _ j, modeUnfold_modeApply]
  exact frobenius_norm_sub_mul_conjTranspose_mul_sq _ U hU hmode

/-- *The error of the higher-order singular value decomposition* (Hackbusch, Theorem 10.3, (10.4b)).
If, for every mode $`j`, the columns of $`U(j)` are orthonormal and are eigenvectors of
$`T_j T_j^{\mathsf{H}}` for the first $`r(j)` squared singular values of the mode-$`j` unfolding
$`T_j`, then the projections $`P(j) = U(j)\, U(j)^{\mathsf{H}}` satisfy
$`\|T - (\bigotimes_j P(j))\, T\|^2 \le \sum_j \sum_{i \ge r(j)} \sigma_i(T_j)^2`. -/
theorem hosvd_projection_error_sq_le {r : Fin d → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmode : ∀ j, modeUnfold T j * (modeUnfold T j)ᴴ * U j =
      U j * Matrix.diagonal (fun i : Fin (r j) ↦
        (((toEuclideanLin (modeUnfold T j)).singularValues i ^ 2 : ℝ) : 𝕜))) :
    sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T) ≤ ∑ j, tailSq (modeUnfold T j) (r j) :=
  (sqDist_kronApply_le T U hU).trans_eq <| sum_congr rfl fun j _ ↦
    sqDist_modeApply_mul_conjTranspose_eq_tailSq T j (U j) (hU j) (hmode j)

/-- *Eckart–Young along one mode.* For every tensor {lean}`w` whose mode-{lean}`j` unfolding has
rank at most {lean}`k`, the squared tail $`\sum_{i \ge k} \sigma_i(T_j)^2` of the singular values of
the mode-{lean}`j` unfolding of {lean}`T` is at most the squared distance from {lean}`T` to
{lean}`w`. -/
theorem tailSq_modeUnfold_le_sqDist (T w : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) {k : ℕ}
    (hw : (modeUnfold w j).rank ≤ k) : tailSq (modeUnfold T j) k ≤ sqDist T w := by
  rw [sqDist_eq_frobenius_norm_modeUnfold_sub_sq T w j]
  exact (isLeast_rankApproximation_frobenius_sq _ _).2 ⟨_, hw, rfl⟩

/-- *Quasi-optimality of the higher-order singular value decomposition* (Hackbusch, Corollary 10.4).
Under the hypotheses of {name}`TauCeti.hosvd_projection_error_sq_le`, the squared error of the HOSVD
projection is at most $`k` times the squared distance from {lean}`T` to any tensor {lean}`w` in the
Tucker format {lean}`r`, where $`k` is the number of modes $`j` with $`r(j)` below the rank of the
mode-$`j` unfolding of {lean}`T`. In particular the HOSVD is exact when no such mode exists. -/
theorem hosvd_quasi_optimal {r : Fin d → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmode : ∀ j, modeUnfold T j * (modeUnfold T j)ᴴ * U j =
      U j * Matrix.diagonal (fun i : Fin (r j) ↦
        (((toEuclideanLin (modeUnfold T j)).singularValues i ^ 2 : ℝ) : 𝕜)))
    (w : (∀ i, Fin (n i)) → 𝕜) (hw : IsTuckerLE r w) :
    sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T) ≤
      (univ.filter fun j ↦ r j < (modeUnfold T j).rank).card * sqDist T w := by
  calc sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T)
      ≤ ∑ j, tailSq (modeUnfold T j) (r j) := hosvd_projection_error_sq_le T U hU hmode
    _ = ∑ j ∈ univ.filter fun j ↦ r j < (modeUnfold T j).rank,
          tailSq (modeUnfold T j) (r j) :=
        (sum_filter_of_ne fun j _ hj ↦ lt_of_not_ge fun hr ↦
          hj (tailSq_eq_zero_of_rank_le _ hr)).symm
    _ ≤ ∑ _j ∈ univ.filter fun j ↦ r j < (modeUnfold T j).rank, sqDist T w :=
        sum_le_sum fun j _ ↦ tailSq_modeUnfold_le_sqDist T w j
          ((isTuckerLE_iff_rank_modeUnfold_le r w).1 hw j)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end TauCeti
