/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Pairing

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.InfinitelyManyZeros
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gram matrices of Li's test functions

The Li Gram matrix {forward_lean (ns := TauCeti.LFunctions)}`liGramMatrix N` is the real
$`N \times N` matrix with entries $`\lambda_{i+1} + \lambda_{j+1} - \lambda_{|i - j|}`, where
$`\lambda_n` = {name (full := TauCeti.LFunctions.liCoeff)}`liCoeff` $`n`. By the pairing of Li's
test functions $`G_n(s) = 1 - (1 - 1 / s)^n` over the zeros
({name (full := TauCeti.LFunctions.tsum_zetaZeroMult_mul_liTestFunction_mul_conj)}`tsum_zetaZeroMult_mul_liTestFunction_mul_conj`),
its entry $`(i, j)` is
$`\sum_\rho m_\rho G_{i+1}(\rho) \operatorname{conj}(G_{j+1}(1 - \operatorname{conj}(\rho)))`, so it
is the Gram matrix of $`G_1, \ldots, G_N` for the Hermitian form
$`(F, G) \mapsto \sum_\rho m_\rho F(\rho) \operatorname{conj}(G(1 - \operatorname{conj}(\rho)))`.
Its diagonal entries are $`2 \lambda_{i+1}`.

Under the Riemann hypothesis every zero satisfies $`1 - \operatorname{conj}(\rho) = \rho`, so for
real $`c` the quadratic form $`\sum c_i c_j L_{ij}` is
$`\sum_\rho m_\rho \|\sum_i c_i G_{i+1}(\rho)\|^2`. With $`u = 1 - 1 / \rho` the inner sum is a
polynomial in $`u`, nonzero when $`c \ne 0`, and $`\rho \mapsto u` is injective; since there are
infinitely many zeros, some term is positive
({forward}`TauCeti.LFunctions.hasSum_dotProduct_mulVec_liGramMatrix_of_riemannHypothesis` and
{forward}`TauCeti.LFunctions.exists_zetaZeroMult_ne_zero_sum_liTestFunction_ne_zero`). Hence:

* {forward}`TauCeti.LFunctions.liGramMatrix_posDef_of_riemannHypothesis`: under the Riemann
  hypothesis every Li Gram matrix is positive definite;
* {forward}`TauCeti.LFunctions.liCoeff_pos_of_riemannHypothesis`: under the Riemann hypothesis every
  Li coefficient $`\lambda_n` with $`n \ge 1` is positive.

In the other direction, {forward}`TauCeti.LFunctions.liCoeff_nonneg_of_posSemidef_liGramMatrix`
reads off $`\lambda_n \ge 0` from positive semidefiniteness of
{forward_lean (ns := TauCeti.LFunctions)}`liGramMatrix n`.

## References

* J. C. Lagarias, _Li coefficients for automorphic L-functions_, arXiv:math/0404394v4,
  Theorem 3.1, p. 13, and the positive definiteness of the pairing on the span of the $`G_n`, p. 14.
* X.-J. Li, _The positivity of a sequence of numbers and the Riemann hypothesis_, J. Number Theory
  65 (1997), 325–333.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- The Li Gram matrix of size {lean}`N`: the real $`N \times N` matrix with entries
$`\lambda_{i+1} + \lambda_{j+1} - \lambda_{|i - j|}`, where $`\lambda_n` =
{name (full := TauCeti.LFunctions.liCoeff)}`liCoeff` $`n` and $`|i - j| = \max(i, j) - \min(i, j)`.
-/
noncomputable def liGramMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    liCoeff (i + 1) + liCoeff (j + 1) - liCoeff (max (i : ℕ) j - min (i : ℕ) j)

/-- The entry $`(i, j)` of the Li Gram matrix is
$`\lambda_{i+1} + \lambda_{j+1} - \lambda_{|i - j|}`. -/
theorem liGramMatrix_apply {N : ℕ} (i j : Fin N) :
    liGramMatrix N i j =
      liCoeff (i + 1) + liCoeff (j + 1) - liCoeff (max (i : ℕ) j - min (i : ℕ) j) := by
  rfl

/-- The diagonal entries of the Li Gram matrix are $`2 \lambda_{i+1}`. -/
@[simp]
theorem liGramMatrix_apply_self {N : ℕ} (i : Fin N) :
    liGramMatrix N i i = 2 * liCoeff (i + 1) := by
  simp [liGramMatrix_apply, liCoeff_zero, two_mul]

/-- The Li Gram matrix is symmetric, hence Hermitian. -/
theorem isHermitian_liGramMatrix (N : ℕ) : (liGramMatrix N).IsHermitian :=
  IsHermitian.ext fun i j ↦ by
    simp only [star_trivial, liGramMatrix_apply, max_comm (j : ℕ), min_comm (j : ℕ), add_comm]

/-- The entries of the Li Gram matrix are the pairings
$`\sum_\rho m_\rho G_{i+1}(\rho) \operatorname{conj}(G_{j+1}(1 - \operatorname{conj}(\rho)))` of
Li's test functions over the zeros. -/
theorem ofReal_liGramMatrix_apply {N : ℕ} (i j : Fin N) :
    (liGramMatrix N i j : ℂ) = ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) *
      (liTestFunction (i + 1) ρ * conj (liTestFunction (j + 1) (1 - conj ρ))) := by
  rw [tsum_zetaZeroMult_mul_liTestFunction_mul_conj, liGramMatrix_apply,
    show max ((i : ℕ) + 1) (j + 1) - min ((i : ℕ) + 1) (j + 1) = max (i : ℕ) j - min (i : ℕ) j by
      omega]
  push_cast
  ring

/-- Under the Riemann hypothesis the quadratic form of the Li Gram matrix at a real vector {lean}`x`
is the sum over the zeros of $`m_\rho \|\sum_i x_i G_{i+1}(\rho)\|^2`. -/
theorem hasSum_dotProduct_mulVec_liGramMatrix_of_riemannHypothesis (hRH : RiemannHypothesis)
    {N : ℕ} (x : Fin N → ℝ) :
    HasSum (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * ‖∑ i, (x i : ℂ) * liTestFunction (i + 1) ρ‖ ^ 2)
      (star x ⬝ᵥ (liGramMatrix N *ᵥ x)) := by
  rw [← hasSum_ofReal]
  have hsum := hasSum_sum (s := Finset.univ) fun (i : Fin N) _ ↦
    hasSum_sum (s := Finset.univ) fun (j : Fin N) _ ↦
    ((summable_zetaZeroMult_mul_liTestFunction_mul_conj (i + 1) (j + 1)).hasSum.mul_left
      ((x i : ℂ) * x j))
  convert hsum using 1
  · ext ρ
    rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
    · simp [hm]
    have hρ : 1 - conj ρ = ρ := by
      have hre := riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp hRH ρ hm
      apply Complex.ext <;> norm_num [hre]
    simp only [hρ, ofReal_mul, ofReal_natCast, ofReal_pow, ← mul_conj', map_sum, map_mul,
      conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [dotProduct, mulVec, star_trivial, ofReal_sum, ofReal_mul, Finset.mul_sum,
      ofReal_liGramMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- At a nonzero real vector {lean}`x`, the combination $`\sum_i x_i G_{i+1}` of Li's test functions
is nonzero at some zero of the completed Riemann zeta function. -/
theorem exists_zetaZeroMult_ne_zero_sum_liTestFunction_ne_zero {N : ℕ} {x : Fin N → ℝ}
    (hx : x ≠ 0) :
    ∃ ρ, zetaZeroMult ρ ≠ 0 ∧ ∑ i, (x i : ℂ) * liTestFunction (i + 1) ρ ≠ 0 := by
  -- The combination is the polynomial `p(u) = ∑_i x_i (1 - u ^ (i + 1))` at `u = 1 - 1 / ρ`.
  set p : Polynomial ℂ := ∑ i, Polynomial.C (x i : ℂ) * (1 - Polynomial.X ^ ((i : ℕ) + 1))
  have hp_eval (ρ : ℂ) : ∑ i, (x i : ℂ) * liTestFunction (i + 1) ρ = p.eval (1 - 1 / ρ) := by
    simp [p, Polynomial.eval_finsetSum, liTestFunction_def]
  have hp : p ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    intro hp0
    have hcoeff : p.coeff ((k : ℕ) + 1) = -(x k : ℂ) := by
      simp [p, Polynomial.coeff_one, Polynomial.coeff_X_pow, Fin.val_inj]
    rw [hp0, Polynomial.coeff_zero, eq_comm, neg_eq_zero, ofReal_eq_zero] at hcoeff
    exact hk hcoeff
  -- Only finitely many `ρ` make `p(1 - 1 / ρ)` vanish, but there are infinitely many zeros.
  have hfin : {ρ : ℂ | p.eval (1 - 1 / ρ) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).preimage fun a _ b _ hab ↦ by
      simpa using hab
  obtain ⟨ρ, hρm, hρp⟩ := (infinite_support_zetaZeroMult.sdiff hfin).nonempty
  exact ⟨ρ, hρm, by rwa [hp_eval]⟩

/-- *Positive definiteness of the Li Gram matrices.* Under the Riemann hypothesis every Li Gram
matrix $`(\lambda_{i+1} + \lambda_{j+1} - \lambda_{|i - j|})_{0 \le i, j < N}` is positive definite.
-/
theorem liGramMatrix_posDef_of_riemannHypothesis (hRH : RiemannHypothesis) (N : ℕ) :
    (liGramMatrix N).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_liGramMatrix N) fun x hx ↦ ?_
  have hsum := hasSum_dotProduct_mulVec_liGramMatrix_of_riemannHypothesis hRH x
  obtain ⟨ρ, hρm, hρ⟩ := exists_zetaZeroMult_ne_zero_sum_liTestFunction_ne_zero hx
  rw [← hsum.tsum_eq]
  exact hsum.summable.tsum_pos (fun _ ↦ by positivity) ρ
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hρm) (by positivity))

/-- *Positivity of the Li coefficients under the Riemann hypothesis.* If the Riemann hypothesis
holds, then $`0 < \lambda_n` for every $`n \ge 1`. -/
theorem liCoeff_pos_of_riemannHypothesis (hRH : RiemannHypothesis) {n : ℕ} (hn : 1 ≤ n) :
    0 < liCoeff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := (liGramMatrix_posDef_of_riemannHypothesis hRH (k + 1)).diag_pos (i := Fin.last k)
  rw [liGramMatrix_apply_self, Fin.val_last] at this
  linarith

/-- Under the Riemann hypothesis every Li coefficient is nonnegative; $`\lambda_0 = 0`. -/
theorem liCoeff_nonneg_of_riemannHypothesis (hRH : RiemannHypothesis) (n : ℕ) :
    0 ≤ liCoeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [liCoeff_zero]
  · exact (liCoeff_pos_of_riemannHypothesis hRH hn).le

/-- If the Li Gram matrix of size {lean}`n` is positive semidefinite, then $`\lambda_n \ge 0`: its
last diagonal entry is $`2 \lambda_n`. -/
theorem liCoeff_nonneg_of_posSemidef_liGramMatrix {n : ℕ} (h : (liGramMatrix n).PosSemidef) :
    0 ≤ liCoeff n := by
  rcases n with _ | k
  · rw [liCoeff_zero]
  · have := h.diag_nonneg (i := Fin.last k)
    rw [liGramMatrix_apply_self, Fin.val_last] at this
    linarith

end TauCeti.LFunctions
