/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.LinearAlgebra.Matrix.Hankel
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Hankel determinants of the moments and the monic orthogonal polynomials

For a measure $`\mu` on $`\mathbb{R}` with finite moments $`\mu_k = \int x^k \, d\mu` (Mathlib's
{forward_lean}`ProbabilityTheory.moment id k μ`), the Hankel matrix $`(\mu_{i+j})_{i,j<n}` is the
Gram matrix of the pairing $`\langle p, q\rangle = \int p q \, d\mu` on the monomials
$`1, x, \ldots, x^{n-1}`. Replacing the monomials by the monic orthogonal polynomials
{forward_lean (ns := TauCeti.OrthogonalPolynomials)}`monic μ k`, which leaves the determinant
unchanged, makes it diagonal, so the Hankel determinant $`\Delta_n = \det (\mu_{i+j})_{i,j<n}` is
the product $`h_0 h_1 \cdots h_{n-1}` of the squared norms
$`h_k = \langle\operatorname{monic}(\mu, k), \operatorname{monic}(\mu, k)\rangle` (DLMF 18.2.27).
Hence $`\Delta_n > 0` exactly when the support of $`\mu` has at least $`n` points, and
$`h_n = \Delta_{n+1} / \Delta_n`.

Replacing the last column of the bordered moment matrix, whose rows are
$`(\mu_i, \ldots, \mu_{i+n})` for $`i < n` and whose last row is $`(1, x, \ldots, x^n)`, by the
combination with the coefficients of
{forward_lean (ns := TauCeti.OrthogonalPolynomials)}`monic μ n`, gives the determinant formula
$`\Delta_n \cdot p_n(x) = \det (\ldots)` (DLMF 18.2.29).

## Main results

* {forward}`TauCeti.OrthogonalPolynomials.pairing_eq_rieszFunctional_moment`: with finite moments,
  the pairing $`\langle p, q\rangle` is the Riesz functional of the moments applied to $`p \cdot q`.
* {forward}`TauCeti.OrthogonalPolynomials.hankelDet_moment_eq_prod`: $`\Delta_n = \prod_{k<n} h_k`,
  for every measure with finite moments.
* {forward}`TauCeti.OrthogonalPolynomials.hankelDet_moment_pos_iff`: with finite moments,
  $`\Delta_n > 0` iff the support of $`\mu` has at least $`n` points.
* {forward}`TauCeti.OrthogonalPolynomials.hankelDet_pos`: the Hankel determinants of an
  orthogonality measure are positive.
* {forward}`TauCeti.OrthogonalPolynomials.normSq_monic_eq`: $`h_n = \Delta_{n+1} / \Delta_n`, for
  every measure with finite moments; when $`\Delta_n = 0` both sides vanish.
* {forward}`TauCeti.OrthogonalPolynomials.det_moment_eq_hankelDet_mul_eval_monic`: with finite
  moments, the bordered moment determinant is $`\Delta_n \cdot p_n(x)`.
* {forward}`TauCeti.OrthogonalPolynomials.eval_monic_eq_det`: for an orthogonality measure,
  $`p_{n+1}(x)` is the bordered moment determinant divided by $`\Delta_{n+1}`.

The determinant formula is adapted from B. Braams,
[lean-DLMF](https://github.com/bjbraams/lean-DLMF), {url}`https://github.com/bjbraams/lean-DLMF`,
file DLMF/OrthogonalPolynomials/GeneralIdentities.lean (the source's determinant lemma for monic
moments, the source's lemma that the Hankel determinant of size n+1 is the squared norm times the
one of size n).

## References

* T. S. Chihara, _An Introduction to Orthogonal Polynomials_, Gordon and Breach, 1978, Ch. I,
  (3.4), p. 12, and Theorem 3.4, p. 15.
* W. Gautschi, _Orthogonal Polynomials: Computation and Approximation_, Oxford University Press,
  2004, Theorem 1.2, p. 2.
* M. E. H. Ismail, _Classical and Quantum Orthogonal Polynomials in One Variable_, Cambridge
  University Press, 2005, (2.1.6), p. 17.
* K. Schmüdgen, _The Moment Problem_, Springer GTM 277, 2017, Proposition 3.11, p. 65.
* _NIST Digital Library of Mathematical Functions_, §18.2(ii), 18.2.27 and 18.2.29.
-/

public section

open MeasureTheory Polynomial ProbabilityTheory Matrix

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

section FiniteMoments

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- With finite moments, the pairing $`\langle p, q\rangle = \int p q \, d\mu` is the Riesz
functional of the moment sequence $`\mu_k = \int x^k \, d\mu` applied to $`p \cdot q`. -/
theorem pairing_eq_rieszFunctional_moment (p q : ℝ[X]) :
    pairing μ p q = rieszFunctional (moment id · μ) (p * q) := by
  have h := integral_eval_eq_sum_support (μ := μ) (g := id) (q := p * q) fun k _ => hint k
  simp only [id_eq, eval_mul] at h
  rw [pairing_def, h, rieszFunctional_apply, Polynomial.sum_def]
  simp [moment_def]

/-- *The Hankel determinants as products of squared norms* (DLMF 18.2.27). For a measure with finite
moments, the Hankel determinant $`\Delta_n = \det (\mu_{i+j})_{i,j<n}` of its moments is the product
$`h_0 h_1 \cdots h_{n-1}` of the squared norms of the monic orthogonal polynomials. -/
theorem hankelDet_moment_eq_prod (n : ℕ) :
    hankelDet (moment id · μ) n = ∏ k ∈ Finset.range n, normSq μ (monic μ) k := by
  have h := det_apply_mul_eq_hankelDet_of_monic (L := rieszFunctional (moment id · μ))
    (p := fun i : Fin n => monic μ i) (q := fun i => monic μ i) (fun i => monic_monic μ i)
    (fun i => natDegree_monic μ i) (fun i => monic_monic μ i) (fun i => natDegree_monic μ i)
  simp only [rieszFunctional_X_pow] at h
  rw [← h, ← Fin.prod_univ_eq_prod_range, ← det_diagonal]
  congr 1
  ext i j
  rw [of_apply, ← pairing_eq_rieszFunctional_moment hint, (isOrthogonal_monic hint).pairing_eq,
    diagonal_apply]
  by_cases hij : i = j <;> simp [hij, Fin.val_inj]

/-- *Positivity of the Hankel determinants.* For a measure with finite moments, $`\Delta_n > 0` iff
the support of {lean}`μ` has at least {lean}`n` points. -/
theorem hankelDet_moment_pos_iff {n : ℕ} :
    0 < hankelDet (moment id · μ) n ↔ (n : ℕ∞) ≤ μ.support.encard := by
  rw [hankelDet_moment_eq_prod hint]
  refine ⟨fun h => ?_, fun h => Finset.prod_pos fun k hk => normSq_def μ (monic μ) k ▸
    pairing_monic_self_pos hint ((Nat.cast_lt.2 (Finset.mem_range.1 hk)).trans_le h)⟩
  by_contra! hlt
  -- the support has `K < n` points, and then `monic μ K` vanishes on it
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  have hKn : K < n := by exact_mod_cast hK ▸ hlt
  refine h.ne' (Finset.prod_eq_zero (Finset.mem_range.2 hKn) ?_)
  exact (normSq_def μ (monic μ) K).trans <| pairing_eq_zero_of_forall_mem_support
    (fun _ hx => eval_monic_eq_zero_of_mem_support hint hK.symm hx) _

/-- *The squared norms as quotients of Hankel determinants.* For a measure with finite moments,
$`h_n = \Delta_{n+1} / \Delta_n`. When $`\Delta_n = 0`, that is when the support has fewer than
{lean}`n` points, both sides are $`0`. -/
theorem normSq_monic_eq (n : ℕ) :
    normSq μ (monic μ) n =
      hankelDet (moment id · μ) (n + 1) / hankelDet (moment id · μ) n := by
  rw [hankelDet_moment_eq_prod hint, hankelDet_moment_eq_prod hint, Finset.prod_range_succ]
  by_cases h0 : ∏ k ∈ Finset.range n, normSq μ (monic μ) k = 0
  · obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.1 h0
    rw [h0, div_zero]
    exact normSq_monic_eq_zero_of_le hint hk0 (Finset.mem_range.1 hk).le
  · rw [mul_div_cancel_left₀ _ h0]

/-- *The determinant formula for the monic orthogonal polynomials* (DLMF 18.2.29), in product form.
For a measure with finite moments, the determinant of the bordered moment matrix, with rows
$`(\mu_i, \ldots, \mu_{i+n})` for $`i < n` and last row $`(1, x, \ldots, x^n)`, is
$`\Delta_n \cdot p_n(x)`. -/
theorem det_moment_eq_hankelDet_mul_eval_monic (n : ℕ) (x : ℝ) :
    (Matrix.of fun i j : Fin (n + 1) =>
      if (i : ℕ) = n then x ^ (j : ℕ) else moment id (i + j) μ).det =
        hankelDet (moment id · μ) n * (monic μ n).eval x := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if (i : ℕ) = n then x ^ (j : ℕ) else moment id (i + j) μ
  -- add to the last column the combination of the others with the coefficients of `monic μ n`
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    A.updateCol (Fin.last n) fun i => ∑ j : Fin (n + 1), (monic μ n).coeff j • A i j
  have hc : (monic μ n).coeff n = 1 := by
    simpa using (monic_monic μ n).coeff_natDegree
  have hdet : B.det = A.det := by
    rw [det_updateCol_sum A (Fin.last n) fun j => (monic μ n).coeff j, Fin.val_last, hc, one_smul]
  -- its entries above the corner are the pairings `⟨Xⁱ, monic μ n⟩ = 0`
  have hcol (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : B i (Fin.last n) = 0 := by
    have hin : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
    have hil : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) hin
    simp only [B, updateCol_self]
    refine Eq.trans ?_ (pairing_monic_eq_zero hint (q := X ^ (i : ℕ)) (by simpa using hil))
    rw [pairing_comm, pairing_eq_rieszFunctional_moment hint]
    conv_rhs => rw [(monic μ n).as_sum_range_C_mul_X_pow]
    simp only [A, of_apply, hin, ite_false, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (monic μ n).coeff j * moment id (i + j) μ),
      natDegree_monic, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← pow_add, C_mul_X_pow_eq_monomial, rieszFunctional_monomial]
  have hcorner : B (Fin.last n) (Fin.last n) = (monic μ n).eval x := by
    simp only [B, A, updateCol_self, of_apply, Fin.val_last, ite_true, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (monic μ n).coeff j * x ^ j), eval_eq_sum_range,
      natDegree_monic]
  have hminor : B.submatrix Fin.castSucc Fin.castSucc = hankelMatrix (moment id · μ) n := by
    ext i j
    simp [B, A, (Fin.castSucc_lt_last j).ne, i.isLt.ne]
  rw [← hdet, det_eq_mul_det_submatrix_castSucc_of_col B hcol, hcorner, hminor,
    det_hankelMatrix, mul_comm]

end FiniteMoments

/-- The Hankel determinants of an orthogonality measure are positive (Chihara, Ch. I,
Theorem 3.4). -/
theorem hankelDet_pos (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    0 < hankelDet (moment id · μ) n :=
  (hankelDet_moment_pos_iff hμ.integrable_pow).2 (hμ.natCast_le_encard_support n)

/-- *The determinant formula for the monic orthogonal polynomials* (DLMF 18.2.29). For an
orthogonality measure, $`p_{n+1}(x)` is the determinant of the bordered moment matrix, with rows
$`(\mu_i, \ldots, \mu_{i+n+1})` for $`i \le n` and last row $`(1, x, \ldots, x^{n+1})`, divided by
$`\Delta_{n+1}`. -/
theorem eval_monic_eq_det (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (x : ℝ) :
    (monic μ (n + 1)).eval x = (Matrix.of fun i j : Fin (n + 2) =>
      if (i : ℕ) = n + 1 then x ^ (j : ℕ) else moment id (i + j) μ).det /
        hankelDet (moment id · μ) (n + 1) := by
  rw [det_moment_eq_hankelDet_mul_eval_monic hμ.integrable_pow,
    mul_div_cancel_left₀ _ (hankelDet_pos hμ (n + 1)).ne']

end TauCeti.OrthogonalPolynomials
