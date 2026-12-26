/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariance identities for the coordinate directions of the Gaussian ensembles

The Gaussian ensemble {forward_lean (ns := TauCeti.Probability)}`gaussianEnsemble β n g` is
real-linear in the array $`g`, so it is the combination $`\sum_{ab} g(ab) \cdot E_{ab}` of the
coordinate directions $`E_{ab}`, the value of {name}`TauCeti.Probability.gaussianEnsemble` at
$`\beta`, $`n` and {name}`Pi.single` $`(ab, 1)`
({name (full := TauCeti.Probability.gaussianEnsemble_eq_sum_smul_single)}`gaussianEnsemble_eq_sum_smul_single`
in {module}`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic`). With independent standard
Gaussian coordinates, or with independent standard Brownian coordinates as in matrix Brownian motion
$`H(t) = H_0 + \sum_{ab} B(ab, t) \cdot E_{ab}`, every covariance and every quadratic covariation of
linear functionals of the matrix is therefore a sum over $`ab` of products of the values of these
functionals on the directions $`E_{ab}`. This file evaluates those sums.

The basic identities are the entry covariances. Summed over $`ab`, the products
$`E_{ab}(k, l) \cdot E_{ab}(k', l')` equal $`n^{-1}` when $`(k, l) = (l', k')` and vanish otherwise
for $`\beta \ne 1`
({forward (full := TauCeti.Probability.sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one)}`sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one`).
For $`\beta = 1` they equal $`n^{-1}` times the number of the two conditions $`(k, l) = (l', k')`
and $`(k, l) = (k', l')` that hold
({forward (full := TauCeti.Probability.sum_gaussianEnsemble_one_single_apply_mul_apply)}`sum_gaussianEnsemble_one_single_apply_mul_apply`).
Contracting against arbitrary complex matrices $`X` and $`Y` gives the trace identities

* $`\sum_{ab} \operatorname{tr}(X E_{ab}) \cdot \operatorname{tr}(Y E_{ab}) = n^{-1} \operatorname{tr}(X Y)`
  for $`\beta \ne 1`,
* $`\sum_{ab} \operatorname{tr}(X E_{ab}) \cdot \operatorname{tr}(Y E_{ab}) = n^{-1} (\operatorname{tr}(X Y) + \operatorname{tr}(X Y^T))`
  for $`\beta = 1`,

which give the coefficient $`n^{-1} \operatorname{Re} \operatorname{tr}(X Y)` for Hermitian $`X`,
$`Y` and $`\beta \ne 1`, and the coefficient $`(2 / n) \operatorname{tr}(X Y)` for real symmetric
$`X`, $`Y` and $`\beta = 1`. At $`\beta = 2` and $`\beta = 1` these are the coefficient
$`2 / (\beta n)` of the bracket formula
$`[tr (X H), tr (Y H)]_t = (2 / (\beta n)) \operatorname{Re} tr (X Y) t` of matrix Brownian motion
(Anderson–Guionnet–Zeitouni, Definition 4.3.1). Taking rank-one matrices
$`X = \operatorname{vecMulVec}(v, w)` gives the same identities for the bilinear expressions
$`w \cdot E_{ab} v`.

Write $`\langle u, w \rangle = \operatorname{star}(u) \cdot w`. In the Itô computation for the
eigenvalues of matrix Brownian motion (the proof of Anderson–Guionnet–Zeitouni, Theorem 4.3.2), the
eigenvalue $`\lambda_i` has first derivative $`\operatorname{Re} \langle u_i, E u_i \rangle` in the
direction $`E` and second derivative
$`2 \sum_{j \ne i} \|\langle u_j, E u_i \rangle\|^2 / (\lambda_i - \lambda_j)`, for an orthonormal
eigenbasis $`u`. The last four theorems evaluate the two sums over the directions that this
computation needs. For $`\beta \ne 1` and unit vectors $`u`, $`v`, the sum of
$`\|\langle u, E_{ab} v \rangle\|^2` is $`n^{-1}`, which turns the second derivatives into the drift
$`n^{-1} \sum_{j \ne i} (\lambda_i - \lambda_j)^{-1}`. The sum of
$`\operatorname{Re} \langle u, E_{ab} u \rangle \cdot \operatorname{Re} \langle v, E_{ab} v \rangle`
is $`n^{-1} \|\langle u, v \rangle\|^2` for $`\beta \ne 1`, so the martingale parts of distinct
eigenvalues have zero bracket and each has bracket $`n^{-1}` per unit time, which is the value
$`2 / (\beta n)` at $`\beta = 2`. For $`\beta = 1` both sums carry the extra term
$`n^{-1} \|u \cdot v\|^2`, which vanishes for real orthogonal vectors.

## Main results

* {forward}`TauCeti.Probability.sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one` and
  {forward}`TauCeti.Probability.sum_gaussianEnsemble_one_single_apply_mul_apply`: entry covariances.
* {forward}`TauCeti.Probability.sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one` and
  {forward}`TauCeti.Probability.sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul`: trace
  identities.
* {forward}`TauCeti.Probability.sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one`
  and {forward}`TauCeti.Probability.sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul`:
  the same sums for the real parts $`\operatorname{Re} \operatorname{tr}(X E_{ab})`, the
  coefficients of the real linear functionals $`\operatorname{Re} \operatorname{tr}(X H)`, in closed
  form for all complex $`X` and $`Y`; their corollaries
  {forward}`TauCeti.Probability.sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one_of_isHermitian`
  and
  {forward}`TauCeti.Probability.sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul_of_isHermitian_of_isSymm`
  give
  $`n^{-1} \operatorname{Re} \operatorname{tr}(X Y)` for Hermitian $`Y` and
  $`(2 / n) \operatorname{Re} \operatorname{tr}(X Y)` for real symmetric $`Y`.
* {forward}`TauCeti.Probability.sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one` and
  {forward}`TauCeti.Probability.sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul`: bilinear
  forms.
* {forward}`TauCeti.Probability.sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq_of_ne_one`,
  {forward}`TauCeti.Probability.sum_norm_star_dotProduct_mulVec_gaussianEnsemble_one_single_sq`,
  {forward}`TauCeti.Probability.sum_re_star_dotProduct_mulVec_gaussianEnsemble_single_mul_re_of_ne_one`
  and
  {forward}`TauCeti.Probability.sum_re_star_dotProduct_mulVec_gaussianEnsemble_one_single_mul_re`:
  the sums entering the eigenvalue equation.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), Definition 4.3.1 and the proof of Theorem 4.3.2.
* T. Tao, _Topics in Random Matrix Theory_, Graduate Studies in Mathematics 132, AMS (2012),
  §3.1.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace Probability

variable {β n : ℕ}

/-- *Entry covariances of the complex Hermitian ensemble.* For $`\beta \ne 1`, summing the products
$`E_{ab}(k, l) \cdot E_{ab}(k', l')` of entries of the directions $`E_{ab}`, the value of
{name}`TauCeti.Probability.gaussianEnsemble` at $`\beta`, $`n` and {name}`Pi.single` $`(ab, 1)` over
all $`ab` gives $`n^{-1}` when $`k = l'` and $`l = k'`, and $`0` otherwise. Equivalently, since
$`E_{ab}(l', k')` is the conjugate of $`E_{ab}(k', l')`, the sum of
$`E_{ab}(k, l) \cdot \operatorname{conj}(E_{ab}(k', l'))` is $`n^{-1}` exactly when
$`(k, l) = (k', l')`. -/
theorem sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one (hβ : β ≠ 1) (k l k' l' : Fin n) :
    ∑ ab, gaussianEnsemble β n (Pi.single ab 1) k l *
        gaussianEnsemble β n (Pi.single ab 1) k' l' =
      if k = l' ∧ l = k' then (n : ℂ)⁻¹ else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Complex.sq_ofReal_sqrt zero_le_two]
    norm_num
  have hn : ((Real.sqrt n : ℝ) : ℂ)⁻¹ ^ 2 = (n : ℂ)⁻¹ := by
    rw [inv_pow, Complex.sq_ofReal_sqrt n.cast_nonneg, Complex.ofReal_natCast]
  have hI := Complex.I_sq
  simp only [gaussianEnsemble_apply, hβ, ite_false, Pi.single_apply]
  -- Split on the position of `(k, l)` and of `(k', l')` relative to the diagonal, evaluate the sum
  -- over `ab` of products of indicators, and close each case by the order relations of the
  -- indices or by arithmetic in `ℂ`.
  split_ifs <;>
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_add,
      add_mul, mul_sub, sub_mul, div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Prod.mk.injEq, mul_one] <;>
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> first | omega | grind

/-- *Entry covariances of the real symmetric ensemble.* For $`\beta = 1`, summing the products
$`E_{ab}(k, l) \cdot E_{ab}(k', l')` of entries of the directions $`E_{ab}`, the value of
{name}`TauCeti.Probability.gaussianEnsemble` at $`1`, $`n` and {name}`Pi.single` $`(ab, 1)` over all
$`ab` gives $`n^{-1}` times the number of the conditions $`(k, l) = (l', k')` and
$`(k, l) = (k', l')` that hold. In particular the diagonal entries have variance $`2 / n` and the
off-diagonal ones $`1 / n`. -/
theorem sum_gaussianEnsemble_one_single_apply_mul_apply (k l k' l' : Fin n) :
    ∑ ab, gaussianEnsemble 1 n (Pi.single ab 1) k l *
        gaussianEnsemble 1 n (Pi.single ab 1) k' l' =
      (n : ℂ)⁻¹ * ((if k = l' ∧ l = k' then 1 else 0) + if k = k' ∧ l = l' then 1 else 0) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [Complex.sq_ofReal_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hn : ((Real.sqrt n : ℝ) : ℂ)⁻¹ ^ 2 = (n : ℂ)⁻¹ := by
    rw [inv_pow, Complex.sq_ofReal_sqrt n.cast_nonneg, Complex.ofReal_natCast]
  simp only [gaussianEnsemble_apply, ite_true, Pi.single_apply]
  -- The same case analysis as for `β ≠ 1`, with real entries.
  split_ifs <;>
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_add,
      ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Prod.mk.injEq, mul_one] <;>
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> first | omega | grind

/-- The sum over the directions of products of traces, expanded in the entries of {lean}`X` and
{lean}`Y`. -/
private theorem sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_eq_sum (β n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, X k l * Y i j * ∑ ab, gaussianEnsemble β n (Pi.single ab 1) l k *
        gaussianEnsemble β n (Pi.single ab 1) j i := by
  simp only [trace, diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  -- Move the sum over the directions `ab` inside the four sums over the entries.
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact Finset.sum_congr rfl fun ab _ ↦ by ring

/-- *Trace identity for the complex Hermitian ensemble.* For $`\beta \ne 1` and all complex matrices
{lean}`X` and {lean}`Y`, the sum over the directions $`E_{ab}`, the values of
{lean}`fun ab ↦ gaussianEnsemble β n (Pi.single ab 1)`, of
$`\operatorname{tr}(X E_{ab}) \cdot \operatorname{tr}(Y E_{ab})` is
$`n^{-1} \operatorname{tr}(X Y)`. For Hermitian {lean}`X` and {lean}`Y` both traces on the left are
real, and this is the covariance $`n^{-1} \operatorname{Re} \operatorname{tr}(X Y)` of
$`\operatorname{tr}(X(H))` and $`\operatorname{tr}(Y(H))` for the GUE $`H`. -/
theorem sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one (hβ : β ≠ 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace =
      (n : ℂ)⁻¹ * (X * Y).trace := by
  rw [sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_eq_sum]
  simp only [sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one hβ, mul_ite, mul_zero, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, trace, diag, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- *Trace identity for the real symmetric ensemble.* For $`\beta = 1` and all complex matrices
{lean}`X` and {lean}`Y`, the sum over the directions $`E_{ab}`, the values of
{lean}`fun ab ↦ gaussianEnsemble 1 n (Pi.single ab 1)`, of
$`\operatorname{tr}(X E_{ab}) \cdot \operatorname{tr}(Y E_{ab})` is
$`n^{-1}(tr(X(Y)) + tr(X(Y^T)))`. For real symmetric {lean}`X` and {lean}`Y` this is the covariance
$`(2 / n) \operatorname{tr}(X Y)` of $`\operatorname{tr}(X(H))` and $`\operatorname{tr}(Y(H))` for
the GOE $`H`. -/
theorem sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble 1 n (Pi.single ab 1)).trace *
        (Y * gaussianEnsemble 1 n (Pi.single ab 1)).trace =
      (n : ℂ)⁻¹ * ((X * Y).trace + (X * Yᵀ).trace) := by
  rw [sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_eq_sum]
  simp only [sum_gaussianEnsemble_one_single_apply_mul_apply, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, trace,
    diag, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For Hermitian directions, the sum of the products of the real parts of
$`\operatorname{tr}(X E_{ab})` and $`\operatorname{tr}(Y E_{ab})` is half the real part of the two
complex sums with {lean}`Y` and with {lean}`Yᴴ`. -/
private theorem sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul (β n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re =
      (2 : ℝ)⁻¹ * (∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
          (Y * gaussianEnsemble β n (Pi.single ab 1)).trace +
        ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
          (Yᴴ * gaussianEnsemble β n (Pi.single ab 1)).trace).re := by
  rw [← Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  -- Since the direction is Hermitian, `tr (Yᴴ E) = tr ((E Y)ᴴ)` is the conjugate of `tr (Y E)`.
  have hconj : (Yᴴ * gaussianEnsemble β n (Pi.single ab 1)).trace =
      star (Y * gaussianEnsemble β n (Pi.single ab 1)).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul,
      (isHermitian_gaussianEnsemble β n (Pi.single ab 1)).eq, trace_mul_comm]
  rw [hconj, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- *Real trace covariances of the complex Hermitian ensemble.* For $`\beta \ne 1` and all complex
matrices {lean}`X` and {lean}`Y`, the sum over the directions
$`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble β n (Pi.single ab 1)`, of
$`\operatorname{Re} \operatorname{tr}(X E_{ab}) \cdot \operatorname{Re} \operatorname{tr}(Y E_{ab})`
is $`(2 n)^{-1} \operatorname{Re}(\operatorname{tr}(X Y) + \operatorname{tr}(X Y^H))`. This is the
covariance of the real linear functionals $`\operatorname{Re} \operatorname{tr}(X H)` and
$`\operatorname{Re} \operatorname{tr}(Y H)` of the GUE $`H`; it is
$`n^{-1} \operatorname{Re} \operatorname{tr}(X Y)` for Hermitian {lean}`Y`. -/
theorem sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one (hβ : β ≠ 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re =
      (2 * n : ℝ)⁻¹ * ((X * Y).trace + (X * Yᴴ).trace).re := by
  rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul,
    sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one hβ,
    sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one hβ]
  simp only [Complex.add_re, inv_mul_eq_div, Complex.div_natCast_re]
  ring

/-- *Real trace covariances of the complex Hermitian ensemble*, with one matrix Hermitian. For
$`\beta \ne 1`, a complex matrix {lean}`X` and a Hermitian matrix {lean}`Y`, the sum over the
directions $`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble β n (Pi.single ab 1)`, of
$`\operatorname{Re} \operatorname{tr}(X E_{ab}) \cdot \operatorname{Re} \operatorname{tr}(Y E_{ab})`
is $`n^{-1} \operatorname{Re} \operatorname{tr}(X Y)`, which is
$`(2 / (\beta n)) \operatorname{Re} \operatorname{tr}(X Y)` at $`\beta = 2`. -/
theorem sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one_of_isHermitian
    (hβ : β ≠ 1) (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y.IsHermitian) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re = (n : ℝ)⁻¹ * (X * Y).trace.re := by
  rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one hβ, hY.eq,
    Complex.add_re]
  ring

/-- *Real trace covariances of the real symmetric ensemble.* For $`\beta = 1` and all complex
matrices {lean}`X` and {lean}`Y`, the sum over the directions
$`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble 1 n (Pi.single ab 1)`, of
$`\operatorname{Re} \operatorname{tr}(X E_{ab}) \cdot \operatorname{Re} \operatorname{tr}(Y E_{ab})`
is
$`(2 n)^{-1} \operatorname{Re}(\operatorname{tr}(X Y) + \operatorname{tr}(X Y^T) + \operatorname{tr}(X Y^H) + \operatorname{tr}(X Y^{HT}))`.
This is the covariance of the real linear functionals $`\operatorname{Re} \operatorname{tr}(X H)`
and $`\operatorname{Re} \operatorname{tr}(Y H)` of the GOE $`H`; it is
$`(2 / n) \operatorname{Re} \operatorname{tr}(X Y)` for real symmetric {lean}`Y`. -/
theorem sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re =
      (2 * n : ℝ)⁻¹ *
        ((X * Y).trace + (X * Yᵀ).trace + (X * Yᴴ).trace + (X * Yᴴᵀ).trace).re := by
  rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul,
    sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul,
    sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul]
  simp only [Complex.add_re, inv_mul_eq_div, Complex.div_natCast_re]
  ring

/-- *Real trace covariances of the real symmetric ensemble*, with one matrix real symmetric. For
$`\beta = 1`, a complex matrix {lean}`X` and a matrix {lean}`Y` that is Hermitian and symmetric,
that is real symmetric, the sum over the directions $`E_{ab}`, the values of
{lean}`fun ab ↦ gaussianEnsemble 1 n (Pi.single ab 1)`, of
$`\operatorname{Re} \operatorname{tr}(X E_{ab}) \cdot \operatorname{Re} \operatorname{tr}(Y E_{ab})`
is $`(2 / n) \operatorname{Re} \operatorname{tr}(X Y)`. -/
theorem sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul_of_isHermitian_of_isSymm
    (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian)
    (hYt : Y.IsSymm) :
    ∑ ab, (X * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re =
      (2 / n : ℝ) * (X * Y).trace.re := by
  rw [sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul, hY.eq, hYt.eq]
  simp only [Complex.add_re]
  ring

/-- *Bilinear forms of the complex Hermitian directions.* For $`\beta \ne 1` and all vectors, the
sum over the directions $`E_{ab}`, the values of
{lean}`fun ab ↦ gaussianEnsemble β n (Pi.single ab 1)`, of
$`(w \cdot E_{ab} v) \cdot (w' \cdot E_{ab} v')` is {lean}`(n : ℂ)⁻¹ * ((w ⬝ᵥ v') * (w' ⬝ᵥ v))`. -/
theorem sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one (hβ : β ≠ 1)
    (w v w' v' : Fin n → ℂ) :
    ∑ ab, (w ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v) *
        (w' ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v') =
      (n : ℂ)⁻¹ * ((w ⬝ᵥ v') * (w' ⬝ᵥ v)) := by
  -- Each bilinear form is the trace of a rank-one matrix times the direction.
  simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul]
  rw [sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one hβ]
  simp only [vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm v]

/-- *Bilinear forms of the real symmetric directions.* For $`\beta = 1` and all vectors, the sum
over the directions $`E_{ab}`, the values of
{lean}`fun ab ↦ gaussianEnsemble 1 n (Pi.single ab 1)`, of
$`(w \cdot E_{ab} v) \cdot (w' \cdot E_{ab} v')` is
{lean}`(n : ℂ)⁻¹ * ((w ⬝ᵥ v') * (w' ⬝ᵥ v) + (w ⬝ᵥ w') * (v ⬝ᵥ v'))`. -/
theorem sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul (w v w' v' : Fin n → ℂ) :
    ∑ ab, (w ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v) *
        (w' ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v') =
      (n : ℂ)⁻¹ * ((w ⬝ᵥ v') * (w' ⬝ᵥ v) + (w ⬝ᵥ w') * (v ⬝ᵥ v')) := by
  -- Each bilinear form is the trace of a rank-one matrix times the direction.
  simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul]
  rw [sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul]
  simp only [transpose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_dotProduct,
    smul_eq_mul, dotProduct_comm v]

/-- A sum of squared norms of the bilinear forms $`\operatorname{star}(u) \cdot E_{ab} v` of
Hermitian directions, written as the sum of the products
$`(\operatorname{star}(u) \cdot E_{ab} v) \cdot (\operatorname{star}(v) \cdot E_{ab} u)` in
$`\mathbb{C}`.
-/
private theorem ofReal_sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq (β n : ℕ)
    (u v : Fin n → ℂ) :
    ((∑ ab, ‖star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v‖ ^ 2 : ℝ) : ℂ) =
      ∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v) *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u) := by
  push_cast
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [← Complex.mul_conj', ← Complex.star_def,
    (isHermitian_gaussianEnsemble β n _).star_dotProduct_mulVec_comm]

/-- *The drift sum for the complex Hermitian ensemble.* For $`\beta \ne 1`, the sum over the
directions $`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble β n (Pi.single ab 1)`, of
$`\|\operatorname{star}(u) \cdot E_{ab} v\|^2` is {lean}`(n : ℂ)⁻¹ * (star u ⬝ᵥ u) * (star v ⬝ᵥ v)`,
so it is $`n^{-1}` for unit vectors. -/
theorem sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq_of_ne_one (hβ : β ≠ 1)
    (u v : Fin n → ℂ) :
    ∑ ab, ‖star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v‖ ^ 2 =
      (n : ℝ)⁻¹ * (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := ofReal_sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq β n u v
  rw [sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one hβ,
    star_dotProduct_self_eq_ofReal_re u, star_dotProduct_self_eq_ofReal_re v,
    RCLike.re_to_complex, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal] at h
  exact Complex.ofReal_injective (by rw [h]; push_cast; ring)

/-- *The drift sum for the real symmetric ensemble.* For $`\beta = 1`, the sum over the directions
$`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble 1 n (Pi.single ab 1)`, of
$`\|\operatorname{star}(u) \cdot E_{ab} v\|^2` is
$`n^{-1} ((\operatorname{star}(u) \cdot u) (\operatorname{star}(v) \cdot v) + \|u \cdot v\|^2)`, so
it is $`n^{-1}` for unit vectors with {lean}`u ⬝ᵥ v = 0`, for instance real orthogonal unit vectors.
-/
theorem sum_norm_star_dotProduct_mulVec_gaussianEnsemble_one_single_sq (u v : Fin n → ℂ) :
    ∑ ab, ‖star u ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v‖ ^ 2 =
      (n : ℝ)⁻¹ * ((star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re + ‖u ⬝ᵥ v‖ ^ 2) := by
  have h := ofReal_sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq 1 n u v
  rw [sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul, star_dotProduct_star,
    dotProduct_comm v u, Complex.star_def, Complex.conj_mul'] at h
  rw [star_dotProduct_self_eq_ofReal_re u, star_dotProduct_self_eq_ofReal_re v,
    RCLike.re_to_complex, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal] at h
  exact Complex.ofReal_injective (by rw [h]; push_cast; ring)

/-- For Hermitian directions, the sum of products of the real parts of the quadratic forms
$`\operatorname{star}(u) \cdot E_{ab} u` and $`\operatorname{star}(v) \cdot E_{ab} v` is the real
part of the sum of their products. -/
private theorem sum_re_mul_re_star_dotProduct_mulVec_gaussianEnsemble_single (β n : ℕ)
    (u v : Fin n → ℂ) :
    ∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u).re *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v).re =
      (∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u) *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have hu := (isHermitian_gaussianEnsemble β n (Pi.single ab 1)).im_star_dotProduct_mulVec_self u
  rw [RCLike.im_to_complex] at hu
  rw [Complex.mul_re, hu, zero_mul, sub_zero]

/-- *The bracket sum for the complex Hermitian ensemble.* For $`\beta \ne 1`, the sum over the
directions $`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble β n (Pi.single ab 1)`, of
the products of the real parts of $`\operatorname{star}(u) \cdot E_{ab} u` and
$`\operatorname{star}(v) \cdot E_{ab} v` is
$`n^{-1} \|\operatorname{star}(u) \cdot v\|^2`: it is $`n^{-1}` for a unit vector $`u = v` and
vanishes for orthogonal {lean}`u` and {lean}`v`. -/
theorem sum_re_star_dotProduct_mulVec_gaussianEnsemble_single_mul_re_of_ne_one (hβ : β ≠ 1)
    (u v : Fin n → ℂ) :
    ∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u).re *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v).re =
      (n : ℝ)⁻¹ * ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [sum_re_mul_re_star_dotProduct_mulVec_gaussianEnsemble_single,
    sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one hβ, star_dotProduct v u,
    Complex.star_def, Complex.mul_conj']
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  norm_cast

/-- *The bracket sum for the real symmetric ensemble.* For $`\beta = 1`, the sum over the directions
$`E_{ab}`, the values of {lean}`fun ab ↦ gaussianEnsemble 1 n (Pi.single ab 1)`, of the products of
the real parts of $`\operatorname{star}(u) \cdot E_{ab} u` and
$`\operatorname{star}(v) \cdot E_{ab} v` is
$`n^{-1} (\|\operatorname{star}(u) \cdot v\|^2 + \|u \cdot v\|^2)`: it is $`2 / n` for a real unit
vector $`u = v` and vanishes for real orthogonal {lean}`u` and {lean}`v`.
-/
theorem sum_re_star_dotProduct_mulVec_gaussianEnsemble_one_single_mul_re (u v : Fin n → ℂ) :
    ∑ ab, (star u ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ u).re *
        (star v ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v).re =
      (n : ℝ)⁻¹ * (‖star u ⬝ᵥ v‖ ^ 2 + ‖u ⬝ᵥ v‖ ^ 2) := by
  rw [sum_re_mul_re_star_dotProduct_mulVec_gaussianEnsemble_single,
    sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul, star_dotProduct v u,
    star_dotProduct_star, dotProduct_comm v u, Complex.star_def, Complex.mul_conj',
    Complex.conj_mul']
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  norm_cast

end Probability

end TauCeti
