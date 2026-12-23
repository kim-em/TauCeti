/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues of a Hermitian form relative to an inner product

Let $`E` be a finite-dimensional inner product space over $`\Bbbk \in \{\mathbb{R}, \mathbb{C}\}` of
dimension $`n`, and let $`a`, a map from $`E` to the $`\Bbbk`-linear forms on $`E` that is
conjugate-linear over $`\Bbbk`, be a Hermitian form ({name}`LinearMap.IsSymm`). Its operator $`A_a`,
the preimage of $`a` under {name}`LinearMap.toSesqForm` (for $`\Bbbk`, $`E`, $`E`), characterized by
$`a(u, v) = \langle u, A_a v\rangle`, is symmetric, and the _relative eigenvalue vector_
$`\lambda[a] \in \mathbb{R}^n` of $`a` is the decreasingly sorted eigenvalue vector of $`A_a`.
Equivalently, $`\lambda[a]` is the antitone list of diagonal entries of $`a` in an orthonormal basis
that diagonalizes it. In a basis with Gram matrix $`g` and coefficient matrix $`(a_{ij})` it is the
spectrum of $`g^{-1}a`.

## Main definitions

* {forward}`LinearMap.IsSymm.relEigenvalues`: the relative eigenvalue vector $`\lambda[a]`.
* {forward}`LinearMap.IsSymm.relEigenvectorBasis`: an orthonormal basis diagonalizing $`a`, ordered
  as $`\lambda[a]`.

## Main results

* {forward}`LinearMap.IsSymm.apply_relEigenvectorBasis` and
  {forward}`LinearMap.IsSymm.relEigenvalues_eq_of_orthonormalBasis`: $`\lambda[a]` is the unique
  antitone list of diagonal entries of $`a` in an orthonormal basis diagonalizing it.
* {forward}`LinearMap.IsSymm.relEigenvalues_innerₛₗ`,
  {forward}`LinearMap.IsSymm.relEigenvalues_add_smul_innerₛₗ`,
  {forward}`LinearMap.IsSymm.relEigenvalues_smul`: $`\lambda[\langle\cdot,\cdot\rangle] = e`,
  $`\lambda[a + t\langle\cdot,\cdot\rangle] = \lambda[a] + t\cdot e` and
  $`\lambda[s\cdot a] = s\cdot\lambda[a]` for $`s \ge 0`.
* {forward}`LinearMap.IsSymm.sum_relEigenvalues`, {forward}`LinearMap.IsSymm.prod_relEigenvalues`
  and {forward}`LinearMap.IsSymm.det_id_add_smul`: $`\sum \lambda_i[a] = \operatorname{tr} A_a`,
  $`\prod \lambda_i[a] = \det A_a` and
  $`\det(\operatorname{Id} + t\cdot A_a) = \sum_k \sigma_k(\lambda[a])\cdot t^k`.
* {forward}`LinearMap.IsSymm.sum_relEigenvalues_eq_sum_re_apply`:
  $`\sum \lambda_i[a] = \sum_j \operatorname{Re} a(b_j, b_j)` in any orthonormal basis $`b`.
* {forward}`LinearMap.IsSymm.relEigenvalues_compl₂`: invariance under linear isometries,
  $`\lambda[a(U\cdot, U\cdot)] = \lambda[a]`.
* {forward}`LinearMap.IsSymm.det_toMatrix₂_sub_smul_gram`: in a basis with Gram matrix $`g`,
  $`\det([a] - \mu\cdot g) = \det g \cdot \prod_i (\lambda_i[a] - \mu)`, so $`\lambda[a]` lists the
  roots of $`\det([a] - \mu\cdot g) = 0`. It rests on $`g\cdot[A_a] = [a]`
  ({name}`LinearMap.gram_mul_toMatrix_toSesqForm_symm`).
* {forward}`LinearMap.IsSymm.relEigenvalues_mono` and
  {forward}`LinearMap.IsSymm.abs_relEigenvalues_sub_le_opNorm`: monotonicity in the order of
  Hermitian forms and the Lipschitz bound $`|\lambda_i[a] - \lambda_i[b]| \le \|A_a - A_b\|`, from
  the Courant–Fischer theory.

## References

* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), Section 2.
* B. Guo, D. H. Phong and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), Section 2.
-/

public section

open Module (finrank)
open scoped InnerProductSpace
open LinearMap (toSesqForm)

namespace LinearMap.IsSymm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} {a b : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

/-- The *relative eigenvalue vector* $`\lambda[a] \in \mathbb{R}^n` of a Hermitian form {lean}`a` on
a finite-dimensional inner product space of dimension {lean}`n`: the decreasingly sorted eigenvalues
of the symmetric operator $`A_a` with $`a(u, v) = \langle u, A_a v\rangle`. -/
noncomputable def relEigenvalues (ha : a.IsSymm) (hn : finrank 𝕜 E = n) : Fin n → ℝ :=
  ha.isSymmetric_toSesqForm_symm.eigenvalues hn

/-- Unfolding lemma for {name}`relEigenvalues`. -/
theorem relEigenvalues_def (ha : a.IsSymm) (hn : finrank 𝕜 E = n) :
    ha.relEigenvalues hn = ha.isSymmetric_toSesqForm_symm.eigenvalues hn :=
  (rfl)

/-- An orthonormal basis of eigenvectors of the operator $`A_a` of a Hermitian form {lean}`a`,
ordered as the relative eigenvalue vector $`\lambda[a]`. It diagonalizes {lean}`a`
({forward}`apply_relEigenvectorBasis`). -/
noncomputable def relEigenvectorBasis (ha : a.IsSymm) (hn : finrank 𝕜 E = n) :
    OrthonormalBasis (Fin n) 𝕜 E :=
  ha.isSymmetric_toSesqForm_symm.eigenvectorBasis hn

/-- Unfolding lemma for {name}`relEigenvectorBasis`. -/
theorem relEigenvectorBasis_def (ha : a.IsSymm) (hn : finrank 𝕜 E = n) :
    ha.relEigenvectorBasis hn = ha.isSymmetric_toSesqForm_symm.eigenvectorBasis hn :=
  (rfl)

/-- The relative eigenvalues are sorted decreasingly. -/
theorem relEigenvalues_antitone (ha : a.IsSymm) (hn : finrank 𝕜 E = n) :
    Antitone (ha.relEigenvalues hn) :=
  ha.isSymmetric_toSesqForm_symm.eigenvalues_antitone hn

/-- The basis {name}`relEigenvectorBasis` diagonalizes the Hermitian form, with diagonal
$`\lambda[a]`. -/
theorem apply_relEigenvectorBasis (ha : a.IsSymm) (hn : finrank 𝕜 E = n) (i j : Fin n) :
    a (ha.relEigenvectorBasis hn i) (ha.relEigenvectorBasis hn j) =
      if i = j then (ha.relEigenvalues hn i : 𝕜) else 0 := by
  rw [← LinearMap.inner_toSesqForm_symm_apply, relEigenvectorBasis_def,
    ha.isSymmetric_toSesqForm_symm.apply_eigenvectorBasis, inner_smul_right,
    (ha.isSymmetric_toSesqForm_symm.eigenvectorBasis hn).inner_eq_ite, relEigenvalues_def]
  split_ifs with h
  · subst h; simp
  · simp

/-- *Uniqueness of the relative eigenvalue vector.* If an orthonormal basis {lean}`w` diagonalizes
the Hermitian form {lean}`a` with an antitone list of diagonal entries {lean}`μ`, then
$`\mu = \lambda[a]`.
-/
theorem relEigenvalues_eq_of_orthonormalBasis (ha : a.IsSymm) (hn : finrank 𝕜 E = n)
    (w : OrthonormalBasis (Fin n) 𝕜 E) {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hw : ∀ i j, a (w i) (w j) = if i = j then (μ i : 𝕜) else 0) :
    ha.relEigenvalues hn = μ := by
  refine ha.isSymmetric_toSesqForm_symm.eigenvalues_eq_of_eigenbasis hn w.toBasis hμ fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  rw [← w.sum_repr' ((toSesqForm 𝕜 E E).symm a (w j))]
  simp_rw [LinearMap.inner_toSesqForm_symm_apply, hw, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The inner product has relative eigenvalue vector $`e = (1, \ldots, 1)`. -/
theorem relEigenvalues_innerₛₗ (h : (innerₛₗ 𝕜 : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜).IsSymm)
    (hn : finrank 𝕜 E = n) : h.relEigenvalues hn = 1 := by
  refine h.relEigenvalues_eq_of_orthonormalBasis hn
    ((stdOrthonormalBasis 𝕜 E).reindex (finCongr hn)) antitone_const fun i j ↦ ?_
  simp [OrthonormalBasis.inner_eq_ite]

/-- Adding a real multiple of the inner product shifts the relative eigenvalues:
$`\lambda[a + t\langle\cdot,\cdot\rangle] = \lambda[a] + t\cdot e`. -/
theorem relEigenvalues_add_smul_innerₛₗ (ha : a.IsSymm) (t : ℝ)
    (h : (a + (t : 𝕜) • innerₛₗ 𝕜).IsSymm) (hn : finrank 𝕜 E = n) :
    h.relEigenvalues hn = ha.relEigenvalues hn + fun _ ↦ t := by
  refine h.relEigenvalues_eq_of_orthonormalBasis hn (ha.relEigenvectorBasis hn)
    ((ha.relEigenvalues_antitone hn).add antitone_const) fun i j ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, innerₛₗ_apply_apply,
    ha.apply_relEigenvectorBasis, (ha.relEigenvectorBasis hn).inner_eq_ite, Pi.add_apply]
  split_ifs <;> simp

/-- Scaling by $`s \ge 0` scales the relative eigenvalues: $`\lambda[s\cdot a] = s\cdot\lambda[a]`.
-/
theorem relEigenvalues_smul (ha : a.IsSymm) {s : ℝ} (hs : 0 ≤ s) (h : ((s : 𝕜) • a).IsSymm)
    (hn : finrank 𝕜 E = n) : h.relEigenvalues hn = s • ha.relEigenvalues hn := by
  refine h.relEigenvalues_eq_of_orthonormalBasis hn (ha.relEigenvectorBasis hn)
    ((ha.relEigenvalues_antitone hn).const_smul hs) fun i j ↦ ?_
  simp only [LinearMap.smul_apply, ha.apply_relEigenvectorBasis, Pi.smul_apply]
  split_ifs <;> simp

/-- The relative eigenvalues sum to the trace of the operator of the form. -/
theorem sum_relEigenvalues (ha : a.IsSymm) (hn : finrank 𝕜 E = n) :
    ∑ i, (ha.relEigenvalues hn i : 𝕜) = LinearMap.trace 𝕜 E ((toSesqForm 𝕜 E E).symm a) :=
  by simp [relEigenvalues_def,
    LinearMap.IsSymmetric.trace_eq_sum_eigenvalues hn ha.isSymmetric_toSesqForm_symm]

/-- The relative eigenvalues of a Hermitian form sum to the sum of the real parts of its diagonal
entries in any orthonormal basis. -/
theorem sum_relEigenvalues_eq_sum_re_apply {ι : Type*} [Fintype ι] (ha : a.IsSymm)
    (hn : finrank 𝕜 E = n) (b : OrthonormalBasis ι 𝕜 E) :
    ∑ i, ha.relEigenvalues hn i = ∑ j, RCLike.re (a (b j) (b j)) := by
  have hsum := congrArg RCLike.re (ha.sum_relEigenvalues hn)
  rw [LinearMap.trace_eq_sum_inner _ b, map_sum, map_sum] at hsum
  simpa only [RCLike.ofReal_re, LinearMap.inner_toSesqForm_symm_apply] using hsum

/-- The relative eigenvalues multiply to the determinant of the operator of the form. -/
theorem prod_relEigenvalues (ha : a.IsSymm) (hn : finrank 𝕜 E = n) :
    ∏ i, (ha.relEigenvalues hn i : 𝕜) = LinearMap.det ((toSesqForm 𝕜 E E).symm a) :=
  (ha.isSymmetric_toSesqForm_symm.det_eq_prod_eigenvalues hn).symm

/-- $`\det(\operatorname{Id} + t\cdot A_a) = \sum_k \sigma_k(\lambda[a])\cdot t^k`, where
$`\sigma_k` is the $`k`-th elementary symmetric polynomial. -/
theorem det_id_add_smul (ha : a.IsSymm) (hn : finrank 𝕜 E = n) (t : 𝕜) :
    LinearMap.det (LinearMap.id + t • (toSesqForm 𝕜 E E).symm a) =
      ∑ k ∈ Finset.range (n + 1),
        (MvPolynomial.eval (ha.relEigenvalues hn) (MvPolynomial.esymm (Fin n) ℝ k) : 𝕜) *
          t ^ k := by
  rw [← one_smul 𝕜 LinearMap.id, ha.isSymmetric_toSesqForm_symm.det_smul_id_add_smul hn]
  have h := TauCeti.prod_one_add_mul_eq_sum_esymm (fun i ↦ (ha.relEigenvalues hn i : 𝕜)) t
  rw [Fintype.card_fin] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [MvPolynomial.esymm, map_sum, map_prod]

/-- *Invariance under linear isometries.* For a linear isometry equivalence {lean}`U`, the form
$`a(U\cdot, U\cdot)` has the same relative eigenvalues as {lean}`a`; in particular
$`\lambda[a(U\cdot, U\cdot)] = \lambda[a]` for every unitary {lean}`U`. -/
theorem relEigenvalues_compl₂ {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    [FiniteDimensional 𝕜 E'] (ha : a.IsSymm) (U : E' ≃ₗᵢ[𝕜] E)
    (h : ((a.comp U.toLinearMap).compl₂ U.toLinearMap).IsSymm) (hn : finrank 𝕜 E = n)
    (hn' : finrank 𝕜 E' = n) : h.relEigenvalues hn' = ha.relEigenvalues hn := by
  refine h.relEigenvalues_eq_of_orthonormalBasis hn' ((ha.relEigenvectorBasis hn).map U.symm)
    (ha.relEigenvalues_antitone hn) fun i j ↦ ?_
  simp [ha.apply_relEigenvectorBasis]

/-- *The relative eigenvalues in a basis.* In a basis {lean}`b` with Gram matrix $`g` and
coefficient matrix $`[a]`, $`\det([a] - \mu\cdot g) = \det g \cdot \prod_i (\lambda_i[a] - \mu)`.
Since $`\det g \ne 0`, the relative eigenvalues are the roots of $`\det([a] - \mu\cdot g) = 0`, the
spectrum of $`g^{-1}[a]`.
-/
theorem det_toMatrix₂_sub_smul_gram (ha : a.IsSymm) (hn : finrank 𝕜 E = n) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E) (μ : 𝕜) :
    (LinearMap.toMatrix₂ b b a - μ • Matrix.gram 𝕜 b).det =
      (Matrix.gram 𝕜 b).det * ∏ i, ((ha.relEigenvalues hn i : 𝕜) - μ) := by
  have hg : μ • Matrix.gram 𝕜 b = Matrix.gram 𝕜 b * LinearMap.toMatrix b b (μ • LinearMap.id) := by
    rw [map_smul, LinearMap.toMatrix_id, Matrix.mul_smul, Matrix.mul_one]
  have hA : (toSesqForm 𝕜 E E).symm a - μ • LinearMap.id =
      (-μ) • LinearMap.id + (1 : 𝕜) • (toSesqForm 𝕜 E E).symm a := by
    rw [one_smul, neg_smul]; abel
  rw [← LinearMap.gram_mul_toMatrix_toSesqForm_symm, hg, ← Matrix.mul_sub, Matrix.det_mul,
    ← map_sub, LinearMap.det_toMatrix, hA,
    ha.isSymmetric_toSesqForm_symm.det_smul_id_add_smul hn]
  simp [relEigenvalues_def, neg_add_eq_sub]

/-- *Monotonicity.* If $`b - a` is positive semidefinite, then $`\lambda_i[a] \le \lambda_i[b]` for
every {lean}`i`. -/
theorem relEigenvalues_mono (ha : a.IsSymm) (hb : b.IsSymm) (hn : finrank 𝕜 E = n)
    (h : ∀ x, RCLike.re (a x x) ≤ RCLike.re (b x x)) (i : Fin n) :
    ha.relEigenvalues hn i ≤ hb.relEigenvalues hn i := by
  refine ha.isSymmetric_toSesqForm_symm.eigenvalue_mono hb.isSymmetric_toSesqForm_symm hn
    (fun x ↦ ?_) i
  rw [← inner_conj_symm, RCLike.conj_re, LinearMap.inner_toSesqForm_symm_apply, ← inner_conj_symm,
    RCLike.conj_re, LinearMap.inner_toSesqForm_symm_apply]
  exact h x

/-- *Lipschitz bound.* $`|\lambda_i[a] - \lambda_i[b]| \le \|A_a - A_b\|` for the operator norm. -/
theorem abs_relEigenvalues_sub_le_opNorm (ha : a.IsSymm) (hb : b.IsSymm)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    |ha.relEigenvalues hn i - hb.relEigenvalues hn i| ≤
      ‖LinearMap.toContinuousLinearMap
        ((toSesqForm 𝕜 E E).symm a - (toSesqForm 𝕜 E E).symm b)‖ :=
  LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm ha.isSymmetric_toSesqForm_symm
    hb.isSymmetric_toSesqForm_symm hn i

end LinearMap.IsSymm
