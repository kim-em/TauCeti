/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigen-coordinates and eigenvalue multisets of a Hermitian matrix

Let $`B` be a Hermitian matrix over an {name}`RCLike` field with orthonormal eigenvector basis
{name}`Matrix.IsHermitian.eigenvectorBasis` of $`\mathit{hB}` and real eigenvalues
{name}`Matrix.IsHermitian.eigenvalues` of $`\mathit{hB}`. Writing $`U` for the eigenvector unitary
{name}`Matrix.IsHermitian.eigenvectorUnitary` of $`\mathit{hB}`, whose columns are the eigenvectors,
the spectral theorem $`B = U \cdot \operatorname{diagonal}(\lambda) \cdot U^{\mathsf H}` reads
entrywise as $`B(i, j) = \sum_k \lambda(k) \, U(i, k) \, \overline{U(j, k)}`. This file also reads
five quantities off the eigen-coordinates: the quadratic form $`x \mapsto \langle x, B x \rangle`,
which becomes a weighted sum of squared moduli, the bilinear form $`x \cdot T y` over $`\mathbb{R}`,
which becomes the corresponding weighted sum of coordinate products, the diagonalization and the
determinant of the pencil $`1 - c \cdot B`, which are read off the scalars
$`1 - c \cdot \lambda(j)`, with $`\lambda` the eigenvalues {name}`Matrix.IsHermitian.eigenvalues` of
$`\mathit{hB}`, and the traces of natural powers of $`B`, which are sums of powers of the
eigenvalues. The pencil is diagonal in the eigenbasis for any scalar $`c`; only its positive
definiteness asks for a real one. The real parts of the determinant and trace are the product and
sum of the eigenvalues, and a Hermitian matrix with all eigenvalues equal to $`c` is $`c \cdot 1`
({forward}`Matrix.IsHermitian.eq_smul_one_of_eigenvalues_eq`).

These are the spectral facts behind the moment-generating function of a Gaussian quadratic form,
whose exponential-integrability domain is a positive-definiteness condition on such a pencil and
whose value is a power of its determinant.

The eigenvalues of a Hermitian matrix, counted with multiplicity, are the roots of its
characteristic polynomial. So if
$`\operatorname{charpoly}(A) = X^k \cdot \operatorname{charpoly}(B)` for Hermitian $`A` and $`B`,
possibly of different sizes, then the eigenvalues of $`A` are those of $`B` together with $`k`
zeros. Mathlib's {name}`Matrix.charpoly_mul_comm_of_le` gives this relation for the two Gram
matrices $`A^{\mathsf H} \cdot A` and $`A \cdot A^{\mathsf H}` of a rectangular matrix, which
therefore have the same nonzero eigenvalues. This is how the spectra of sample covariance matrices
$`X \cdot X^{\mathsf H}` and of their companions $`X^{\mathsf H} \cdot X` are compared. Since
unitary conjugation preserves the characteristic polynomial, a decreasing real diagonal is recovered
from the ordered eigenvalues of any of its unitary conjugates; this is the ordered diagonal
coordinate in the spectral change of variables.

Eigen-coordinates also bound the pseudo-inverse of $`B` along eigenvectors of a matrix below it in
the Loewner order: if $`0 \le A \le B` and $`u` is a unit eigenvector of $`A` with eigenvalue $`a`,
then $`a \langle u, B^{-1} u \rangle \le 1`. This bound underlies the trace inequality
$`\operatorname{Tr}(A \log A) \le \operatorname{Tr}(A \log B)` for $`0 \le A \le B`.

A unit eigenvector of a simple eigenvalue is a unimodular multiple of the matching column of $`U`,
so the quadratic form of any matrix $`C` at it is a diagonal entry of $`U^{\mathsf H} C U`. This
identifies the first variation of a simple eigenvalue. The adjugate of $`\lambda(k_0) - B`
multiplies an eigenvector for $`\lambda(k_0)` by the product of the gaps
$`\lambda(k_0) - \lambda(k)` to the other eigenvalues, which is nonzero exactly when $`\lambda(k_0)`
is simple; this gives differentiable curves of eigenvectors.

Over $`\mathbb{R}`, where the conjugate transpose is the transpose, the spectral theorem
diagonalizes a symmetric matrix by an orthogonal one:
$`X = O \cdot \operatorname{diagonal}(d) \cdot O^{-1}` with $`O^{-1} = O^T`.

## Main results

* {forward}`Matrix.IsHermitian.apply_eq_sum_eigenvalues` — the entrywise spectral expansion
  $`B(i, j) = \sum_k \lambda(k) \, U(i, k) \, \overline{U(j, k)}`;
* {forward}`Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis` — the quadratic form
  of $`B` at $`\sum_j c(j) \cdot b(j)` is $`\sum_j \lambda(j) \, \|c(j)\|^2`, with $`\lambda` =
  {name}`Matrix.IsHermitian.eigenvalues` of $`\mathit{hB}`;
* {forward}`Matrix.IsHermitian.dotProduct_mulVec_eq_sum` — over $`\mathbb{R}`, the bilinear form
  splits in eigen-coordinates: $`x \cdot T y = \sum_j \mu(j) \, (c(j, x) \, c(j, y))`;
* {forward}`Matrix.IsHermitian.dotProduct_pow_mulVec_eq_sum` — over $`\mathbb{R}`, the bilinear form
  of $`T^m` splits in eigen-coordinates:
  $`x \cdot (T^m) y = \sum_j \mu(j)^m \, (c(j, x) \, c(j, y))`;
* {forward}`Matrix.IsHermitian.posDef_one_sub_smul_iff` — $`1 - c \cdot B` is positive definite
  exactly when $`c \cdot \lambda(j) < 1` for every $`j`;
* {forward}`Matrix.IsHermitian.eventually_posDef_one_sub_smul` — $`1 - c \cdot B` is positive
  definite for all real $`c` near $`0`;
* {forward}`Matrix.IsHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal` and
  {forward}`Matrix.IsHermitian.det_one_sub_smul` — $`1 - c \cdot B` is conjugate to a diagonal
  matrix, and its determinant is $`\prod_j (1 - c \cdot \lambda(j))`;
* {forward}`Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow` — the trace of $`B^k` is
  $`\sum_j \lambda(j)^k` for every natural $`k`;
* {forward}`Matrix.PosSemidef.eigenvalues_le_re_trace` — each eigenvalue of a positive-semidefinite
  $`B` is at most $`\operatorname{re}(\operatorname{tr}(B))`;
* {forward}`Matrix.PosSemidef.mul_eigenvalues_lt_one` — for a positive-semidefinite $`B` and a real
  $`c` with $`c \cdot \operatorname{re}(\operatorname{tr}(B)) < 1`, every eigenvalue $`\lambda(j)`
  satisfies $`c \cdot \lambda(j) < 1`;
* {forward}`Matrix.IsHermitian.map_eigenvalues_of_charpoly_eq_X_pow_mul` — if
  $`\operatorname{charpoly}(A) = X^k \cdot \operatorname{charpoly}(B)`, the eigenvalue multiset of
  $`A` is that of $`B` plus $`k` zeros;
* {forward}`Matrix.filter_map_eigenvalues_conjTranspose_mul_self` — $`A^{\mathsf H} \cdot A` and
  $`A \cdot A^{\mathsf H}` have the same nonzero eigenvalues, counted with multiplicity;
* {forward}`Matrix.eigenvalues₀_conjStarAlgAut_diagonal` — the ordered eigenvalues of a unitary
  conjugate of a decreasing real diagonal are its diagonal entries;
* {forward}`Matrix.IsHermitian.eigenvalues_eq_zero_of_inner_ne_zero` — if the kernel of $`B` lies in
  the kernel of a Hermitian $`A`, an eigenvector of $`B` with eigenvalue zero is orthogonal to every
  eigenvector of $`A` with nonzero eigenvalue.
* {forward}`Matrix.IsHermitian.eq_of_forall_inner_ne_zero_imp_eigenvalues_eq` — two Hermitian
  matrices are equal if pairs from their chosen orthonormal eigenbases with nonzero overlap have
  equal eigenvalues;
* {forward}`Matrix.PosSemidef.eigenvalues_mul_sum_inv_mul_le_one` — if $`0 \le A \le B`, a unit
  eigenvector $`u` of $`A` with eigenvalue $`a` satisfies $`a \langle u, B^{-1} u \rangle \le 1` for
  the pseudo-inverse of $`B`;
* {forward}`Matrix.IsHermitian.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary` —
  $`U^{\mathsf H} B U` is the diagonal matrix of eigenvalues;
* {forward}`Matrix.IsHermitian.star_eigenvectorUnitary_mulVec_apply_eq_zero` — the eigen-coordinates
  of an eigenvector for $`\mu` vanish off the indices with eigenvalue $`\mu`;
* {forward}`Matrix.IsHermitian.adjugate_scalar_sub_mulVec_eq_prod_smul` — the adjugate of
  $`\lambda(k_0) - B` multiplies an eigenvector for $`\lambda(k_0)` by the product of the gaps
  $`\lambda(k_0) - \lambda(k)`, $`k \ne k_0`;
* {forward}`Matrix.IsHermitian.star_dotProduct_mulVec_eq_of_simple` — a unit eigenvector $`u` of a
  simple eigenvalue $`\lambda(k_0)` satisfies
  $`\langle u, C u \rangle = (U^{\mathsf H} C U)(k_0, k_0)` for every matrix $`C`;
* {forward}`Matrix.IsSymm.exists_orthogonal_diagonal` — a real symmetric matrix is
  $`O \cdot \operatorname{diagonal}(d) \cdot O^{-1}` for an invertible $`O` with $`O^{-1} = O^T`;
* {forward}`Matrix.PosDef.exists_simultaneous_diagonal_real` — a real positive-definite matrix $`A`
  and Hermitian matrix $`C` admit $`P : \operatorname{GL} \iota \mathbb{R}` with
  $`P^T \cdot A \cdot P = 1` and $`P^T \cdot C \cdot P = \operatorname{diagonal}(\mathit{lam})`;
* {forward}`Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq`,
  {forward}`Matrix.IsHermitian.eigenvalues₀_equivOfCardEq_symm` and
  {forward}`Matrix.IsHermitian.eigenvalues_ne_eigenvalues_equivOfCardEq` — the canonical equivalence
  $`\operatorname{Fin}(\operatorname{card}(\iota)) \simeq \iota` reindexes the sorted eigenvalues
  {name}`Matrix.IsHermitian.eigenvalues₀` of $`\mathit{hB}` as the matrix-indexed eigenvalues
  {name}`Matrix.IsHermitian.eigenvalues` of $`\mathit{hB}`, so a simple sorted eigenvalue is simple
  as a matrix-indexed one;
* {forward}`Matrix.IsHermitian.eigenvalues₀_mem_spectrum_real` — each sorted eigenvalue belongs to
  the real spectrum;
* {forward}`Matrix.IsHermitian.prod_erase_sub_eigenvalues_ne_zero` — at a simple sorted eigenvalue
  $`\lambda_i`, the gaps $`\lambda_i - \lambda_k` to the other matrix-indexed eigenvalues have
  nonzero product;
* {forward}`Matrix.IsHermitian.det_scalar_eigenvalues₀_sub_eq_zero` — every sorted eigenvalue $`\mu`
  is a root of the characteristic polynomial, so $`\mu - A` is singular;
* {forward}`Matrix.IsHermitian.aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero` — a Hermitian
  matrix is annihilated by $`\prod (X - t)` over the distinct roots $`t` of its characteristic
  polynomial;
* {forward}`Matrix.IsHermitian.prod_comp_eigenvalues` and
  {forward}`Matrix.IsHermitian.sum_comp_eigenvalues` — a product or sum of a function over the
  matrix-indexed eigenvalues is the same over the sorted eigenvalues.
* {forward}`Matrix.spectrum_real_diagonal_ofReal`: the real spectrum of the diagonal matrix of real
  numbers $`d(i)`, read in $`\mathbb{k}`, is the range of $`d`.

## References

* R. A. Horn, C. R. Johnson, _Matrix Analysis_, 2nd ed., Cambridge University Press (2013),
  Theorem 1.3.22 ($`AB` and $`BA` have the same nonzero eigenvalues).
* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), §4.1 (ordered diagonal coordinate of the spectral change of variables).
-/

public section

noncomputable section

open Unitary
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι 𝕜}
  (hB : B.IsHermitian)
include hB

/-- The entrywise spectral expansion of a Hermitian matrix: with $`U` =
{lean}`hB.eigenvectorUnitary`, $`B(i, j) = \sum_k \lambda(k) \, U(i, k) \, \overline{U(j, k)}`,
where $`\lambda` = {lean}`hB.eigenvalues`. -/
theorem apply_eq_sum_eigenvalues (i j : ι) :
    B i j = ∑ k, (hB.eigenvalues k : 𝕜) * (hB.eigenvectorUnitary : Matrix ι ι 𝕜) i k *
      star ((hB.eigenvectorUnitary : Matrix ι ι 𝕜) j k) := by
  conv_lhs => rw [hB.spectral_theorem]
  rw [conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, star_apply, Function.comp_apply]
  ring

/-- The eigenvectors of a Hermitian matrix are eigenvectors of the associated linear map on
Euclidean space. -/
@[simp]
theorem toEuclideanLin_eigenvectorBasis (j : ι) :
    B.toEuclideanLin (hB.eigenvectorBasis j) = (hB.eigenvalues j : 𝕜) • hB.eigenvectorBasis j := by
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp [toLpLin_apply, hB.mulVec_eigenvectorBasis]

/-- Raising a Hermitian matrix to the power {lean}`k` raises its eigenvalues to the same power
on the original orthonormal eigenbasis. -/
theorem toEuclideanLin_pow_eigenvectorBasis (k : ℕ) (j : ι) :
    (B ^ k).toEuclideanLin (hB.eigenvectorBasis j) =
      (hB.eigenvalues j : 𝕜) ^ k • hB.eigenvectorBasis j := by
  have hj : Module.End.HasEigenvector B.toEuclideanLin (hB.eigenvalues j : 𝕜)
      (hB.eigenvectorBasis j) :=
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (hB.toEuclideanLin_eigenvectorBasis j),
        norm_ne_zero_iff.mp (by simp)⟩
  rw [Matrix.toLpLin_pow]
  exact hj.pow_apply k

/-- In the eigen-coordinates of a Hermitian matrix, its quadratic form is the sum of the squared
moduli of the coordinates weighted by the eigenvalues. -/
theorem inner_toEuclideanLin_sum_smul_eigenvectorBasis (c : ι → 𝕜) :
    ⟪∑ j, c j • hB.eigenvectorBasis j,
      B.toEuclideanLin (∑ j, c j • hB.eigenvectorBasis j)⟫_𝕜 =
      ∑ j, (hB.eigenvalues j : 𝕜) * (‖c j‖ : 𝕜) ^ 2 := by
  rw [map_sum]
  simp_rw [map_smul, hB.toEuclideanLin_eigenvectorBasis, smul_smul]
  rw [hB.eigenvectorBasis.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, RCLike.conj_mul]
  ring

/-- The pencil $`1 - c \cdot B` is conjugate, by the eigenvector unitary of {lean}`B`, to the
diagonal matrix with entries $`1 - c \cdot \lambda(j)`, with $`\lambda` the eigenvalues
{name}`Matrix.IsHermitian.eigenvalues` of $`\mathit{hB}`. -/
theorem one_sub_smul_eq_conjStarAlgAut_diagonal (c : 𝕜) :
    1 - c • B =
      conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary
        (diagonal fun j => 1 - c * (hB.eigenvalues j : 𝕜)) := by
  have h : (diagonal fun j => 1 - c * (hB.eigenvalues j : 𝕜)) =
      1 - c • diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
    simp [← diagonal_one, ← diagonal_sub, ← diagonal_smul, Pi.smul_def]
  rw [h, map_sub, map_one, map_smul, ← hB.spectral_theorem]

open scoped ComplexOrder in
/-- The pencil $`1 - c \cdot B` is positive definite exactly when $`c \cdot \lambda(j) < 1` for
every eigenvalue. -/
theorem posDef_one_sub_smul_iff (c : ℝ) :
    (1 - c • B).PosDef ↔ ∀ j, c * hB.eigenvalues j < 1 := by
  have hentry (j : ι) : 1 - (c : 𝕜) * (hB.eigenvalues j : 𝕜) =
      ((1 - c * hB.eigenvalues j : ℝ) : 𝕜) := by push_cast; ring
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),
    hB.one_sub_smul_eq_conjStarAlgAut_diagonal (c : 𝕜), conjStarAlgAut_apply,
    IsUnit.posDef_star_right_conjugate_iff isUnit_coe, posDef_diagonal_iff]
  simp only [hentry, RCLike.ofReal_pos, sub_pos]

/-- The determinant of the pencil $`1 - c \cdot B` is the product of $`1 - c \cdot \lambda(j)` over
the eigenvalues. -/
theorem det_one_sub_smul (c : 𝕜) :
    (1 - c • B).det = ∏ j, (1 - c * (hB.eigenvalues j : 𝕜)) := by
  rw [hB.one_sub_smul_eq_conjStarAlgAut_diagonal c, conjStarAlgAut_apply, det_mul, det_mul,
    mul_right_comm, ← det_mul, mul_star_self_of_mem hB.eigenvectorUnitary.property, det_one,
    one_mul, det_diagonal]

/-- The trace of a natural power of a Hermitian matrix is the sum of the corresponding
powers of its eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues_pow (k : ℕ) :
    (B ^ k).trace = ∑ j, (hB.eigenvalues j : 𝕜) ^ k := by
  conv_lhs => rw [hB.spectral_theorem, ← map_pow]
  rw [conjStarAlgAut_apply, trace_mul_cycle, star_mul_self_of_mem hB.eigenvectorUnitary.property,
    one_mul, diagonal_pow, trace_diagonal]
  simp

end Matrix.IsHermitian

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

/-- *Bilinear expansion of powers of a Hermitian matrix.* For a real Hermitian matrix {lean}`T`,
$`x \cdot (T^m) y = \sum_j \mu_j^m c_j(x) c_j(y)`, where $`\mu_j` are the eigenvalues and
$`c_j` the eigen-coordinates. -/
theorem dotProduct_pow_mulVec_eq_sum (hT : T.IsHermitian) (m : ℕ) (x y : ι → ℝ) :
    x ⬝ᵥ ((T ^ m) *ᵥ y) =
      ∑ j, hT.eigenvalues j ^ m *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
  have hb : ∀ i, (T ^ m).toEuclideanLin (hT.eigenvectorBasis i) =
      hT.eigenvalues i ^ m • hT.eigenvectorBasis i := fun i ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hT.toEuclideanLin_pow_eigenvectorBasis m i
  have hcoord : ∀ j, hT.eigenvectorBasis.repr
        ((T ^ m).toEuclideanLin (WithLp.toLp 2 y)) j =
      hT.eigenvalues j ^ m * hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j :=
    fun j ↦ hT.eigenvectorBasis.repr_apply_of_eigenbasis (T ^ m).toEuclideanLin hb
      (WithLp.toLp 2 y) j
  calc x ⬝ᵥ ((T ^ m) *ᵥ y) =
        ⟪WithLp.toLp 2 x, (T ^ m).toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ := by
        simp only [Matrix.toLpLin_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    _ = ∑ j, hT.eigenvalues j ^ m *
          (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
        rw [hT.eigenvectorBasis.inner_eq_sum_repr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcoord j]
        simp only [conj_trivial]
        ring

/-- *Bilinear expansion of a Hermitian form.* For a real Hermitian matrix {lean}`T`,
$`x \cdot T y = \sum_j \mu_j c_j(x) c_j(y)`, where $`\mu_j` are the eigenvalues and
$`c_j` the eigen-coordinates. -/
theorem dotProduct_mulVec_eq_sum (hT : T.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ (T *ᵥ y) =
      ∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
  simpa only [pow_one] using hT.dotProduct_pow_mulVec_eq_sum 1 x y

end Matrix.IsHermitian

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι 𝕜}
  (hB : B.IsHermitian)
include hB

/-- Unitary diagonalization of a Hermitian matrix as a matrix product: $`U^{\mathsf H} B U` is the
diagonal matrix of the eigenvalues of {lean}`B`, where $`U` = {lean}`hB.eigenvectorUnitary`. -/
theorem star_eigenvectorUnitary_mul_mul_eigenvectorUnitary :
    star (hB.eigenvectorUnitary : Matrix ι ι 𝕜) * B * (hB.eigenvectorUnitary : Matrix ι ι 𝕜) =
      diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  simpa [Unitary.conjStarAlgAut_star_apply] using hB.conjStarAlgAut_star_eigenvectorUnitary

/-- The coordinates $`U^{\mathsf H} u` of an eigenvector {lean}`u` of {lean}`B` for the eigenvalue
{lean}`μ`, in the eigenbasis $`U` = {lean}`hB.eigenvectorUnitary`, vanish at every index whose
eigenvalue differs from {lean}`μ`. -/
theorem star_eigenvectorUnitary_mulVec_apply_eq_zero {μ : ℝ} {u : ι → 𝕜}
    (hu : B *ᵥ u = (μ : 𝕜) • u) {k : ι} (hk : hB.eigenvalues k ≠ μ) :
    (star (hB.eigenvectorUnitary : Matrix ι ι 𝕜) *ᵥ u) k = 0 := by
  set U : Matrix ι ι 𝕜 := (hB.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.property
  have h : diagonal (RCLike.ofReal ∘ hB.eigenvalues) *ᵥ (star U *ᵥ u) =
      (μ : 𝕜) • (star U *ᵥ u) := by
    rw [← hB.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary, ← mulVec_mulVec,
      mulVec_mulVec _ U, hU', one_mulVec, ← mulVec_mulVec, hu, mulVec_smul]
  have hk' := congrFun h k
  simp only [mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hk'
  have h' : ((hB.eigenvalues k : 𝕜) - μ) * (star U *ᵥ u) k = 0 := by rw [sub_mul, hk', sub_self]
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (by exact_mod_cast hk))

/-- The adjugate of $`\lambda(k_0) - B` multiplies an eigenvector of a Hermitian matrix {lean}`B`
for the eigenvalue $`\lambda(k_0)` = {lean}`hB.eigenvalues k₀` by the product
$`\prod_{k \ne k_0} (\lambda(k_0) - \lambda(k))` of the gaps to the eigenvalues at the other
indices. This product vanishes unless the eigenvalue is simple. -/
theorem adjugate_scalar_sub_mulVec_eq_prod_smul {k₀ : ι} {u : ι → 𝕜}
    (hu : B *ᵥ u = (hB.eigenvalues k₀ : 𝕜) • u) :
    Matrix.adjugate (scalar ι (hB.eigenvalues k₀ : 𝕜) - B) *ᵥ u =
      (∏ k ∈ Finset.univ.erase k₀, ((hB.eigenvalues k₀ - hB.eigenvalues k : ℝ) : 𝕜)) • u := by
  set U : Matrix ι ι 𝕜 := (hB.eigenvectorUnitary : Matrix ι ι 𝕜)
  set d := hB.eigenvalues
  set μ := d k₀
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.property
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.property
  -- In the eigenbasis, `μ - B` is the diagonal matrix of the gaps `μ - λₖ`.
  have hN : scalar ι (μ : 𝕜) - B = U * diagonal (fun k ↦ ((μ - d k : ℝ) : 𝕜)) * star U := by
    have hD : diagonal (fun k ↦ ((μ - d k : ℝ) : 𝕜)) =
        (μ : 𝕜) • 1 - diagonal (RCLike.ofReal ∘ d) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
      simp
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU',
      scalar_apply, ← smul_one_eq_diagonal]
    conv_lhs => rw [hB.spectral_theorem, conjStarAlgAut_apply]
  -- Conjugation by a unitary commutes with the adjugate.
  have hadj : Matrix.adjugate (scalar ι (μ : 𝕜) - B) =
      U * Matrix.adjugate (diagonal fun k ↦ ((μ - d k : ℝ) : 𝕜)) * star U := by
    rw [hN, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_eq_det_smul_of_mul_eq_one hU,
      adjugate_eq_det_smul_of_mul_eq_one hU']
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [← det_mul, hU', det_one, one_smul]
  -- Off `k₀`, either the eigen-coordinate of `u` or the adjugate entry, a product containing the
  -- gap `μ - λ k₀ = 0`, vanishes.
  have hdiag : Matrix.adjugate (diagonal fun k ↦ ((μ - d k : ℝ) : 𝕜)) *ᵥ (star U *ᵥ u) =
      (∏ k ∈ Finset.univ.erase k₀, ((μ - d k : ℝ) : 𝕜)) • (star U *ᵥ u) := by
    ext k
    rw [adjugate_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    obtain rfl | hk := eq_or_ne k₀ k
    · rfl
    obtain hdk | hdk := ne_or_eq (d k) μ
    · rw [hB.star_eigenvectorUnitary_mulVec_apply_eq_zero hu hdk, mul_zero, mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k₀⟩) (by simp [μ]),
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ k⟩)
          (by rw [hdk, sub_self, RCLike.ofReal_zero])]
  rw [hadj, ← mulVec_mulVec, ← mulVec_mulVec, hdiag, mulVec_smul, mulVec_mulVec, hU', one_mulVec]

/-- A unit eigenvector {lean}`u` of a simple eigenvalue $`\lambda(k_0)` of a Hermitian matrix
{lean}`B` is a unimodular multiple of the {lean}`k₀`-th column of $`U` =
{lean}`hB.eigenvectorUnitary`, so $`\langle u, C u \rangle = (U^{\mathsf H} C U)(k_0, k_0)` for
every matrix {lean}`C`. -/
theorem star_dotProduct_mulVec_eq_of_simple {k₀ : ι}
    (hk₀ : ∀ k ≠ k₀, hB.eigenvalues k ≠ hB.eigenvalues k₀) {u : ι → 𝕜}
    (hu : B *ᵥ u = (hB.eigenvalues k₀ : 𝕜) • u) (hu1 : star u ⬝ᵥ u = 1) (C : Matrix ι ι 𝕜) :
    star u ⬝ᵥ (C *ᵥ u) =
      (star (hB.eigenvectorUnitary : Matrix ι ι 𝕜) * C * hB.eigenvectorUnitary) k₀ k₀ := by
  set U : Matrix ι ι 𝕜 := (hB.eigenvectorUnitary : Matrix ι ι 𝕜)
  set d := hB.eigenvalues
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.property
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.property
  -- Coordinates of `u` in the eigenbasis vanish off `k₀`.
  set w := star U *ᵥ u
  have huw : u = U *ᵥ w := by rw [mulVec_mulVec, hU', one_mulVec]
  have hw : w = Pi.single k₀ (w k₀) := by
    ext k
    obtain rfl | hk := eq_or_ne k k₀
    · simp
    rw [Pi.single_eq_of_ne hk]
    exact hB.star_eigenvectorUnitary_mulVec_apply_eq_zero hu (hk₀ k hk)
  have hconj (D : Matrix ι ι 𝕜) : star u ⬝ᵥ (D *ᵥ u) = star w ⬝ᵥ ((star U * D * U) *ᵥ w) := by
    rw [huw, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, star_eq_conjTranspose,
      Matrix.mul_assoc]
  have hsingle (D : Matrix ι ι 𝕜) (a : 𝕜) :
      star (Pi.single k₀ a) ⬝ᵥ (D *ᵥ Pi.single k₀ a) = star a * a * D k₀ k₀ := by
    rw [← Pi.single_star, single_dotProduct]
    simp only [mulVec, dotProduct_single]
    ring
  have h1 : star (w k₀) * w k₀ = 1 := by
    have h := hconj 1
    rw [Matrix.mul_one, hU, hw, hsingle, one_mulVec, hu1] at h
    simpa using h.symm
  rw [hconj, hw, hsingle, h1, one_mul]

end Matrix.IsHermitian

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Finite ι] [DecidableEq ι] {B : Matrix ι ι 𝕜}

open scoped ComplexOrder Topology in
/-- For all real $`c` close enough to $`0`, the pencil $`1 - c \cdot B` is positive definite. -/
theorem eventually_posDef_one_sub_smul (hB : B.IsHermitian) :
    ∀ᶠ c in 𝓝 (0 : ℝ), (1 - c • B).PosDef := by
  have := Fintype.ofFinite ι
  simp only [hB.posDef_one_sub_smul_iff]
  exact Filter.eventually_all.2 fun j =>
    ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds zero_lt_one)

end Matrix.IsHermitian

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

open Function Module.End in
/-- Two commuting Hermitian matrices share an orthonormal eigenbasis with real eigenvalues. -/
theorem exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_commute
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ (e : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (a b : ι → ℝ),
      (∀ i, toEuclideanLin A (e i) = (a i : 𝕜) • e i) ∧
      ∀ i, toEuclideanLin B (e i) = (b i : 𝕜) • e i := by
  let T (k : Bool) : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
    cond k (toEuclideanLin B) (toEuclideanLin A)
  have hs (k : Bool) : (T k).IsSymmetric := by
    cases k <;> exact isSymmetric_toEuclideanLin_iff.mpr (by assumption)
  have hc : Pairwise (Commute on T) :=
    pairwise_on_bool.mpr (hAB.symm.map (Matrix.toLpLinAlgEquiv 2))
  obtain ⟨e, d, he⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      hs hc finrank_euclideanSpace.symm
  have hre (k i) : ((RCLike.re (d k i) : ℝ) : 𝕜) = d k i :=
    RCLike.conj_eq_iff_re.mp <| (hs k).conj_eigenvalue_eq_self <|
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (he k i), e.toBasis.ne_zero i⟩
  exact ⟨e, fun i => RCLike.re (d false i), fun i => RCLike.re (d true i),
    fun i => by rw [hre]; exact he false i, fun i => by rw [hre]; exact he true i⟩

/-- If the kernel of {lean}`B` lies in the kernel of the Hermitian matrix {lean}`A`, then an
eigenvector of {lean}`B` with eigenvalue zero is orthogonal to every eigenvector of {lean}`A` with
nonzero eigenvalue: a nonzero overlap forces the eigenvalue of {lean}`A` to vanish. -/
theorem eigenvalues_eq_zero_of_inner_ne_zero (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) {i j : ι}
    (hij : ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 ≠ 0) (hj : hB.eigenvalues j = 0) :
    hA.eigenvalues i = 0 := by
  have hker : A *ᵥ ⇑(hB.eigenvectorBasis j) = 0 := by
    have hv : B *ᵥ ⇑(hB.eigenvectorBasis j) = 0 := by
      rw [hB.mulVec_eigenvectorBasis, hj, zero_smul]
    exact h hv
  have hsymm := isSymmetric_toEuclideanLin_iff.mpr hA (hA.eigenvectorBasis i)
    (hB.eigenvectorBasis j)
  rw [hA.toEuclideanLin_eigenvectorBasis, inner_smul_left] at hsymm
  simpa [toLpLin_apply, hker, hij] using hsymm

/-- Two Hermitian matrices are equal if pairs from their chosen orthonormal eigenbases
with nonzero overlap have equal eigenvalues. -/
theorem eq_of_forall_inner_ne_zero_imp_eigenvalues_eq (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ i j, ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 ≠ 0 →
      hA.eigenvalues i = hB.eigenvalues j) : A = B := by
  apply toEuclideanLin.injective
  exact hA.eigenvectorBasis.linearMap_eq_of_forall_inner_ne_zero_imp_eigenvalues_eq
    hB.eigenvectorBasis.toBasis hA.toEuclideanLin_eigenvectorBasis
    hB.toEuclideanLin_eigenvectorBasis
    fun i j hij ↦ by rw [h i j hij]

end Matrix.IsHermitian

namespace Matrix

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let $`0 \le A \le B`, that is {lean}`A` and $`B - A` positive semidefinite, let $`u` be a unit
eigenvector of {lean}`A` with eigenvalue $`a`, and let {lean}`B` have eigenvalues $`b_j` and
orthonormal eigenvectors $`v_j`. Then $`a \sum_j b_j^{-1} \|\langle u, v_j \rangle\|^2 \le 1`, that
is $`a \langle u, B^{-1} u \rangle \le 1` for the pseudo-inverse $`B^{-1}` of {lean}`B`, with the
convention $`0^{-1} = 0`. For $`a = 0` the bound is trivial. -/
theorem PosSemidef.eigenvalues_mul_sum_inv_mul_le_one {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (hB : B.IsHermitian) (i : ι) :
    hA.1.eigenvalues i * ∑ j, (hB.eigenvalues j)⁻¹ *
      ‖⟪hA.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 ≤ 1 := by
  obtain hi | hi := (hA.eigenvalues_nonneg i).eq_or_lt
  · simp [← hi]
  set a := hA.1.eigenvalues i
  set u := hA.1.eigenvectorBasis i
  set v := hB.eigenvectorBasis
  set b := hB.eigenvalues
  set c : ι → 𝕜 := fun j ↦ ⟪v j, u⟫_𝕜
  set s : ℝ := ∑ j, (b j)⁻¹ * ‖⟪u, v j⟫_𝕜‖ ^ 2
  rcases (hA.eigenvalues_nonneg i).eq_or_lt with ha | hi
  · have ha0 : a = 0 := ha.symm
    rw [ha0, zero_mul]
    exact zero_le_one
  have hb (j : ι) : 0 ≤ b j := by simpa using (hA.add hBA).eigenvalues_nonneg j
  have hcn (j : ι) : ‖c j‖ = ‖⟪u, v j⟫_𝕜‖ := norm_inner_symm _ _
  -- The test vector `y = B⁻¹ u`, written in the eigenbasis of `B`, has `⟪y, B y⟫ = ⟪u, y⟫ = s`.
  set y : EuclideanSpace 𝕜 ι := ∑ j, (((b j)⁻¹ : ℝ) * c j : 𝕜) • v j
  have hyBy : ⟪y, B.toEuclideanLin y⟫_𝕜 = s := by
    rw [hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    have key (j : ι) :
        b j * ‖(((b j)⁻¹ : ℝ) : 𝕜) * c j‖ ^ 2 = (b j)⁻¹ * ‖⟪u, v j⟫_𝕜‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (hb j)), hcn]
      by_cases h : b j = 0
      · simp [h]
      · field_simp
    simp only [s, b, ← key, RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow]
  have huy : ⟪u, y⟫_𝕜 = s := by
    conv_lhs => rw [← v.sum_repr' u]
    rw [v.orthonormal.inner_sum]
    simp only [s]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, RCLike.conj_mul, hcn]
  have hTu : A.toEuclideanLin u = (a : 𝕜) • u := hA.1.toEuclideanLin_eigenvectorBasis i
  have huu : ⟪u, u⟫_𝕜 = 1 := hA.1.eigenvectorBasis.inner_eq_one i
  have hTyu : ⟪A.toEuclideanLin y, u⟫_𝕜 = a * s := by
    rw [isSymmetric_toEuclideanLin_iff.mpr hA.1, hTu, inner_smul_right, ← inner_conj_symm, huy,
      RCLike.conj_ofReal]
  -- Positivity of `B - A` at `y` gives `re ⟪A y, y⟫ ≤ s`.
  have hyAy : RCLike.re ⟪A.toEuclideanLin y, y⟫_𝕜 ≤ s := by
    have h := (isPositive_toEuclideanLin_iff.2 hBA).re_inner_nonneg_left y
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at h
    rwa [inner_re_symm (𝕜 := 𝕜) (B.toEuclideanLin y), hyBy, RCLike.ofReal_re] at h
  -- Positivity of `A` at `u - a y` gives `0 ≤ a - 2 a² s + a² re ⟪A y, y⟫ ≤ a - a² s`.
  have h := (isPositive_toEuclideanLin_iff.2 hA).re_inner_nonneg_left (u - (a : 𝕜) • y)
  simp only [map_sub, map_smul, hTu, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, huu, huy, hTyu, RCLike.conj_ofReal, RCLike.re_ofReal_mul, mul_one,
    RCLike.ofReal_re] at h
  nlinarith [mul_le_mul_of_nonneg_left hyAy (mul_nonneg hi.le hi.le)]

end Matrix

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

open Polynomial in
/-- If the characteristic polynomial of a Hermitian matrix {lean}`A` is $`X^k` times that of a
Hermitian matrix {lean}`B`, then the eigenvalues of {lean}`A`, counted with multiplicity, are those
of {lean}`B` together with {lean}`k` additional zeros. -/
theorem IsHermitian.map_eigenvalues_of_charpoly_eq_X_pow_mul {A : Matrix ι ι 𝕜}
    {B : Matrix κ κ 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ}
    (h : A.charpoly = X ^ k * B.charpoly) :
    Finset.univ.val.map hA.eigenvalues =
      Multiset.replicate k 0 + Finset.univ.val.map hB.eigenvalues := by
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  rw [Multiset.map_map, ← hA.roots_charpoly_eq_eigenvalues, h,
    roots_mul ((monic_X_pow k).mul B.charpoly_monic).ne_zero, roots_X_pow,
    hB.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Multiset.nsmul_singleton]

open Polynomial in
/-- If the characteristic polynomial of a Hermitian matrix {lean}`A` is $`X^k` times that of a
Hermitian matrix {lean}`B`, then summing a function over the eigenvalues of {lean}`A` gives its sum
over the eigenvalues of {lean}`B` plus {lean}`k` copies of its value at $`0`. -/
theorem IsHermitian.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul {M : Type*} [AddCommMonoid M]
    {A : Matrix ι ι 𝕜} {B : Matrix κ κ 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) {k : ℕ}
    (h : A.charpoly = X ^ k * B.charpoly) (g : ℝ → M) :
    ∑ i, g (hA.eigenvalues i) = k • g 0 + ∑ j, g (hB.eigenvalues j) := by
  have := congrArg (fun s => (s.map g).sum) (hA.map_eigenvalues_of_charpoly_eq_X_pow_mul hB h)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    Multiset.map_map, Function.comp_def] at this
  rwa [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]

/-- {lean}`Aᴴ * A` and {lean}`A * Aᴴ` have the same nonzero eigenvalues, counted with multiplicity.
-/
theorem filter_map_eigenvalues_conjTranspose_mul_self (A : Matrix ι κ 𝕜) :
    (Finset.univ.val.map (isHermitian_conjTranspose_mul_self A).eigenvalues).filter (· ≠ 0) =
      (Finset.univ.val.map (isHermitian_mul_conjTranspose_self A).eigenvalues).filter
        (· ≠ 0) := by
  rcases le_total (Fintype.card ι) (Fintype.card κ) with hle | hle
  · rw [IsHermitian.map_eigenvalues_of_charpoly_eq_X_pow_mul _
      (isHermitian_mul_conjTranspose_self A) (charpoly_mul_comm_of_le Aᴴ A hle)]
    simp +contextual [Multiset.mem_replicate]
  · rw [IsHermitian.map_eigenvalues_of_charpoly_eq_X_pow_mul
      (isHermitian_mul_conjTranspose_self A) (isHermitian_conjTranspose_mul_self A)
      (charpoly_mul_comm_of_le A Aᴴ hle)]
    simp +contextual [Multiset.mem_replicate]

end Matrix

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [LinearOrder ι]

/-- If a real diagonal decreases along a linear order on its finite index type, its entries listed
in that order are the ordered eigenvalues of every unitary conjugate of the diagonal. -/
theorem eigenvalues₀_conjStarAlgAut_diagonal (U : unitaryGroup ι 𝕜) {d : ι → ℝ}
    (hd : Antitone d) (hA : (Unitary.conjStarAlgAut ℝ _ U
      (diagonal fun i ↦ (d i : 𝕜))).IsHermitian) :
    hA.eigenvalues₀ = d ∘ Fintype.orderIsoFinOfCardEq ι rfl := by
  let D := diagonal fun i : ι ↦ (d i : 𝕜)
  let o := Fintype.orderIsoFinOfCardEq ι rfl
  have hC : (Unitary.conjStarAlgAut ℝ _ U D).charpoly = D.charpoly := by
    rw [Unitary.conjStarAlgAut_apply, ← inv_eq_left_inv (Unitary.coe_star_mul_self U)]
    exact charpoly_units_conj (Unitary.toUnits U) D
  rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀, hC,
    roots_charpoly_diagonal, Multiset.map_map]
  have hmap : Finset.univ.val.map (RCLike.re ∘ fun i ↦ (d i : 𝕜)) =
      (List.ofFn (d ∘ o) : Multiset ℝ) := by
    have ho : Finset.univ.val.map (d ∘ o) = Finset.univ.val.map d := by
      rw [← Multiset.map_map, ← OrderIso.coe_toEquiv, Multiset.map_univ_val_equiv]
    rw [← Fin.univ_val_map, ho]
    simp
  rw [hmap, Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (by
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (hd.comp_monotone o.monotone).sortedGE_ofFn)

end Matrix

namespace Matrix.IsSymm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *Orthogonal diagonalization.* A real symmetric matrix is
$`O \cdot \operatorname{diagonal}(d) \cdot O^{-1}` for an invertible $`O` with $`O^{-1} = O^T`; one
can take for $`O` the eigenvector unitary and for $`d` the eigenvalues. -/
theorem exists_orthogonal_diagonal {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    ∃ (O : GL ι ℝ) (d : ι → ℝ), ((O⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) = (O : Matrix ι ι ℝ)ᵀ ∧
      X = O * diagonal d * ((O⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) := by
  have hH : X.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hX
  have hstar : star (hH.eigenvectorUnitary : Matrix ι ι ℝ) =
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ :=
    conjTranspose_eq_transpose_of_trivial _
  refine ⟨⟨hH.eigenvectorUnitary, (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ,
    hstar ▸ Unitary.coe_mul_star_self _, hstar ▸ Unitary.coe_star_mul_self _⟩,
    hH.eigenvalues, rfl, ?_⟩
  conv_lhs => rw [hH.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, hstar]

end Matrix.IsSymm

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- Reindexing a sorted eigenvalue by the canonical finite equivalence gives the
corresponding matrix-indexed eigenvalue. -/
@[simp]
theorem eigenvalues_apply_equivOfCardEq (hA : A.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i) =
      hA.eigenvalues₀ i := by
  simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Each sorted eigenvalue of a Hermitian matrix belongs to its real spectrum. -/
theorem eigenvalues₀_mem_spectrum_real (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ∈ spectrum ℝ A :=
  hA.eigenvalues_apply_equivOfCardEq i ▸ hA.eigenvalues_mem_spectrum_real _

/-- The sorted eigenvalue at the index the canonical finite equivalence sends to {lean}`i` is the
matrix-indexed eigenvalue at {lean}`i`. -/
theorem eigenvalues₀_equivOfCardEq_symm (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i) =
      hA.eigenvalues i := by
  rw [← eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]

/-- A product of a function over the matrix-indexed eigenvalues of a Hermitian matrix is its
product over the sorted eigenvalues. -/
@[to_additive /-- A sum of a function over the matrix-indexed eigenvalues of a Hermitian matrix is
its sum over the sorted eigenvalues. -/]
theorem prod_comp_eigenvalues {M : Type*} [CommMonoid M] (hA : A.IsHermitian) (g : ℝ → M) :
    ∏ i, g (hA.eigenvalues i) = ∏ k, g (hA.eigenvalues₀ k) := by
  rw [← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))]
  simp only [eigenvalues_apply_equivOfCardEq]

/-- A simple sorted eigenvalue is simple as a matrix-indexed eigenvalue at the index given by the
canonical finite equivalence. -/
theorem eigenvalues_ne_eigenvalues_equivOfCardEq (hA : A.IsHermitian)
    {i : Fin (Fintype.card ι)} (hi : ∀ j ≠ i, hA.eigenvalues₀ j ≠ hA.eigenvalues₀ i) :
    ∀ k ≠ Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i, hA.eigenvalues k ≠
      hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i) := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  intro k hk
  have hk' : e.symm k ≠ i := fun h ↦ hk (by rw [← h, e.apply_symm_apply])
  simpa [e, IsHermitian.eigenvalues] using hi _ hk'

/-- A Hermitian matrix whose eigenvalues are all equal to {lean}`c` is $`c \cdot 1`. -/
theorem eq_smul_one_of_eigenvalues_eq (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ i, hA.eigenvalues i = c) : A = c • (1 : Matrix ι ι 𝕜) := by
  have hdiag : diagonal (RCLike.ofReal ∘ hA.eigenvalues) = algebraMap 𝕜 (Matrix ι ι 𝕜) c := by
    ext i j
    simp [hc, diagonal_apply, algebraMap_matrix_apply]
  rw [hA.spectral_theorem, hdiag, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
    ← RCLike.real_smul_eq_coe_smul]

open Polynomial in
/-- A Hermitian matrix is annihilated by $`\prod (X - t)` over its distinct eigenvalues $`t`, the
distinct roots of its characteristic polynomial. -/
theorem aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero (hA : A.IsHermitian) :
    aeval A (∏ t ∈ A.charpoly.roots.toFinset, (X - C t)) = 0 := by
  set P := ∏ t ∈ A.charpoly.roots.toFinset, (X - C t) with hP
  have hz : aeval (RCLike.ofReal ∘ hA.eigenvalues : ι → 𝕜) P = 0 := by
    funext i
    rw [aeval_pi_apply₂, coe_aeval_eq_eval, hP, eval_prod]
    refine Finset.prod_eq_zero (i := (hA.eigenvalues i : 𝕜)) ?_ (by simp)
    simp [hA.roots_charpoly_eq_eigenvalues]
  have hA' : A = conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) hA.eigenvectorUnitary
      (diagonalAlgHom 𝕜 (RCLike.ofReal ∘ hA.eigenvalues)) := by
    simpa only [diagonalAlgHom_apply] using hA.spectral_theorem
  clear_value P
  rw [hA', aeval_algHom_apply, aeval_algHom_apply, hz, map_zero, map_zero]

/-- The real part of the determinant of a Hermitian matrix is the product of its eigenvalues. -/
theorem re_det_eq_prod_eigenvalues (hA : A.IsHermitian) :
    RCLike.re A.det = ∏ i, hA.eigenvalues i := by
  rw [hA.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]

/-- The real part of the trace of a Hermitian matrix is the sum of its eigenvalues. -/
theorem re_trace_eq_sum_eigenvalues (hA : A.IsHermitian) :
    RCLike.re A.trace = ∑ i, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]

/-- At a simple ordered eigenvalue $`\lambda_i`, the product
$`\prod_{j \ne i} (\lambda_i - \lambda_j)` over the remaining matrix-indexed eigenvalues does not
vanish. -/
theorem prod_erase_sub_eigenvalues_ne_zero (hA : A.IsHermitian)
    {i : Fin (Fintype.card ι)} (hi : ∀ j ≠ i, hA.eigenvalues₀ j ≠ hA.eigenvalues₀ i) :
    ∏ j ∈ Finset.univ.erase (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i),
      (hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i) -
        hA.eigenvalues j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2
    (hA.eigenvalues_ne_eigenvalues_equivOfCardEq hi j (Finset.ne_of_mem_erase hj)).symm

/-- Every ordered eigenvalue $`\mu` of a Hermitian matrix {lean}`A` is a root of its characteristic
polynomial, so $`\mu - A` is singular. -/
theorem det_scalar_eigenvalues₀_sub_eq_zero (hA : A.IsHermitian)
    (i : Fin (Fintype.card ι)) : (scalar ι (hA.eigenvalues₀ i : 𝕜) - A).det = 0 := by
  have hroot : (hA.eigenvalues₀ i : 𝕜) ∈ A.charpoly.roots := by
    rw [hA.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  rw [← eval_charpoly, ((Polynomial.mem_roots (charpoly_monic _).ne_zero).1 hroot).eq_zero]

end Matrix.IsHermitian

namespace Matrix

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι 𝕜}

/-- Each eigenvalue of a positive-semidefinite matrix is at most the real part of its trace. -/
theorem PosSemidef.eigenvalues_le_re_trace (hB : B.PosSemidef) (j : ι) :
    hB.isHermitian.eigenvalues j ≤ RCLike.re B.trace := by
  rw [hB.isHermitian.re_trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun i _ ↦ hB.eigenvalues_nonneg i) (Finset.mem_univ j)

/-- For a positive-semidefinite matrix {lean}`B` and a real {lean}`c` with
$`c \cdot \operatorname{re}(\operatorname{tr}(B)) < 1`, every eigenvalue $`\lambda(j)` of {lean}`B`
satisfies $`c \cdot \lambda(j) < 1`. -/
theorem PosSemidef.mul_eigenvalues_lt_one (hB : B.PosSemidef) {c : ℝ}
    (hc : c * RCLike.re B.trace < 1) (j : ι) : c * hB.isHermitian.eigenvalues j < 1 := by
  rcases le_or_gt 0 c with hc₀ | hc₀
  · exact (mul_le_mul_of_nonneg_left (hB.eigenvalues_le_re_trace j) hc₀).trans_lt hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc₀.le (hB.eigenvalues_nonneg j)).trans_lt one_pos

end Matrix

namespace Matrix.PosDef

/-- Simultaneous diagonalization of a real positive-definite matrix {lean}`A` and a real Hermitian
(symmetric) matrix {lean}`C`: there exist an invertible matrix
$`P : \operatorname{GL} \iota \mathbb{R}` and a vector $`\mathit{lam}` (the generalized eigenvalues
of {lean}`C` relative to {lean}`A`) such that $`P^T \cdot A \cdot P = 1` and
$`P^T \cdot C \cdot P = \operatorname{diagonal}(\mathit{lam})`. -/
theorem exists_simultaneous_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.IsHermitian) :
    ∃ (P : GL ι ℝ) (lam : ι → ℝ),
      (P : Matrix ι ι ℝ)ᵀ * A * (P : Matrix ι ι ℝ) = 1 ∧
      (P : Matrix ι ι ℝ)ᵀ * C * (P : Matrix ι ι ℝ) = Matrix.diagonal lam := by
  obtain ⟨P₁, hP₁⟩ := hA.exists_conjTranspose_mul_mul_eq_one
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hP₁
  let uP₁ : GL ι ℝ := ⟨P₁, P₁ᵀ * A, mul_eq_one_comm.mp hP₁, hP₁⟩
  set M := P₁ᵀ * C * P₁
  have hM : M.IsHermitian := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul P₁ hC
  have hMS : M.IsSymm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
    exact hM
  obtain ⟨O, lam, hO_inv, hM_diag⟩ := hMS.exists_orthogonal_diagonal
  have hOL : (O : Matrix ι ι ℝ)ᵀ * (O : Matrix ι ι ℝ) = 1 := by
    rw [← hO_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hOL_mul (X : Matrix ι ι ℝ) : (O : Matrix ι ι ℝ)ᵀ * ((O : Matrix ι ι ℝ) * X) = X := by
    rw [← Matrix.mul_assoc, hOL, Matrix.one_mul]
  have hP₁_mul (X : Matrix ι ι ℝ) : P₁ᵀ * (A * (P₁ * X)) = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₁, Matrix.one_mul]
  have hM_mul (X : Matrix ι ι ℝ) : P₁ᵀ * (C * (P₁ * X)) = M * X := by
    simp only [M, Matrix.mul_assoc]
  refine ⟨uP₁ * O, lam, ?_, ?_⟩
  · simp [Units.val_mul, uP₁, Matrix.transpose_mul, Matrix.mul_assoc, hP₁_mul, hOL]
  · simp [Units.val_mul, uP₁, Matrix.transpose_mul, Matrix.mul_assoc, hM_mul, hM_diag, hO_inv,
      hOL_mul, hOL]

end Matrix.PosDef

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real spectrum of a diagonal matrix with real entries, read in {lean}`𝕜`, is the set of its
diagonal entries. -/
@[simp]
theorem spectrum_real_diagonal_ofReal (d : ι → ℝ) :
    spectrum ℝ (diagonal (RCLike.ofReal ∘ d) : Matrix ι ι 𝕜) = Set.range d := by
  rw [← spectrum.preimage_algebraMap 𝕜, spectrum_diagonal]
  ext x
  simp [RCLike.algebraMap_eq_ofReal]

end Matrix
