/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Circulant
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.RingTheory.RootsOfUnity.Chebotarev
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete Fourier matrix and circulant matrices

The coordinate matrix of {name}`ZMod.dft` has rows indexed by frequencies and columns indexed by
sample positions. The transform is unnormalized. Its matrix simultaneously diagonalizes
all circulant matrices, with each diagonal given by the transform of the first column.

The Fourier matrix $`F` is symmetric, and its conjugate transpose acts by $`N` times the inverse
transform. Hence $`F^{H} F = F F^{H} = N \cdot 1`, the inverse of $`F` is $`N^{-1} \cdot F^{H}`, and
$`F / \sqrt{N}` is unitary. These identities are what turn a factorization of $`F` into a
factorization of its inverse.

## Main results

* {forward}`TauCeti.dftMatrix_mulVec`: the Fourier matrix acts by {name}`ZMod.dft`.
* {forward}`TauCeti.transpose_dftMatrix`: the Fourier matrix is symmetric.
* {forward}`TauCeti.conjTranspose_dftMatrix_mulVec`: its conjugate transpose acts by $`N` times the
  inverse transform.
* {forward}`TauCeti.conjTranspose_dftMatrix_mul_dftMatrix`,
  {forward}`TauCeti.dftMatrix_mul_conjTranspose_dftMatrix`: $`F^{H} F = F F^{H} = N \cdot 1`.
* {forward}`TauCeti.inv_dftMatrix`: $`F^{-1} = N^{-1} \cdot F^{H}`.
* {forward}`TauCeti.inv_sqrt_smul_dftMatrix_mem_unitaryGroup`: the normalized Fourier matrix is
  unitary.
* {forward}`TauCeti.dftMatrix_unitary`: the Fourier matrix is symmetric, its adjoint is its
  inverse up to a scalar, and normalization gives an element of {name}`Matrix.unitaryGroup`.
* {forward}`TauCeti.dftMatrix_mul_circulant`: the Fourier matrix intertwines a circulant matrix with
  the diagonal matrix of the discrete Fourier transform of its first column.
* {forward}`TauCeti.circulant_eq_inv_dftMatrix_mul_diagonal_mul`: the resulting similarity formula.
* {forward}`TauCeti.charpoly_circulant`, {forward}`TauCeti.roots_charpoly_circulant`,
  {forward}`TauCeti.spectrum_circulant`: the eigenvalues of a circulant matrix, with multiplicity,
  are the values of the discrete Fourier transform of its first column.
* {forward}`TauCeti.circulant_mulVec_stdAddChar_mul`, {forward}`TauCeti.hasEigenvector_circulant`:
  the character $`j \mapsto \psi(j k)`, where $`\psi` is {name}`ZMod.stdAddChar`, the $`k`-th
  column of $`F^{H}`, is an eigenvector of the circulant with first column $`a`, with eigenvalue
  {name}`ZMod.dft` of $`a` evaluated at $`k`.
* {forward}`TauCeti.det_circulant`, {forward}`TauCeti.isUnit_circulant_iff`: its determinant is the
  product of those values, so it is invertible exactly when the transform of its first column has no
  zero.
* {forward}`TauCeti.dftMatrix_mul_shift`: the Fourier matrix intertwines the cyclic shift by $`s`
  with the diagonal matrix whose entry at frequency $`k` is {name}`ZMod.stdAddChar` evaluated at
  $`-(s k)`.
* {forward}`TauCeti.dft_mul_eq_addRingConvolution`:
  $`N \cdot \operatorname{dft}(a \cdot b) = \operatorname{dft}(a) \star \operatorname{dft}(b)`
  (additive-ring convolution).
* {forward}`TauCeti.det_submatrix_dftMatrix_ne_zero`: for a prime $`p`, every square submatrix
  {name}`Matrix.submatrix` of {forward}`TauCeti.dftMatrix` $`p` along $`a` and $`b` with injective
  $`a, b : \iota \to \operatorname{ZMod}(p)` has nonzero determinant (Chebotarëv's theorem).

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, _Foundations of Signal Processing_,
  §3.6.3, equations (3.181a) and (3.181b), p. 259 of version 1.1.
* G. Plonka, D. Potts, G. Steidl and M. Tasche, _Numerical Fourier Analysis_, Birkhäuser, 2018,
  §3.2, (3.28), pp. 119–120, and Theorem 3.16, p. 124; §3.3, Corollary 3.33, (3.48),
  pp. 138–139.
* N. G. Chebotarëv (1926), as presented in P. Stevenhagen and H. W. Lenstra, Jr., *Chebotarëv and
  his density theorem*, Math. Intelligencer 18 (1996), no. 2, pp. 26–37.
* T. Tao, _An uncertainty principle for cyclic groups of prime order_, Math. Res. Lett. 12 (2005),
  121–127 (arXiv:math/0308286), Lemma 1.3.
-/

public section

open Matrix Polynomial
open scoped DiscreteConvolution ZMod

namespace TauCeti

/-- The matrix of the unnormalized discrete Fourier transform in the standard basis of
{lean}`ZMod N → ℂ`, with frequency $`k` in row $`k` and sample position $`j` in column $`j`. -/
noncomputable def dftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  LinearMap.toMatrix' (ZMod.dft : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ)).toLinearMap

variable {N : ℕ} [NeZero N]

/-- The entry at frequency {lean}`k` and position {lean}`j` is the character at $`-(j \cdot k)`. -/
@[simp]
theorem dftMatrix_apply (k j : ZMod N) : dftMatrix N k j = ZMod.stdAddChar (-(j * k)) := by
  simp [dftMatrix, ZMod.dft_apply, Pi.single_apply]

/-- Left multiplication of a vector by the Fourier matrix is the discrete Fourier transform. -/
@[simp]
theorem dftMatrix_mulVec (v : ZMod N → ℂ) : dftMatrix N *ᵥ v = ZMod.dft v := by
  simp [dftMatrix]

/-- The discrete Fourier matrix is a unit. -/
theorem isUnit_dftMatrix (N : ℕ) [NeZero N] : IsUnit (dftMatrix N) := by
  rw [dftMatrix, LinearMap.isUnit_toMatrix'_iff, Module.End.isUnit_iff]
  exact ZMod.dft.bijective

/-- The Fourier matrix intertwines the circulant with first column {lean}`v` and the diagonal
matrix with entries {lean}`ZMod.dft v`. -/
theorem dftMatrix_mul_circulant (v : ZMod N → ℂ) :
    dftMatrix N * circulant v = diagonal (ZMod.dft v) * dftMatrix N := by
  ext k j
  rw [diagonal_mul]
  simp only [Matrix.mul_apply, circulant_apply, dftMatrix_apply, ZMod.dft_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun l ↦ ?_
  simp only [Equiv.subRight_apply]
  have h : ZMod.stdAddChar (-(l * k)) =
      ZMod.stdAddChar (-((l - j) * k)) * ZMod.stdAddChar (-(j * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h, mul_right_comm]

/-- The discrete Fourier transform of the vector supported at {lean}`s` with value {lean}`c` is
{lean}`fun k ↦ ZMod.stdAddChar (-(s * k)) • c`. -/
@[simp]
theorem dft_single {E : Type*} [AddCommGroup E] [Module ℂ E] (s : ZMod N) (c : E) :
    ZMod.dft (Pi.single s c) = fun k ↦ ZMod.stdAddChar (-(s * k)) • c := by
  funext k
  simp [ZMod.dft_apply, Pi.single_apply]

/-- The cyclic shift by {lean}`s` moves the input at $`j` to $`j + s` and is diagonalized by the
Fourier matrix with multiplier {lean}`fun k ↦ ZMod.stdAddChar (-(s * k))` at frequency $`k`.
In particular, for $`s = 1` this is the negative-exponent Fourier phase of Plonka et al., equation
(3.43). -/
theorem dftMatrix_mul_shift (s : ZMod N) :
    dftMatrix N * circulant (Pi.single s (1 : ℂ)) =
      diagonal (fun k ↦ ZMod.stdAddChar (-(s * k))) * dftMatrix N := by
  simp only [dftMatrix_mul_circulant, dft_single, smul_eq_mul, mul_one]

/-- The additive convolution of two discrete Fourier transforms is {lean}`N` times the
discrete Fourier transform of the pointwise product (Plonka et al., Theorem 3.26, property 5). -/
theorem dft_mul_eq_addRingConvolution (a b : ZMod N → ℂ) :
    (N : ℂ) • ZMod.dft (a * b) = ZMod.dft a ⋆ᵣ₊ ZMod.dft b := by
  have hdiag : ZMod.dft (ZMod.dft a ⋆ᵣ₊ ZMod.dft b) =
      diagonal (ZMod.dft (ZMod.dft a)) *ᵥ ZMod.dft (ZMod.dft b) := by
    rw [← Matrix.circulant_mulVec_eq_addRingConvolution]
    simpa only [← Matrix.mulVec_mulVec, dftMatrix_mulVec] using
      congrArg (fun M ↦ M *ᵥ ZMod.dft b) (dftMatrix_mul_circulant (ZMod.dft a))
  apply ZMod.dft.injective
  rw [hdiag, ZMod.dft_const_smul]
  simp only [ZMod.dft_dft]
  funext k
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Conjugating the diagonal of Fourier coefficients by the Fourier matrix gives the circulant
with the original vector as first column. -/
theorem circulant_eq_inv_dftMatrix_mul_diagonal_mul (v : ZMod N → ℂ) :
    circulant v = (dftMatrix N)⁻¹ * diagonal (ZMod.dft v) * dftMatrix N := by
  rw [Matrix.mul_assoc, ← dftMatrix_mul_circulant]
  exact (Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dftMatrix N))).symm

/-- The characteristic polynomial of the circulant with first column {lean}`v` is the product of the
linear factors $`X - C(\mathcal{F}(v, k))`: the Fourier matrix conjugates it to the diagonal matrix
of {lean}`ZMod.dft v`. -/
theorem charpoly_circulant (v : ZMod N → ℂ) :
    (circulant v).charpoly = ∏ k, (X - C (ZMod.dft v k)) := by
  rw [circulant_eq_inv_dftMatrix_mul_diagonal_mul, ← (isUnit_dftMatrix N).unit_spec,
    charpoly_units_conj', charpoly_diagonal]

/-- The eigenvalues of the circulant with first column {lean}`v`, counted with multiplicity as the
roots of its characteristic polynomial, are the values of the discrete Fourier transform of
{lean}`v`. -/
theorem roots_charpoly_circulant (v : ZMod N → ℂ) :
    (circulant v).charpoly.roots = Finset.univ.val.map (ZMod.dft v) := by
  have h : Finset.univ.val.map (fun k ↦ X - C (ZMod.dft v k)) =
      (Finset.univ.val.map (ZMod.dft v)).map fun a ↦ X - C a :=
    (Multiset.map_map (fun a ↦ X - C a) (ZMod.dft v) _).symm
  rw [charpoly_circulant, Finset.prod_eq_multiset_prod, h, roots_multiset_prod_X_sub_C]

/-- The spectrum of the circulant with first column {lean}`v` is the set of values of the discrete
Fourier transform of {lean}`v`. -/
theorem spectrum_circulant (v : ZMod N → ℂ) :
    spectrum ℂ (circulant v) = Set.range (ZMod.dft v) := by
  ext r
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_circulant, IsRoot.def, eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm (a := r)]

/-- The circulant with first column {lean}`a` multiplies the character
{lean}`fun j ↦ (ZMod.stdAddChar (j * k) : ℂ)`, the {lean}`k`-th column of the conjugate transpose
of the Fourier matrix, by {lean}`ZMod.dft a k`. -/
theorem circulant_mulVec_stdAddChar_mul (a : ZMod N → ℂ) (k : ZMod N) :
    circulant a *ᵥ (fun j ↦ (ZMod.stdAddChar (j * k) : ℂ)) =
      ZMod.dft a k • fun j ↦ (ZMod.stdAddChar (j * k) : ℂ) := by
  have hψ : ⇑((ZMod.stdAddChar (N := N)).mulShift k) = fun j ↦ ZMod.stdAddChar (j * k) := by
    funext j
    rw [AddChar.mulShift_apply, mul_comm]
  have hdft : ∑ m, a m * (ZMod.stdAddChar (N := N)).mulShift k (-m) = ZMod.dft a k := by
    rw [ZMod.dft_apply]
    refine Fintype.sum_congr _ _ fun m ↦ ?_
    rw [AddChar.mulShift_apply, smul_eq_mul, mul_comm, mul_neg, mul_comm k]
  rw [← hψ, Matrix.circulant_mulVec_addChar, hdft]

/-- *The characters are eigenvectors of every circulant matrix.* The character
{lean}`fun j ↦ (ZMod.stdAddChar (j * k) : ℂ)`, the {lean}`k`-th column of the conjugate transpose
of the Fourier matrix, is an eigenvector of the circulant with first column {lean}`a`, with
eigenvalue {lean}`ZMod.dft a k`. See Plonka, Potts, Steidl and Tasche,
_Numerical Fourier Analysis_, Corollary 3.33, (3.48). -/
theorem hasEigenvector_circulant (a : ZMod N → ℂ) (k : ZMod N) :
    Module.End.HasEigenvector (circulant a).mulVecLin (ZMod.dft a k)
      (fun j ↦ (ZMod.stdAddChar (j * k) : ℂ)) := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply, circulant_mulVec_stdAddChar_mul]
  · simpa using congrFun h 0

/-- The determinant of the circulant with first column {lean}`v` is the product of the values of the
discrete Fourier transform of {lean}`v`. -/
theorem det_circulant (v : ZMod N → ℂ) : (circulant v).det = ∏ k, ZMod.dft v k := by
  rw [circulant_eq_inv_dftMatrix_mul_diagonal_mul, det_conj' (isUnit_dftMatrix N), det_diagonal]

/-- The circulant with first column {lean}`v` is invertible exactly when the discrete Fourier
transform of {lean}`v` has no zero. -/
theorem isUnit_circulant_iff (v : ZMod N → ℂ) :
    IsUnit (circulant v) ↔ ∀ k, ZMod.dft v k ≠ 0 := by
  simp [isUnit_iff_isUnit_det, det_circulant, Finset.prod_ne_zero_iff]

/-- The Fourier matrix is symmetric. -/
@[simp]
theorem transpose_dftMatrix : (dftMatrix N)ᵀ = dftMatrix N := by
  ext k j
  simp [mul_comm]

/-- The Fourier matrix is symmetric, as a {name}`Matrix.IsSymm` statement. -/
theorem isSymm_dftMatrix : (dftMatrix N).IsSymm :=
  transpose_dftMatrix

/-- The entry of the conjugate transpose at position {lean}`k` and frequency {lean}`j` is the
character at $`j \cdot k`. -/
theorem conjTranspose_dftMatrix_apply (k j : ZMod N) :
    (dftMatrix N)ᴴ k j = ZMod.stdAddChar (j * k) := by
  rw [conjTranspose_apply, dftMatrix_apply, RCLike.star_def, ← AddChar.map_neg_eq_conj, neg_neg,
    mul_comm]

/-- Left multiplication of a vector by the conjugate transpose of the Fourier matrix is {lean}`N`
times the inverse discrete Fourier transform. -/
@[simp]
theorem conjTranspose_dftMatrix_mulVec (v : ZMod N → ℂ) :
    (dftMatrix N)ᴴ *ᵥ v = (N : ℂ) • 𝓕⁻ v := by
  ext k
  simp only [mulVec, dotProduct, conjTranspose_dftMatrix_apply, Pi.smul_apply, ZMod.invDFT_apply,
    smul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℂ) ≠ 0)]

/-- The columns of the Fourier matrix are orthogonal, each of squared norm {lean}`N`:
$`F^{H} F = N \cdot 1`. -/
@[simp]
theorem conjTranspose_dftMatrix_mul_dftMatrix :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • 1 := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  rw [← mulVec_mulVec, dftMatrix_mulVec, conjTranspose_dftMatrix_mulVec,
    LinearEquiv.symm_apply_apply, smul_mulVec, one_mulVec]

/-- The rows of the Fourier matrix are orthogonal, each of squared norm {lean}`N`:
$`F F^{H} = N \cdot 1`.
-/
@[simp]
theorem dftMatrix_mul_conjTranspose_dftMatrix :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • 1 := by
  refine ext_iff_mulVec.2 fun v ↦ ?_
  rw [← mulVec_mulVec, conjTranspose_dftMatrix_mulVec, mulVec_smul, dftMatrix_mulVec,
    LinearEquiv.apply_symm_apply, smul_mulVec, one_mulVec]

/-- The inverse of the Fourier matrix is $`N^{-1}` times its conjugate transpose. -/
theorem inv_dftMatrix : (dftMatrix N)⁻¹ = (N : ℂ)⁻¹ • (dftMatrix N)ᴴ := by
  refine inv_eq_left_inv ?_
  rw [smul_mul_assoc, conjTranspose_dftMatrix_mul_dftMatrix, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)), one_smul]

/-- The Fourier matrix divided by $`\sqrt{N}` is unitary. -/
theorem inv_sqrt_smul_dftMatrix_mem_unitaryGroup :
    ((√N : ℝ) : ℂ)⁻¹ • dftMatrix N ∈ unitaryGroup (ZMod N) ℂ :=
  inv_sqrt_smul_mem_unitaryGroup_of_mul_conjTranspose_eq (Nat.cast_pos.2 N.pos_of_neZero)
    (by rw [RCLike.ofReal_natCast]; exact dftMatrix_mul_conjTranspose_dftMatrix)

/-- The Fourier matrix is symmetric, both adjoint products are $`N \cdot 1`, its inverse is
$`(N : \mathbb{C})^{-1}` times its adjoint, and dividing by {lean}`Real.sqrt N` gives a unitary
matrix. See Plonka, Potts, Steidl and Tasche, _Numerical Fourier Analysis_, §3.2. -/
theorem dftMatrix_unitary :
    (dftMatrix N)ᵀ = dftMatrix N ∧
      (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • 1 ∧
      dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • 1 ∧
      (dftMatrix N)⁻¹ = (N : ℂ)⁻¹ • (dftMatrix N)ᴴ ∧
      ((Real.sqrt N : ℂ)⁻¹ • dftMatrix N) ∈ Matrix.unitaryGroup (ZMod N) ℂ :=
  ⟨transpose_dftMatrix, conjTranspose_dftMatrix_mul_dftMatrix,
    dftMatrix_mul_conjTranspose_dftMatrix, inv_dftMatrix, inv_sqrt_smul_dftMatrix_mem_unitaryGroup⟩

end TauCeti

namespace TauCeti

/-- *Chebotarëv's theorem for square minors of the prime-modulus discrete Fourier matrix*
(Chebotarëv 1926; Stevenhagen–Lenstra 1996; Tao 2005, Lemma 1.3), specializing
{name}`Polynomial.IsRoot.det_pow_mul_ne_zero_of_cyclotomic`. For a prime {lean}`p`, a finite index
type {lean}`ι`, and injective maps $`a, b : \iota \to \operatorname{ZMod}(p)`, the square submatrix
{lean}`(dftMatrix p).submatrix a b` has nonzero determinant. -/
theorem det_submatrix_dftMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {a b : ι → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    ((dftMatrix p).submatrix a b).det ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hζ : (Polynomial.cyclotomic (p ^ (0 + 1)) ℂ).IsRoot (ZMod.stdAddChar (1 : ZMod p)) := by
    simpa only [zero_add, pow_one] using
      (ZMod.isPrimitiveRoot_stdAddChar_one p).isRoot_cyclotomic hp.pos
  have hmat : (dftMatrix p).submatrix a b =
      Matrix.of fun i j ↦ (ZMod.stdAddChar (1 : ZMod p)) ^ ((-a i).val * (b j).val) := by
    ext i j
    simp only [Matrix.submatrix_apply, dftMatrix_apply, Matrix.of_apply,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul, ZMod.natCast_zmod_val,
      neg_mul]
    rw [mul_comm]
  rw [hmat]
  exact hζ.det_pow_mul_ne_zero_of_cyclotomic hp
    (by simpa only [ZMod.natCast_zmod_val, Function.comp_def] using neg_injective.comp ha)
    (by simpa only [ZMod.natCast_zmod_val] using hb)

end TauCeti
