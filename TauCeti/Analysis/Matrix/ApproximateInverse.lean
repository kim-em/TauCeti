/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximate inverses and verified error bounds for matrix linear systems

An _approximate inverse_ $`R` of a matrix $`A` is one whose defect $`I - R A` is small.
The tests below give nonzero determinants, and invertibility when the scalars form a field.
The norm test also bounds the error of an approximate solution $`x` of $`A y = b` by its
preconditioned residual $`R (b - A x)`.

* *Spectral test.* If the spectral radius of $`I - R A` after mapping into a normed field is
  less than $`1`, then $`A` and $`R` have nonzero determinants over the original commutative ring.
* *Residual bound.* If $`\|I - R A\| < 1` in the $`\infty`-operator norm (the largest absolute row
  sum, the scoped norm instances of the namespace Matrix.Norms.Operator), then every solution $`y`
  of $`A y = b` satisfies $`\|y - x\| \le \|R (b - A x)\| / (1 - \|I - R A\|)`, giving componentwise
  error bars. For square matrices over a normed field, $`A` and $`R` are then invertible, so the
  bound applies to $`y = A^{-1} b`.

## Main results

* {forward}`Matrix.mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub`: over a ring, if $`A y = b`, then
  $`R (b - A x) + (1 - R A) (y - x) = y - x` for every $`x`.
* {forward}`Matrix.norm_sub_le_of_norm_one_sub_mul_lt_one`: the residual bound for any solution,
  with no invertibility or completeness assumption.
* {forward}`Matrix.det_ne_zero_of_spectralRadius_lt_one`: the spectral test.
* {forward}`Matrix.det_ne_zero_and_norm_inv_mulVec_sub_le`: invertibility and the residual bound for
  square matrices over a normed field in the $`\infty`-norm.

The operator forms are in {module -checked}`TauCeti.Analysis.Normed.Operator.ApproximateInverse`.

## References

* S. M. Rump, _Verification methods: rigorous results using floating-point arithmetic_,
  Acta Numerica *19* (2010), 287–449, Theorem 1.1, pp. 299–300, and Theorem 10.2, p. 339.
* The matrix residual bound follows the proof of
  [NASC.norm\_sub\_le\_of\_norm\_one\_sub\_comp\_lt\_one][VerifiedComputation-558], and the
  determinant argument of {forward}`Matrix.det_ne_zero_and_norm_inv_mulVec_sub_le` is adapted
  from the lean-NASC error bound lemma for approximate inverses (Euclidean-norm form), in
  [NASC/VerifiedComputation.lean][VerifiedComputation] of https://github.com/bjbraams/lean-NASC at
  commit [92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0][leanNASC-92a6dba].

[VerifiedComputation]: https://github.com/bjbraams/lean-NASC/blob/92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0/NASC/VerifiedComputation.lean
[leanNASC-92a6dba]: https://github.com/bjbraams/lean-NASC/tree/92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0
[VerifiedComputation-558]: https://github.com/bjbraams/lean-NASC/blob/92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0/NASC/VerifiedComputation.lean#L558
-/

public section

open scoped Matrix

namespace Matrix

/-- *Spectral test.* Let {lean}`A`, {lean}`R` be square matrices over a commutative ring {lean}`K`,
and let the spectral radius of $`I - R A`, mapped into a normed field {lean}`𝕜`, be less than $`1`
(for instance $`K = \mathbb{R}`, $`\mathbb{k} = \mathbb{C}`). Then {lean}`A` and {lean}`R` have
nonzero determinants, so they are invertible when {lean}`K` is a field. -/
theorem det_ne_zero_of_spectralRadius_lt_one {K 𝕜 n : Type*} [CommRing K] [NormedField 𝕜]
    [Algebra K 𝕜] [Fintype n] [DecidableEq n] (A R : Matrix n n K)
    (h : spectralRadius 𝕜 ((1 - R * A).map (algebraMap K 𝕜)) < 1) :
    A.det ≠ 0 ∧ R.det ≠ 0 := by
  -- `1` is not in the spectrum of `I - R A`, so `R A` is invertible after the change of scalars.
  have h1 : (1 : 𝕜) ∈ resolventSet 𝕜 ((1 - R * A).map (algebraMap K 𝕜)) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (by rwa [eNorm_one])
  rw [spectrum.mem_resolventSet_iff] at h1
  have hunit : IsUnit ((R * A).map (algebraMap K 𝕜)) := by
    simpa [← RingHom.mapMatrix_apply] using h1
  have hdet_unit : IsUnit (algebraMap K 𝕜 (R.det * A.det)) := by
    simpa only [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul] using
      (isUnit_iff_isUnit_det _).1 hunit
  have hdet : R.det * A.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_unit
  exact ⟨right_ne_zero_of_mul hdet, left_ne_zero_of_mul hdet⟩

/-- *Residual identity.* Let {lean}`A` be an $`m \times n` matrix and {lean}`R` an $`n \times m`
matrix over a ring. If $`A y = b`, then $`R (b - A x) + (1 - R A) (y - x) = y - x` for every
{lean}`x`, so the error $`y - x` is a fixed point of the affine map
$`e \mapsto R (b - A x) + (1 - R A) e`.
-/
theorem mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub {α m n : Type*} [Ring α] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n α) (R : Matrix n m α) {b : m → α}
    {x y : n → α} (hy : A *ᵥ y = b) :
    R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ (y - x) = y - x := by
  subst b
  simp only [mulVec_sub, sub_mulVec, one_mulVec, mulVec_mulVec]
  abel

open scoped Matrix.Norms.Operator

/-- *Residual bound for an approximate inverse, matrix form.* In the $`\infty`-operator norm, if
$`\|1 - R A\| < 1`, then every solution {lean}`y` of $`A y = b` lies within
$`\|R (b - A x)\| / (1 - \|1 - R A\|)` of any {lean}`x`. -/
theorem norm_sub_le_of_norm_one_sub_mul_lt_one {α m n : Type*} [SeminormedRing α] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n α) (R : Matrix n m α) {b : m → α}
    {x y : n → α} (hy : A *ᵥ y = b) (h : ‖1 - R * A‖ < 1) :
    ‖y - x‖ ≤ ‖R *ᵥ (b - A *ᵥ x)‖ / (1 - ‖1 - R * A‖) := by
  have hbound := linfty_opNorm_mulVec (1 - R * A) (y - x)
  have htri := norm_add_le (R *ᵥ (b - A *ᵥ x)) ((1 - R * A) *ᵥ (y - x))
  rw [mulVec_sub_mulVec_add_one_sub_mul_mulVec_sub A R hy] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- *Residual bound in the $`\infty`-norm.* Let {lean}`A`, {lean}`R` be square matrices over a
normed field with $`\|1 - R A\| < 1` in the $`\infty`-operator norm (largest absolute row sum). Then
{lean}`A` and {lean}`R` are nonsingular, and
$`\|A^{-1} b - x\| \le \|R (b - A x)\| / (1 - \|1 - R A\|)` in the sup norm. -/
theorem det_ne_zero_and_norm_inv_mulVec_sub_le {𝕜 n : Type*} [NormedField 𝕜] [Fintype n]
    [DecidableEq n] (A R : Matrix n n 𝕜) (h : ‖1 - R * A‖ < 1) (b x : n → 𝕜) :
    A.det ≠ 0 ∧ R.det ≠ 0 ∧ ‖A⁻¹ *ᵥ b - x‖ ≤ ‖R *ᵥ (b - A *ᵥ x)‖ / (1 - ‖1 - R * A‖) := by
  -- `R A` is injective: the residual bound for `R A` with the approximate inverse `1`.
  have hinj : Function.Injective ((R * A) *ᵥ ·) := by
    refine (injective_iff_map_eq_zero (mulVecLin (R * A))).2 fun v hv ↦ ?_
    have hv' := norm_sub_le_of_norm_one_sub_mul_lt_one (R * A) 1 (x := 0) hv
      (by rwa [one_mul])
    simpa only [sub_zero, mulVec_zero, norm_zero, zero_div, norm_le_zero_iff] using hv'
  have hdet : R.det * A.det ≠ 0 := by
    rw [← det_mul]
    exact ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)).ne_zero
  have hA := right_ne_zero_of_mul hdet
  refine ⟨hA, left_ne_zero_of_mul hdet, norm_sub_le_of_norm_one_sub_mul_lt_one A R ?_ h⟩
  rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA), one_mulVec]

end Matrix
