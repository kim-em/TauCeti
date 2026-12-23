/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.Matrix.DiscreteLyapunov
import TauCeti.Analysis.Matrix.SpectralPower
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The Householder–John theorem

Let $`A = M - N` be a splitting of a square matrix over $`\mathbb{R}` or $`\mathbb{C}`, with $`M`
invertible and $`M^H + N` positive definite. The theorem of Householder and John, with its converse,
says that the powers of the iteration matrix $`G = M^{-1} \cdot N` tend to zero if and only if $`A`
is positive definite. For a complex matrix $`G`, the powers tend to zero if and only if
$`\operatorname{spectralRadius}(\mathbb{C}, G) < 1`; for a real matrix, the spectral radius is that
of its complexification, not $`\operatorname{spectralRadius}(\mathbb{R}, G)`.

With $`Q = M^{-1} \cdot A`, so that $`G = 1 - Q`, the splitting satisfies the energy identity

  $`A - G^H \cdot A \cdot G = Q^H \cdot (M^H + N) \cdot Q`

for Hermitian $`A` ({forward}`Matrix.sub_conjTranspose_inv_mul_mul_mul_inv_mul`, the case
$`\omega = 1` of {name}`IsSelfAdjoint.sub_star_one_sub_smul_mul_mul_one_sub_smul`), and $`A` is
Hermitian since $`M^H + N` is. If $`A` is positive definite, then $`Q` is invertible, so
$`A - G^H \cdot A \cdot G` is positive definite, and the powers of $`G` tend to zero by
{name}`Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`. Conversely, if the
powers of $`G` tend to zero, then $`Q = 1 - G` is invertible, $`A - G^H \cdot A \cdot G` is again
positive definite, and $`A` is positive definite by
{name}`IsTopologicallyNilpotent.posDef_of_posDef_sub_conjTranspose_mul_mul`.

The Jacobi criterion for positive definite matrices, a consequence of this theorem, is in
{module -checked}`TauCeti.Analysis.Matrix.JacobiSOR.PosDef`.

## Main results

* {forward}`Matrix.sub_conjTranspose_inv_mul_mul_mul_inv_mul`: the energy identity
  $`A - G^H \cdot A \cdot G = Q^H \cdot (M^H + N) \cdot Q` of a splitting of a Hermitian matrix,
  over a commutative star ring.
* {forward}`Matrix.isTopologicallyNilpotent_inv_mul_iff_posDef`: the Householder–John theorem with
  its converse, for the powers of $`M^{-1} \cdot N`.
* {forward}`Matrix.spectralRadius_inv_mul_lt_one_iff_posDef`: the same for complex matrices, through
  the spectral radius.

## References

* H. Fawzi, _Numerical Analysis_, Mathematical Tripos Part II, Lecture 16, Michaelmas 2021:
  Theorem 4.12 (the Householder–John theorem), p. 33, one direction.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section CommRing

variable {R : Type*} [CommRing R] [StarRing R]

/-- The energy identity of a splitting $`A = M - N` of a Hermitian matrix with {lean}`M` invertible:
with $`G = M^{-1} \cdot N` and $`Q = M^{-1} \cdot A`,
$`A - G^H \cdot A \cdot G = Q^H \cdot (M^H + N) \cdot Q`. -/
theorem sub_conjTranspose_inv_mul_mul_mul_inv_mul {A M N : Matrix ι ι R}
    (hAMN : A = M - N) (hM : IsUnit M) (hA : A.IsHermitian) :
    A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N) = (M⁻¹ * A)ᴴ * (Mᴴ + N) * (M⁻¹ * A) := by
  have hMQ : M * (M⁻¹ * A) = A :=
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det M).1 hM)
  have hG : M⁻¹ * N = 1 - M⁻¹ * A := by rw [inv_mul_eq_one_sub_inv_mul hAMN hM, sub_sub_cancel]
  have hMN : Mᴴ + N = M + Mᴴ - A := by
    rw [hAMN]
    abel
  rw [hG, hMN]
  -- `star X` is `Xᴴ` for a matrix `X`, by `Matrix.star_eq_conjTranspose`.
  simpa only [one_smul, one_mul, star_eq_conjTranspose] using
    hA.isSelfAdjoint.sub_star_one_sub_smul_mul_mul_one_sub_smul hMQ (IsSelfAdjoint.one R)

end CommRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *The Householder–John theorem* with its converse: let $`A = M - N` with {lean}`M` invertible and
{lean}`Mᴴ + N` positive definite. Then the powers of $`M^{-1} \cdot N` tend to zero if and only if
{lean}`A` is positive definite. -/
theorem isTopologicallyNilpotent_inv_mul_iff_posDef {A M N : Matrix ι ι 𝕜} (hAMN : A = M - N)
    (hM : IsUnit M) (hMN : (Mᴴ + N).PosDef) :
    IsTopologicallyNilpotent (M⁻¹ * N) ↔ A.PosDef := by
  -- `A = (Mᴴ + M) - (Mᴴ + N)` is a difference of Hermitian matrices.
  have hA : A.IsHermitian := by
    have h := (isHermitian_transpose_add_self M).sub hMN.isHermitian
    rwa [add_sub_add_left_eq_sub, ← hAMN] at h
  have hQ := inv_mul_eq_one_sub_inv_mul hAMN hM
  -- If `M⁻¹ * A` is invertible, then `A - Gᴴ * A * G` is positive definite.
  have hP (hu : IsUnit (M⁻¹ * A)) : (A - (M⁻¹ * N)ᴴ * A * (M⁻¹ * N)).PosDef := by
    rw [sub_conjTranspose_inv_mul_mul_mul_inv_mul hAMN hM hA]
    exact hMN.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  refine ⟨fun hG ↦ ?_, fun hA' ↦ ?_⟩
  · refine hG.posDef_of_posDef_sub_conjTranspose_mul_mul (hP ?_)
    rw [hQ]
    exact hG.isUnit_one_sub_of_isOpenUnits
  · exact isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hA'.posSemidef
      (hP ((isUnit_nonsing_inv_iff.2 hM).mul hA'.isUnit))

end RCLike

/-- *The Householder–John theorem* with its converse: let $`A = M - N` be a splitting of a complex
matrix with {lean}`M` invertible and {lean}`Mᴴ + N` positive definite. Then the spectral radius of
$`M^{-1} \cdot N` is less than one if and only if {lean}`A` is positive definite. -/
theorem spectralRadius_inv_mul_lt_one_iff_posDef {A M N : Matrix ι ι ℂ} (hAMN : A = M - N)
    (hM : IsUnit M) (hMN : (Mᴴ + N).PosDef) :
    spectralRadius ℂ (M⁻¹ * N) < 1 ↔ A.PosDef := by
  rw [← isTopologicallyNilpotent_iff_spectralRadius_lt_one]
  exact isTopologicallyNilpotent_inv_mul_iff_posDef hAMN hM hMN

end Matrix
