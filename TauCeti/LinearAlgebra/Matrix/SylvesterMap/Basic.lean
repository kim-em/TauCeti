/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sylvester operator on matrices

For square matrices $`A` of size $`m` and $`B` of size $`n` over a commutative ring, the Sylvester
map {forward}`Matrix.sylvesterMap` of $`A` and $`B` is the linear map
$`X \mapsto A \cdot X - X \cdot B` on $`m \times n` matrices, the difference of
{name (scope := "Mathlib.LinearAlgebra.Matrix.Bilinear")}`Matrix.mulLeftLinearMap` and
{name (scope := "Mathlib.LinearAlgebra.Matrix.Bilinear")}`Matrix.mulRightLinearMap`. Its equation
$`A \cdot X - X \cdot B = C` is the Sylvester equation.

Over an algebraically closed field the spectrum of the Sylvester map is the set of differences
$`\lambda - \mu` of an eigenvalue $`\lambda` of $`A` and an eigenvalue $`\mu` of $`B`, so the
Sylvester equation has a unique solution for every right side exactly when $`A` and $`B` have no
common eigenvalue. Both statements fail over $`\mathbb{R}`: the rotation
{forward_lean}`A = !![0, -1; 1, 0]` has no real eigenvalue, yet $`X \mapsto A \cdot X - X \cdot A`
kills $`X = 1`. When $`m` or $`n` is empty both spectra of the conclusion are empty and the map is
bijective.

The inclusion of the spectrum in the set of differences rests on an abstract statement: if a nonzero
linear map $`X : E \to F` from a finite-dimensional space satisfies
$`A \circ X = X \circ B + z \cdot X`, then $`z = a - b` for spectral values $`a` of $`A` and $`b` of
$`B`. The reverse inclusion uses the rank-one matrices $`u v^T` built from right and left
eigenvectors of $`A` and $`B`, respectively.

## Main results

* {forward}`Matrix.sylvesterMap` of $`A` and $`B`: the Sylvester map
  $`X \mapsto A \cdot X - X \cdot B`.
* {forward}`Matrix.image2_sub_subset_spectrum_sylvesterMap`: over any field, differences of
  eigenvalues belong to the Sylvester spectrum.
* {forward}`Matrix.disjoint_spectrum_of_bijective_sylvesterMap`: over any field, bijectivity implies
  disjoint spectra.
* {forward}`Matrix.spectrum_sylvesterMap`: over an algebraically closed field, the spectrum of the
  Sylvester map is $`\{\lambda - \mu \mid \lambda \in \sigma(A), \mu \in \sigma(B)\}`.
* {forward}`Matrix.bijective_sylvesterMap_iff`: over an algebraically closed field, the Sylvester
  map is bijective if and only if the spectra of $`A` and $`B` are disjoint.

## References

* G. W. Stewart, J.-G. Sun, _Matrix Perturbation Theory_, Academic Press, 1990: Theorem V.1.3,
  p. 222, and Corollary V.1.4, p. 223.
* N. J. Higham, _Functions of Matrices_, SIAM, 2008: Lemma 15.1, p. 370 (with $`B` replaced by
  $`-B`).

The definition and the spectrum computation are adapted from the Lean project lean-NASC
(https://github.com/bjbraams/lean-NASC), file
NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean (its Sylvester linear map definition,
{name (full := Module.End.exists_sub_mem_spectrum_of_intertwining)}`exists_sub_mem_spectrum_of_intertwining`,
its theorem on the spectrum of the Sylvester linear map).
-/

public section

open Set
open scoped Matrix

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

section CommRing

variable [CommRing R]

/-- The _Sylvester map_ $`X \mapsto A \cdot X - X \cdot B` on $`m \times n` matrices, for square
matrices {lean}`A` of size {lean}`m` and {lean}`B` of size {lean}`n`. Its equation
{lean}`fun (X C : Matrix m n R) => sylvesterMap A B X = C` is the Sylvester equation. -/
def sylvesterMap (A : Matrix m m R) (B : Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap n R A - mulRightLinearMap m R B

/-- The Sylvester map is the difference of left multiplication by {lean}`A` and right multiplication
by {lean}`B`. -/
theorem sylvesterMap_def (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterMap A B = mulLeftLinearMap n R A - mulRightLinearMap m R B :=
  (rfl)

/-- The Sylvester map sends {lean}`X` to $`A \cdot X - X \cdot B`. -/
@[simp]
theorem sylvesterMap_apply (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterMap A B X = A * X - X * B :=
  (rfl)

/-- On square matrices the Sylvester map is the difference of the two regular actions. -/
theorem sylvesterMap_eq_mulLeft_sub_mulRight {ι : Type*} [Fintype ι]
    (Y X : Matrix ι ι R) :
    sylvesterMap Y X = LinearMap.mulLeft R Y - LinearMap.mulRight R X :=
  LinearMap.ext fun A ↦ sylvesterMap_apply Y X A

end CommRing

variable {K : Type*} [Field K] [DecidableEq m] [DecidableEq n]

/-- Over any field, each difference of a spectral value of {lean}`A` and a spectral value of
{lean}`B` belongs to the spectrum of the Sylvester map. -/
theorem image2_sub_subset_spectrum_sylvesterMap (A : Matrix m m K) (B : Matrix n n K) :
    image2 (· - ·) (spectrum K A) (spectrum K B) ⊆ spectrum K (sylvesterMap A B) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← spectrum_mulVecLin] at ha
  rw [← spectrum_transpose B, ← spectrum_mulVecLin] at hb
  obtain ⟨u, hu⟩ := (Module.End.HasEigenvalue.of_mem_spectrum ha).exists_hasEigenvector
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hb).exists_hasEigenvector
  have hu' : A *ᵥ u = a • u := Module.End.mem_eigenspace_iff.mp hu.1
  have hv' : v ᵥ* B = b • v := by
    rw [← transpose_transpose B, vecMul_transpose]
    exact Module.End.mem_eigenspace_iff.mp hv.1
  have hX : Module.End.HasEigenvector (sylvesterMap A B) (a - b) (vecMulVec u v) := by
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [sylvesterMap_apply, mul_vecMulVec, vecMulVec_mul, hu', hv', smul_vecMulVec,
        vecMulVec_smul, sub_smul]
    · simp [hu.2, hv.2]
  exact (Module.End.hasEigenvalue_of_hasEigenvector hX).mem_spectrum

/-- Over any field, bijectivity of the Sylvester map implies that the spectra of {lean}`A` and
{lean}`B` are disjoint. -/
theorem disjoint_spectrum_of_bijective_sylvesterMap (A : Matrix m m K) (B : Matrix n n K)
    (h : Function.Bijective (sylvesterMap A B)) : Disjoint (spectrum K A) (spectrum K B) := by
  have hzero : (0 : K) ∉ spectrum K (sylvesterMap A B) :=
    (spectrum.zero_notMem_iff K).mpr ((Module.End.isUnit_iff _).mpr h)
  refine Set.disjoint_left.mpr fun a ha hb ↦ hzero ?_
  exact image2_sub_subset_spectrum_sylvesterMap A B
    (sub_self a ▸ mem_image2_of_mem ha hb)

variable [IsAlgClosed K]

/-- *The spectrum of the Sylvester map.* Over an algebraically closed field, the spectrum of
$`X \mapsto A \cdot X - X \cdot B` is the set of differences $`\lambda - \mu` of an eigenvalue
$`\lambda` of {lean}`A` and an eigenvalue $`\mu` of {lean}`B`. -/
theorem spectrum_sylvesterMap (A : Matrix m m K) (B : Matrix n n K) :
    spectrum K (sylvesterMap A B) = image2 (· - ·) (spectrum K A) (spectrum K B) := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨X, hX⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
    have hx := Module.End.mem_eigenspace_iff.mp hX.1
    rw [sylvesterMap_apply, sub_eq_iff_eq_add] at hx
    have hne : X.mulVecLin ≠ 0 := fun h ↦ hX.2 (mulVecLin_injective (h.trans mulVecLin_zero.symm))
    have hint (w : n → K) :
        A.mulVecLin (X.mulVecLin w) = X.mulVecLin (B.mulVecLin w) + z • X.mulVecLin w := by
      simp only [mulVecLin_apply, mulVec_mulVec, hx, add_mulVec, smul_mulVec, add_comm]
    obtain ⟨a, ha, b, hb, hz⟩ :=
      Module.End.exists_sub_mem_spectrum_of_intertwining _ _ X.mulVecLin hne hint
    rw [spectrum_mulVecLin] at ha hb
    exact hz ▸ mem_image2_of_mem ha hb
  · exact image2_sub_subset_spectrum_sylvesterMap A B

/-- *Unique solvability of the Sylvester equation.* Over an algebraically closed field,
$`A \cdot X - X \cdot B = C` has a unique solution $`X` for every right side $`C` if and only if
{lean}`A` and {lean}`B` have no common eigenvalue. -/
theorem bijective_sylvesterMap_iff (A : Matrix m m K) (B : Matrix n n K) :
    Function.Bijective (sylvesterMap A B) ↔ Disjoint (spectrum K A) (spectrum K B) := by
  refine ⟨disjoint_spectrum_of_bijective_sylvesterMap A B, fun h ↦ ?_⟩
  apply (Module.End.isUnit_iff _).mp
  apply (spectrum.zero_notMem_iff K).mp
  rw [spectrum_sylvesterMap]
  rintro ⟨a, ha, b, hb, hab⟩
  exact Set.disjoint_left.mp h ha (sub_eq_zero.mp hab ▸ hb)

end Matrix
