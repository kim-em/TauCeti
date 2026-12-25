/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence action on hermitian matrices over a quadratic algebra

Let $`E` be a commutative algebra over a field $`F` with an involution {name}`star` whose fixed ring
is $`F`, and which has a unit $`t` with {forward_lean}`star t = -t`; for instance a quadratic étale
algebra $`E / F` in characteristic different from $`2` with its nontrivial involution. A matrix
$`C \in \operatorname{Matrix}(n, n, E)` acts on the hermitian matrices, and on the skew-hermitian
matrices, by the congruence $`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}`. These are $`F`-vector
spaces of dimension $`n^2` ({forward}`Matrix.finrank_selfAdjoint_submodule`,
{forward}`Matrix.finrank_skewAdjoint_submodule`), and the congruence has $`F`-determinant
$`N_{E/F}(\det C)^n` on both ({forward}`Matrix.det_selfAdjointConjugate`,
{forward}`Matrix.det_skewAdjointConjugate`).

This is the determinant that computes the modulus character of the Siegel parabolic subgroup of a
unitary group in $`2 n` variables: the unipotent radical is a space of $`n \times n` hermitian (or
skew-hermitian) matrices, and the Levi factor acts on it by
$`Y \mapsto \lambda \cdot C \cdot Y \cdot C^{\mathsf{H}}`, with $`F`-determinant
$`\lambda^{n^2} \cdot N_{E/F}(\det C)^n` ({forward}`Matrix.det_smul_selfAdjointConjugate`). Over
$`\mathbb{C} / \mathbb{R}` the norm is {name}`Complex.normSq`
({forward}`Matrix.det_selfAdjointConjugate_complex`). A similitude
$`D^{\mathsf{H}} \cdot U \cdot A = c \cdot U` of a hermitian unit $`U` acts on the coordinates
$`U \cdot M` by such a scaled congruence
({forward}`Matrix.mul_mul_mul_eq_smul_mul_mul_conjTranspose`).

## References

* E. Eischen, M. Harris, J.-S. Li, C. Skinner, _p-adic L-functions for unitary groups_,
  Forum Math. Pi 8 (2020), §4.1.
-/

public section

open scoped Matrix

open Module (finrank)

namespace Matrix

variable {F E : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] {n : Type*} [Fintype n]

/-- The congruence $`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}` commutes with conjugate
transposition. -/
theorem mulLeft_comp_mulRight_conjTranspose_star (C Y : Matrix n n E) :
    (LinearMap.mulLeft E C ∘ₗ LinearMap.mulRight E Cᴴ) (star Y) =
      star ((LinearMap.mulLeft E C ∘ₗ LinearMap.mulRight E Cᴴ) Y) := by
  simp [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]

variable (F) in
/-- The congruence action $`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}` of a matrix {lean}`C` over
{lean}`E` on the hermitian matrices, as an {lean}`F`-linear map. -/
def selfAdjointConjugate (C : Matrix n n E) :
    selfAdjoint.submodule F (Matrix n n E) →ₗ[F] selfAdjoint.submodule F (Matrix n n E) :=
  (LinearMap.mulLeft E C ∘ₗ LinearMap.mulRight E Cᴴ).restrictSelfAdjoint F
    (mulLeft_comp_mulRight_conjTranspose_star C)

@[simp]
theorem coe_selfAdjointConjugate_apply (C : Matrix n n E)
    (Y : selfAdjoint.submodule F (Matrix n n E)) :
    (selfAdjointConjugate F C Y : Matrix n n E) = C * Y * Cᴴ := by
  simp [selfAdjointConjugate, Matrix.mul_assoc]

variable (F) in
/-- The congruence action $`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}` of a matrix {lean}`C` over
{lean}`E` on the skew-hermitian matrices, as an {lean}`F`-linear map. -/
def skewAdjointConjugate (C : Matrix n n E) :
    skewAdjoint.submodule F (Matrix n n E) →ₗ[F] skewAdjoint.submodule F (Matrix n n E) :=
  (LinearMap.mulLeft E C ∘ₗ LinearMap.mulRight E Cᴴ).restrictSkewAdjoint F
    (mulLeft_comp_mulRight_conjTranspose_star C)

@[simp]
theorem coe_skewAdjointConjugate_apply (C : Matrix n n E)
    (Y : skewAdjoint.submodule F (Matrix n n E)) :
    (skewAdjointConjugate F C Y : Matrix n n E) = C * Y * Cᴴ := by
  simp [skewAdjointConjugate, Matrix.mul_assoc]

/-- The two-sided multiplication $`M \mapsto D \cdot M \cdot A'` in the coordinates
$`P = U \cdot M`, for a hermitian unit {lean}`U` with {lean}`Dᴴ * U * A = c • U` and
$`A \cdot A' = 1`, is the scaled congruence
$`P \mapsto c^{-1} \cdot (C \cdot P \cdot C^{\mathsf{H}})` by $`C = U \cdot D \cdot U^{-1}`. This
turns a sesquilinear similitude into {name}`skewAdjointConjugate` or {name}`selfAdjointConjugate`.
-/
theorem mul_mul_mul_eq_smul_mul_mul_conjTranspose [DecidableEq n] (U : (Matrix n n E)ˣ)
    (hU : (U : Matrix n n E)ᴴ = U) {A A' D : Matrix n n E} (hA : A * A' = 1) (c : Eˣ)
    (hD : Dᴴ * (U : Matrix n n E) * A = (c : E) • (U : Matrix n n E)) (M : Matrix n n E) :
    (U : Matrix n n E) * (D * M * A') =
      ((c⁻¹ : Eˣ) : E) • ((U : Matrix n n E) * D * (↑U⁻¹ : Matrix n n E) *
        ((U : Matrix n n E) * M) * ((U : Matrix n n E) * D * (↑U⁻¹ : Matrix n n E))ᴴ) := by
  have hUinv : (↑U⁻¹ : Matrix n n E)ᴴ = ↑U⁻¹ := by
    rw [coe_units_inv]
    exact (IsHermitian.inv hU).eq
  have hC : ((U : Matrix n n E) * D * (↑U⁻¹ : Matrix n n E))ᴴ = (c : E) • A' :=
    calc ((U : Matrix n n E) * D * (↑U⁻¹ : Matrix n n E))ᴴ
        = ↑U⁻¹ * (Dᴴ * (U : Matrix n n E) * A * A') := by
          rw [Matrix.mul_assoc _ A, hA, Matrix.mul_one, conjTranspose_mul, conjTranspose_mul, hU,
            hUinv]
      _ = (c : E) • A' := by
          rw [hD, smul_mul_assoc, Matrix.mul_smul, ← Matrix.mul_assoc, U.inv_mul, Matrix.one_mul]
  rw [hC, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

section Dimension

variable [Nontrivial E] {t : Eˣ}

variable (F E n) in
/-- The hermitian $`n \times n` matrices over {lean}`E` form an {lean}`F`-vector space of dimension
$`n^2`. -/
theorem finrank_selfAdjoint_submodule [Invertible (2 : F)]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) :
    finrank F (selfAdjoint.submodule F (Matrix n n E)) = Fintype.card n ^ 2 := by
  rw [TauCeti.finrank_selfAdjoint_submodule_eq F (Matrix n n E) hfix ht, Module.finrank_matrix,
    Module.finrank_self, mul_one, sq]

variable (F E n) in
/-- The skew-hermitian $`n \times n` matrices over {lean}`E` form an {lean}`F`-vector space of
dimension $`n^2`. -/
theorem finrank_skewAdjoint_submodule [Invertible (2 : F)]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) :
    finrank F (skewAdjoint.submodule F (Matrix n n E)) = Fintype.card n ^ 2 := by
  rw [(TauCeti.skewAdjointEquivSelfAdjoint t ht).finrank_eq,
    finrank_selfAdjoint_submodule F E n hfix ht]

end Dimension

section Determinant

variable [DecidableEq n] [Invertible (2 : F)] {t : Eˣ}

/-- *The determinant of the congruence action on hermitian matrices*:
$`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}` has {lean}`F`-determinant $`N_{E/F}(\det C)^n`. -/
theorem det_selfAdjointConjugate
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (C : Matrix n n E) :
    LinearMap.det (selfAdjointConjugate F C) = Algebra.norm F C.det ^ Fintype.card n := by
  cases subsingleton_or_nontrivial E
  · rw [LinearMap.det_eq_one_of_subsingleton, Subsingleton.elim C.det 1, map_one, one_pow]
  refine (algebraMap F E).injective ?_
  rw [selfAdjointConjugate, LinearMap.algebraMap_det_restrictSelfAdjoint hfix ht,
    det_mulLeft_comp_mulRight, det_conjTranspose, map_pow,
    TauCeti.algebraMap_norm_eq_star_mul_self hfix ht, mul_pow, mul_comm]

/-- *The determinant of the congruence action on skew-hermitian matrices*:
$`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}` has {lean}`F`-determinant $`N_{E/F}(\det C)^n`. -/
theorem det_skewAdjointConjugate
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (C : Matrix n n E) :
    LinearMap.det (skewAdjointConjugate F C) = Algebra.norm F C.det ^ Fintype.card n := by
  rw [skewAdjointConjugate, LinearMap.det_restrictSkewAdjoint ht, ← selfAdjointConjugate,
    det_selfAdjointConjugate hfix ht]

/-- *The determinant of the scaled congruence action on hermitian matrices*: the scaled congruence
{lean}`fun Y : Matrix n n E => a • (C * Y * Cᴴ)` has {lean}`F`-determinant
$`a^{n^2} \cdot N_{E/F}(\det C)^n`. Its absolute value is the modulus of the Siegel Levi action. -/
theorem det_smul_selfAdjointConjugate [Nontrivial E]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (a : F) (C : Matrix n n E) :
    LinearMap.det (a • selfAdjointConjugate F C) =
      a ^ Fintype.card n ^ 2 * Algebra.norm F C.det ^ Fintype.card n := by
  rw [LinearMap.det_smul, finrank_selfAdjoint_submodule F E n hfix ht,
    det_selfAdjointConjugate hfix ht]

/-- *The determinant of the scaled congruence action on skew-hermitian matrices*: the scaled
congruence {lean}`fun Y : Matrix n n E => a • (C * Y * Cᴴ)` has {lean}`F`-determinant
$`a^{n^2} \cdot N_{E/F}(\det C)^n`. Its absolute value is the modulus of the Siegel Levi action. -/
theorem det_smul_skewAdjointConjugate [Nontrivial E]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (a : F) (C : Matrix n n E) :
    LinearMap.det (a • skewAdjointConjugate F C) =
      a ^ Fintype.card n ^ 2 * Algebra.norm F C.det ^ Fintype.card n := by
  rw [LinearMap.det_smul, finrank_skewAdjoint_submodule F E n hfix ht,
    det_skewAdjointConjugate hfix ht]

end Determinant

/-- *The congruence action on complex hermitian matrices*: over $`\mathbb{C} / \mathbb{R}`,
$`Y \mapsto C \cdot Y \cdot C^{\mathsf{H}}` has real determinant $`|\det C|^{2 n}`, written
$`\operatorname{normSq}(\det C)^n`. -/
theorem det_selfAdjointConjugate_complex [DecidableEq n] (C : Matrix n n ℂ) :
    LinearMap.det (selfAdjointConjugate ℝ C) = Complex.normSq C.det ^ Fintype.card n := by
  rw [← Algebra.norm_complex_apply]
  exact det_selfAdjointConjugate Complex.mem_range_algebraMap_of_isSelfAdjoint
    Complex.val_mk0_I_mem_skewAdjoint C

end Matrix
