/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.LinearAlgebra.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Riesz representation for a coordinate sesquilinear form

For a square matrix {forward_lean (ns := Matrix)}`(J : Matrix n n R)` over a commutative
{name}`StarRing` $`R`, the sesquilinear form
$`\langle x, y\rangle_J = \operatorname{star}(x) \cdot (J y)` is conjugate-linear in its first
argument. The *Riesz vector* of an $`R`-linear functional $`L` from $`n \to R` to $`R` is
$`\operatorname{rieszVector}(J, L) = J^{-1} \cdot (i \mapsto \operatorname{star}(L(\operatorname{Pi.single}(i, 1))))`
({forward}`Matrix.rieszVector_def`).

When $`J` is invertible ({name}`IsUnit` of {name}`Matrix.det` $`J`), {forward}`Matrix.rieszVector`
of $`J` and $`L` is the unique vector $`v` with
$`\operatorname{star}(x) \cdot (J v) = \operatorname{star}(L(x))` for all $`x`
({forward}`Matrix.star_dotProduct_mulVec_rieszVector`,
{forward}`Matrix.rieszVector_eq_iff_forall_star_dotProduct_mulVec`); when $`J` is also Hermitian, it
is the unique $`v` with $`\operatorname{star}(v) \cdot (J x) = L(x)`
({forward}`Matrix.IsHermitian.star_rieszVector_dotProduct_mulVec`,
{forward}`Matrix.IsHermitian.rieszVector_eq_iff_forall_star_dotProduct_mulVec`). Any map preserving
$`\langle\cdot, \cdot\rangle_J` transports Riesz vectors
({forward}`Matrix.rieszVector_eq_of_isometry`, {forward}`Matrix.rieszVector_eq_smul_of_isometry`).
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The *Riesz vector* {lean}`J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1))` of
{lean}`L : (n → R) →ₗ[R] R` for the form
$`\langle x, y\rangle_J = \operatorname{star}(x) \cdot (J y)`. For invertible {lean}`J` it is the
unique $`v` with $`\operatorname{star}(x) \cdot (J v) = \operatorname{star}(L(x))` for all $`x`, and
for invertible Hermitian {lean}`J` it satisfies $`\operatorname{star}(v) \cdot (J x) = L(x)`. -/
noncomputable def rieszVector (J : Matrix n n R) (L : (n → R) →ₗ[R] R) : n → R :=
  J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1))

/-- Definitional formula for {name}`Matrix.rieszVector`. -/
theorem rieszVector_def (J : Matrix n n R) (L : (n → R) →ₗ[R] R) :
    rieszVector J L = J⁻¹ *ᵥ fun i ↦ star (L (Pi.single i 1)) :=
  (rfl)

/-- The Riesz vector of the zero functional is zero. -/
@[simp]
theorem rieszVector_zero (J : Matrix n n R) : rieszVector J 0 = 0 := by
  rw [rieszVector_def]; simp only [LinearMap.zero_apply, star_zero]; exact mulVec_zero _

/-- The Riesz vector is additive in the linear functional. -/
@[simp]
theorem rieszVector_add (J : Matrix n n R) (L₁ L₂ : (n → R) →ₗ[R] R) :
    rieszVector J (L₁ + L₂) = rieszVector J L₁ + rieszVector J L₂ := by
  rw [rieszVector_def, rieszVector_def, rieszVector_def, ← mulVec_add]; congr 1; ext i; simp

/-- The Riesz vector is conjugate-linear in the linear functional. -/
@[simp]
theorem rieszVector_smul (J : Matrix n n R) (c : R) (L : (n → R) →ₗ[R] R) :
    rieszVector J (c • L) = star c • rieszVector J L := by
  rw [rieszVector_def, rieszVector_def, ← mulVec_smul]; congr 1; ext i; simp

/-- For $`J = 1`, the Riesz vector is {lean}`fun i ↦ star (L (Pi.single i 1))`. -/
@[simp]
theorem rieszVector_one (L : (n → R) →ₗ[R] R) :
    rieszVector 1 L = fun i ↦ star (L (Pi.single i 1)) := by simp [rieszVector_def]

variable {J : Matrix n n R} {L : (n → R) →ₗ[R] R}

/-- *Right-slot Riesz representation*: for invertible {lean}`J`,
{lean}`star x ⬝ᵥ J *ᵥ rieszVector J L = star (L x)` for every $`x : n \to R`. -/
@[simp]
theorem star_dotProduct_mulVec_rieszVector (hJ : IsUnit J.det) (L : (n → R) →ₗ[R] R) (x : n → R) :
    star x ⬝ᵥ J *ᵥ rieszVector J L = star (L x) := by
  calc star x ⬝ᵥ J *ᵥ rieszVector J L
      = star x ⬝ᵥ fun i ↦ star (L (Pi.single i 1)) := by
        rw [rieszVector_def, mulVec_mulVec, mul_nonsing_inv _ hJ, one_mulVec]
    _ = star (∑ i, x i * L (Pi.single i 1)) := by simp [dotProduct, star_sum]
    _ = star (L x) := by
        conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
        simp only [map_smul, smul_eq_mul]

/-- For invertible {lean}`J`, {lean}`rieszVector J L` is the unique vector {lean}`v` satisfying
$`\operatorname{star}(x) \cdot (J v) = \operatorname{star}(L(x))` for all $`x : n \to R`. -/
theorem rieszVector_eq_iff_forall_star_dotProduct_mulVec (hJ : IsUnit J.det) {v : n → R} :
    rieszVector J L = v ↔ ∀ x, star x ⬝ᵥ J *ᵥ v = star (L x) := by
  refine ⟨fun h x ↦ h ▸ star_dotProduct_mulVec_rieszVector hJ L x, fun h ↦ ?_⟩
  have hJv : J *ᵥ v = fun i ↦ star (L (Pi.single i 1)) := by
    ext i; simpa [dotProduct, Pi.single_apply, apply_ite star] using h (Pi.single i 1)
  rw [rieszVector_def, ← hJv, mulVec_mulVec, nonsing_inv_mul _ hJ, one_mulVec]

/-- *Left-slot Riesz representation*: for invertible Hermitian {lean}`J`,
{lean}`star (rieszVector J L) ⬝ᵥ J *ᵥ x = L x` for every $`x : n \to R`. -/
@[simp]
theorem IsHermitian.star_rieszVector_dotProduct_mulVec (hJ : J.IsHermitian) (hdet : IsUnit J.det)
    (L : (n → R) →ₗ[R] R) (x : n → R) :
    star (rieszVector J L) ⬝ᵥ J *ᵥ x = L x := by
  rw [← hJ.star_dotProduct_mulVec_comm, star_dotProduct_mulVec_rieszVector hdet, star_star]

/-- For invertible Hermitian {lean}`J`, {lean}`rieszVector J L` is the unique vector {lean}`v`
satisfying $`\operatorname{star}(v) \cdot (J x) = L(x)` for all $`x : n \to R`. -/
theorem IsHermitian.rieszVector_eq_iff_forall_star_dotProduct_mulVec (hJ : J.IsHermitian)
    (hdet : IsUnit J.det) {v : n → R} :
    rieszVector J L = v ↔ ∀ x, star v ⬝ᵥ J *ᵥ x = L x := by
  rw [Matrix.rieszVector_eq_iff_forall_star_dotProduct_mulVec hdet]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← hJ.star_dotProduct_mulVec_comm, h x, star_star]
  · rw [← star_star (star x ⬝ᵥ J *ᵥ v), hJ.star_dotProduct_mulVec_comm, h x]

/-- *Equivariance of the Riesz vector under a form-preserving map*: if {lean}`J` is invertible,
$`T : (n \to R) \to (n \to R)` preserves
$`\langle u, v\rangle_J = \operatorname{star}(u) \cdot (J v)`, and $`L'(T(x)) = L(x)` for all $`x`,
then {lean}`rieszVector J L' = T (rieszVector J L)`. -/
theorem rieszVector_eq_of_isometry (hJ : IsUnit J.det) {L L' : (n → R) →ₗ[R] R}
    {T : (n → R) → (n → R)} (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v)
    (hL : ∀ x, L' (T x) = L x) :
    rieszVector J L' = T (rieszVector J L) := by
  refine (rieszVector_eq_iff_forall_star_dotProduct_mulVec hJ).mpr fun ζ ↦ ?_
  obtain ⟨u, rfl⟩ := (bijective_of_isometry hJ hiso).surjective ζ
  rw [hiso, star_dotProduct_mulVec_rieszVector hJ, hL]

/-- *Equivariance of the Riesz vector under a unitary scalar twist*: if {lean}`J` is invertible,
{lean}`star c * c = 1`, $`T : (n \to R) \to (n \to R)` preserves $`\langle u, v\rangle_J`, and
$`L'(c \cdot T(x)) = L(x)` for all $`x`, then {lean}`rieszVector J L' = c • T (rieszVector J L)`. -/
theorem rieszVector_eq_smul_of_isometry (hJ : IsUnit J.det) {L L' : (n → R) →ₗ[R] R}
    {c : R} (hc : star c * c = 1) {T : (n → R) → (n → R)}
    (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v)
    (hL : ∀ x, L' (c • T x) = L x) :
    rieszVector J L' = c • T (rieszVector J L) := by
  refine rieszVector_eq_of_isometry hJ (T := fun x ↦ c • T x) (fun u v ↦ ?_) hL
  have hsc : star (c • T u) = star c • star (T u) := by ext i; simp
  rw [hsc, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_eq_mul, hc, one_mul, hiso]

end Matrix
