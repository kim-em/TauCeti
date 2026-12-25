/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint of a matrix between two sesquilinear forms

Let $`R` be a commutative ring with an involution {name}`star`. A square matrix $`J` over $`R` is
the Gram matrix of the sesquilinear form
$`\langle x, y \rangle_J = \operatorname{star}(x) \cdot (J y)`, conjugate-linear in the first slot,
the convention of {name}`Matrix.unitaryGroupOf`. For Gram matrices $`J` on $`n` and $`J'` on $`m`,
the *form adjoint* of a matrix {forward_lean (ns := Matrix)}`(T : Matrix m n R)`, read as a map
$`(n \to R) \to (m \to R)`, is

  $`\operatorname{formAdjoint}(J, J', T) = J^{-1} \cdot T^{\mathsf{H}} \cdot J'`.

When $`J` is invertible it is the unique matrix $`T^\dagger` with
$`\langle x, T^\dagger y \rangle_J = \langle T x, y \rangle_{J'}` for all vectors $`x` and $`y`
({forward}`Matrix.formAdjoint_eq_iff_forall_dotProduct`). For $`J = J' = 1` it is the conjugate
transpose ({forward}`Matrix.formAdjoint_one_one`), and for invertible $`J` the inverse of an element
$`g` of {name}`Matrix.unitaryGroupOf` $`J` is $`\operatorname{formAdjoint}(J, J, g)`
({forward}`Matrix.val_inv_eq_formAdjoint`).

## Main definitions

* {forward}`Matrix.formAdjoint` applied to $`J`, $`J'` and $`T`: the adjoint
  $`J^{-1} \cdot T^{\mathsf{H}} \cdot J'` of $`T` for the forms of $`J` and $`J'`.

## Main results

* {forward}`Matrix.mul_formAdjoint`:
  $`J \cdot \operatorname{formAdjoint}(J, J', T) = T^{\mathsf{H}} \cdot J'` for invertible $`J`.
* {forward}`Matrix.formAdjoint_eq_iff`: the form adjoint is the unique solution $`S` of
  $`J \cdot S = T^{\mathsf{H}} \cdot J'`.
* {forward}`Matrix.dotProduct_mulVec_formAdjoint`: the adjunction
  $`\langle x, T^\dagger y \rangle_J = \langle T x, y \rangle_{J'}`.
* {forward}`Matrix.formAdjoint_eq_iff_forall_dotProduct`: the adjunction characterises the form
  adjoint.
* {forward}`Matrix.formAdjoint_mul`: $`(S \cdot T)^\dagger = T^\dagger \cdot S^\dagger` when the
  middle Gram matrix is invertible.
* {forward}`Matrix.formAdjoint_add`, {forward}`Matrix.formAdjoint_sub`: the form adjoint is
  additive.
* {forward}`Matrix.formAdjoint_formAdjoint`: $`(T^\dagger)^\dagger = T` for invertible Hermitian
  Gram matrices.
* {forward}`Matrix.trace_formAdjoint`:
  $`\operatorname{trace}(T^\dagger) = \operatorname{star}(\operatorname{trace}(T))` for an
  invertible Gram matrix.
* {forward}`Matrix.formAdjoint_one_one`: for $`J = J' = 1` the form adjoint is the conjugate
  transpose.
* {forward}`Matrix.val_inv_eq_formAdjoint`: for invertible $`J`, the inverse of
  $`g \in \operatorname{unitaryGroupOf}(J)` is its form adjoint
  $`\operatorname{formAdjoint}(J, J, g)`.
* {forward}`Matrix.formAdjoint_val_sub_one`: for invertible $`J` and
  $`g \in \operatorname{unitaryGroupOf}(J)`, the form adjoint of $`g - 1` is $`g^{-1} - 1`.
* {forward}`Matrix.star_mul_mul_eq_of_formAdjoint_mul_self`: a matrix $`T` with
  $`\operatorname{formAdjoint}(J, J, T) \cdot T = 1` satisfies
  $`\operatorname{star}(T) \cdot J \cdot T = J`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): {forward}`Matrix.formAdjoint_sub`,
  {forward}`Matrix.formAdjoint_one`, {forward}`Matrix.trace_formAdjoint`, and
  {forward}`Matrix.formAdjoint_formAdjoint` follow the lemmas of the same names about
  the source's form adjoint in [src/New/Appendix/DiscreteSeries/Positions.lean][Positions],
  stated there for diagonal matrices of signs;
  {forward}`Matrix.star_mul_mul_eq_of_formAdjoint_mul_self` is adapted from
  the source's auxiliary lemma on isometries and conjugation by the form adjoint in
  [src/New/Appendix/DiscreteSeries/PositionGroup.lean][PositionGroup].

[Positions]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Positions.lean
[PositionGroup]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/PositionGroup.lean
-/

public section

namespace Matrix

variable {l m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The *form adjoint* {lean}`J⁻¹ * Tᴴ * J'` of {lean}`T : Matrix m n R` for the sesquilinear forms
$`\langle x, y \rangle_J = \operatorname{star}(x) \cdot (J y)` on $`n \to R` and
$`\langle x, y \rangle_{J'} = \operatorname{star}(x) \cdot (J' y)` on $`m \to R`. When {name}`J` is
invertible it is the unique matrix $`T^\dagger` with
$`\langle x, T^\dagger y \rangle_J = \langle T x, y \rangle_{J'}`. -/
noncomputable def formAdjoint (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) :
    Matrix n m R :=
  J⁻¹ * Tᴴ * J'

variable {J : Matrix n n R} {J' : Matrix m m R} {T : Matrix m n R}

theorem formAdjoint_def (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) :
    formAdjoint J J' T = J⁻¹ * Tᴴ * J' :=
  (rfl)

/-- For the standard forms $`J = J' = 1`, the form adjoint is the conjugate transpose. -/
@[simp]
theorem formAdjoint_one_one [DecidableEq m] (T : Matrix m n R) : formAdjoint 1 1 T = Tᴴ := by
  simp [formAdjoint_def]

/-- The defining equation of the form adjoint: $`J \cdot T^\dagger = T^{\mathsf{H}} \cdot J'` when
{name}`J` is invertible. -/
theorem mul_formAdjoint (hJ : IsUnit J.det) : J * formAdjoint J J' T = Tᴴ * J' := by
  rw [formAdjoint_def, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hJ]

/-- For invertible {name}`J`, the form adjoint of {lean}`T` is the unique matrix {lean}`S` with
{lean}`J * S = Tᴴ * J'`. -/
theorem formAdjoint_eq_iff (hJ : IsUnit J.det) {S : Matrix n m R} :
    formAdjoint J J' T = S ↔ J * S = Tᴴ * J' := by
  refine ⟨fun h ↦ h ▸ mul_formAdjoint hJ, fun h ↦ ?_⟩
  rw [formAdjoint_def, Matrix.mul_assoc, ← h, nonsing_inv_mul_cancel_left _ _ hJ]

/-- *The adjunction*: $`\langle x, T^\dagger y \rangle_J = \langle T x, y \rangle_{J'}` when
{name}`J` is invertible. -/
theorem dotProduct_mulVec_formAdjoint (hJ : IsUnit J.det) (x : n → R) (y : m → R) :
    star x ⬝ᵥ J *ᵥ (formAdjoint J J' T *ᵥ y) = star (T *ᵥ x) ⬝ᵥ J' *ᵥ y := by
  rw [mulVec_mulVec, mul_formAdjoint hJ, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- For invertible {name}`J`, the form adjoint of {lean}`T` is the unique matrix {lean}`S` with
$`\langle x, S y\rangle_J = \langle T x, y\rangle_J'` for all $`x` and $`y`. -/
theorem formAdjoint_eq_iff_forall_dotProduct (hJ : IsUnit J.det) {S : Matrix n m R} :
    formAdjoint J J' T = S ↔
      ∀ x y, star x ⬝ᵥ J *ᵥ (S *ᵥ y) = star (T *ᵥ x) ⬝ᵥ J' *ᵥ y := by
  refine ⟨fun h ↦ h ▸ dotProduct_mulVec_formAdjoint hJ, fun h ↦ (formAdjoint_eq_iff hJ).2 ?_⟩
  classical
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at hij
  simpa [mulVec_single_one, Pi.star_single, single_one_dotProduct] using hij

/-- The form adjoint of $`0` is $`0`. -/
@[simp]
theorem formAdjoint_zero (J : Matrix n n R) (J' : Matrix m m R) :
    formAdjoint J J' (0 : Matrix m n R) = 0 := by
  simp only [formAdjoint_def, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The form adjoint is additive: $`(S + T)^\dagger = S^\dagger + T^\dagger`. -/
@[simp]
theorem formAdjoint_add (J : Matrix n n R) (J' : Matrix m m R) (S T : Matrix m n R) :
    formAdjoint J J' (S + T) = formAdjoint J J' S + formAdjoint J J' T := by
  simp only [formAdjoint_def, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

/-- The form adjoint commutes with negation: $`(-T)^\dagger = -T^\dagger`. -/
@[simp]
theorem formAdjoint_neg (J : Matrix n n R) (J' : Matrix m m R) (T : Matrix m n R) :
    formAdjoint J J' (-T) = -formAdjoint J J' T := by
  simp only [formAdjoint_def, conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- The form adjoint commutes with subtraction: $`(S - T)^\dagger = S^\dagger - T^\dagger`. -/
@[simp]
theorem formAdjoint_sub (J : Matrix n n R) (J' : Matrix m m R) (S T : Matrix m n R) :
    formAdjoint J J' (S - T) = formAdjoint J J' S - formAdjoint J J' T := by
  simp only [formAdjoint_def, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- For an invertible Gram matrix {name}`J`, the identity is its own form adjoint. -/
@[simp]
theorem formAdjoint_one (hJ : IsUnit J.det) : formAdjoint J J (1 : Matrix n n R) = 1 := by
  rw [formAdjoint_def, conjTranspose_one, Matrix.mul_one, nonsing_inv_mul _ hJ]

/-- For an invertible Gram matrix {name}`J`, the trace of the form adjoint of an endomorphism
{lean}`T` is {lean}`star (trace T)`. -/
theorem trace_formAdjoint (hJ : IsUnit J.det) (T : Matrix n n R) :
    (formAdjoint J J T).trace = star T.trace := by
  rw [formAdjoint_def, trace_mul_cycle, mul_nonsing_inv _ hJ, Matrix.one_mul, trace_conjTranspose]

/-- *The form adjoint is an involution* for invertible Hermitian Gram matrices:
$`(T^\dagger)^\dagger = T`. -/
theorem formAdjoint_formAdjoint [DecidableEq m] (hJ : J.IsHermitian) (hJ' : J'.IsHermitian)
    (hJu : IsUnit J.det) (hJ'u : IsUnit J'.det) (T : Matrix m n R) :
    formAdjoint J' J (formAdjoint J J' T) = T := by
  simp [formAdjoint_def, conjTranspose_nonsing_inv, hJ.eq, hJ'.eq, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hJ'u, nonsing_inv_mul _ hJu]

/-- *The form adjoint of a product* is the product of the form adjoints in reverse order, when
the Gram matrix {lean}`J'` of the middle space is invertible. -/
theorem formAdjoint_mul [Fintype l] [DecidableEq m] {J'' : Matrix l l R} (hJ' : IsUnit J'.det)
    (S : Matrix l m R) (T : Matrix m n R) :
    formAdjoint J J'' (S * T) = formAdjoint J J' T * formAdjoint J' J'' S := by
  simp only [formAdjoint_def, conjTranspose_mul, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ hJ']

/-- *The inverse of an isometry is its form adjoint*: for invertible {name}`J`, the inverse of an
element {lean}`g` of {lean}`unitaryGroupOf J` is {lean}`formAdjoint J J g = J⁻¹ * gᴴ * J`. -/
theorem val_inv_eq_formAdjoint (hJ : IsUnit J.det) {g : GL n R} (hg : g ∈ unitaryGroupOf J) :
    (↑g⁻¹ : Matrix n n R) = formAdjoint J J (g : Matrix n n R) := by
  rw [val_inv_of_mem_unitaryGroupOf ((isUnit_iff_isUnit_det J).2 hJ) hg, formAdjoint_def,
    star_eq_conjTranspose]

/-- For invertible {name}`J` and {lean}`g ∈ unitaryGroupOf J`, the form adjoint of $`g - 1` is
$`g^{-1} - 1`. -/
theorem formAdjoint_val_sub_one (hJ : IsUnit J.det) {g : GL n R} (hg : g ∈ unitaryGroupOf J) :
    formAdjoint J J ((g : Matrix n n R) - 1) = (↑g⁻¹ : Matrix n n R) - 1 := by
  rw [formAdjoint_sub, formAdjoint_one hJ, val_inv_eq_formAdjoint hJ hg]

/-- *A matrix whose form adjoint is a left inverse is an isometry*: if
{lean}`formAdjoint J J T * T = 1` then {lean}`star T * J * T = J`, i.e. {lean}`T` preserves the form
of {name}`J`. This is the converse of {name}`Matrix.val_inv_eq_formAdjoint`. -/
theorem star_mul_mul_eq_of_formAdjoint_mul_self {T : Matrix n n R}
    (hT : formAdjoint J J T * T = 1) : star T * J * T = J := by
  by_cases hJ : IsUnit J.det
  · rw [star_eq_conjTranspose, ← mul_formAdjoint hJ, Matrix.mul_assoc, hT, Matrix.mul_one]
  · -- Otherwise `J⁻¹ = 0`, so `hT` reads `0 = 1` and every matrix over `n` is equal.
    simp only [formAdjoint_def, nonsing_inv_apply_not_isUnit J hJ, Matrix.zero_mul] at hT
    ext i j
    have h01 : (0 : R) = 1 := by simpa using congr_fun (congr_fun hT i) i
    have := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _

end Matrix
