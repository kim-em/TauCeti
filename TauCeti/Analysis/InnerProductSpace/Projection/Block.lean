/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonal and off-diagonal blocks of an operator

Let $`U` be a submodule of an inner product space $`E` admitting an orthogonal projection $`P_U`.
Relative to the orthogonal decomposition $`E = U \oplus U^\perp`, a bounded operator $`A` on $`E` is
a $`2 \times 2` block operator. Its _diagonal part_
$`\operatorname{diagBlock}_U(A) = P_U A P_U + P_{U^\perp} A P_{U^\perp}` keeps the $`U \to U` and
$`U^\perp \to U^\perp` blocks, and its _off-diagonal part_
$`\operatorname{offDiagBlock}_U(A) = P_U A P_{U^\perp} + P_{U^\perp} A P_U` keeps the
$`U^\perp \to U` and $`U \to U^\perp` blocks.

Both parts are expressed through the reflection $`R_U = 2 P_U - 1` across $`U`: conjugating by
$`R_U` fixes the diagonal blocks and negates the off-diagonal ones, so the two parts are the
average and the half-difference of $`A` and $`R_U A R_U`. Since $`R_U` is an isometry, these
formulas turn operator-norm estimates for $`A` into estimates for its blocks.

The reduced extension {forward}`ContinuousLinearMap.reducedExtension` of $`A`, $`U` and κ applies
$`A` on $`U` and extends it by scalar multiplication by $`\kappa` on $`U^\perp`. Its quadratic form
splits orthogonally when $`U` is invariant.

## Main definitions

* {forward}`ContinuousLinearMap.reducedExtension` of $`A`, $`U` and κ: the reduced extension from
  $`U` with scalar $`\kappa` on $`U^\perp`.
* {forward}`Submodule.diagBlock` of $`U` and $`A`: the block-diagonal part of $`A` relative to
  $`U \oplus U^\perp`.
* {forward}`Submodule.offDiagBlock` of $`U` and $`A`: the off-diagonal part of $`A` relative to
  $`U \oplus U^\perp`.

## Main results

* {forward}`Submodule.diagBlock_add_offDiagBlock`: the two parts sum to $`A`.
* {forward}`Submodule.diagBlock_diagBlock`, {forward}`Submodule.offDiagBlock_offDiagBlock`,
  {forward}`Submodule.diagBlock_offDiagBlock`, {forward}`Submodule.offDiagBlock_diagBlock`: taking
  either part is idempotent, and each part annihilates the other.
* {forward}`Submodule.two_smul_diagBlock`: $`2 \cdot \operatorname{diagBlock}_U(A) = A + R_U A R_U`.
* {forward}`Submodule.two_smul_offDiagBlock`:
  $`2 \cdot \operatorname{offDiagBlock}_U(A) = A - R_U A R_U`.
* {forward}`Submodule.commute_reflection_iff`: $`R_U` commutes with $`A` exactly when $`P_U` does.
* {forward}`Submodule.offDiagBlock_eq_zero_iff`, {forward}`Submodule.diagBlock_eq_self_iff`: $`A` is
  block diagonal exactly when $`P_U` commutes with $`A`.
* {forward}`ContinuousLinearMap.reducedExtension_def`,
  {forward}`ContinuousLinearMap.eq_reducedExtension_iff`: its operator equation and characterization
  by its actions on the two blocks.
* {forward}`ContinuousLinearMap.re_inner_reducedExtension_self`: its orthogonal form splitting.
* {forward}`ContinuousLinearMap.le_re_inner_reducedExtension_self`,
  {forward}`ContinuousLinearMap.re_inner_reducedExtension_self_le`: a local lower (upper)
  bound $`r` extends to the whole space when $`r \le \kappa` (respectively $`\kappa \le r`).

## References

* C. Davis, W. M. Kahan, _The rotation of eigenvectors by a perturbation. III_,
  SIAM J. Numer. Anal. *7* (1970).

## Acknowledgements

The block-diagonal extension lemmas belong to the $`\sin \Theta` lineage adapted from the [Spectra
Formalization Project](https://github.com/adambornemann-glitch/Spectra) (Adam Bornemann; Apache-2.0)
at upstream revision [8dbaaf6728d1342ae16acf79fd7eef7c59b37e63][Spectra-8dbaaf6]. The
reduced-extension specialization is also present in the maintained [AIQ-Kitware DKPS
formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization) (Kitware, Inc.; Apache-2.0),
at
[ForTauCeti/Analysis/InnerProductSpace/ReducedExtension.lean](https://github.com/AIQ-Kitware/aiq-dkps-formalization/blob/HEAD/ForTauCeti/Analysis/InnerProductSpace/ReducedExtension.lean).

[Spectra-8dbaaf6]: https://github.com/adambornemann-glitch/Spectra/tree/8dbaaf6728d1342ae16acf79fd7eef7c59b37e63
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Extend {lean}`A` from the selected block {lean}`U` by the scalar {lean}`κ` on {lean}`Uᗮ`. It
agrees with {lean}`A` on {lean}`U` and acts as scalar multiplication by {lean}`κ` on {lean}`Uᗮ`. -/
def reducedExtension (A : E →L[𝕜] E) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (κ : ℝ) : E →L[𝕜] E :=
  A ∘L U.starProjection + (κ : 𝕜) • Uᗮ.starProjection

/-- The reduced extension applies {lean}`A` after projection onto {lean}`U`, plus {lean}`κ` times
the projection onto {lean}`Uᗮ`. -/
theorem reducedExtension_def (A : E →L[𝕜] E) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (κ : ℝ) :
    A.reducedExtension U κ = A ∘L U.starProjection + (κ : 𝕜) • Uᗮ.starProjection := by
  rfl

/-- The reduced extension acts blockwise on an arbitrary vector. -/
theorem reducedExtension_apply (A : E →L[𝕜] E) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (κ : ℝ) (x : E) :
    A.reducedExtension U κ x =
      A (U.starProjection x) + (κ : 𝕜) • Uᗮ.starProjection x := by
  simp only [reducedExtension, add_apply, comp_apply, smul_apply]

/-- On the selected subspace, the reduced extension agrees with the original operator. -/
@[simp]
theorem reducedExtension_apply_of_mem (A : E →L[𝕜] E) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (κ : ℝ) {x : E} (hx : x ∈ U) :
    A.reducedExtension U κ x = A x := by
  rw [reducedExtension_apply, U.starProjection_eq_self_iff.mpr hx,
    U.starProjection_orthogonal_apply_eq_zero hx]
  simp

/-- On the orthogonal block, the reduced extension acts by the scalar {lean}`κ`. -/
@[simp]
theorem reducedExtension_apply_of_mem_orthogonal (A : E →L[𝕜] E)
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (κ : ℝ)
    {x : E} (hx : x ∈ Uᗮ) :
    A.reducedExtension U κ x = (κ : 𝕜) • x := by
  rw [reducedExtension_apply, (U.starProjection_apply_eq_zero_iff).mpr hx,
    Uᗮ.starProjection_eq_self_iff.mpr hx]
  simp

/-- A continuous linear map is the reduced extension of {lean}`A` precisely when it agrees with
{lean}`A` on {lean}`U` and acts as multiplication by {lean}`κ` on {lean}`Uᗮ`. -/
theorem eq_reducedExtension_iff (B A : E →L[𝕜] E) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (κ : ℝ) :
    B = A.reducedExtension U κ ↔
      (∀ x ∈ U, B x = A x) ∧ (∀ x ∈ Uᗮ, B x = (κ : 𝕜) • x) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hx => A.reducedExtension_apply_of_mem U κ hx,
      fun _ hx => A.reducedExtension_apply_of_mem_orthogonal U κ hx⟩
  · rintro ⟨hU, hUorth⟩
    ext x
    calc
      B x = B (U.starProjection x + Uᗮ.starProjection x) := by
        rw [U.starProjection_add_starProjection_orthogonal]
      _ = A (U.starProjection x) + (κ : 𝕜) • Uᗮ.starProjection x := by
        rw [map_add, hU _ (U.starProjection_apply_mem x),
          hUorth _ (Uᗮ.starProjection_apply_mem x)]
      _ = A.reducedExtension U κ x := (A.reducedExtension_apply U κ x).symm

section Extension

open scoped InnerProductSpace

/-- For an invariant block {lean}`U`, the form of $`A P_U + \kappa P_{U^\perp}` splits
orthogonally into the form of {lean}`A` on {lean}`U` and the scalar form on {lean}`Uᗮ`. -/
theorem re_inner_reducedExtension_self (A : E →L[𝕜] E)
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (hU : ∀ x ∈ U, A x ∈ U) (κ : ℝ) (x : E) :
    RCLike.re ⟪A.reducedExtension U κ x, x⟫_𝕜 =
      RCLike.re ⟪A (U.starProjection x), U.starProjection x⟫_𝕜 +
        κ * ‖Uᗮ.starProjection x‖ ^ 2 := by
  set u := U.starProjection x
  set v := Uᗮ.starProjection x
  have hu : u ∈ U := U.starProjection_apply_mem x
  have hv : v ∈ Uᗮ := Uᗮ.starProjection_apply_mem x
  have hx : x = u + v := (U.starProjection_add_starProjection_orthogonal x).symm
  have hAuv : ⟪A u, v⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (hU u hu) hv
  have hvu : ⟪v, u⟫_𝕜 = 0 := Submodule.inner_left_of_mem_orthogonal hu hv
  have happ : A.reducedExtension U κ x = A u + (κ : 𝕜) • v := by
    simp only [ContinuousLinearMap.reducedExtension_apply, u, v]
  rw [happ]
  conv_lhs => rw [hx]
  simp [inner_add_left, inner_add_right, inner_smul_left, hAuv, hvu,
    inner_self_eq_norm_sq_to_K]

/-- A local lower bound {lean}`r` extends to the reduced extension whenever the
complementary-block scalar satisfies $`r \le \kappa`. -/
theorem le_re_inner_reducedExtension_self (A : E →L[𝕜] E)
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (hU : ∀ x ∈ U, A x ∈ U) {r κ : ℝ} (hκ : r ≤ κ)
    (hA : ∀ x ∈ U, r * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜) (x : E) :
    r * ‖x‖ ^ 2 ≤ RCLike.re ⟪A.reducedExtension U κ x, x⟫_𝕜 := by
  rw [A.re_inner_reducedExtension_self U hU κ x,
    Submodule.norm_sq_eq_add_norm_sq_starProjection x U, mul_add]
  exact add_le_add (hA _ (U.starProjection_apply_mem x))
    (mul_le_mul_of_nonneg_right hκ (sq_nonneg _))

/-- A local upper bound {lean}`r` extends to the reduced extension whenever the
complementary-block scalar satisfies $`\kappa \le r`. -/
theorem re_inner_reducedExtension_self_le (B : E →L[𝕜] E)
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (hU : ∀ x ∈ U, B x ∈ U) {r κ : ℝ} (hκ : κ ≤ r)
    (hB : ∀ x ∈ U, RCLike.re ⟪B x, x⟫_𝕜 ≤ r * ‖x‖ ^ 2) (x : E) :
    RCLike.re ⟪B.reducedExtension U κ x, x⟫_𝕜 ≤ r * ‖x‖ ^ 2 := by
  rw [B.re_inner_reducedExtension_self U hU κ x,
    Submodule.norm_sq_eq_add_norm_sq_starProjection x U, mul_add]
  exact add_le_add (hB _ (U.starProjection_apply_mem x))
    (mul_le_mul_of_nonneg_right hκ (sq_nonneg _))

end Extension

end ContinuousLinearMap

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]

/-- The block-diagonal part $`P_U A P_U + P_{U^\perp} A P_{U^\perp}` of an operator {lean}`A`
relative to the orthogonal decomposition $`E = U \oplus U^\perp`. -/
def diagBlock (A : E →L[𝕜] E) : E →L[𝕜] E :=
  U.starProjection ∘L A ∘L U.starProjection + Uᗮ.starProjection ∘L A ∘L Uᗮ.starProjection

/-- The off-diagonal part $`P_U A P_{U^\perp} + P_{U^\perp} A P_U` of an operator {lean}`A` relative
to the orthogonal decomposition $`E = U \oplus U^\perp`. -/
def offDiagBlock (A : E →L[𝕜] E) : E →L[𝕜] E :=
  U.starProjection ∘L A ∘L Uᗮ.starProjection + Uᗮ.starProjection ∘L A ∘L U.starProjection

theorem diagBlock_def (A : E →L[𝕜] E) :
    U.diagBlock A =
      U.starProjection ∘L A ∘L U.starProjection + Uᗮ.starProjection ∘L A ∘L Uᗮ.starProjection :=
  (rfl)

theorem offDiagBlock_def (A : E →L[𝕜] E) :
    U.offDiagBlock A =
      U.starProjection ∘L A ∘L Uᗮ.starProjection + Uᗮ.starProjection ∘L A ∘L U.starProjection :=
  (rfl)

/-- Taking the diagonal part is additive. -/
@[simp]
theorem diagBlock_add (A B : E →L[𝕜] E) :
    U.diagBlock (A + B) = U.diagBlock A + U.diagBlock B := by
  simp only [diagBlock, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  abel

/-- Taking the diagonal part commutes with scalar multiplication. -/
@[simp]
theorem diagBlock_smul (c : 𝕜) (A : E →L[𝕜] E) : U.diagBlock (c • A) = c • U.diagBlock A := by
  simp only [diagBlock, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_add]

/-- Taking the off-diagonal part is additive. -/
@[simp]
theorem offDiagBlock_add (A B : E →L[𝕜] E) :
    U.offDiagBlock (A + B) = U.offDiagBlock A + U.offDiagBlock B := by
  simp only [offDiagBlock, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  abel

/-- Taking the off-diagonal part commutes with scalar multiplication. -/
@[simp]
theorem offDiagBlock_smul (c : 𝕜) (A : E →L[𝕜] E) :
    U.offDiagBlock (c • A) = c • U.offDiagBlock A := by
  simp only [offDiagBlock, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_add]

@[simp]
theorem diagBlock_zero : U.diagBlock 0 = 0 := by
  simp [diagBlock]

@[simp]
theorem offDiagBlock_zero : U.offDiagBlock 0 = 0 := by
  simp [offDiagBlock]

/-- Taking the diagonal part commutes with negation. -/
@[simp]
theorem diagBlock_neg (A : E →L[𝕜] E) : U.diagBlock (-A) = -U.diagBlock A := by
  simpa using U.diagBlock_smul (-1) A

/-- Taking the off-diagonal part commutes with negation. -/
@[simp]
theorem offDiagBlock_neg (A : E →L[𝕜] E) : U.offDiagBlock (-A) = -U.offDiagBlock A := by
  simpa using U.offDiagBlock_smul (-1) A

/-- Taking the diagonal part commutes with subtraction. -/
@[simp]
theorem diagBlock_sub (A B : E →L[𝕜] E) :
    U.diagBlock (A - B) = U.diagBlock A - U.diagBlock B := by
  rw [sub_eq_add_neg, diagBlock_add, diagBlock_neg, sub_eq_add_neg]

/-- Taking the off-diagonal part commutes with subtraction. -/
@[simp]
theorem offDiagBlock_sub (A B : E →L[𝕜] E) :
    U.offDiagBlock (A - B) = U.offDiagBlock A - U.offDiagBlock B := by
  rw [sub_eq_add_neg, offDiagBlock_add, offDiagBlock_neg, sub_eq_add_neg]

/-- Every operator is the sum of its diagonal and off-diagonal parts. -/
@[simp]
theorem diagBlock_add_offDiagBlock (A : E →L[𝕜] E) :
    U.diagBlock A + U.offDiagBlock A = A := by
  simp only [diagBlock, offDiagBlock, starProjection_orthogonal', ← ContinuousLinearMap.mul_def]
  noncomm_ring

/-- The diagonal part of {lean}`A` is the average of {lean}`A` and its conjugate $`R_U A R_U` by the
reflection across {lean}`U`. -/
theorem two_smul_diagBlock (A : E →L[𝕜] E) :
    2 • U.diagBlock A = A + (U.reflection : E →L[𝕜] E) ∘L A ∘L (U.reflection : E →L[𝕜] E) := by
  simp only [diagBlock, coe_reflection, starProjection_orthogonal',
    ← ContinuousLinearMap.mul_def]
  noncomm_ring

/-- The off-diagonal part of {lean}`A` is half the difference of {lean}`A` and its conjugate
$`R_U A R_U` by the reflection across {lean}`U`. -/
theorem two_smul_offDiagBlock (A : E →L[𝕜] E) :
    2 • U.offDiagBlock A = A - (U.reflection : E →L[𝕜] E) ∘L A ∘L (U.reflection : E →L[𝕜] E) := by
  simp only [offDiagBlock, coe_reflection, starProjection_orthogonal',
    ← ContinuousLinearMap.mul_def]
  noncomm_ring

/-- The reflection across {lean}`U` commutes with an operator exactly when the orthogonal projection
onto {lean}`U` does, that is, exactly when {lean}`U` reduces the operator. -/
theorem commute_reflection_iff {A : E →L[𝕜] E} :
    Commute (U.reflection : E →L[𝕜] E) A ↔ Commute U.starProjection A := by
  rw [coe_reflection]
  refine ⟨fun h => ?_, fun h => (h.smul_left 2).sub_left (Commute.one_left A)⟩
  have h2 : Commute ((2 : 𝕜)⁻¹ • (2 • U.starProjection - 1 + 1)) A :=
    (h.add_left (Commute.one_left A)).smul_left _
  rwa [sub_add_cancel, ← ofNat_smul_eq_nsmul 𝕜, inv_smul_smul₀ two_ne_zero] at h2

/-- Reflection across an invariant subspace commutes with a symmetric operator. -/
theorem _root_.LinearMap.IsSymmetric.commute_reflection {A : E →L[𝕜] E}
    (hA : A.toLinearMap.IsSymmetric) (hU : ∀ x ∈ U, A x ∈ U) :
    Commute (U.reflection : E →L[𝕜] E) A :=
  (U.commute_reflection_iff).2
    (Submodule.isReducing_coe_iff_commute_starProjection.mp
      ((hA.isReducing_iff_mem_invtSubmodule U).2 hU))

/-- The off-diagonal part of {lean}`A` vanishes exactly when {lean}`A` commutes with the orthogonal
projection onto {lean}`U`, that is, when {lean}`A` is block diagonal relative to {lean}`U ⊕ Uᗮ`. -/
@[simp]
theorem offDiagBlock_eq_zero_iff {A : E →L[𝕜] E} :
    U.offDiagBlock A = 0 ↔ Commute U.starProjection A := by
  simp only [offDiagBlock, starProjection_orthogonal', ← ContinuousLinearMap.mul_def]
  have hP := U.isIdempotentElem_starProjection
  have h0 := hP.mul_one_sub_self
  have h1 := hP.one_sub_mul_self
  set P := U.starProjection
  constructor
  · intro h
    -- Compressing the off-diagonal part by `P` on the left isolates the block `P A (1 - P)`, and
    -- on the right isolates the block `(1 - P) A P`.
    have hl : P * (A * (1 - P)) = 0 := by
      simpa only [mul_add, ← mul_assoc, hP.eq, h0, zero_mul, add_zero, mul_zero]
        using congrArg (P * ·) h
    have hr : (1 - P) * (A * P) = 0 := by
      simpa only [add_mul, mul_assoc, hP.eq, h1, mul_zero, zero_add, zero_mul]
        using congrArg (· * P) h
    rw [mul_sub, mul_one, mul_sub, sub_eq_zero] at hl
    rw [sub_mul, one_mul, sub_eq_zero] at hr
    exact hl.trans hr.symm
  · intro h
    have h' : Commute A (1 - P) := (Commute.one_right A).sub_right h.symm
    rw [h'.eq, ← h.eq, ← mul_assoc, ← mul_assoc, h0, h1, zero_mul, add_zero]

/-- An operator equals its diagonal part exactly when it commutes with the orthogonal projection
onto {lean}`U`. -/
@[simp]
theorem diagBlock_eq_self_iff {A : E →L[𝕜] E} :
    U.diagBlock A = A ↔ Commute U.starProjection A := by
  rw [← offDiagBlock_eq_zero_iff, ← add_eq_left (a := U.diagBlock A),
    diagBlock_add_offDiagBlock, eq_comm]

/-- The diagonal part of any operator commutes with the orthogonal projection onto {lean}`U`. -/
theorem commute_starProjection_diagBlock (A : E →L[𝕜] E) :
    Commute U.starProjection (U.diagBlock A) := by
  simp only [diagBlock, starProjection_orthogonal', ← ContinuousLinearMap.mul_def]
  have hP := U.isIdempotentElem_starProjection
  have h0 := hP.mul_one_sub_self
  have h1 := hP.one_sub_mul_self
  set P := U.starProjection
  -- Both products reduce to `P A P`, since `P (1 - P) = (1 - P) P = 0`.
  have hPP (B : E →L[𝕜] E) : P * (P * B) = P * B := by rw [← mul_assoc, hP.eq]
  have h0' (B : E →L[𝕜] E) : P * ((1 - P) * B) = 0 := by rw [← mul_assoc, h0, zero_mul]
  rw [commute_iff_eq]
  simp only [mul_add, add_mul, mul_assoc, hP.eq, h1, hPP, h0', mul_zero, add_zero]

/-- The diagonal part of the diagonal part of {lean}`A` is the diagonal part of {lean}`A`. -/
@[simp]
theorem diagBlock_diagBlock (A : E →L[𝕜] E) : U.diagBlock (U.diagBlock A) = U.diagBlock A :=
  (U.diagBlock_eq_self_iff).2 (U.commute_starProjection_diagBlock A)

/-- The off-diagonal part of the diagonal part of {lean}`A` vanishes. -/
@[simp]
theorem offDiagBlock_diagBlock (A : E →L[𝕜] E) : U.offDiagBlock (U.diagBlock A) = 0 :=
  (U.offDiagBlock_eq_zero_iff).2 (U.commute_starProjection_diagBlock A)

/-- The diagonal part of the off-diagonal part of {lean}`A` vanishes. -/
@[simp]
theorem diagBlock_offDiagBlock (A : E →L[𝕜] E) : U.diagBlock (U.offDiagBlock A) = 0 := by
  have h := congrArg U.diagBlock (U.diagBlock_add_offDiagBlock A)
  rwa [diagBlock_add, diagBlock_diagBlock, add_eq_left] at h

/-- The off-diagonal part of the off-diagonal part of {lean}`A` is the off-diagonal part of
{lean}`A`. -/
@[simp]
theorem offDiagBlock_offDiagBlock (A : E →L[𝕜] E) :
    U.offDiagBlock (U.offDiagBlock A) = U.offDiagBlock A := by
  have h := congrArg U.offDiagBlock (U.diagBlock_add_offDiagBlock A)
  rwa [offDiagBlock_add, offDiagBlock_diagBlock, zero_add] at h

/-- The diagonal part of {lean}`A` relative to {lean}`Uᗮ ⊕ Uᗮᗮ` is its diagonal part relative to
{lean}`U ⊕ Uᗮ`. -/
@[simp]
theorem diagBlock_orthogonal (A : E →L[𝕜] E) : Uᗮ.diagBlock A = U.diagBlock A := by
  simp only [diagBlock, starProjection_orthogonal', ← ContinuousLinearMap.mul_def]
  noncomm_ring

/-- The off-diagonal part of {lean}`A` relative to {lean}`Uᗮ ⊕ Uᗮᗮ` is its off-diagonal part
relative to {lean}`U ⊕ Uᗮ`. -/
@[simp]
theorem offDiagBlock_orthogonal (A : E →L[𝕜] E) : Uᗮ.offDiagBlock A = U.offDiagBlock A := by
  simp only [offDiagBlock, starProjection_orthogonal', ← ContinuousLinearMap.mul_def]
  noncomm_ring

/-- The two-block lift of the cross-projections $`P_{V^\perp}|_U` and $`-(P_{U^\perp}|_V)^{H}`
through the orthogonal decompositions is the difference of the projections $`P_U - P_V`. -/
theorem lift_crossBlocks_eq_starProjection_sub [FiniteDimensional 𝕜 E]
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] :
    ((V.orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdComm 2 𝕜 V Vᗮ)).symm :
        WithLp 2 (Vᗮ × V) →ₗ[𝕜] E) ∘ₗ
      (((Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype).prodMap
        (-(LinearMap.adjoint (Uᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype)))).withLpMap
          2) ∘ₗ
      (U.orthogonalDecomposition : E →ₗ[𝕜] WithLp 2 (U × Uᗮ)) =
      (U.starProjection : E →ₗ[𝕜] E) - (V.starProjection : E →ₗ[𝕜] E) := by
  ext x
  simp [WithLp.map, LinearMap.prodMap_apply, LinearMap.comp_apply,
    Submodule.orthogonalDecomposition_apply]

/-- The two-block lift of the residual blocks $`P_{V^\perp} (B - A)|_U` and
$`(P_{U^\perp} (A - B)|_V)^{H}` through the orthogonal decompositions is the checkerboard residual
$`(B - A) P_U - P_V (B - A)`. -/
theorem lift_residualBlocks_eq_comp_sub [FiniteDimensional 𝕜 E]
    {A B : E →L[𝕜] E} (hAB : ((A - B : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric)
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] :
    ((V.orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdComm 2 𝕜 V Vᗮ)).symm :
        WithLp 2 (Vᗮ × V) →ₗ[𝕜] E) ∘ₗ
      (((Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ
          (((B - A : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ U.subtype)).prodMap
        (LinearMap.adjoint (Uᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ
          (((A - B : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ V.subtype)))).withLpMap 2) ∘ₗ
      (U.orthogonalDecomposition : E →ₗ[𝕜] WithLp 2 (U × Uᗮ)) =
      (((B - A : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ (U.starProjection : E →ₗ[𝕜] E)) -
        ((V.starProjection : E →ₗ[𝕜] E) ∘ₗ ((B - A : E →L[𝕜] E) : E →ₗ[𝕜] E)) := by
  simp only [LinearMap.adjoint_comp, Submodule.adjoint_subtype,
    Submodule.adjoint_orthogonalProjectionOnto_toLinearMap, hAB.adjoint_eq, LinearMap.comp_assoc]
  ext x
  simp [WithLp.map, LinearMap.prodMap_apply, LinearMap.comp_apply,
    Submodule.orthogonalDecomposition_apply]
  module

end Submodule
