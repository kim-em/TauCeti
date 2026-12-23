/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import scripts.DocRoles

set_option doc.verso true

/-!
# Near isometries and the Hilbert–Schmidt defect

Let a continuous $`\Bbbk`-linear map $`A` from $`S` to $`T` be a linear map out of a
finite-dimensional inner product space. An isometry satisfies
$`\|A \circ \operatorname{pr}_U\|_{HS}^2 = \dim U` for every subspace $`U \le S`, where $`pr_U` is
the orthogonal projection onto $`U` and $`\|\cdot\|_{HS}` the Hilbert–Schmidt norm. We call $`A` a
*near isometry with error $`\varepsilon`* if
$`\|A \circ \operatorname{pr}_U\|_{HS}^2 \ge \dim U - \varepsilon \cdot \dim S` for every subspace
$`U`.

The Hilbert–Schmidt size of the defect $`A^\dagger A - 1` controls this error. For a unit vector
$`f`,
$`\|A(f)\|^2 = 1 + \operatorname{re} \langle f, (A^\dagger A - 1)(f) \rangle \ge 1 - \|(A^\dagger A - 1)(f)\|`;
summing over an orthonormal basis of $`U` and applying Cauchy–Schwarz to the sum
({name}`ContinuousLinearMap.sum_norm_apply_le_sqrt_card_mul_hilbertSchmidtNorm`) gives
$`\|A \circ \operatorname{pr}_U\|_{HS}^2 \ge \dim U - \sqrt{\dim U} \cdot \|A^\dagger A - 1\|_{HS}`.
Hence $`\|A^\dagger A - 1\|_{HS}^2 \le \varepsilon^2 \dim S` with $`\varepsilon \ge 0` makes $`A` a
near isometry with error $`\varepsilon`.

Following a near isometry by an orthogonal projection $`p` of the target costs at most the
normalised energy $`\|(1 - p) A\|_{HS}^2 / \dim S` that $`p` removes, by Pythagoras for the
Hilbert–Schmidt norm ({name}`ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_comp_add_one_sub_comp`).
The energy removed by a product $`p q` is bounded in the same file
({name}`ContinuousLinearMap.sq_hilbertSchmidtNorm_one_sub_mul_comp_le`).

## Main definitions

* {forward_lean}`ContinuousLinearMap.IsNearIsometry A ε`: $`A` is a near isometry with
  error $`\varepsilon`.

## Main results

* {forward}`ContinuousLinearMap.isNearIsometry_of_one_le` and
  {forward}`ContinuousLinearMap.isNearIsometry_zero_of_isometry`: every map is a near isometry with
  error $`\varepsilon \ge 1`, and an isometry is one with error $`0`.
* {forward}`ContinuousLinearMap.finrank_sub_sqrt_mul_le_sq_hilbertSchmidtNorm_comp_starProjection`:
  $`\dim U - \sqrt{\dim U} \cdot \|A^\dagger A - 1\|_{HS} \le \|A \circ \operatorname{pr}_U\|_{HS}^2`.
* {forward}`ContinuousLinearMap.finrank_sub_mul_sqrt_le_sq_hilbertSchmidtNorm_comp_starProjection`
  and {forward}`ContinuousLinearMap.isNearIsometry_of_sq_hilbertSchmidtNorm_le`: if
  $`\|A^\dagger A - 1\|_{HS}^2 \le \varepsilon^2 \dim S` with $`\varepsilon \ge 0`, then
  $`\|A \circ \operatorname{pr}_U\|_{HS}^2 \ge \dim U - \varepsilon \sqrt{\dim U \cdot \dim S}` for
  every $`U`, so $`A` is a near isometry with error $`\varepsilon`.
* {forward}`ContinuousLinearMap.IsNearIsometry.isStarProjection_comp`: if $`A` is a near isometry
  with error $`\varepsilon`, $`p` is an orthogonal projection and
  $`\|(1 - p) A\|_{HS}^2 \le \delta \dim S`, then $`p A` is a near isometry with error
  $`\varepsilon + \delta`.

## References

* L. R. Welch, _Lower bounds on the maximum cross correlation of signals_, IEEE Transactions on
  Information Theory 20 (1974), 397–399.
* The statements follow the folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  [New/Spanning/SecondMoment/FewTranslates.lean][FewTranslates] (the source's Hilbert–Schmidt norm,
  the source's near-isometry predicate, the source's lemma deriving a near isometry from a
  Hilbert–Schmidt bound, the source's lemma on composing a near isometry with a projection).

[FewTranslates]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean
-/

public section

open scoped InnerProductSpace
open Module RCLike

namespace ContinuousLinearMap

variable {𝕜 S T : Type*} [RCLike 𝕜]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S] [CompleteSpace S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]

/-- A linear map {lean}`A : S →L[𝕜] T` out of a finite-dimensional inner product space is a *near
isometry with error {lean}`ε`* if
$`\|A \circ \operatorname{pr}_U\|_{HS}^2 \ge \dim U - \varepsilon \cdot \dim S` for every subspace
$`U` of {lean}`S`, where $`pr_U` is the orthogonal projection onto $`U` and $`\|\cdot\|_{HS}` is the
Hilbert–Schmidt norm {name}`ContinuousLinearMap.hilbertSchmidtNorm`. -/
def IsNearIsometry (A : S →L[𝕜] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule 𝕜 S,
    (finrank 𝕜 U : ℝ) - ε * finrank 𝕜 S ≤ (A ∘L U.starProjection).hilbertSchmidtNorm ^ 2

/-- Unfolding lemma for {name}`ContinuousLinearMap.IsNearIsometry`. -/
theorem isNearIsometry_iff (A : S →L[𝕜] T) (ε : ℝ) :
    A.IsNearIsometry ε ↔ ∀ U : Submodule 𝕜 S,
      (finrank 𝕜 U : ℝ) - ε * finrank 𝕜 S ≤ (A ∘L U.starProjection).hilbertSchmidtNorm ^ 2 :=
  Iff.rfl

/-- A near isometry with error {lean}`ε` is one with every larger error. -/
theorem IsNearIsometry.mono {A : S →L[𝕜] T} {ε ε' : ℝ} (hA : A.IsNearIsometry ε)
    (hε : ε ≤ ε') : A.IsNearIsometry ε' := fun U ↦ by
  have : ε * finrank 𝕜 S ≤ ε' * finrank 𝕜 S := by gcongr
  linarith [hA U]

/-- Every linear map is a near isometry with error $`\varepsilon \ge 1`, since $`\dim U \le \dim S`.
-/
theorem isNearIsometry_of_one_le (A : S →L[𝕜] T) {ε : ℝ} (hε : 1 ≤ ε) :
    A.IsNearIsometry ε := fun U ↦ by
  have hU : (finrank 𝕜 U : ℝ) ≤ finrank 𝕜 S := by exact_mod_cast U.finrank_le
  have : (finrank 𝕜 S : ℝ) ≤ ε * finrank 𝕜 S := le_mul_of_one_le_left (Nat.cast_nonneg _) hε
  linarith [sq_nonneg (A ∘L U.starProjection).hilbertSchmidtNorm]

/-- An isometry is a near isometry with error $`0`: it has
$`\|A \circ \operatorname{pr}_U\|_{HS}^2 = \dim U`. -/
theorem isNearIsometry_zero_of_isometry {A : S →L[𝕜] T} (hA : Isometry A) :
    A.IsNearIsometry 0 := fun U ↦ by
  rw [zero_mul, sub_zero, hilbertSchmidtNorm_comp_starProjection,
    sq_hilbertSchmidtNorm_eq_sum _ (stdOrthonormalBasis 𝕜 U)]
  simp [(AddMonoidHomClass.isometry_iff_norm A).mp hA, Submodule.norm_coe,
    OrthonormalBasis.norm_eq_one]

section Defect

variable [CompleteSpace T]

omit [FiniteDimensional 𝕜 S] in
/-- For a unit vector {lean}`f`, $`\|A(f)\|^2 \ge 1 - \|(A^\dagger A - 1)(f)\|`. -/
private theorem one_sub_norm_le_norm_sq (A : S →L[𝕜] T) {f : S} (hf : ‖f‖ = 1) :
    1 - ‖(adjoint A ∘L A - 1) f‖ ≤ ‖A f‖ ^ 2 := by
  have h : ‖A f‖ ^ 2 = 1 + re ⟪f, (adjoint A ∘L A - 1) f⟫_𝕜 := by
    rw [apply_norm_sq_eq_inner_adjoint_right, sub_apply, one_apply_eq_self, inner_sub_right,
      map_sub, inner_self_eq_norm_sq, hf]
    ring
  have h' : |re ⟪f, (adjoint A ∘L A - 1) f⟫_𝕜| ≤ ‖(adjoint A ∘L A - 1) f‖ := by
    simpa [hf] using (abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) f _)
  rw [h]
  linarith [neg_abs_le (re ⟪f, (adjoint A ∘L A - 1) f⟫_𝕜)]

/-- *The Hilbert–Schmidt defect bounds the loss on every subspace.* For every subspace {lean}`U`,
$`\dim U - \sqrt{\dim U} \cdot \|A^\dagger A - 1\|_{HS} \le \|A \circ \operatorname{pr}_U\|_{HS}^2`.
-/
theorem finrank_sub_sqrt_mul_le_sq_hilbertSchmidtNorm_comp_starProjection (A : S →L[𝕜] T)
    (U : Submodule 𝕜 S) :
    (finrank 𝕜 U : ℝ) - √(finrank 𝕜 U) * (adjoint A ∘L A - 1).hilbertSchmidtNorm ≤
      (A ∘L U.starProjection).hilbertSchmidtNorm ^ 2 := by
  set b := stdOrthonormalBasis 𝕜 U
  have hsum : (A ∘L U.starProjection).hilbertSchmidtNorm ^ 2 = ∑ j, ‖A (b j)‖ ^ 2 := by
    rw [hilbertSchmidtNorm_comp_starProjection, sq_hilbertSchmidtNorm_eq_sum _ b]
    simp only [comp_apply, Submodule.subtypeL_apply]
  have hle : ∑ j, (1 - ‖(adjoint A ∘L A - 1) (b j)‖) ≤ ∑ j, ‖A (b j)‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ one_sub_norm_le_norm_sq A (b.norm_eq_one j)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hle
  -- Cauchy–Schwarz for the columns of the defect on the orthonormal family `(b j)` in `S`.
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 S
  have hcs := sum_norm_apply_le_sqrt_card_mul_hilbertSchmidtNorm (adjoint A ∘L A - 1) c
    (hilbertSchmidtEnergy_ne_top _ c) (b.orthonormal.comp_linearIsometry U.subtypeₗᵢ)
  simp only [Fintype.card_fin, Function.comp_apply, Submodule.coe_subtypeₗᵢ,
    Submodule.subtype_apply] at hcs
  linarith

/-- If $`\|A^\dagger A - 1\|_{HS}^2 \le \varepsilon^2 \cdot \dim S` with $`\varepsilon \ge 0`, then
$`\|A \circ \operatorname{pr}_U\|_{HS}^2 \ge \dim U - \varepsilon \cdot \sqrt{\dim U \cdot \dim S}`
for every subspace {lean}`U`. -/
theorem finrank_sub_mul_sqrt_le_sq_hilbertSchmidtNorm_comp_starProjection {A : S →L[𝕜] T}
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : (adjoint A ∘L A - 1).hilbertSchmidtNorm ^ 2 ≤ ε ^ 2 * finrank 𝕜 S)
    (U : Submodule 𝕜 S) :
    (finrank 𝕜 U : ℝ) - ε * √(finrank 𝕜 U * finrank 𝕜 S) ≤
      (A ∘L U.starProjection).hilbertSchmidtNorm ^ 2 := by
  have hX : (adjoint A ∘L A - 1).hilbertSchmidtNorm ≤ ε * √(finrank 𝕜 S) := by
    rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg ε)]
    exact Real.le_sqrt_of_sq_le h
  have key : √(finrank 𝕜 U) * (adjoint A ∘L A - 1).hilbertSchmidtNorm ≤
      ε * √(finrank 𝕜 U * finrank 𝕜 S) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_left_comm]
    gcongr
  linarith [finrank_sub_sqrt_mul_le_sq_hilbertSchmidtNorm_comp_starProjection A U]

/-- *A small Hilbert–Schmidt defect gives a near isometry.* If
$`\|A^\dagger A - 1\|_{HS}^2 \le \varepsilon^2 \cdot \dim S` with $`\varepsilon \ge 0`, then
{lean}`A` is a near isometry with error {lean}`ε`. -/
theorem isNearIsometry_of_sq_hilbertSchmidtNorm_le {A : S →L[𝕜] T} {ε : ℝ} (hε : 0 ≤ ε)
    (h : (adjoint A ∘L A - 1).hilbertSchmidtNorm ^ 2 ≤ ε ^ 2 * finrank 𝕜 S) :
    A.IsNearIsometry ε := fun U ↦ by
  have hUS : √(finrank 𝕜 U * finrank 𝕜 S : ℝ) ≤ finrank 𝕜 S := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    rw [sq]
    gcongr
    exact_mod_cast U.finrank_le
  have : ε * √(finrank 𝕜 U * finrank 𝕜 S : ℝ) ≤ ε * finrank 𝕜 S := by gcongr
  linarith [finrank_sub_mul_sqrt_le_sq_hilbertSchmidtNorm_comp_starProjection hε h U]

end Defect

section Projection

variable [CompleteSpace T]

/-- *Projecting a near isometry.* If {lean}`A` is a near isometry with error {lean}`ε`, {lean}`p` is
an orthogonal projection of the target and $`\|(1 - p) A\|_{HS}^2 \le \delta \cdot \dim S`, then
$`p A` is a near isometry with error $`\varepsilon + \delta`. -/
theorem IsNearIsometry.isStarProjection_comp {A : S →L[𝕜] T} {ε δ : ℝ}
    (hA : A.IsNearIsometry ε) {p : T →L[𝕜] T} (hp : IsStarProjection p)
    (hδ : ((1 - p) ∘L A).hilbertSchmidtNorm ^ 2 ≤ δ * finrank 𝕜 S) :
    (p ∘L A).IsNearIsometry (ε + δ) := fun U ↦ by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 S
  have hpy := sq_hilbertSchmidtNorm_eq_comp_add_one_sub_comp hp (A ∘L U.starProjection) b
    (hilbertSchmidtEnergy_ne_top _ b)
  have hcomp : ((1 - p) ∘L A ∘L U.starProjection).hilbertSchmidtNorm ≤
      ((1 - p) ∘L A).hilbertSchmidtNorm := by
    rw [← comp_assoc]
    refine (hilbertSchmidtNorm_comp_le_right_of_finiteDimensional _ _).trans ?_
    exact mul_le_of_le_one_right (hilbertSchmidtNorm_nonneg _) U.starProjection_norm_le
  have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hcomp 2
  rw [comp_assoc]
  linarith [hA U]

end Projection

end ContinuousLinearMap
