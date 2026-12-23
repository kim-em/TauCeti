/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arcsin
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import scripts.DocRoles

set_option doc.verso true

/-!
# Rectangular double-angle Gram identities

For rectangular linear maps $`T : K_1 \to K_0` and $`C : K_0 \to L`, suppose
$`C^\dagger C = 1 - T T^\dagger`. The Gram operator of their composite is
$`(CT)^\dagger (CT) = M - M^2`, where $`M = T^\dagger T`. Thus doubling the composite gives
$`(2 CT)^\dagger (2 CT) = 4 (M - M^2)`, the squared operator form of
$`\sin (2\theta) = 2 \sin \theta \cos \theta`.

The identities use no equality-of-dimensions assumption. They also apply to
complementary coordinate blocks (including partial isometries) and to a reflected
cross block, as in the Davis--Kahan double-angle argument.

The complementary-block Pythagorean identity
{forward}`LinearIsometry.adjoint_comp_self_adjoint_comp_eq_id_sub_comp_adjoint`
supplies the Gram hypothesis for the reflected cross-block formula below.

## Provenance

Adapted from the maintained
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(Apache-2.0),
file ForTauCeti/Analysis/InnerProductSpace/DoubleAngle/Gram.lean.

## Reference

C. Davis and W. Kahan, _The rotation of eigenvectors by a perturbation. III_,
SIAM Journal on Numerical Analysis 7 (1970), 1--46, Section 7.
-/

public section

namespace LinearMap

/-! ### The rectangular double-angle Gram identity -/

section Rectangular

variable {𝕜 : Type*} [RCLike 𝕜]
variable {K₀ K₁ L : Type*}
  [NormedAddCommGroup K₀] [InnerProductSpace 𝕜 K₀] [FiniteDimensional 𝕜 K₀]
  [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [FiniteDimensional 𝕜 K₁]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [FiniteDimensional 𝕜 L]

/-- *The rectangular double-angle Gram identity.*  If $`C^\star C = 1 - T T^\star` then
the Gram operator of the composite $`C \circ T` is $`M - M^2` for $`M = T^\star T`.

The three spaces are independent: {lean}`(T : K₁ →ₗ[𝕜] K₀)` and {lean}`(C : K₀ →ₗ[𝕜] L)` need not
have equal-dimensional domains and codomains, and no direct rotation between them is assumed. This
is what makes the $`\sin 2\theta` estimate survive the dimension mismatch
$`\dim \mathfrak{X}(E_0) < \dim \mathfrak{X}(F_0)` of Davis--Kahan 1970. -/
theorem adjoint_comp_self_comp_eq_sub_of_adjoint_comp_self_eq_id_sub
    {C : K₀ →ₗ[𝕜] L} {T : K₁ →ₗ[𝕜] K₀}
    (hC : LinearMap.adjoint C ∘ₗ C = LinearMap.id - T ∘ₗ LinearMap.adjoint T) :
    LinearMap.adjoint (C ∘ₗ T) ∘ₗ (C ∘ₗ T) =
      (LinearMap.adjoint T ∘ₗ T) -
        (LinearMap.adjoint T ∘ₗ T) ∘ₗ (LinearMap.adjoint T ∘ₗ T) := by
  ext x
  have hx := LinearMap.congr_fun hC (T x)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at hx
  rw [LinearMap.adjoint_comp]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, hx, map_sub]

/-- The Gram operator of $`2 (C \circ T)` is $`4 (M - M^2)`, $`M = T^\star T`: the operator
form of $`\sin 2\theta = 2 \sin \theta \cos \theta`, squared. -/
theorem adjoint_comp_self_two_smul_comp_of_adjoint_comp_self_eq_id_sub
    {C : K₀ →ₗ[𝕜] L} {T : K₁ →ₗ[𝕜] K₀}
    (hC : LinearMap.adjoint C ∘ₗ C = LinearMap.id - T ∘ₗ LinearMap.adjoint T) :
    LinearMap.adjoint ((2 : 𝕜) • (C ∘ₗ T)) ∘ₗ ((2 : 𝕜) • (C ∘ₗ T)) =
      (4 : 𝕜) • ((LinearMap.adjoint T ∘ₗ T) -
        (LinearMap.adjoint T ∘ₗ T) ∘ₗ (LinearMap.adjoint T ∘ₗ T)) := by
  have hadj : LinearMap.adjoint ((2 : 𝕜) • (C ∘ₗ T)) =
      (2 : 𝕜) • LinearMap.adjoint (C ∘ₗ T) := by
    rw [map_smulₛₗ, map_ofNat]
  rw [hadj, LinearMap.smul_comp, LinearMap.comp_smul,
    adjoint_comp_self_comp_eq_sub_of_adjoint_comp_self_eq_id_sub hC, smul_smul]
  norm_num

/-- *Squared double-angle Gram action.* If {lean}`x` satisfies $`M x = s^2 \cdot x` for
$`M = T^\star T` and $`-1 \le s \le 1`, then the Gram operator of $`2 (C \circ T)` acts on {lean}`x`
by $`\sin(2 \arcsin s)^2`. This statement also includes negative {lean}`s` and $`x = 0`.
For $`x \ne 0`, the corresponding singular value is $`|\sin(2 \arcsin s)|`. -/
theorem adjoint_comp_self_two_smul_comp_apply_of_adjoint_comp_self_eq_id_sub_of_apply_eq_smul
    {C : K₀ →ₗ[𝕜] L} {T : K₁ →ₗ[𝕜] K₀}
    (hC : LinearMap.adjoint C ∘ₗ C = LinearMap.id - T ∘ₗ LinearMap.adjoint T)
    {s : ℝ} (h₀ : -1 ≤ s) (h₁ : s ≤ 1) {x : K₁}
    (hx : (LinearMap.adjoint T ∘ₗ T) x = ((s ^ 2 : ℝ) : 𝕜) • x) :
    (LinearMap.adjoint ((2 : 𝕜) • (C ∘ₗ T)) ∘ₗ ((2 : 𝕜) • (C ∘ₗ T))) x =
      ((Real.sin (2 * Real.arcsin s) ^ 2 : ℝ) : 𝕜) • x := by
  rw [adjoint_comp_self_two_smul_comp_of_adjoint_comp_self_eq_id_sub hC]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hx,
    map_smul, smul_smul]
  rw [Real.sin_two_mul_arcsin_sq h₀ h₁]
  push_cast
  module

end Rectangular

end LinearMap

/-! ### Complementary blocks and double-angle Gram transfer -/

section IsometryBlocks

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
variable {K₀ K₁ L : Type*}
  [NormedAddCommGroup K₀] [InnerProductSpace 𝕜 K₀] [FiniteDimensional 𝕜 K₀]
  [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [FiniteDimensional 𝕜 K₁]
  [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [FiniteDimensional 𝕜 L]

omit [FiniteDimensional 𝕜 K₁] in
/-- *Cross-block identity under orthogonality.* For arbitrary linear maps
{lean}`E₀`, {lean}`F₀`, and {lean}`F₁` with $`F_0^\star F_1 = 0`, the adjoint cross block of
$`(2 E_0 E_0^\star - 1) F_0` equals $`2 (F_0^\star E_0)(E_0^\star F_1)`.
For general {lean}`E₀` the operator $`2 E_0 E_0^\star - 1` need not be a reflection. -/
theorem LinearMap.adjoint_two_smul_comp_adjoint_sub_id_comp_comp_eq_of_adjoint_comp_eq_zero
    (E₀ : K₀ →ₗ[𝕜] E) (F₀ : L →ₗ[𝕜] E) (F₁ : K₁ →ₗ[𝕜] E)
    (horth : LinearMap.adjoint F₀ ∘ₗ F₁ = 0) :
    LinearMap.adjoint
        (((2 : 𝕜) • (E₀ ∘ₗ LinearMap.adjoint E₀) -
          LinearMap.id) ∘ₗ F₀) ∘ₗ F₁ =
      (2 : 𝕜) • ((LinearMap.adjoint F₀ ∘ₗ E₀) ∘ₗ
        (LinearMap.adjoint E₀ ∘ₗ F₁)) := by
  have hX : LinearMap.adjoint
      ((2 : 𝕜) • (E₀ ∘ₗ LinearMap.adjoint E₀) - LinearMap.id) =
      (2 : 𝕜) • (E₀ ∘ₗ LinearMap.adjoint E₀) - LinearMap.id := by
    rw [map_sub, map_smulₛₗ, map_ofNat, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint, LinearMap.adjoint_id]
  rw [LinearMap.adjoint_comp, hX]
  ext y
  have hy := LinearMap.congr_fun horth y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hy
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, map_smul, hy, sub_zero]

namespace LinearIsometry

/-- *Pythagorean Gram identity for complementary linear blocks.* If the ranges of linear maps
{lean}`F₀` and {lean}`F₁` satisfy $`F_0 F_0^\star + F_1 F_1^\star = 1` and {lean}`E₀` is an
isometry, then $`(F_0^\star E_0)^\star (F_0^\star E_0) = 1 - (E_0^\star F_1)(E_0^\star F_1)^\star`.
No isometry hypothesis on {lean}`F₀` or {lean}`F₁` is needed. -/
theorem adjoint_comp_self_adjoint_comp_eq_id_sub_comp_adjoint
    (E₀ : K₀ →ₗᵢ[𝕜] E)
    (F₀ : L →ₗ[𝕜] E) (F₁ : K₁ →ₗ[𝕜] E)
    (hF : F₀ ∘ₗ LinearMap.adjoint F₀ +
        F₁ ∘ₗ LinearMap.adjoint F₁ = LinearMap.id) :
    LinearMap.adjoint (LinearMap.adjoint F₀ ∘ₗ E₀.toLinearMap) ∘ₗ
        (LinearMap.adjoint F₀ ∘ₗ E₀.toLinearMap) =
      LinearMap.id -
        (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁) ∘ₗ
          LinearMap.adjoint
            (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁) := by
  ext x
  have hx := LinearMap.congr_fun hF (E₀.toLinearMap x)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at hx
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
    LinearMap.adjoint_adjoint]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [eq_sub_iff_add_eq, ← map_add, hx]
  exact E₀.adjoint_apply_apply x

/-- *Reflected cross-block Gram identity for linear blocks.* If {lean}`E₀` is an
isometry and {lean}`F₀`, {lean}`F₁` are linear maps with complementary final operators
and orthogonal cross block, the reflected cross block has Gram operator
$`4 (M - M^2)` for $`M = T^\star T` and $`T = E_0^\star F_1`.
For arbitrary {lean}`F₁`, complementarity alone does not imply orthogonality,
so $`F_0^\star F_1 = 0` is explicitly assumed; it follows if {lean}`F₁` is a partial isometry. -/
theorem adjoint_comp_self_adjoint_two_smul_comp_adjoint_sub_id_comp_comp_of_adjoint_comp_eq_zero
    (E₀ : K₀ →ₗᵢ[𝕜] E) (F₀ : L →ₗ[𝕜] E) (F₁ : K₁ →ₗ[𝕜] E)
    (hF : F₀ ∘ₗ LinearMap.adjoint F₀ +
        F₁ ∘ₗ LinearMap.adjoint F₁ = LinearMap.id)
    (horth : LinearMap.adjoint F₀ ∘ₗ F₁ = 0) :
    LinearMap.adjoint (LinearMap.adjoint
          (((2 : 𝕜) • (E₀.toLinearMap ∘ₗ LinearMap.adjoint E₀.toLinearMap) -
            LinearMap.id) ∘ₗ F₀) ∘ₗ F₁) ∘ₗ
        (LinearMap.adjoint
          (((2 : 𝕜) • (E₀.toLinearMap ∘ₗ LinearMap.adjoint E₀.toLinearMap) -
            LinearMap.id) ∘ₗ F₀) ∘ₗ F₁) =
      (4 : 𝕜) • ((LinearMap.adjoint (LinearMap.adjoint E₀.toLinearMap ∘ₗ
            F₁) ∘ₗ (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁)) -
        (LinearMap.adjoint (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁) ∘ₗ
            (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁)) ∘ₗ
          (LinearMap.adjoint (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁) ∘ₗ
            (LinearMap.adjoint E₀.toLinearMap ∘ₗ F₁))) := by
  rw [LinearMap.adjoint_two_smul_comp_adjoint_sub_id_comp_comp_eq_of_adjoint_comp_eq_zero
    E₀.toLinearMap F₀ F₁ horth]
  exact LinearMap.adjoint_comp_self_two_smul_comp_of_adjoint_comp_self_eq_id_sub
    (LinearIsometry.adjoint_comp_self_adjoint_comp_eq_id_sub_comp_adjoint E₀ F₀ F₁ hF)

end LinearIsometry

end IsometryBlocks
