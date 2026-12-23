/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.MeasureTheory.Measure.Haar.ComplexRotation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy transform commutes with rotations

Multiplication by a complex number $`c` of modulus one is a rotation of $`\mathbb{C}`, so it
preserves Lebesgue measure ({name}`MeasureTheory.Measure.integral_comp_smul_of_norm_eq_one`).
Substituting $`c z` for $`z` in the Cauchy integral
$`T f(w) = \pi^{-1} \int (w - z)^{-1} f(z) \, dz` gives

$`T (f \circ (c \cdot))(w) = c T f(c w)`

({forward}`TauCeti.cauchyTransform_comp_mul_left`). Equivalently, $`T` intertwines the action
$`f \mapsto c^{-1} f(c \cdot)` of the circle group on sources with the action
$`g \mapsto g(c \cdot)` on solutions of $`\bar\partial g = f`, as it must, since
$`\bar\partial (g(c \cdot)) = \operatorname{conj}(c) (\bar\partial g)(c \cdot)`
({name}`TauCeti.conjWirtingerDeriv_comp_mul_left`) and $`\operatorname{conj}(c) = c^{-1}`. This is
the symmetry behind rotation-equivariant constructions with the Cauchy transform, such as
pseudoholomorphic discs normalized by their first jet.
-/

public section

open MeasureTheory

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The Cauchy transform commutes with rotations.* For $`\|c\| = 1`,
$`T (f \circ (c \cdot))(w) = c T f(c w)`. No integrability of {lean}`f` is needed: both sides use
the same integral up to the measure-preserving substitution $`z \mapsto c z`. -/
theorem cauchyTransform_comp_mul_left {c : ℂ} (hc : ‖c‖ = 1) (f : ℂ → F) (w : ℂ) :
    cauchyTransform (fun z ↦ f (c * z)) w = c • cauchyTransform f (c * w) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h : ∀ z : ℂ, (w - z)⁻¹ • f (c * z) = c • ((c * w - c * z)⁻¹ • f (c * z)) := fun z ↦ by
    rw [smul_smul, ← mul_sub, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  -- Rotation invariance of Lebesgue measure, with `c • z = c * z` on `ℂ`.
  have hrot : ∫ z, (c * w - c * z)⁻¹ • f (c * z) = ∫ z, (c * w - z)⁻¹ • f z := by
    simpa only [smul_eq_mul] using
      volume.integral_comp_smul_of_norm_eq_one hc fun z ↦ (c * w - z)⁻¹ • f z
  rw [cauchyTransform_apply, cauchyTransform_apply, smul_comm c, funext h, integral_smul, hrot]

end TauCeti
