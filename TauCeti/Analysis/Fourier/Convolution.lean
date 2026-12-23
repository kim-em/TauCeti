/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse Fourier transform of a convolution

Mathlib's convolution theorem {name}`Real.fourier_mul_convolution_eq` says that the Fourier
transform of the convolution of two integrable functions is the product of their Fourier transforms.
Since the inverse Fourier transform is the Fourier transform evaluated at $`-x`
({name}`Real.fourierInv_eq_fourier_neg`), the same holds for the inverse Fourier transform:

$`\mathcal{F}^-(f_1 \star f_2) = \mathcal{F}^- f_1 \cdot \mathcal{F}^- f_2`

({forward}`Real.fourierInv_mul_convolution_eq`). Read backwards, this writes the pointwise product
of two functions with integrable Fourier transforms as the inverse Fourier transform of an
integrable function, which is how products are handled in Fourier-side Sobolev estimates.

For an integrable real kernel $`k` and an integrable function $`f` with values in a complex Banach
space, the plain convolution $`k \star f` has Fourier transform
$`\mathcal{F} k \cdot \mathcal{F} f`, with $`k` viewed as complex valued
({forward}`Real.fourier_convolution_eq`).

Finally, the inverse Fourier image of $`L^1` is stable under convolution with integrable functions:
for a bounded complex bilinear map $`B` and integrable $`u` and $`v`,

$`u \star_B \mathcal{F}^- v = \mathcal{F}^-(\xi \mapsto B(\mathcal{F} u(\xi), v(\xi)))`

({forward}`Real.convolution_fourierInv_eq`), and the datum on the right is again integrable. This is
the form in which Fourier multipliers act on inverse Fourier transforms of integrable functions, for
instance when a frequency cutoff is removed by subtracting a convolution.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution FourierTransform RealInnerProductSpace

namespace Real

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R]
  [SMulCommClass ℂ R R] [CompleteSpace R]

/-- *The convolution theorem for the inverse Fourier transform.* The inverse Fourier transform
of the convolution of two integrable functions is the product of their inverse Fourier
transforms. -/
theorem fourierInv_mul_convolution_eq {f₁ f₂ : E → R} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (x : E) : 𝓕⁻ (f₁ ⋆[mul ℂ R] f₂) x = 𝓕⁻ f₁ x * 𝓕⁻ f₂ x := by
  simp only [fourierInv_eq_fourier_neg, fourier_mul_convolution_eq hf₁ hf₂]

/-- *The convolution theorem for a real kernel.* For an integrable real kernel {lean}`k` and an
integrable {lean}`f`, the Fourier transform of {lean}`k ⋆ f` is
$`\mathcal{F} k \cdot \mathcal{F} f`, with {lean}`k` viewed as complex valued. -/
theorem fourier_convolution_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {k : E → ℝ} {f : E → F} (hk : Integrable k) (hf : Integrable f) (ξ : E) :
    𝓕 (k ⋆ f) ξ = 𝓕 (fun x ↦ (k x : ℂ)) ξ • 𝓕 f ξ := by
  -- The real convolution is the complex one with the kernel viewed as complex valued.
  have hk' : k ⋆ f = (fun x ↦ (k x : ℂ)) ⋆[lsmul ℂ ℂ] f := by
    ext x
    simp only [convolution_lsmul, Complex.coe_smul]
  have hki : Integrable (fun x ↦ (k x : ℂ)) := hk.ofReal
  rw [hk', fourier_smul_convolution_eq hki hf]

section Bilinear

variable {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {u : V → E} {v : V → F}

/-- *Convolution with an inverse Fourier transform.* For a bounded bilinear map {lean}`B` and
integrable {lean}`u` and {lean}`v`, the convolution of {lean}`u` with $`\mathcal{F}^- v` is the
inverse Fourier transform of {lean}`fun ξ ↦ B (𝓕 u ξ) (v ξ)`. This datum is again integrable, since
{lean}`𝓕 u` is bounded by {lean}`∫ y, ‖u y‖`
({name (scope := "Mathlib.MeasureTheory.Function.Holder")}`ContinuousLinearMap.integrable_of_bilin_of_bdd_left`).
-/
theorem convolution_fourierInv_eq (B : E →L[ℂ] F →L[ℂ] G) (hu : Integrable u)
    (hv : Integrable v) (x : V) :
    (u ⋆[B] 𝓕⁻ v) x = 𝓕⁻ (fun ξ ↦ B (𝓕 u ξ) (v ξ)) x := by
  -- Translating `u` by `x` multiplies its Fourier transform by the character `𝐞 ⟪·, x⟫`.
  have htr : ∀ ξ, 𝐞 ⟪ξ, x⟫ • 𝓕 u ξ = 𝓕 (fun y ↦ u (y - -x)) ξ := fun ξ ↦ by
    rw [TauCeti.fourier_comp_sub_const, inner_neg_left, neg_neg, real_inner_comm]
  calc (u ⋆[B] 𝓕⁻ v) x = ∫ y, B (u y) (𝓕 v (y - x)) := by
        simp only [convolution_def, fourierInv_eq_fourier_neg, neg_sub]
    _ = ∫ y, B (u (y - -x)) (𝓕 v y) := by
        rw [← integral_sub_right_eq_self _ (-x)]
        simp only [sub_neg_eq_add, add_sub_cancel_right]
    _ = ∫ ξ, B (𝓕 (fun y ↦ u (y - -x)) ξ) (v ξ) :=
        ((hu.comp_sub_right (-x)).integral_bilin_fourier_eq hv B).symm
    _ = 𝓕⁻ (fun ξ ↦ B (𝓕 u ξ) (v ξ)) x := by
        simp only [fourierInv_eq, ← htr, Circle.smul_def, map_smul, smul_apply]

end Bilinear

end Real
