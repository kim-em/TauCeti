/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# Convolution with an even kernel is self-adjoint on $`L^2`

Let $`E` be a finite-dimensional real normed space with an additive Haar measure $`\mu` and let $`k`
be a real kernel that is even, $`k(-x) = k(x)`. By {name}`TauCeti.adjoint_convolutionLp`,
convolution with $`k` on $`L^2` is self-adjoint:
$`\langle k \star f, g\rangle = \langle f, k \star g\rangle`
({forward}`TauCeti.inner_convolutionLp_left`). For $`L^2` fields of operators between real inner
product spaces, with finite-dimensional source, it is also self-adjoint for the integrated
Hilbert–Schmidt pairing ({forward}`TauCeti.integral_hilbertSchmidtInner_convolutionLp`), since that
pairing is the sum of the $`L^2` pairings of the columns.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {k : E → ℝ}

/-- *Convolution with an even kernel is self-adjoint on $`L^2`*:
$`\langle k \star f, g\rangle = \langle f, k \star g\rangle` when $`k(-x) = k(x)`. -/
theorem inner_convolutionLp_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hke : ∀ x, k (-x) = k x) (f g : Lp H 2 μ) :
    ⟪convolutionLp ENNReal.ofNat_ne_top k μ f, g⟫_ℝ =
      ⟪f, convolutionLp ENNReal.ofNat_ne_top k μ g⟫_ℝ := by
  have hk : (fun y ↦ k (-y)) = k := funext hke
  have h := adjoint_convolutionLp (H := H) (μ := μ) k
  rw [hk] at h
  calc _ = ⟪f, adjoint (convolutionLp (F := H) (p := 2) ENNReal.ofNat_ne_top k μ) g⟫_ℝ :=
        (adjoint_inner_right _ f g).symm
    _ = _ := by rw [h]

/-- *Convolution with an even kernel is self-adjoint for the Hilbert–Schmidt pairing* of $`L^2`
operator fields:
$`\int \langle k \star G_1, G_2\rangle_{HS} = \int \langle G_1, k \star G_2\rangle_{HS}`. -/
theorem integral_hilbertSchmidtInner_convolutionLp {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (hke : ∀ x, k (-x) = k x)
    (G₁ G₂ : Lp (V →L[ℝ] W) 2 μ) :
    ∫ x, (convolutionLp ENNReal.ofNat_ne_top k μ G₁ x).hilbertSchmidtInner (G₂ x) ∂μ =
      ∫ x, (G₁ x).hilbertSchmidtInner (convolutionLp ENNReal.ofNat_ne_top k μ G₂ x) ∂μ :=
  Lp.integral_hilbertSchmidtInner_of_isSymmetric (inner_convolutionLp_left hke)
    (fun _ _ ↦ compLpL_convolutionLp _ _ _ _) G₁ G₂

end TauCeti
