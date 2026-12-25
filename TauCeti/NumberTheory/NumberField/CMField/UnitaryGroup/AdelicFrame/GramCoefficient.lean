/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Matrix.Countable
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient

set_option doc.verso true

/-!
# Central Fourier coefficients of integrated frame expansions

The central frame phase has label $`-j \cdot (X^{\mathsf{H}} \cdot \operatorname{gram}(V) \cdot X)`.
For $`j \ne 0`, testing against the positive character at $`j \cdot \beta` selects the Gram fibre at
$`\beta`, even for singular $`\beta`. For $`j = 0`, every frame contributes.

For the theta lift version see the source's lemma expressing the centre coefficient integral as a
sum in lsernau/grh-lean, [DescentVanishing.lean][DescentVanishing] at
[72fead1](https://github.com/lsernau/grh-lean/commit/72fead1). Here the expansion on representatives
is an input.

[DescentVanishing]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/DescentVanishing.lean
-/

public section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι p : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  [Fintype p]
  [MeasurableSpace (Matrix p p 𝔸[E] ⧸ principalMatrixSubgroup E p p)]
  [BorelSpace (Matrix p p 𝔸[E] ⧸ principalMatrixSubgroup E p p)]

/-- For $`j \ne 0`, the coefficient at $`j \cdot \beta` is the sum of the integrated terms over all
rational frames with Gram matrix {lean}`β`, including when {lean}`β` is singular. -/
theorem integral_adeleMatrixQuotientChar_mul_eq_tsum_gramFiber
    {μ : Measure (Matrix p p 𝔸[E] ⧸ principalMatrixSubgroup E p p)}
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {A : Type*} [MeasurableSpace A] {ν : Measure A} {j : E} (hj : j ≠ 0)
    (β : Matrix p p E) (k : Matrix ι p E → A → ℂ)
    (hk : ∀ X, Integrable (k X) ν) (hs : Summable fun X ↦ ∫ a, ‖k X a‖ ∂ν)
    (F : (Matrix p p 𝔸[E] ⧸ principalMatrixSubgroup E p p) → ℂ)
    (hF : ∀ M : Matrix p p 𝔸[E], F M =
      ∫ a, ∑' X, (centralFramePhase s j (V.rationalFrameCoords X) M : ℂ) * k X a ∂ν) :
    (∫ M, (adeleMatrixQuotientChar (j • β) M : ℂ) * F M ∂μ) =
      ∑' X : ↑({X : Matrix ι p E | Xᴴ * V.gram * X = β} : Set _), ∫ a, k X a ∂ν := by
  classical
  let T := fun X : Matrix ι p E ↦ -j • (Xᴴ * V.gram * X)
  have hphase (M) : F M =
      ∫ a, ∑' X, (adeleMatrixQuotientChar (T X) M : ℂ) * k X a ∂ν := by
    induction M using QuotientAddGroup.induction_on with
    | _ M => simp only [hF, T, adeleMatrixQuotientChar_mk, centralFramePhase_rationalFrameCoords]
  have hfibre : {X | T X = -j • β} = {X | Xᴴ * V.gram * X = β} := by
    ext X
    exact smul_right_inj (neg_ne_zero.mpr hj)
  have h := integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul
    (μ := μ) T (-j • β) k hk hs
  rw [hfibre] at h
  simpa only [← hphase, neg_smul, adeleMatrixQuotientChar_neg, AddChar.neg_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv, inv_inv] using h

end TauCeti.FramedHermitianSpace
