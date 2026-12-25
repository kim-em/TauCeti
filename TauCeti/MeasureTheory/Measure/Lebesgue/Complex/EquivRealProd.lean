/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost-everywhere statements along the real coordinates of the plane

The identification {lean}`Complex.equivRealProdCLM : ℂ ≃ ℝ × ℝ`, $`s + i t \mapsto (s, t)`,
preserves Lebesgue measure. So an almost-everywhere statement on a measurable set
$`S \subseteq \mathbb{R} \times \mathbb{R}` holds almost everywhere on its preimage
$`\operatorname{equivRealProdCLM}^{-1}(S) \subseteq \mathbb{C}`, read through
{forward_lean (ns := Complex)}`equivRealProdCLM`
({forward}`Complex.ae_restrict_preimage_equivRealProdCLM`). Finitely many points form a null set, so
almost every point of $`\mathbb{R} \times \mathbb{R}`, read in $`\mathbb{C}`, avoids finitely many
given points ({forward}`Complex.ae_forall_equivRealProdCLM_symm_ne`).
-/

public section

open MeasureTheory

namespace Complex

/-- An almost-everywhere statement on a measurable set $`S \subseteq \mathbb{R} \times \mathbb{R}`
holds almost everywhere on the preimage of {lean}`S` in $`\mathbb{C}`, read through the
measure-preserving map $`z \mapsto (re z, im z)`. -/
theorem ae_restrict_preimage_equivRealProdCLM {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict S, P z) :
    ∀ᵐ z ∂volume.restrict (equivRealProdCLM ⁻¹' S), P (equivRealProdCLM z) :=
  ((coe_measurableEquivRealProd_eq_equivRealProdCLM ▸
    volume_preserving_equiv_real_prod).restrict_preimage hS).quasiMeasurePreserving.ae h

/-- Almost every point of $`\mathbb{R} \times \mathbb{R}`, read in $`\mathbb{C}` through
{name}`equivRealProdCLM`, avoids finitely many given points $`c(i)`: the plane minus finitely many
points has full measure. -/
theorem ae_forall_equivRealProdCLM_symm_ne {ι : Type*} [Finite ι] (c : ι → ℂ) :
    ∀ᵐ z : ℝ × ℝ, ∀ i, equivRealProdCLM.symm z ≠ c i := by
  refine measure_mono_null (t := Set.range fun i ↦ equivRealProdCLM (c i)) (fun z hz ↦ ?_) ?_
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    exact ⟨i, by beta_reduce; rw [← not_not.1 hi, ContinuousLinearEquiv.apply_symm_apply]⟩
  · rw [Measure.volume_eq_prod]
    exact (Set.finite_range _).measure_zero _

end Complex
