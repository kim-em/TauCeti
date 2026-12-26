/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.GiryMonad
import scripts.DocRoles

set_option doc.verso true

/-!
# The intensity measure of a random measure

A random measure on $`X` is a map $`N : \Omega \to \operatorname{Measure}(X)` on a measure space
$`(\Omega, P)`. Its *intensity* is the mixture {name}`MeasureTheory.Measure.bind` of $`P` and $`N`,
which gives a measurable set $`B` the mean mass $`\mathbb{E} N(B)`.

## Main definitions

* {forward}`MeasureTheory.Measure.intensity` of $`P` and $`N`: the intensity measure
  {name}`MeasureTheory.Measure.bind` of $`P` and $`N`.

## Main results

* {forward}`MeasureTheory.Measure.lintegral_intensity`: Campbell's formula
  $`\int f \, d(\operatorname{intensity}) = \mathbb{E} \int f \, dN`.
* {forward}`MeasureTheory.Measure.integral_intensity`: Campbell's formula for Bochner integrals.
* {forward}`MeasureTheory.Measure.integrable_integral_intensity`:
  $`\omega \mapsto \int f \, d(N \omega)` is integrable for $`f` integrable against the intensity.
* {forward}`MeasureTheory.Measure.exists_partition_intensity_ne_top`: for σ-finite intensity, a
  countable measurable partition of $`X` into sets of finite intensity on each of which almost every
  $`N \omega` is finite.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, 2024, Lemma 3.1.1.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N N' : Ω → Measure X}

/-- The *intensity measure* of a random measure {lean}`N` on $`(\Omega, P)`: the mixture
{lean}`P.bind N`, so that $`\operatorname{intensity}(P, N)(B) = \mathbb{E} N(B)` for measurable $`B`
and measurable {lean}`N`.
-/
def intensity (P : Measure Ω) (N : Ω → Measure X) : Measure X :=
  P.bind N

theorem intensity_def (P : Measure Ω) (N : Ω → Measure X) : intensity P N = P.bind N :=
  (rfl)

/-- The intensity of a measurable set is the mean mass $`\mathbb{E} N(B)`. -/
theorem intensity_apply (hN : AEMeasurable N P) {B : Set X} (hB : MeasurableSet B) :
    intensity P N B = ∫⁻ ω, N ω B ∂P :=
  bind_apply hB hN

/-- *Campbell's formula*: $`\int f \, d(\operatorname{intensity}(P, N)) = \mathbb{E} \int f \, dN`
for $`f \ge 0`, an identity in $`\mathbb{R}\ge0\infty` with no integrability assumption. -/
theorem lintegral_intensity (hN : AEMeasurable N P) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (intensity P N)) :
    ∫⁻ x, f x ∂intensity P N = ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P :=
  lintegral_bind hN hf

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Campbell's formula* for Bochner integrals:
$`\int f \, d(\operatorname{intensity}(P, N)) = \mathbb{E} \int f \, dN` for {lean}`f` integrable
against the intensity. -/
theorem integral_intensity (hN : AEMeasurable N P) {f : X → E}
    (hf : Integrable f (intensity P N)) :
    ∫ x, f x ∂intensity P N = ∫ ω, ∫ x, f x ∂N ω ∂P :=
  integral_bind hN hf

/-- For {lean}`f` integrable against the intensity of a random measure {lean}`N`, the integral
$`\omega \mapsto \int f \, d(N \omega)` is integrable. -/
theorem integrable_integral_intensity (hN : AEMeasurable N P) {f : X → E}
    (hf : Integrable f (intensity P N)) : Integrable (fun ω ↦ ∫ x, f x ∂N ω) P :=
  integrable_integral_bind hN hf

end Integral

/-- Almost everywhere equal random measures have the same intensity. -/
theorem intensity_congr (h : N =ᵐ[P] N') : intensity P N = intensity P N' :=
  bind_congr_right h

/-- For σ-finite intensity there is a countable measurable partition of {lean}`X` into sets of
finite intensity on each of which almost every $`N \omega` is finite. -/
theorem exists_partition_intensity_ne_top (hN : AEMeasurable N P)
    [SigmaFinite (intensity P N)] :
    ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = univ ∧ (∀ n, intensity P N (C n) ≠ ∞) ∧ ∀ᵐ ω ∂P, ∀ n, N ω (C n) ≠ ∞ := by
  set C := disjointed (spanningSets (intensity P N))
  have hcm : ∀ n, MeasurableSet (C n) := .disjointed (measurableSet_spanningSets _)
  have hfin (n : ℕ) : intensity P N (C n) ≠ ∞ :=
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top _ n)).ne
  exact ⟨C, hcm, disjoint_disjointed _, iUnion_disjointed.trans (iUnion_spanningSets _), hfin,
    (ae_forall_measure_lt_top_of_bind hN fun n ↦ (hfin n).lt_top).mono fun _ h n ↦ (h n).ne⟩

end MeasureTheory.Measure
