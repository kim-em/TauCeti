/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality for Fourier type

Let $`V` be a finite-dimensional real inner product space with its Lebesgue measure, $`X` a complex
Banach space and $`1 \le p < \infty` with conjugate exponent $`q`. This file proves that $`X` and
its dual $`X^\star` have the same Fourier bounds at $`(p, q)`
({forward}`TauCeti.fourierBound_strongDual_iff`). For $`1 \le p \le 2` this says that $`X` has
Fourier type $`p` exactly when $`X^\star` has, with the same constant.

* {forward}`TauCeti.FourierBound.strongDual`: a Fourier bound for $`X` is one for $`X^\star`. For an
  integrable $`G \in L^p(V; X^\star)`, the continuous function $`\mathcal{F} G` is normed in
  $`L^q(V; X^\star)` by its pairings with the integrable simple functions $`g : V \to X`
  ({name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le`),
  without knowing beforehand that $`\mathcal{F} G \in L^q`. By the self-duality of the Fourier
  integral ({name}`MeasureTheory.Integrable.integral_bilin_fourier_eq`) and Hölder's inequality,
  $`\left|\int \mathcal{F} G(g)\right| = \left|\int G(\mathcal{F} g)\right| \le \|G\|_p \|\mathcal{F} g\|_q \le A \|G\|_p \|g\|_p`.
* {forward}`TauCeti.FourierBound.of_strongDual`: conversely, a Fourier bound for $`X^\star` is one
  for $`X^{\star\star}`, and hence for $`X`, which embeds isometrically into $`X^{\star\star}`
  ({name}`TauCeti.FourierBound.of_linearIsometry`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Proposition 2.4.16.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] {A : ℝ≥0}

/-- *Fourier bounds pass to the dual.* For conjugate exponents $`p < \infty` and {lean}`q`, a
Fourier bound for the complex Banach space {lean}`X` at $`(p, q)` is a Fourier bound for its dual
$`X^\star`. -/
theorem FourierBound.strongDual (hp : p ≠ ∞) (h : FourierBound X V p q A) :
    FourierBound (StrongDual ℂ X) V p q A := by
  refine fourierBound_of_forall_eLpNorm_fourier_le hp fun G hG _ => ?_
  -- Test the continuous function `𝓕 G` against integrable simple functions `g : V → X`.
  refine hG.continuous_fourier.aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun g hg => ?_
  have hgp : MemLp g p volume :=
    (SimpleFunc.memLp_iff_integrable hp).2 hg
  -- Move the Fourier integral from `G` to `g`.
  have hself := hG.integral_bilin_fourier_eq hg (ContinuousLinearMap.id ℂ (StrongDual ℂ X))
  simp only [ContinuousLinearMap.id_apply] at hself
  calc ‖∫ ξ, 𝓕 G ξ (g ξ)‖ₑ = ‖∫ x, G x (𝓕 (g : V → X) x)‖ₑ := by rw [hself]
    _ ≤ eLpNorm (fun x => G x (𝓕 (g : V → X) x)) 1 volume :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    -- Hölder's inequality for the pairing of `X⋆` with `X`.
    _ ≤ 1 * eLpNorm G p volume * eLpNorm (𝓕 (g : V → X)) q volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun (φ : StrongDual ℂ X) x => φ x) 1
          isBoundedBilinearMap_apply.continuous
          (ae_of_all _ fun x => by simpa using (G x).le_opNorm (𝓕 (g : V → X) x)) zero_lt_one
    _ ≤ 1 * eLpNorm G p volume * (A * eLpNorm g p volume) := by
        gcongr
        exact h.eLpNorm_fourier_le hg hgp
    _ = A * eLpNorm G p volume * eLpNorm g p volume := by ring

/-- *Fourier bounds pass from the dual.* For conjugate exponents $`p < \infty` and {lean}`q`, a
Fourier bound for the dual $`X^\star` of a complex Banach space {lean}`X` at $`(p, q)` is a Fourier
bound for {lean}`X`. -/
theorem FourierBound.of_strongDual (hp : p ≠ ∞) (h : FourierBound (StrongDual ℂ X) V p q A) :
    FourierBound X V p q A :=
  (h.strongDual hp).of_linearIsometry (NormedSpace.inclusionInDoubleDualLi ℂ) hp

/-- *Fourier type is self-dual.* For conjugate exponents $`p < \infty` and {lean}`q`, a complex
Banach space {lean}`X` and its dual $`X^\star` have the same Fourier bounds at $`(p, q)`. For
$`1 \le p \le 2` this says that {lean}`X` has Fourier type {lean}`p` exactly when $`X^\star` has,
with the same constant. -/
theorem fourierBound_strongDual_iff (hp : p ≠ ∞) :
    FourierBound (StrongDual ℂ X) V p q A ↔ FourierBound X V p q A :=
  ⟨FourierBound.of_strongDual hp, FourierBound.strongDual hp⟩

end TauCeti
