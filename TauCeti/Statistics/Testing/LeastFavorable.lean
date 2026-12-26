/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Statistics.Experiments.Tests
import TauCeti.MeasureTheory.Integral.Bind
import scripts.DocRoles

set_option doc.verso true

/-!
# Least favorable mixtures

Let $`P`, a {name}`ProbabilityTheory.Kernel` from $`\Theta` to $`X`, be a statistical model, $`H_0`
a set of null parameters and $`\Lambda` a probability prior carried by $`H_0`, that is
$`\Lambda H_0^c = 0`. A test $`\psi` of level $`\alpha` on $`H_0` has level $`\alpha` also under the
mixture $`P \circ_m \Lambda`. When $`\psi` is integrable under the mixture, its power under the
mixture is the $`\Lambda`-average of its powers; the nonintegrable case is handled separately below.
Hence a test that is most powerful at level $`\alpha` for the simple null $`P \circ_m \Lambda`
against an alternative $`Q` is at least as powerful against $`Q` as every test of level $`\alpha` on
the composite null $`H_0` (Pfanzagl, Prop. 4.4.2). If moreover the test has level $`\alpha` on
$`H_0` and size $`\alpha` under the mixture, its power equals $`\alpha` for $`\Lambda`-almost every
parameter: a least favorable prior is concentrated where the power function attains the level. Such
a test is also a competitor in the problem of every other prior $`\Lambda'` carried by $`H_0`, so a
most powerful test for $`P \circ_m \Lambda'` has at least its power against $`Q`.

No finiteness of the kernel is assumed: an observable that is not integrable under the mixture
has the junk integral $`0`, and the level $`\alpha` is then nonnegative because a probability prior
carried by $`H_0` forces $`H_0` to be nonempty.

## Main results

* {forward}`TauCeti.HasTestLevel.integral_comp_le`: a test of level $`\alpha` on $`H_0` has level
  $`\alpha` under the mixture $`P \circ_m \Lambda` of every probability prior $`\Lambda` carried by
  $`H_0`.
* {forward}`TauCeti.most_powerful_of_mixture_null`: a most powerful level-$`\alpha` test for the
  mixture null is at least as powerful against $`Q` as every test of level $`\alpha` on $`H_0`.
* {forward}`TauCeti.HasTestLevel.ae_testPower_eq`: a test of level $`\alpha` on $`H_0` with size
  $`\alpha` under the mixture has power $`\alpha` for $`\Lambda`-almost every parameter.
* {forward}`TauCeti.ae_testPower_eq_and_power_le_of_mixture_size`: this concentration, together with
  the comparison with the most powerful tests of the other priors carried by $`H_0`.

## References

* J. Pfanzagl, _Parametric Statistical Theory_, de Gruyter, 1994, Lemma 4.3.12, p. 135, and
  Proposition 4.4.2, p. 136.

The sufficiency part is adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Inference/Testing.lean
({forward (full := TauCeti.most_powerful_of_mixture_null)}`most_powerful_of_mixture_null`), where
the level is required at every parameter.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] {P : Kernel Θ X} {H₀ : Set Θ}
  {Λ : Measure Θ} {α : ℝ} {φ : X → ℝ}

/-- The power of a test of level {lean}`α` on {lean}`H₀` lies in $`[0, \alpha]` for almost every
parameter of a prior carried by {lean}`H₀`. -/
private theorem HasTestLevel.ae_mem_Icc (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ)
    (hΛ : Λ H₀ᶜ = 0) : ∀ᵐ θ ∂Λ, ∫ x, φ x ∂P θ ∈ Icc 0 α := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hΛ] with θ hθ
  exact ⟨integral_nonneg hφ.isStatisticalTest.nonneg,
    (testPower_def _ φ θ).symm.trans_le (hφ.testPower_le (not_notMem.1 hθ))⟩

/-- *A level on the null set is a level under the mixture*: a test of level {lean}`α` on {lean}`H₀`
has level {lean}`α` under the mixture {lean}`P ∘ₘ Λ` of a probability prior {lean}`Λ` carried by
{lean}`H₀`. -/
theorem HasTestLevel.integral_comp_le (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ)
    [IsProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) : ∫ x, φ x ∂(P ∘ₘ Λ) ≤ α := by
  have h := hφ.ae_mem_Icc hΛ
  by_cases hint : Integrable φ (P ∘ₘ Λ)
  · rw [Measure.integral_bind P.aemeasurable hint]
    calc ∫ θ, ∫ x, φ x ∂P θ ∂Λ ≤ ∫ _, α ∂Λ :=
          integral_mono_of_nonneg (h.mono fun _ h ↦ h.1) (integrable_const α)
            (h.mono fun _ h ↦ h.2)
      _ = α := by simp
  · -- the junk value `0`; the level is nonnegative since `Λ`-almost every parameter is null
    obtain ⟨θ, hθ⟩ := h.exists
    rw [integral_undef hint]
    exact hθ.1.trans hθ.2

/-- *Least favorable mixtures, sufficiency* (Pfanzagl, Prop. 4.4.2): let {lean}`Λ` be a probability
prior carried by the null set {lean}`H₀`. A test {lean}`φ` that is most powerful at level {lean}`α`
for the simple null {lean}`P ∘ₘ Λ` against {lean}`Q` is at least as powerful against {lean}`Q` as
every test of level {lean}`α` on the composite null {lean}`H₀`. -/
theorem most_powerful_of_mixture_null (P : Kernel Θ X) (H₀ : Set Θ) (Λ : Measure Θ)
    [IsProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) (Q : Measure X) (α : ℝ) (φ : X → ℝ)
    (hmp : ∀ ψ, IsStatisticalTest ψ → ∫ x, ψ x ∂(P ∘ₘ Λ) ≤ α → ∫ x, ψ x ∂Q ≤ ∫ x, φ x ∂Q) :
    ∀ ψ, HasTestLevel (fun θ ↦ P θ) H₀ α ψ → ∫ x, ψ x ∂Q ≤ ∫ x, φ x ∂Q :=
  fun ψ hψ ↦ hmp ψ hψ.isStatisticalTest (hψ.integral_comp_le hΛ)

/-- *Least favorable priors concentrate where the power attains the level* (Pfanzagl, Prop. 4.4.2):
if a test {lean}`φ` has level {lean}`α` on the null set {lean}`H₀` and size {lean}`α` under the
mixture {lean}`P ∘ₘ Λ` of a prior {lean}`Λ` carried by {lean}`H₀`, then its power is {lean}`α` for
{lean}`Λ`-almost every parameter. The prior may also be the zero measure, where the statement is
empty. -/
theorem HasTestLevel.ae_testPower_eq (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ)
    [IsZeroOrProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) (hsize : ∫ x, φ x ∂(P ∘ₘ Λ) = α) :
    ∀ᵐ θ ∂Λ, testPower (fun θ ↦ P θ) φ θ = α := by
  rcases eq_zero_or_isProbabilityMeasure Λ with rfl | _
  · simp
  have h := hφ.ae_mem_Icc hΛ
  simp only [testPower_def]
  by_cases hint : Integrable φ (P ∘ₘ Λ)
  · rw [Measure.integral_bind P.aemeasurable hint] at hsize
    exact (integral_eq_iff_of_ae_le (Measure.integrable_integral_bind P.aemeasurable hint)
      (integrable_const α) (h.mono fun _ h ↦ h.2)).1 (by simpa using hsize)
  · -- a junk integral `0` forces `α = 0`, and the power is squeezed between `0` and `α`
    have hα : α = 0 := by rw [← hsize, integral_undef hint]
    filter_upwards [h] with θ hθ
    exact le_antisymm hθ.2 (hα ▸ hθ.1)

/-- *Least favorable mixtures, concentration* (Pfanzagl, Prop. 4.4.2): if a test {lean}`φ` has level
{lean}`α` on the null set {lean}`H₀` and size {lean}`α` under the mixture {lean}`P ∘ₘ Λ` of a prior
{lean}`Λ` carried by {lean}`H₀`, then its power is {lean}`α` for {lean}`Λ`-almost every parameter,
and for every probability prior $`\Lambda'` carried by {lean}`H₀`, any function $`\varphi'`
dominating all level-{lean}`α` tests for {forward_lean}`P ∘ₘ Λ'` against {lean}`Q` is at least as
powerful against {lean}`Q` as {lean}`φ`. When {lean}`φ` is also most powerful for {lean}`P ∘ₘ Λ`,
the second part says that {lean}`Λ` is least favorable. -/
theorem ae_testPower_eq_and_power_le_of_mixture_size (P : Kernel Θ X) (H₀ : Set Θ) (Λ : Measure Θ)
    [IsZeroOrProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) (Q : Measure X) (α : ℝ) (φ : X → ℝ)
    (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ) (hsize : ∫ x, φ x ∂(P ∘ₘ Λ) = α) :
    (∀ᵐ θ ∂Λ, testPower (fun θ ↦ P θ) φ θ = α) ∧
      ∀ Λ' : ProbabilityMeasure Θ, (Λ' : Measure Θ) H₀ᶜ = 0 → ∀ φ' : X → ℝ,
        (∀ ψ, IsStatisticalTest ψ → ∫ x, ψ x ∂(P ∘ₘ (Λ' : Measure Θ)) ≤ α →
          ∫ x, ψ x ∂Q ≤ ∫ x, φ' x ∂Q) →
        ∫ x, φ x ∂Q ≤ ∫ x, φ' x ∂Q :=
  ⟨hφ.ae_testPower_eq hΛ hsize, fun Λ' hΛ' φ' hmp' ↦
    most_powerful_of_mixture_null P H₀ (Λ' : Measure Θ) hΛ' Q α φ' hmp' φ hφ⟩

end TauCeti
