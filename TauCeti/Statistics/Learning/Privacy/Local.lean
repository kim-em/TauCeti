/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Probability.Kernel.Integral
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Contraction of the relative entropy under local privacy

An $`\varepsilon`-locally private Markov kernel $`Q` contracts the relative entropy: the release
laws $`Q \circ_m P_1` and $`Q \circ_m P_2` of two input laws satisfy
$`\operatorname{klDiv}(Q \circ_m P_1, Q \circ_m P_2) \le (e^{\varepsilon} - 1)^2 (\operatorname{tvDist}(P_1, P_2) / 2)^2`,
where $`\operatorname{tvDist}(P_1, P_2) / 2 = \sup_B |P_1(B) - P_2(B)|`. However informative the
inputs are, one private release carries relative entropy of order $`\varepsilon^2` only.

The proof is eventwise. For a measurable $`A` the release probabilities $`q(x) = Q(x)(A)` lie in
$`[m, e^{\varepsilon} m]` with $`m = \inf q`, so their integrals against $`P_1` and $`P_2` differ by
at most $`(e^{\varepsilon} - 1)(m, \operatorname{tvDist}(P_1, P_2) / 2)`, and
$`m \le (Q \circ_m P_2)(A)`. Hence the density of $`Q \circ_m P_1` with respect to $`Q \circ_m P_2`
lies within $`\delta = (e^{\varepsilon} - 1)(\operatorname{tvDist}(P_1, P_2) / 2)` of $`1`, and the
relative entropy is at most $`\delta^2`.

## Main results

* {forward}`ProbabilityTheory.Kernel.abs_measureReal_comp_sub_le_of_isLocallyPrivate`: the eventwise
  bound
  $`|(Q \circ_m P_1)(A) - (Q \circ_m P_2)(A)| \le (e^{\varepsilon} - 1) (\operatorname{tvDist}(P_1, P_2) / 2) (Q \circ_m P_2)(A)`.
* {forward}`ProbabilityTheory.Kernel.klDiv_comp_le_of_isLocallyPrivate`: the one-sided contraction.
* {forward}`ProbabilityTheory.Kernel.klDiv_add_klDiv_le_of_isLocallyPrivate`: the symmetrized
  relative entropy is at most $`2 (e^{\varepsilon} - 1)^2 (\operatorname{tvDist}(P_1, P_2) / 2)^2`,
  strengthening the constant $`4` of Duchi, Jordan and Wainwright.

## References

* J. C. Duchi, M. I. Jordan and M. J. Wainwright, _Local privacy and statistical minimax rates_,
  FOCS 2013, Theorem 1.

The proofs are adapted from B. Braams, [lean-CKSD](https://github.com/bjbraams/lean-CKSD)
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Learning/Privacy/Basic.lean.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti

namespace ProbabilityTheory.Kernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ε : ℝ}

/-- For an {lean}`ε`-locally private Markov kernel {lean}`Q`, the release laws {lean}`Q ∘ₘ P₁` and
{lean}`Q ∘ₘ P₂` differ on each event {lean}`A` by at most
$`(e^{\varepsilon} - 1)(\operatorname{tvDist}(P_1, P_2) / 2)` times the probability of {lean}`A`
under {lean}`Q ∘ₘ P₂`. -/
theorem abs_measureReal_comp_sub_le_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {A : Set Y} (hA : MeasurableSet A) :
    |(Q ∘ₘ P₁).real A - (Q ∘ₘ P₂).real A| ≤
      (Real.exp ε - 1) * (tvDist P₁ P₂ / 2) * (Q ∘ₘ P₂).real A := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P₁
  have he1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.2 <|
    Real.one_le_exp_iff.2 (hQ.nonneg (x := Classical.arbitrary X) (B := univ) (by simp))
  set q : X → ℝ := fun x ↦ (Q x).real A
  have hqm : Measurable q := (Q.measurable_coe hA).ennreal_toReal
  -- the infimum `m` of the release probabilities of `A`, which all lie in `[m, e^ε m]`
  set m : ℝ := ⨅ x, q x
  have hbdd : BddBelow (range q) := ⟨0, by rintro _ ⟨x, rfl⟩; exact measureReal_nonneg⟩
  have hmq (x : X) : m ≤ q x := ciInf_le hbdd x
  have hqm' (x : X) : q x ≤ Real.exp ε * m := by
    have : q x / Real.exp ε ≤ m := le_ciInf fun x' ↦ by
      rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact hQ.measureReal_le x x' hA
    rwa [div_le_iff₀ (Real.exp_pos _), mul_comm] at this
  have hreal (P : Measure X) [IsProbabilityMeasure P] : (Q ∘ₘ P).real A = ∫ x, q x ∂P :=
    Measure.bind_apply_real Q.aemeasurable hA (ae_of_all _ fun x ↦ by finiteness)
  have hint (P : Measure X) [IsProbabilityMeasure P] : Integrable q P :=
    IsMarkovKernel.integrable P Q hA
  have hψ := abs_integral_sub_integral_le_mul_tvDist_div_two (μ := P₁) (ν := P₂)
    (a := m) (b := Real.exp ε * m) (by simp) hqm.aestronglyMeasurable
    hqm.aestronglyMeasurable (ae_of_all _ fun x ↦ ⟨hmq x, hqm' x⟩)
    (ae_of_all _ fun x ↦ ⟨hmq x, hqm' x⟩)
  have hmP : m ≤ ∫ x, q x ∂P₂ := by
    simpa using integral_mono (integrable_const m) (hint P₂) hmq
  rw [hreal, hreal]
  calc |∫ x, q x ∂P₁ - ∫ x, q x ∂P₂| ≤
      (Real.exp ε * m - m) * (tvDist P₁ P₂ / 2) := hψ
    _ = (Real.exp ε - 1) * (tvDist P₁ P₂ / 2) * m := by ring
    _ ≤ (Real.exp ε - 1) * (tvDist P₁ P₂ / 2) * ∫ x, q x ∂P₂ := by
      gcongr
      exact mul_nonneg he1 (div_nonneg tvDist_nonneg zero_le_two)

/-- *Contraction of the relative entropy under local privacy.* For an {lean}`ε`-locally private
Markov kernel {lean}`Q`, the relative entropy of the release laws is at most
$`(e^{\varepsilon} - 1)^2 (\operatorname{tvDist}(P_1, P_2) / 2)^2`. -/
theorem klDiv_comp_le_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (Q ∘ₘ P₁) (Q ∘ₘ P₂) ≤
      ENNReal.ofReal ((Real.exp ε - 1) ^ 2 * (tvDist P₁ P₂ / 2) ^ 2) := by
  rw [← mul_pow]
  simpa using Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le _ _
    (fun A hA ↦ abs_measureReal_comp_sub_le_of_isLocallyPrivate Q hQ P₁ P₂ hA)

/-- *Contraction under local privacy*, with the constant $`2`: for an {lean}`ε`-locally private
Markov kernel {lean}`Q`, the symmetrized relative entropy of the release laws is at most
$`2 (e^{\varepsilon} - 1)^2 (\operatorname{tvDist}(P_1, P_2) / 2)^2`, strengthening the constant
$`4` of Duchi, Jordan and Wainwright.
-/
theorem klDiv_add_klDiv_le_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (Q ∘ₘ P₁) (Q ∘ₘ P₂) + klDiv (Q ∘ₘ P₂) (Q ∘ₘ P₁) ≤
      ENNReal.ofReal (2 * (Real.exp ε - 1) ^ 2 * (tvDist P₁ P₂ / 2) ^ 2) := by
  have h1 := klDiv_comp_le_of_isLocallyPrivate Q hQ P₁ P₂
  have h2 := klDiv_comp_le_of_isLocallyPrivate Q hQ P₂ P₁
  rw [tvDist_comm P₂ P₁] at h2
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ProbabilityTheory.Kernel
