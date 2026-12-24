/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Floquet.Basic
import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import TauCeti.Analysis.SpecialFunctions.Mathieu.Floquet.Fourier
import scripts.DocRoles

set_option doc.verso true

/-!
# Ince's theorem: periodic solutions of Mathieu's equation do not coexist

Mathieu's equation is $`w'' + (a - 2q \cos 2z) w = 0`. For $`q \ne 0` and every multiplier $`\rho`,
the entire solutions with $`w (z + \pi) = \rho w z` form a space of dimension at most one. A
solution of period $`2\pi` has the multiplier $`w_I(\pi)`, so for $`q \ne 0` two solutions of period
$`\pi` or $`2\pi` are linearly dependent: this is Ince's theorem.

The hypothesis $`q \ne 0` is needed. For $`q = 0` and $`a = 1` the independent solutions $`\cos z`
and $`\sin z` both have the multiplier $`-1` and the period $`2\pi`.

## Main results

* {forward}`TauCeti.IsMathieuSolution.exists_eq_smul_of_forall_add_pi_eq_mul`: for $`q \ne 0`, a
  solution with $`w (z + \pi) = \rho w z` is unique up to a factor. For $`\rho = e^{i\pi\nu}` these
  are the Floquet solutions with characteristic exponent $`\nu`.
* {forward}`TauCeti.mathieuMonodromy_ne_smul_one`: for $`q \ne 0` the monodromy matrix is not a
  scalar matrix.
* {forward}`TauCeti.IsMathieuSolution.apply_add_pi_of_periodic`: a solution of period $`2\pi`
  satisfies $`w (z + \pi) = w_I(\pi) w z`.
* {forward}`TauCeti.ince_theorem`: for $`q \ne 0`, two solutions of period $`2\pi` are linearly
  dependent.

## Implementation notes

The Fourier coefficients of two Floquet solutions with the same exponent solve the same three-term
recurrence and tend to zero. For $`q \ne 0` their Casoratian is constant, hence zero, and they are
proportional ({name}`TauCeti.exists_eq_smul_of_add_eq_mul_of_tendsto_zero`). This treats even and
odd solutions together.

## References

* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §19.2, p. 407.
* NIST _Digital Library of Mathematical Functions_, §28.5(i), {url}`https://dlmf.nist.gov/28.5.i`.
* The Casoratian argument is adapted from B. Braams,
  [lean-DLMF](https://github.com/bjbraams/lean-DLMF), {url}`https://github.com/bjbraams/lean-DLMF`,
  file DLMF/Mathieu/SecondSolutions/Ince.lean.
-/

public section

open Complex Filter
open scoped Real Topology

namespace TauCeti

variable {a q ρ : ℂ} {v w : ℂ → ℂ}

/-- For $`q \ne 0`, the Fourier coefficients of a Floquet solution of Mathieu's equation solve a
two-sided recurrence $`c(n + 1) + c(n - 1) = \beta(n) \cdot c(n)` and tend to zero. -/
private theorem mathieuFloquetCoeff_add_eq_mul_and_tendsto (hq : q ≠ 0) {ν : ℂ}
    (hw : IsMathieuSolution a q w) (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    (∀ n : ℤ, mathieuFloquetCoeff ν w (n + 1) + mathieuFloquetCoeff ν w (n - 1) =
      (a - (ν + 2 * n) ^ 2) / q * mathieuFloquetCoeff ν w n) ∧
    Tendsto (mathieuFloquetCoeff ν w) atTop (𝓝 0) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have h := mathieuFloquetCoeff_recurrence hw hper n
    field_simp
    linear_combination -h
  · have hs : Summable fun n : ℤ ↦ ‖mathieuFloquetCoeff ν w n‖ := by
      simpa using summable_norm_mathieuFloquetCoeff_mul_exp hw.differentiable hper 0
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (hs.tendsto_cofinite_zero.mono_left atTop_le_cofinite)

/-- *Uniqueness of Floquet solutions.* For $`q \ne 0`, if $`w \ne 0` and {lean}`v` are solutions of
Mathieu's equation with the same multiplier, $`w (z + \pi) = \rho w z` and
$`v (z + \pi) = \rho v z`, then {lean}`v` is a constant multiple of {lean}`w`. With
$`\rho = e^{i\pi\nu}`, the Floquet solution with characteristic exponent $`\nu` is unique up to a
factor. -/
theorem IsMathieuSolution.exists_eq_smul_of_forall_add_pi_eq_mul (hq : q ≠ 0)
    (hw : IsMathieuSolution a q w) (hw₀ : w ≠ 0) (hwρ : ∀ z, w (z + π) = ρ * w z)
    (hv : IsMathieuSolution a q v) (hvρ : ∀ z, v (z + π) = ρ * v z) : ∃ c : ℂ, v = c • w := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact hw₀ (funext fun z ↦ by simpa using hwρ (z - π))
  obtain ⟨ν, rfl⟩ : ∃ ν : ℂ, cexp (π * I * ν) = ρ :=
    ⟨log ρ / (π * I), by rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), exp_log hρ]⟩
  obtain ⟨hwr, hwt⟩ := mathieuFloquetCoeff_add_eq_mul_and_tendsto hq hw hwρ
  obtain ⟨hvr, hvt⟩ := mathieuFloquetCoeff_add_eq_mul_and_tendsto hq hv hvρ
  have hne : mathieuFloquetCoeff ν w ≠ 0 := fun h ↦ hw₀ <| funext fun z ↦
    (hasSum_mathieuFloquetCoeff hw.differentiable hwρ z).unique (by simp [h])
  obtain ⟨c, hc⟩ := exists_eq_smul_of_add_eq_mul_of_tendsto_zero hwr hvr hwt hvt hne
  refine ⟨c, funext fun z ↦ (hasSum_mathieuFloquetCoeff hv.differentiable hvρ z).unique ?_⟩
  simpa only [hc, Pi.smul_apply, smul_eq_mul, mul_assoc] using
    (hasSum_mathieuFloquetCoeff hw.differentiable hwρ z).mul_left c

/-- For $`q \ne 0` the monodromy matrix of Mathieu's equation is not a scalar matrix: otherwise
$`w_I` and $`w_{II}` would have the same multiplier. -/
theorem mathieuMonodromy_ne_smul_one {a q : ℂ} (hq : q ≠ 0) (ρ : ℂ) :
    mathieuMonodromy a q ≠ ρ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hρ {w : ℂ → ℂ} (hw : IsMathieuSolution a q w) : ∀ z, w (z + π) = ρ * w z := by
    rw [hw.forall_add_pi_eq_mul_iff_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hI := isMathieuSolution_mathieuWI a q
  have hII := isMathieuSolution_mathieuWII a q
  obtain ⟨c, hc⟩ := hI.exists_eq_smul_of_forall_add_pi_eq_mul hq
    (fun h ↦ by simpa using congrFun h 0) (hρ hI) hII (hρ hII)
  have h₀ : c = 0 := by simpa using (congrFun hc 0).symm
  simpa [hc, h₀] using deriv_mathieuWII_zero a q

/-- A solution of Mathieu's equation of period $`2\pi` has the multiplier $`w_I(\pi)`:
$`w (z + \pi) = w_I(\pi) w z`. Unless $`w = 0`, it follows that $`w_I(\pi) = 1` or $`w_I(\pi) = -1`.
-/
theorem IsMathieuSolution.apply_add_pi_of_periodic (hw : IsMathieuSolution a q w)
    (hper : Function.Periodic w (2 * π)) (z : ℂ) : w (z + π) = mathieuWI a q π * w z := by
  have h := hw.add_pi_add_sub_pi z
  have hz : w (z - π) = w (z + π) := by
    rw [← hper (z - π)]
    congr 1
    ring
  rw [hz] at h
  linear_combination h / 2

/-- *Ince's theorem* (Whittaker–Watson §19.2; DLMF §28.5(i)): for $`q \ne 0`, two solutions of
Mathieu's equation of period $`2\pi` are linearly dependent. In particular this holds for two
solutions of period $`\pi`, and for one of period $`\pi` and one of period $`2\pi`. -/
theorem ince_theorem (hq : q ≠ 0) {w₁ w₂ : ℂ → ℂ}
    (h₁ : IsMathieuSolution a q w₁) (h₂ : IsMathieuSolution a q w₂)
    (p₁ : Function.Periodic w₁ (2 * π)) (p₂ : Function.Periodic w₂ (2 * π)) :
    ∃ c₁ c₂ : ℂ, (c₁, c₂) ≠ (0, 0) ∧ ∀ z, c₁ * w₁ z + c₂ * w₂ z = 0 := by
  by_cases hw : w₁ = 0
  · exact ⟨1, 0, by simp, fun z ↦ by simp [hw]⟩
  obtain ⟨c, rfl⟩ := h₁.exists_eq_smul_of_forall_add_pi_eq_mul hq hw
    (h₁.apply_add_pi_of_periodic p₁) h₂ (h₂.apply_add_pi_of_periodic p₂)
  exact ⟨c, -1, by simp, fun z ↦ by simp⟩

end TauCeti
