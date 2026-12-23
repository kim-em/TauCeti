/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero-temperature limits of Boltzmann weights

Let $`a` be a self-adjoint element with finite spectrum of an algebra with a real continuous
functional calculus, for instance a Hermitian matrix, and let
$`\lambda_0 = \inf \operatorname{spectrum}_{\mathbb{R}}(a)` be its least spectral value. The
spectral projection of $`a` at $`\lambda_0` is
$`P_0 = \operatorname{cfc}(\mathbf{1}_{\{\lambda_0\}}, a)`, a star projection by
{name (scope := "TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection")}`TauCeti.isStarProjection_cfc_indicator`.

As the inverse temperature $`\beta` tends to $`+\infty`, the rescaled Boltzmann weights converge to
$`P_0`: $`\exp(\beta \lambda_0) \exp(-\beta a) \to P_0`. Indeed
$`\exp(\beta \lambda_0) \exp(-\beta a)` is the functional calculus of
$`t \mapsto \exp(-\beta (t - \lambda_0))`, which tends to $`1` at $`t = \lambda_0` and to $`0` at
every larger point of the spectrum, and on a finite spectrum pointwise convergence passes to the
functional calculus.

Consequently, for a continuous real-linear functional $`\varphi` with $`\varphi P_0 \ne 0`, the
normalised functionals $`x \mapsto \varphi(\exp(-\beta a) x) / \varphi(\exp(-\beta a))` converge
pointwise to $`x \mapsto \varphi(P_0 x) / \varphi(P_0)`. The instance of this for the trace of a
Hermitian matrix, the zero-temperature limit of the Gibbs state of a matrix Hamiltonian, is
{name (scope := "TauCeti.Analysis.Matrix.Exponential.ZeroTemperature")}`Matrix.IsHermitian.tendsto_trace_exp_neg_smul_mul_div`
in {module -checked}`TauCeti.Analysis.Matrix.Exponential.ZeroTemperature`.

## Main results

* {forward}`TauCeti.tendsto_cfc_exp_neg_mul_sub_sInf`:
  $`\operatorname{cfc}(t \mapsto \exp(-\beta (t - \lambda_0)), a) \to P_0`;
* {forward}`TauCeti.tendsto_exp_mul_sInf_smul_exp_neg_smul`:
  $`\exp(\beta \lambda_0) \cdot \exp(-(\beta \cdot a)) \to P_0` in a normed algebra;
* {forward}`TauCeti.tendsto_apply_exp_neg_smul_mul_div`:
  $`\varphi (\exp (-(\beta \cdot a)) x) / \varphi (\exp (-(\beta \cdot a)))` tends to
  $`\varphi(P_0 x) / \varphi(P_0)`.

## References

Bratteli--Robinson, _Operator Algebras and Quantum Statistical Mechanics 2_, second edition,
Section 5.3.1, for the Gibbs states of a finite quantum system and their zero-temperature
limits.
-/

public section

open Filter Topology NormedSpace

namespace TauCeti

section CFC

variable {A : Type*} [Ring A] [StarRing A] [TopologicalSpace A] [Algebra ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a : A}

/-- On a finite spectrum, the functional calculi of the shifted Boltzmann weights
$`t \mapsto \exp(-\beta (t - \lambda_0))`, with $`\lambda_0` the least spectral value, converge as
$`\beta \to +\infty` to the spectral projection at $`\lambda_0`. -/
theorem tendsto_cfc_exp_neg_mul_sub_sInf (hfin : (spectrum ℝ a).Finite) :
    Tendsto (fun β : ℝ ↦ cfc (fun t ↦ Real.exp (-(β * (t - sInf (spectrum ℝ a))))) a) atTop
      (𝓝 (cfc (Set.indicator {sInf (spectrum ℝ a)} 1) a)) := by
  refine tendsto_cfc_fun_of_finite_spectrum hfin fun t ht ↦ ?_
  rcases (csInf_le hfin.bddBelow ht).eq_or_lt with h | h
  · simp [← h]
  · rw [Set.indicator_of_notMem (by simpa using h.ne')]
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact tendsto_id.atTop_mul_const (sub_pos.mpr h)

end CFC

section Normed

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a : A}

/-- The exponential $`\exp (-(\beta \cdot a))` of a self-adjoint element, rescaled by
$`\exp(\beta \lambda_0)` with $`\lambda_0` the least spectral value, converges as
$`\beta \to +\infty` to the spectral projection at $`\lambda_0` when the spectrum is finite. -/
theorem tendsto_exp_mul_sInf_smul_exp_neg_smul (ha : IsSelfAdjoint a)
    (hfin : (spectrum ℝ a).Finite) :
    Tendsto (fun β : ℝ ↦ Real.exp (β * sInf (spectrum ℝ a)) • exp (-(β • a))) atTop
      (𝓝 (cfc (Set.indicator {sInf (spectrum ℝ a)} 1) a)) := by
  refine (tendsto_cfc_exp_neg_mul_sub_sInf hfin).congr fun β ↦ ?_
  have hβa : IsSelfAdjoint (-(β • a)) := ((IsSelfAdjoint.all β).smul ha).neg
  rw [← CFC.real_exp_eq_normedSpace_exp hβa, ← cfc_comp_neg .., ← cfc_comp_smul ..,
    ← cfc_const_mul ..]
  refine cfc_congr fun t _ ↦ ?_
  rw [← Real.exp_add, smul_eq_mul]
  congr 1
  ring

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- *Zero-temperature limit.* Let {lean}`a` be self-adjoint with finite spectrum and spectral
projection $`P_0` at its least spectral value. For a continuous real-linear functional {lean}`φ`
with $`\varphi P_0 \ne 0`, the normalised functionals
$`x \mapsto \varphi (\exp (-(\beta \cdot a)) x) / \varphi (\exp (-(\beta \cdot a)))` converge as
$`\beta \to +\infty` to $`x \mapsto \varphi(P_0 x) / \varphi(P_0)`. -/
theorem tendsto_apply_exp_neg_smul_mul_div (ha : IsSelfAdjoint a) (hfin : (spectrum ℝ a).Finite)
    (φ : A →L[ℝ] 𝕜) (hφ : φ (cfc (Set.indicator {sInf (spectrum ℝ a)} 1) a) ≠ 0) (x : A) :
    Tendsto (fun β : ℝ ↦ φ (exp (-(β • a)) * x) / φ (exp (-(β • a)))) atTop
      (𝓝 (φ (cfc (Set.indicator {sInf (spectrum ℝ a)} 1) a * x) /
        φ (cfc (Set.indicator {sInf (spectrum ℝ a)} 1) a))) := by
  have h := tendsto_exp_mul_sInf_smul_exp_neg_smul ha hfin
  refine ((φ.continuous.tendsto _ |>.comp (h.mul_const x)).div
    (φ.continuous.tendsto _ |>.comp h) hφ).congr fun β ↦ ?_
  -- the positive scalar `exp (β λ₀)` cancels between numerator and denominator
  have hc : algebraMap ℝ 𝕜 (Real.exp (β * sInf (spectrum ℝ a))) ≠ 0 := by
    simp [(Real.exp_pos _).ne']
  simp only [Pi.div_apply, Function.comp_apply, smul_mul_assoc, map_smul]
  rw [Algebra.smul_def (A := 𝕜), Algebra.smul_def (A := 𝕜), mul_div_mul_left _ _ hc]

end Normed

end TauCeti
