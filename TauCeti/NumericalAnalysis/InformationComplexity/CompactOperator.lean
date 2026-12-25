/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.NumericalAnalysis.InformationComplexity.MinimalError
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment
import scripts.DocRoles

set_option doc.verso true

/-!
# Optimal algorithms for compact operators

Let $`S : H \to K` be a compact operator from a real inner product space to a seminormed space, $`F`
the closed unit ball of $`H`, and allow all continuous linear functionals as information. The
minimal error $`e(n)` is the approximation number $`a_n(S)` for every bounded $`S`
({name}`ContinuousLinearMap.minimalError_closedBall_eq_singularValue`). For compact $`S` it is
attained by a linear algorithm
({forward}`ContinuousLinearMap.exists_linear_algorithmError_eq_singularValue`), and the complexity
is the least $`n` with $`a_n(S) \le \varepsilon`, or {lean}`(⊤ : ℕ∞)` if no such $`n` exists
({forward}`ContinuousLinearMap.informationComplexity_closedBall_eq`), with the zero-based
approximation numbers of {name}`ContinuousLinearMap.singularValue`.

A compact $`S` has a bounded linear approximation $`R` of rank at most $`n` with
$`\|S - R\| = a_n(S)` ({name}`IsCompactOperator.exists_rank_le_nnnorm_sub_eq_singularValue`), and an
operator of rank at most $`n` gives an algorithm with $`n` functionals and a continuous linear
decoder whose error is at most $`\|S - R\|`
({name}`ContinuousLinearMap.exists_algorithmError_closedBall_le_nnnorm_sub`). Its error is also at
least $`e(n) = a_n(S)`, so it equals $`a_n(S)`.

## Main results

* {forward}`ContinuousLinearMap.exists_linear_algorithmError_eq_singularValue`: a linear algorithm
  with $`n` functionals attains the error $`a_n(S)` on the unit ball.
* {forward}`ContinuousLinearMap.informationComplexity_closedBall_eq`: the least $`n` with
  $`a_n(S) \le \varepsilon`, or {lean}`(⊤ : ℕ∞)` if there is none.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008,
  Corollary 4.12, p. 119, and p. 157.
-/

public section

noncomputable section

open Metric TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SeminormedAddCommGroup K] [NormedSpace ℝ K]

/-- *Optimal linear algorithm.* For a compact operator {lean}`S` from a real inner product space
to a seminormed space, some algorithm with {lean}`n` continuous linear functionals and a
continuous linear decoder has worst-case error $`a_n(S)` on the unit ball, the minimal error. -/
theorem exists_linear_algorithmError_eq_singularValue (S : H →L[ℝ] K)
    (hS : IsCompactOperator S) (n : ℕ) :
    ∃ (L : Fin n → StrongDual ℝ H) (Φ : (Fin n → ℝ) →L[ℝ] K),
      algorithmError S (closedBall 0 1) L Φ = S.singularValue n := by
  obtain ⟨R, hR, hRS⟩ := hS.exists_rank_le_nnnorm_sub_eq_singularValue n
  obtain ⟨L, Φ, h⟩ := S.exists_algorithmError_closedBall_le_nnnorm_sub hR
  refine ⟨L, Φ, (hRS ▸ h).antisymm ?_⟩
  rw [← minimalError_closedBall_eq_singularValue]
  exact minimalError_le_algorithmError (fun _ ↦ Set.mem_univ _) Φ

/-- *Information complexity of a compact operator.* For a compact operator {lean}`S` from an inner
product space to a seminormed space, on the unit ball and with all continuous linear functionals,
$`n(\varepsilon)` is the least $`n` with $`a_n(S) \le \varepsilon`, and {lean}`(⊤ : ℕ∞)` if there is
none. -/
theorem informationComplexity_closedBall_eq (S : H →L[ℝ] K) (hS : IsCompactOperator S)
    (ε : ℝ≥0∞) :
    informationComplexity S (closedBall 0 1) Set.univ ε =
      ⨅ (n : ℕ) (_ : (S.singularValue n : ℝ≥0∞) ≤ ε), (n : ℕ∞) := by
  rw [informationComplexity_def]
  refine iInf_congr fun n ↦ iInf_congr_Prop ⟨fun ⟨L, _, φ, h⟩ ↦ ?_, fun h ↦ ?_⟩ fun _ ↦ rfl
  · rw [← minimalError_closedBall_eq_singularValue]
    exact (minimalError_le_algorithmError (fun _ ↦ Set.mem_univ _) φ).trans h
  · obtain ⟨L, Φ, hΦ⟩ := S.exists_linear_algorithmError_eq_singularValue hS n
    exact ⟨L, fun _ ↦ Set.mem_univ _, Φ, hΦ.trans_le h⟩

end ContinuousLinearMap
