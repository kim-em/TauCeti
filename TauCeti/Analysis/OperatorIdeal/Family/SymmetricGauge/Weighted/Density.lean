/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Density
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of finite-rank operators in weighted operator ideals

Let $`\omega : \mathbb{N} \to \mathbb{R}\ge0` be an antitone weight with $`\omega 0 = 1` and
$`\sum_j \omega(j) = \infty`. The ideal of the weighted symmetric gauge
{name}`TauCeti.SymmetricGauge.weightedGauge` consists of the bounded maps $`X` with
$`\|X\|_{\omega} = \sum_j \omega(j) a_j(X) < \infty`. This file shows that its members are compact
and that the finite-rank operators are dense in it. The Lorentz ideals $`L^{p,1}` are the case
$`\omega j = (j + 1)^{1 / p - 1}`.

The divergence of $`\sum_j \omega(j)` cannot be dropped. For the weight $`(1, 0, 0, \ldots)` the
gauge is the operator norm, the ideal contains every bounded operator, and finite-rank operators are
not dense in it on an infinite-dimensional space.

* *Compactness.* The approximation numbers $`a_j(X)` decrease to some $`c \ge 0`, and
  $`c \sum_j \omega(j) \le \|X\|_{\omega} < \infty` forces $`c = 0`. A map into a Banach space whose
  approximation numbers tend to zero is compact.
* *Norm convergence upgrades to gauge convergence.* If the $`A_i` are uniformly bounded by $`C` and
  $`\|A_i X\| \to 0`, then $`a_j(A_i X) \le \min(C a_j(X), \|A_i X\|)`. The series
  $`\sum_j \omega(j) a_j(A_i X)` is therefore dominated by the summable $`\sum_j C \omega(j) a_j(X)`
  with terms tending to $`0`, and tends to $`0` by dominated convergence.
* *Density.* For compact $`X`, uniformly bounded strongly null $`A_i` give $`\|A_i X\| \to 0`, hence
  $`\|A_i X\|_{\omega} \to 0`; the same holds for $`X^\dagger`. This is the hypothesis of the
  density theorems for an arbitrary symmetric gauge in
  {module}`TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Density`, which approximate $`X` by
  the compressions $`Q_i X P_i` to spans of finite sets.

The argument adapts {module -checked}`TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density` from
the Schatten gauges to weighted gauges.

## Main results

* {forward}`TauCeti.SymmetricGauge.tendsto_singularValue_of_opGauge_weightedGauge_lt_top`,
  {forward}`TauCeti.SymmetricGauge.isCompactOperator_of_opGauge_weightedGauge_lt_top`: members of
  the ideal have approximation numbers tending to zero and are compact.
* {forward}`TauCeti.SymmetricGauge.tendsto_opGauge_weightedGauge_comp_of_tendsto`: uniformly bounded
  $`A_i` with $`\|A_i X\| \to 0` give $`\|A_i X\|_{\omega} \to 0`.
* {forward}`TauCeti.SymmetricGauge.tendsto_opGauge_weightedGauge_comp_of_tendsto_apply`: the same
  for uniformly bounded $`A_i` converging strongly to $`0`.
* {forward}`TauCeti.SymmetricGauge.exists_rank_le_opGauge_weightedGauge_sub_lt`,
  {forward}`TauCeti.SymmetricGauge.dense_setOf_rank_le_weightedGauge`: finite-rank operators are
  dense in the ideal.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, AMS (1969), Chapter III.
* B. Simon, _Trace Ideals and Their Applications_, second edition, AMS, 2005, Chapter 2.
-/

public section

open Filter ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal Topology

universe u v w

namespace TauCeti.SymmetricGauge

variable {ω : ℕ → ℝ≥0} {ι : Type*} {l : Filter ι}

section General

variable {𝕜 E F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- If $`\sum_j \omega(j) = \infty`, the approximation numbers of a member of the weighted ideal
tend to zero: $`\sum_j \omega(j) a_j(T) < \infty` implies $`a_j(T) \to 0`. -/
theorem tendsto_singularValue_of_opGauge_weightedGauge_lt_top (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {T : E →L[𝕜] F} (hT : (weightedGauge ω hω hω0).opGauge T < ∞) :
    Tendsto T.singularValue atTop (𝓝 0) := by
  -- The antitone sequence `aⱼ(T)` tends to its infimum `c`, and `c ∑ⱼ ω j ≤ ∑ⱼ ω j aⱼ(T) < ∞`.
  have hc := tendsto_atTop_ciInf T.antitone_singularValue (OrderBot.bddBelow _)
  suffices h : ⨅ j, T.singularValue j = 0 by rwa [h] at hc
  by_contra hc0
  have htop : ∑' j, (ω j : ℝ≥0∞) = ∞ :=
    not_not.1 (mt ENNReal.tsum_coe_ne_top_iff_summable.1 hωs)
  have hle : ∑' j, (ω j : ℝ≥0∞) * ((⨅ j, T.singularValue j : ℝ≥0) : ℝ≥0∞) ≤
      (weightedGauge ω hω hω0).opGauge T := by
    rw [opGauge_weightedGauge]
    exact tsum_le_tsum fun j ↦ by gcongr; exact ciInf_le (OrderBot.bddBelow _) j
  rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (by exact_mod_cast hc0)] at hle
  exact lt_irrefl _ (hle.trans_lt hT)

/-- *Norm convergence upgrades to gauge convergence.* If $`\|X\|_{\omega} < \infty` and the
operators $`A_i` are uniformly bounded with $`\|A_i X\| \to 0`, then $`\|A_i X\|_{\omega} \to 0`. -/
theorem tendsto_opGauge_weightedGauge_comp_of_tendsto (hω : Antitone ω) (hω0 : ω 0 = 1)
    {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞) {A : ι → F →L[𝕜] F'}
    {C : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C) (hlim : Tendsto (fun i ↦ A i ∘L X) l (𝓝 0)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge (A i ∘L X)) l (𝓝 0) := by
  rw [opGauge_weightedGauge] at hX
  simp_rw [← ENNReal.coe_mul] at hX
  have hsum : Summable fun j ↦ C * (ω j * X.singularValue j) :=
    (ENNReal.tsum_coe_ne_top_iff_summable.1 hX.ne).mul_left C
  -- `ω j aⱼ(A_i X) ≤ C ω j aⱼ(X)`, a summable bound independent of `i`
  have hba (i : ι) (j : ℕ) : ω j * (A i ∘L X).singularValue j ≤ C * (ω j * X.singularValue j) :=
    calc ω j * (A i ∘L X).singularValue j ≤ ω j * (‖A i‖₊ * X.singularValue j) := by
          gcongr; exact (A i).singularValue_comp_le_left X j
      _ ≤ C * (ω j * X.singularValue j) := by
          rw [mul_left_comm]; gcongr; exact hA i
  -- dominated convergence for the real series, termwise `ω j aⱼ(A_i X) ≤ ω j ‖A_i X‖ → 0`
  have hreal : Tendsto (fun i ↦ ∑' j, ((ω j * (A i ∘L X).singularValue j : ℝ≥0) : ℝ)) l
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (NNReal.summable_coe.2 hsum) (fun j ↦ ?_)
      (.of_forall fun i j ↦ ?_)
    · have h := ((tendsto_norm_zero.comp hlim).const_mul (ω j : ℝ))
      rw [mul_zero] at h
      refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ ?_) h
      push_cast
      gcongr
      exact_mod_cast (A i ∘L X).singularValue_le_nnnorm j
    · rw [Real.norm_of_nonneg (by positivity)]
      exact_mod_cast hba i j
  rw [tsum_zero] at hreal
  have hnn : Tendsto (fun i ↦ ∑' j, ω j * (A i ∘L X).singularValue j) l (𝓝 0) :=
    NNReal.tendsto_coe.1 (by simpa only [NNReal.coe_tsum, NNReal.coe_zero] using hreal)
  refine (ENNReal.tendsto_coe.2 hnn).congr fun i ↦ ?_
  rw [opGauge_weightedGauge, ENNReal.coe_tsum (NNReal.summable_of_le (hba i) hsum)]
  simp only [ENNReal.coe_mul]

variable [LocallyCompactSpace 𝕜] {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
  [CompleteSpace F₀]

/-- *Members of a non-summable weighted ideal are compact.* If $`\sum_j \omega(j) = \infty`, every
bounded map into a Banach space with $`\sum_j \omega(j) a_j(T) < \infty` is a compact operator. -/
theorem isCompactOperator_of_opGauge_weightedGauge_lt_top (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {T : E →L[𝕜] F₀} (hT : (weightedGauge ω hω hω0).opGauge T < ∞) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto_singularValue
    (tendsto_singularValue_of_opGauge_weightedGauge_lt_top hω hω0 hωs hT)

end General

section Normed

variable {𝕜 E F F' : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- If $`\sum_j \omega(j) = \infty`, $`\|X\|_{\omega} < \infty` and the operators $`A_i` are
uniformly bounded and converge strongly to $`0`, then $`\|A_i X\|_{\omega} \to 0`. -/
theorem tendsto_opGauge_weightedGauge_comp_of_tendsto_apply (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞)
    {A : ι → F →L[𝕜] F'} {C : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C)
    (hlim : ∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge (A i ∘L X)) l (𝓝 0) :=
  tendsto_opGauge_weightedGauge_comp_of_tendsto hω hω0 hX hA <|
    tendsto_comp_zero_of_isCompactOperator (C := C) (fun i ↦ hA i) hlim X
      (isCompactOperator_of_opGauge_weightedGauge_lt_top hω hω0 hωs hX)

end Normed

section InnerProductSpace

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- *Finite-rank approximation in a weighted ideal.* If $`\sum_j \omega(j) = \infty`, every operator
with $`\|X\|_{\omega} < \infty` is approximated in $`\|\cdot\|_{\omega}` by finite-rank operators.
-/
theorem exists_rank_le_opGauge_weightedGauge_sub_lt (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : E →L[𝕜] F) (k : ℕ), Y.rank ≤ k ∧ (weightedGauge ω hω hω0).opGauge (X - Y) < ε :=
  (weightedGauge ω hω hω0).exists_rank_le_opGauge_sub_lt
    (tendsto_opGauge_weightedGauge_comp_of_tendsto_apply hω hω0 hωs hX)
    (tendsto_opGauge_weightedGauge_comp_of_tendsto_apply hω hω0 hωs
      ((opGauge_adjoint _ X).trans_lt hX)) hε

variable (E F) in
/-- *Finite-rank operators are dense in a weighted ideal.* If $`\sum_j \omega(j) = \infty`, the
finite-rank operators are dense in the normed carrier of the ideal of the weighted gauge of
{lean}`ω`. -/
theorem dense_setOf_rank_le_weightedGauge (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) :
    Dense {Y : (((weightedGauge ω hω hω0).operatorIdealFamily.{u, v, w} 𝕜).operatorGauge
      E F).Carrier | ∃ k : ℕ, Y.toContinuousLinearMap.rank ≤ k} :=
  (weightedGauge ω hω hω0).dense_setOf_rank_le_operatorIdealFamily E F
    (fun _ hX _ _ _ _ ↦ tendsto_opGauge_weightedGauge_comp_of_tendsto_apply hω hω0 hωs hX)
    (fun _ hX _ _ _ _ ↦ tendsto_opGauge_weightedGauge_comp_of_tendsto_apply hω hω0 hωs hX)

end InnerProductSpace

end TauCeti.SymmetricGauge
