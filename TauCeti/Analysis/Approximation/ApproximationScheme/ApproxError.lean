/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Approximation.ApproximationScheme.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The error of best approximation

For an approximation scheme $`A` for a quasi-norm $`N` on $`X`, the _error of best approximation_ of
$`f : X` by the approximants of level $`n` is
$`E_n(f) = \inf_{a \in \operatorname{level}(A, n)} N(f - a)`
({forward}`TauCeti.ApproximationScheme.approxError`). The decay of $`n \mapsto E_n(f)` measures how
well $`f` is approximated by the scheme; Pietsch's approximation spaces are defined by weighted
$`\mathcal{l}_q` conditions on this sequence.

Since $`\operatorname{level}(A, 0) = \{0\}`, $`E_0(f) = N f`, and the levels increase, so
$`n \mapsto E_n(f)` is antitone. The error is homogeneous, and the inclusion
$`\operatorname{level}(A, m) + \operatorname{level}(A, n) \subseteq \operatorname{level}(A, m + n)`
turns the quasi-triangle inequality of $`N`, and the $`\rho`-triangle inequality when $`N` is a
$`\rho`-norm, into the same inequality for the errors, with the levels added. Finally
$`E_n(f) \to 0` exactly when $`f` can be approximated arbitrarily well by elements of
$`\bigcup_n \operatorname{level}(A, n)`, which for the norm of a seminormed space says that $`f`
lies in the closure of $`\bigcup_n \operatorname{level}(A, n)`.

## Main definitions

* {forward}`TauCeti.ApproximationScheme.approxError`: the error $`E_n(f)` of best approximation.

## Main results

* {forward}`TauCeti.ApproximationScheme.approxError_zero_left`: $`E_0(f) = N f`.
* {forward}`TauCeti.ApproximationScheme.approxError_antitone`: $`n \mapsto E_n(f)` is antitone.
* {forward}`TauCeti.ApproximationScheme.approxError_smul`: $`E_n(c \cdot f) = \|c\|_e \, E_n(f)`.
* {forward}`TauCeti.ApproximationScheme.approxError_add_le`:
  $`E_{m+n}(f + g) \le K (E_m(f) + E_n(g))`.
* {forward}`TauCeti.ApproximationScheme.approxError_add_rpow_le`: for a $`\rho`-norm,
  $`E_{m+n}(f + g)^{\rho} \le E_m(f)^{\rho} + E_n(g)^{\rho}`.
* {forward}`TauCeti.ApproximationScheme.approxError_le_mul_add`:
  $`E_n(f) \le K (E_n(g) + N (f - g))`.
* {forward}`TauCeti.ApproximationScheme.tendsto_approxError_atTop_zero_iff`: $`E_n(f) \to 0` if and
  only if $`f` is approximated arbitrarily well by elements of
  $`\bigcup_n \operatorname{level}(A, n)`;
  {forward}`TauCeti.ApproximationScheme.tendsto_approxError_atTop_zero_iff_mem_closure` is the
  closure form in a seminormed space.

## References

* A. Pietsch, _Approximation spaces_, J. Approx. Theory 32 (1981), 115–134, §1.
* R. A. DeVore, _Nonlinear approximation_, Acta Numer. 7 (1998), 51–150, §4.1.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace TauCeti

namespace ApproximationScheme

section QuasiENorm

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  (A : ApproximationScheme N)

/-- The *error of best approximation* $`E_n(f) = \inf_{a \in \operatorname{level}(A, n)} N(f - a)`
of {lean}`f` by the approximants of level {lean}`n` of the scheme {lean}`A`. -/
def approxError (n : ℕ) (f : X) : ℝ≥0∞ :=
  ⨅ a ∈ A.level n, N (f - a)

theorem approxError_def (n : ℕ) (f : X) : A.approxError n f = ⨅ a ∈ A.level n, N (f - a) :=
  (rfl)

variable {A} {n : ℕ} {f a : X} {r : ℝ≥0∞}

/-- The error of best approximation is at most the error of any approximant of the level. -/
theorem approxError_le_of_mem (ha : a ∈ A.level n) : A.approxError n f ≤ N (f - a) :=
  iInf₂_le a ha

theorem le_approxError_iff : r ≤ A.approxError n f ↔ ∀ a ∈ A.level n, r ≤ N (f - a) :=
  le_iInf₂_iff

/-- An error of best approximation below {lean}`r` is witnessed by an approximant of the level. -/
theorem approxError_lt_iff : A.approxError n f < r ↔ ∃ a ∈ A.level n, N (f - a) < r := by
  simp only [approxError, iInf_lt_iff, exists_prop]

variable (A)

/-- The error of best approximation by the level $`0 = \{0\}` is the quasi-norm itself. -/
@[simp]
theorem approxError_zero_left (f : X) : A.approxError 0 f = N f := by
  simp [approxError, A.level_zero]

/-- The error of best approximation decreases as the level grows. -/
theorem approxError_antitone (f : X) : Antitone fun n ↦ A.approxError n f := fun _ _ hmn ↦
  le_approxError_iff.2 fun _ ha ↦ approxError_le_of_mem (A.monotone_level hmn ha)

/-- The error of best approximation is at most the quasi-norm. -/
theorem approxError_le_self (n : ℕ) (f : X) : A.approxError n f ≤ N f := by
  simpa using approxError_le_of_mem (f := f) (A.zero_mem_level n)

/-- An approximant of level {lean}`n` has error $`0` at level {lean}`n`. -/
theorem approxError_eq_zero_of_mem (hf : f ∈ A.level n) : A.approxError n f = 0 :=
  nonpos_iff_eq_zero.1 <| by simpa using approxError_le_of_mem (f := f) hf

@[simp]
theorem approxError_zero_right (n : ℕ) : A.approxError n 0 = 0 :=
  A.approxError_eq_zero_of_mem (A.zero_mem_level n)

/-- The error of best approximation is finite exactly when the quasi-norm is, since the
approximants have finite quasi-norm. -/
theorem approxError_lt_top_iff : A.approxError n f < ∞ ↔ N f < ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (A.approxError_le_self n f).trans_lt h⟩
  obtain ⟨a, ha, hfa⟩ := approxError_lt_iff.1 h
  simpa using N.add_lt_top hfa (N.mem_finiteSubmodule.1 (A.level_subset_finiteSubmodule n ha))

private theorem approxError_smul_le (n : ℕ) (c : 𝕜) (f : X) :
    A.approxError n (c • f) ≤ ‖c‖ₑ * A.approxError n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  simp only [approxError, ENNReal.mul_iInf_of_ne (eNorm_ne_zero.2 hc) eNorm_ne_top]
  refine le_iInf₂ fun a ha ↦ ?_
  rw [← N.map_smul_eq_mul, smul_sub]
  exact iInf₂_le _ (A.smul_mem c ha)

/-- Homogeneity of the error of best approximation. -/
@[simp]
theorem approxError_smul (n : ℕ) (c : 𝕜) (f : X) :
    A.approxError n (c • f) = ‖c‖ₑ * A.approxError n f := by
  refine le_antisymm (A.approxError_smul_le n c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ‖c‖ₑ * A.approxError n f = ‖c‖ₑ * A.approxError n (c⁻¹ • c • f) := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * A.approxError n (c • f)) := by
        gcongr
        exact A.approxError_smul_le n c⁻¹ (c • f)
    _ = A.approxError n (c • f) := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

@[simp]
theorem approxError_neg (n : ℕ) (f : X) : A.approxError n (-f) = A.approxError n f := by
  simpa using A.approxError_smul n (-1 : 𝕜) f

/-- The quasi-triangle inequality for errors of best approximation:
$`E_{m+n}(f + g) \le K (E_m(f) + E_n(g))`, with $`K` the quasi-triangle constant of {lean}`N`. -/
theorem approxError_add_le (m n : ℕ) (f g : X) :
    A.approxError (m + n) (f + g) ≤ N.K * (A.approxError m f + A.approxError n g) := by
  simp only [approxError, ENNReal.iInf_add, ENNReal.add_iInf,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 N.K_pos.ne') ENNReal.coe_ne_top]
  refine le_iInf₂ fun b hb ↦ le_iInf₂ fun a ha ↦ ?_
  calc ⨅ c ∈ A.level (m + n), N (f + g - c) ≤ N (f + g - (a + b)) :=
        iInf₂_le _ (A.add_mem ha hb)
    _ ≤ N.K * (N (f - a) + N (g - b)) := by
        rw [add_sub_add_comm]
        exact N.add_le _ _

/-- The {lean}`ρ`-triangle inequality for errors of best approximation: when {lean}`N` is a
{lean}`ρ`-norm, $`E_{m+n}(f + g)^{\rho} \le E_m(f)^{\rho} + E_n(g)^{\rho}`. -/
theorem approxError_add_rpow_le {ρ : ℝ} (hN : N.IsRhoNorm ρ) (hρ : 0 < ρ) (m n : ℕ) (f g : X) :
    A.approxError (m + n) (f + g) ^ ρ ≤ A.approxError m f ^ ρ + A.approxError n g ^ ρ := by
  simp only [approxError, ENNReal.iInf_rpow_of_pos hρ, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun b hb ↦ le_iInf₂ fun a ha ↦ ?_
  calc ⨅ c ∈ A.level (m + n), N (f + g - c) ^ ρ ≤ N (f + g - (a + b)) ^ ρ :=
        iInf₂_le _ (A.add_mem ha hb)
    _ ≤ N (f - a) ^ ρ + N (g - b) ^ ρ := by
        rw [add_sub_add_comm]
        exact hN.rpow_add_le _ _

/-- The error of best approximation of {lean}`f` is controlled by that of {lean}`g` and the distance
{lean}`N (f - g)`: $`E_n(f) \le K (E_n(g) + N (f - g))`, with $`K` the quasi-triangle constant of
{lean}`N`. -/
theorem approxError_le_mul_add (n : ℕ) (f g : X) :
    A.approxError n f ≤ N.K * (A.approxError n g + N (f - g)) := by
  simpa [add_comm (N (f - g))] using A.approxError_add_le 0 n (f - g) g

/-- For a {lean}`ρ`-norm, $`E_n(f)^{\rho} \le E_n(g)^{\rho} + N (f - g)^{\rho}`. -/
theorem approxError_rpow_le_add {ρ : ℝ} (hN : N.IsRhoNorm ρ) (hρ : 0 < ρ) (n : ℕ) (f g : X) :
    A.approxError n f ^ ρ ≤ A.approxError n g ^ ρ + N (f - g) ^ ρ := by
  simpa [add_comm (N (f - g) ^ ρ)] using A.approxError_add_rpow_le hN hρ 0 n (f - g) g

/-- The error of best approximation tends to $`0` exactly when {lean}`f` is approximated arbitrarily
well, in the quasi-norm {lean}`N`, by elements of {lean}`⋃ n, A.level n`. -/
theorem tendsto_approxError_atTop_zero_iff (f : X) :
    Tendsto (fun n ↦ A.approxError n f) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ a ∈ ⋃ n, A.level n, N (f - a) < ε := by
  rw [ENNReal.tendsto_atTop_zero_iff_lt_of_antitone (A.approxError_antitone f)]
  simp only [approxError_lt_iff, Set.mem_iUnion]
  exact forall₂_congr fun _ _ ↦
    ⟨fun ⟨n, a, ha, h⟩ ↦ ⟨a, ⟨n, ha⟩, h⟩, fun ⟨a, ⟨n, ha⟩, h⟩ ↦ ⟨n, a, ha, h⟩⟩

end QuasiENorm

section ENorm

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E] (A : ApproximationScheme (QuasiENorm.ofENorm 𝕜 E))

/-- For the norm of a seminormed space, the error of best approximation is the extended distance
{name}`Metric.infEDist` from {lean}`f` to the level. -/
theorem approxError_ofENorm (n : ℕ) (f : E) :
    A.approxError n f = Metric.infEDist f (A.level n) := by
  simp [approxError, Metric.infEDist, eDist_eq_eNorm_sub]

/-- In a seminormed space, the error of best approximation tends to $`0` exactly when {lean}`f` lies
in the closure of {lean}`⋃ n, A.level n`. -/
theorem tendsto_approxError_atTop_zero_iff_mem_closure (f : E) :
    Tendsto (fun n ↦ A.approxError n f) atTop (𝓝 0) ↔ f ∈ closure (⋃ n, A.level n) := by
  rw [A.tendsto_approxError_atTop_zero_iff, EMetric.mem_closure_iff]
  simp [eDist_eq_eNorm_sub]

end ENorm

end ApproximationScheme

end TauCeti
