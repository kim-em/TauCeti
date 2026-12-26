/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Normed.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Urysohn cutoffs of continuous maps, and bump functions

In a normal space, a map into a topological real module that is continuous on an open set $`\Omega`
agrees on each closed subset $`K \subseteq \Omega` with a map continuous everywhere
({forward}`ContinuousOn.exists_continuous_eqOn_of_isClosed`): multiply it by a Urysohn cutoff equal
to $`1` on $`K` and to $`0` off an open $`W \supseteq K` with
$`\operatorname{closure}(W) \subseteq \Omega`.

In a locally compact regular space, a continuous map $`\psi` into a real normed space tending to
$`0` at infinity is uniformly approximated by continuous compactly supported maps $`\chi \cdot \psi`
of no larger norm ({forward}`Continuous.exists_hasCompactSupport_norm_sub_le`), where
$`0 \le \chi \le 1` is a compactly supported Urysohn cutoff equal to $`1` on a compact set outside
which $`\|\psi\| < \varepsilon`.

Along a compact exhaustion $`K` of an {name}`R1Space`, Urysohn cutoffs $`\psi n` equal to $`1` on
$`K(n)` and with topological support in the interior of $`K(n + 1)` increase with $`n`
({forward}`CompactExhaustion.exists_monotone_cutoff`).

In a completely regular space, every point $`x` of an open set $`U` carries an {name}`RCLike`-valued
Urysohn function $`g` with $`\|g\| \le 1`, $`g(x) = 1` and $`g = 0` off $`U`
({forward}`TauCeti.exists_bump_of_isOpen`).

A cutoff $`0 \le \varphi \le 1` equal to $`1` on $`K` and to $`0` off $`U` differs from the
indicator of any $`s` with $`K \subseteq s \subseteq U` by at most the indicator of $`U \setminus K`
({forward}`TauCeti.abs_indicator_one_sub_le_indicator_sdiff`).
-/

public section

open Set Filter Topology

/-- A map continuous on an open set {lean}`Ω` of a normal space agrees on each closed subset
$`K \subseteq \Omega` with a map continuous everywhere, namely its product with a Urysohn cutoff
equal to $`1` on {lean}`K` and to $`0` near $`\Omega^c`. -/
theorem ContinuousOn.exists_continuous_eqOn_of_isClosed {X E : Type*} [TopologicalSpace X]
    [NormalSpace X] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E]
    {u : X → E} {Ω K : Set X} (hu : ContinuousOn u Ω) (hΩ : IsOpen Ω) (hK : IsClosed K)
    (hKΩ : K ⊆ Ω) : ∃ g : X → E, Continuous g ∧ EqOn g u K := by
  -- The cutoff `χ` is `1` on `K` and `0` off an open `W ⊇ K` with `closure W ⊆ Ω`.
  obtain ⟨W, hW, hKW, hWΩ⟩ := normal_exists_closure_subset hK hΩ hKΩ
  obtain ⟨χ, hχW, hχK, -⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl hK
    (disjoint_compl_left_iff_subset.2 hKW)
  have hχ : Function.support χ ⊆ W := fun x hx ↦ by_contra fun h ↦ hx (hχW h)
  -- The product is continuous on `Ω` and supported in `closure W ⊆ Ω`.
  exact ⟨fun x ↦ χ x • u x, (χ.continuous.continuousOn.smul hu).continuous_of_tsupport_subset hΩ
    (((tsupport_smul_subset_left _ _).trans (closure_mono hχ)).trans hWΩ),
    fun x hx ↦ by simp [hχK hx]⟩

/-- *Compactly supported approximation of maps vanishing at infinity.* In a locally compact regular
space, a continuous map {lean}`ψ` into a real normed space tending to $`0` at infinity is uniformly
within {lean}`ε` of a continuous compactly supported map $`\psi'` with
$`\|\psi' x\| \le \|\psi x\|`. It is $`\chi \cdot \psi` for a continuous compactly supported cutoff
$`0 \le \chi \le 1` equal to $`1` on a compact set outside which $`\|\psi\| < \varepsilon`. -/
theorem Continuous.exists_hasCompactSupport_norm_sub_le {X E : Type*} [TopologicalSpace X]
    [RegularSpace X] [LocallyCompactSpace X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : X → E} (hψ : Continuous ψ) (hψ0 : Tendsto ψ (cocompact X) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ' : X → E, Continuous ψ' ∧ HasCompactSupport ψ' ∧ (∀ x, ‖ψ' x‖ ≤ ‖ψ x‖) ∧
      ∀ x, ‖ψ x - ψ' x‖ ≤ ε := by
  obtain ⟨K, hKc, hK⟩ := mem_cocompact.1 (hψ0 (Metric.ball_mem_nhds (0 : E) hε))
  obtain ⟨χ, hχ1, -, hχc, hχI⟩ := exists_continuous_one_zero_of_isCompact hKc isClosed_empty
    (disjoint_empty _)
  refine ⟨fun x ↦ χ x • ψ x, χ.continuous.smul hψ, hχc.smul_right, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hχI x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
  · by_cases hx : x ∈ K
    · simp [hχ1 hx, hε.le]
    · rw [show ψ x - χ x • ψ x = (1 - χ x) • ψ x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (hχI x).2)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI x).1])).trans ?_
      exact (mem_ball_zero_iff.1 (hK hx)).le

/-- Increasing Urysohn cutoffs along a compact exhaustion {lean}`K` of an {name}`R1Space`: a
monotone sequence of compactly supported continuous functions $`\psi n` with values in $`[0, 1]`
such that $`\psi n = 1` on $`K(n)` and
$`\operatorname{tsupport}(\psi(n)) \subseteq \operatorname{interior}(K(n + 1))`. -/
theorem CompactExhaustion.exists_monotone_cutoff {X : Type*} [TopologicalSpace X] [R1Space X]
    (K : CompactExhaustion X) :
    ∃ ψ : ℕ → C(X, ℝ), (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n, tsupport (ψ n) ⊆ interior (K (n + 1))) ∧ (∀ n x, ψ n x ∈ Icc 0 1) ∧
      (∀ n, EqOn (ψ n) 1 (K n)) ∧ ∀ x, Monotone fun n ↦ ψ n x := by
  -- a compact exhaustion gives every point a compact neighborhood
  have : WeaklyLocallyCompactSpace X :=
    ⟨fun x ↦ (K.exists_mem_nhds x).elim fun n hn ↦ ⟨K n, K.isCompact n, hn⟩⟩
  have h (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact n)
    isOpen_interior (K.subset_interior_succ n)
  choose ψ h_one h_cpt h_supp h_mem using h
  refine ⟨ψ, h_cpt, h_supp, h_mem, h_one, fun x ↦ monotone_nat_of_le_succ fun n ↦ ?_⟩
  by_cases hx : x ∈ tsupport (ψ n)
  · rw [h_one (n + 1) (interior_subset (h_supp n hx))]
    exact (h_mem n x).2
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact (h_mem (n + 1) x).1

namespace TauCeti

/-- A function {lean}`φ` with values in $`[0, 1]`, equal to $`1` on {lean}`K` and to $`0` outside
{lean}`U`, differs from the indicator of any {lean}`s` with $`K \subseteq s \subseteq U` by at most
the indicator of {lean}`U \ K`. -/
theorem abs_indicator_one_sub_le_indicator_sdiff {α : Type*} {s K U : Set α} {φ : α → ℝ}
    (hKs : K ⊆ s) (hsU : s ⊆ U) (hφK : EqOn φ 1 K) (hφU : EqOn φ 0 Uᶜ)
    (hφ01 : ∀ x, φ x ∈ Icc 0 1) (x : α) :
    |s.indicator 1 x - φ x| ≤ (U \ K).indicator 1 x := by
  by_cases hxK : x ∈ K
  · rw [indicator_of_notMem fun h : x ∈ U \ K ↦ h.2 hxK]
    simp [hKs hxK, hφK hxK]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem (mem_sdiff_of_mem hxU hxK), Pi.one_apply, abs_le]
    have := hφ01 x
    by_cases hxs : x ∈ s
    · simp only [hxs, indicator_of_mem, Pi.one_apply, mem_Icc] at this ⊢
      constructor <;> linarith
    · simp only [hxs, not_false_eq_true, indicator_of_notMem, mem_Icc] at this ⊢
      constructor <;> linarith
  · have hxs : x ∉ s := fun h ↦ hxU (hsU h)
    simp [hxs, hxU, hφU hxU]

/-- An Urysohn function at {lean}`x`: $`\|g\| \le 1`, $`g(x) = 1`, and $`g` vanishes off the open
set $`U \ni x`. -/
theorem exists_bump_of_isOpen {X 𝕜 : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [RCLike 𝕜] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ g : C(X, 𝕜), (∀ x', ‖g x'‖ ≤ 1) ∧ g x = 1 ∧ ∀ x', g x' ≠ 0 → x' ∈ U := by
  obtain ⟨f, hf, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hU hx
  -- The bump is `1 - f`, which is `1` at `x` and `0` off `U`.
  refine ⟨ContinuousMap.realToRCLike 𝕜 ⟨fun x' ↦ 1 - (f x' : ℝ), by fun_prop⟩, fun x' ↦ ?_,
    by simp [hfx], fun x' hx' ↦ by_contra fun hU' ↦ hx' (by simp [hfU hU'])⟩
  rw [ContinuousMap.realToRCLike_apply, RCLike.norm_ofReal]
  exact abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (unitInterval.nonneg _)
    (unitInterval.le_one _)

end TauCeti
