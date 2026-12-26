/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.SpecificLimits.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending solutions of a dilation equation from a neighbourhood of zero

Let $`V` be a topological module over a normed division ring $`\mathbb{k}` and $`a : \mathbb{k}`
with $`1 < \|a\|`. Every point of $`V` is $`a^n \cdot w` with $`w` as close to $`0` as we like, so a
statement about the points of $`V` which holds near $`0` and passes from $`z` to $`a \cdot z` holds
everywhere. This file applies this to functional equations of the form

$`\sigma(a \cdot z) = \Phi(z, \sigma(z))`,

which give the value of $`\sigma` at $`a \cdot z` in terms of the value at $`z`: a function
$`\sigma_0` which satisfies the equation near $`0` agrees near $`0` with exactly one function
$`\sigma` which satisfies it everywhere. The value of $`\sigma` at $`z` is found by applying the
equation $`n` times to the value of $`\sigma_0` at $`{a^{-1}}^n \cdot z`, for $`n` large.

## Main results

* {forward (full := TauCeti.forall_of_eventually_nhds_zero_of_forall_smul)}`forall_of_eventually_nhds_zero_of_forall_smul`:
  if $`P` holds near $`0` and $`P(z)` implies $`P (a \cdot z)`, then $`P` holds everywhere.
* {forward (full := TauCeti.eventually_forall_inv_pow_smul_mem)}`eventually_forall_inv_pow_smul_mem`:
  every neighbourhood $`W` of $`0` contains a neighbourhood of $`0` whose points $`z` have all the
  points $`{a^{-1}}^n \cdot z` in $`W`.
* {forward (full := TauCeti.exists_forall_comp_smul_eq_of_eventually)}`exists_forall_comp_smul_eq_of_eventually`:
  if $`\sigma_0(a \cdot z) = \Phi(z, \sigma_0(z))` for $`z` near $`0`, there is $`\sigma` equal to
  $`\sigma_0` near $`0` with $`\sigma(a \cdot z) = \Phi(z, \sigma(z))` for all $`z`.
* {forward (full := TauCeti.eq_of_eventuallyEq_nhds_zero_of_forall_comp_smul_eq)}`eq_of_eventuallyEq_nhds_zero_of_forall_comp_smul_eq`:
  two functions which satisfy the equation everywhere and agree near $`0` are equal.

## References

* Compare the source's extension lemma for the doubling equation (New.exists​_extension​_double) and
  the source's induction lemma for the doubling equation (New.induction​_on​_double)
  ([Lib/Shimura/Uniformisation/AppellHumbert][AppellHumbert], in the folder grh of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207), cited for
  the extension by halving of a solution of a doubling equation, the case $`a = 2`.

[AppellHumbert]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Uniformisation/AppellHumbert.lean
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 V Y : Type*} [NormedDivisionRing 𝕜] [AddCommMonoid V] [Module 𝕜 V] {a : 𝕜}

section Iterate

/-- The function obtained from {lean}`σ₀` by applying the equation
$`\sigma(a \cdot z) = \Phi(z, \sigma(z))` to it $`n` times: its value at $`z` is computed from the
value of {lean}`σ₀` at $`{a^{-1}}^n \cdot z`. -/
private def dilationIterate (a : 𝕜) (Φ : V → Y → Y) (σ₀ : V → Y) : ℕ → V → Y
  | 0 => σ₀
  | n + 1 => fun z ↦ Φ (a⁻¹ • z) (dilationIterate a Φ σ₀ n (a⁻¹ • z))

variable {Φ : V → Y → Y} {σ₀ : V → Y} {U : Set V}

/-- If {lean}`σ₀` satisfies the equation on a set {lean}`U` stable under $`a^{-1}`, the iterates
{lean}`dilationIterate a Φ σ₀ n` and {lean}`dilationIterate a Φ σ₀ (n + 1)` agree at the points
{lean}`z` with $`{a^{-1}}^n \cdot z \in U`. -/
private theorem dilationIterate_succ (ha : a ≠ 0) (hU : ∀ z ∈ U, a⁻¹ • z ∈ U)
    (h : ∀ z ∈ U, σ₀ (a • z) = Φ z (σ₀ z)) :
    ∀ (n : ℕ) (z : V), a⁻¹ ^ n • z ∈ U →
      dilationIterate a Φ σ₀ (n + 1) z = dilationIterate a Φ σ₀ n z
  | 0, z, hz => by
    have hz' : a⁻¹ • z ∈ U := hU z (by simpa only [pow_zero, one_smul] using hz)
    simpa only [dilationIterate, smul_inv_smul₀ ha] using (h _ hz').symm
  | n + 1, z, hz => by
    simp only [dilationIterate]
    rw [← dilationIterate_succ ha hU h n (a⁻¹ • z) (by rwa [← mul_smul, ← pow_succ])]
    simp only [dilationIterate]

/-- If {lean}`σ₀` satisfies the equation on a set {lean}`U` stable under $`a^{-1}`, the iterates
{lean}`dilationIterate a Φ σ₀ m` with $`n \le m` agree at the points {lean}`z` with
$`{a^{-1}}^n \cdot z \in U`. -/
private theorem dilationIterate_of_le (ha : a ≠ 0) (hU : ∀ z ∈ U, a⁻¹ • z ∈ U)
    (h : ∀ z ∈ U, σ₀ (a • z) = Φ z (σ₀ z)) {n m : ℕ} (hnm : n ≤ m) {z : V}
    (hz : a⁻¹ ^ n • z ∈ U) : dilationIterate a Φ σ₀ m z = dilationIterate a Φ σ₀ n z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [← ih, dilationIterate_succ ha hU h m z]
    clear ih
    induction m, hnm using Nat.le_induction with
    | base => exact hz
    | succ m hnm ih => simpa only [pow_succ', mul_smul] using hU _ ih

end Iterate

variable [TopologicalSpace V] [ContinuousSMul 𝕜 V]

/-- For {lean}`a` of norm greater than $`1`, the points $`{a^{-1}}^n \cdot z` tend to $`0`. -/
theorem tendsto_inv_pow_smul_atTop_nhds_zero (ha : 1 < ‖a‖) (z : V) :
    Tendsto (fun n : ℕ ↦ a⁻¹ ^ n • z) atTop (𝓝 0) := by
  have ha' : ‖a⁻¹‖ < 1 := by simpa only [norm_inv] using inv_lt_one_of_one_lt₀ ha
  simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha').smul_const z

/-- *Induction along a dilation.* Let {lean}`a` be a scalar of norm greater than $`1`. A property of
the points of a topological module which holds near $`0`, and which holds at $`a \cdot z` if it
holds at {lean}`z`, holds everywhere. -/
theorem forall_of_eventually_nhds_zero_of_forall_smul (ha : 1 < ‖a‖) {P : V → Prop}
    (h0 : ∀ᶠ z in 𝓝 0, P z) (hstep : ∀ z, P z → P (a • z)) (z : V) : P z := by
  obtain ⟨n, hn⟩ := ((tendsto_inv_pow_smul_atTop_nhds_zero ha z).eventually h0).exists
  have hpow (m : ℕ) (w : V) (hw : P w) : P (a ^ m • w) := by
    induction m with
    | zero => simpa only [pow_zero, one_smul] using hw
    | succ m ih => simpa only [pow_succ', mul_smul] using hstep _ ih
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  simpa only [inv_pow, smul_inv_smul₀ (pow_ne_zero n ha0)] using hpow n _ hn

/-- Let {lean}`a` be a scalar of norm greater than $`1`. Two functions on a topological module which
satisfy the equation $`\sigma(a \cdot z) = \Phi(z, \sigma(z))` everywhere and agree near $`0` are
equal. -/
theorem eq_of_eventuallyEq_nhds_zero_of_forall_comp_smul_eq (ha : 1 < ‖a‖) {Φ : V → Y → Y}
    {σ τ : V → Y} (h : σ =ᶠ[𝓝 0] τ) (hσ : ∀ z, σ (a • z) = Φ z (σ z))
    (hτ : ∀ z, τ (a • z) = Φ z (τ z)) : σ = τ :=
  funext <| forall_of_eventually_nhds_zero_of_forall_smul ha h fun z hz ↦ by rw [hσ, hτ, hz]

/-- For {lean}`a` of norm greater than $`1`, every neighbourhood {lean}`W` of $`0` in a topological
module contains a neighbourhood of $`0` whose points $`z` have all the points $`{a^{-1}}^n \cdot z`
in {lean}`W`: the balanced core of {lean}`W` is one. -/
theorem eventually_forall_inv_pow_smul_mem (ha : 1 < ‖a‖) {W : Set V} (hW : W ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 0, ∀ n : ℕ, a⁻¹ ^ n • z ∈ W := by
  -- a module over a ring is an additive group, as Mathlib's balanced core asks
  let := Module.addCommMonoidToAddCommGroup 𝕜 (M := V)
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  have ha' : ‖a⁻¹‖ < 1 := by simpa only [norm_inv] using inv_lt_one_of_one_lt₀ ha
  -- the scalars are not discrete at `0`, as the nonzero powers of `a⁻¹` tend to `0`
  have : NeBot (𝓝[≠] (0 : 𝕜)) := (tendsto_nhdsWithin_iff.2
    ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha',
      .of_forall fun n ↦ pow_ne_zero n (inv_ne_zero ha0)⟩).neBot
  filter_upwards [balancedCore_mem_nhds_zero (𝕜 := 𝕜) hW] with z hz n
  exact balancedCore_subset W <| (balancedCore.balanced W).smul_mem
    (by simpa only [norm_pow] using pow_le_one₀ (norm_nonneg _) ha'.le) hz

/-- *Extension of a solution of a dilation equation.* Let {lean}`a` be a scalar of norm greater than
$`1` and let {lean}`σ₀` be a function on a topological module with
$`\sigma_0(a \cdot z) = \Phi(z, \sigma_0(z))` for $`z` near $`0`. Then there is a function
$`\sigma`, equal to {lean}`σ₀` near $`0`, with $`\sigma(a \cdot z) = \Phi(z, \sigma(z))` for all
$`z`. It is unique by {name}`eq_of_eventuallyEq_nhds_zero_of_forall_comp_smul_eq`. -/
theorem exists_forall_comp_smul_eq_of_eventually (ha : 1 < ‖a‖) (Φ : V → Y → Y) {σ₀ : V → Y}
    (h : ∀ᶠ z in 𝓝 0, σ₀ (a • z) = Φ z (σ₀ z)) :
    ∃ σ : V → Y, σ =ᶠ[𝓝 0] σ₀ ∧ ∀ z, σ (a • z) = Φ z (σ z) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  -- `U` is a neighbourhood of `0`, stable under `a⁻¹`, on which `σ₀` satisfies the equation
  let U : Set V := {z | ∀ n : ℕ, σ₀ (a • a⁻¹ ^ n • z) = Φ (a⁻¹ ^ n • z) (σ₀ (a⁻¹ ^ n • z))}
  have hU0 : U ∈ 𝓝 0 := eventually_forall_inv_pow_smul_mem ha h
  have hU (z : V) (hz : z ∈ U) : a⁻¹ • z ∈ U := fun n ↦ by
    simpa only [pow_succ, mul_smul] using hz (n + 1)
  have hUΦ (z : V) (hz : z ∈ U) : σ₀ (a • z) = Φ z (σ₀ z) := by
    simpa only [pow_zero, one_smul] using hz 0
  have hex (z : V) : ∃ n : ℕ, a⁻¹ ^ n • z ∈ U :=
    ((tendsto_inv_pow_smul_atTop_nhds_zero ha z).eventually hU0).exists
  classical
  -- the value at `z` is that of the `n`-th iterate, for any `n` with `a⁻¹ ^ n • z ∈ U`
  have hσ (z : V) (n : ℕ) (hn : a⁻¹ ^ n • z ∈ U) :
      dilationIterate a Φ σ₀ (Nat.find (hex z)) z = dilationIterate a Φ σ₀ n z :=
    (dilationIterate_of_le ha0 hU hUΦ (Nat.find_min' (hex z) hn) (Nat.find_spec (hex z))).symm
  refine ⟨fun z ↦ dilationIterate a Φ σ₀ (Nat.find (hex z)) z,
    eventually_of_mem hU0 fun z hz ↦ hσ z 0 (by simpa only [pow_zero, one_smul] using hz),
    fun z ↦ ?_⟩
  obtain ⟨n, hn⟩ := hex z
  -- compute both sides with the iterates `n + 1` at `a • z` and `n` at `z`
  beta_reduce
  rw [hσ z n hn, hσ (a • z) (n + 1) (by rwa [pow_succ, mul_smul, inv_smul_smul₀ ha0])]
  simp only [dilationIterate, inv_smul_smul₀ ha0]

end TauCeti

end
