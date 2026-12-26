/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Continuous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Passage of continuous valuation bounds to limits

Let $`v`, a {name}`Valuation` on $`A` with values in $`\Gamma_0` be a continuous valuation
({name}`Valuation.IsContinuous`). By {name}`Valuation.IsContinuous.isClosed_ge` and
{name}`Valuation.IsContinuous.isClosed_le` (in
{module}`TauCeti.RingTheory.Valuation.Continuous.Basic`), attained superlevel sets
$`\{a \mid v(b) \le v(a)\}` are closed with no compatibility between the topology and the ring
operations, and under {name}`SeparatelyContinuousAdd` on $`A` closed balls
$`\{a \mid v(a) \le \gamma\}` are closed for _every_ $`\gamma : \Gamma_0`, attained or not.

Passing to topological limits along a nontrivial filter therefore preserves:
* attained lower bounds $`v(b) \le v(f(i))` ({forward}`Valuation.IsContinuous.ge_of_tendsto`),
  needing only a topology on $`A`;
* upper bounds $`v(f(i)) \le \gamma` for arbitrary $`\gamma : \Gamma_0`
  ({forward}`Valuation.IsContinuous.le_of_tendsto`) — covering genuinely unattained thresholds
  {forward_lean}`γ ∈ Γ₀ \ Set.range v` and applying directly to $`\gamma = \max(v(x), v(y))` without
  case-splitting on {name}`le_total` applied to $`v(x)` and $`v(y)` (including $`\gamma = 0`, where
  {name (full := Valuation.IsContinuous.isOpen_le)}`IsContinuous.isOpen_le`'s $`v b \ne 0`
  hypothesis fails), as needed when pulling continuous valuations back along limit constructions
  such as the tilt of a uniform Tate ring;
* eventually constant values $`v(f(i)) = \gamma` ({forward}`Valuation.IsContinuous.eq_of_tendsto`).

## Main results

* {forward}`Valuation.IsContinuous.ge_of_tendsto` : preservation of attained lower bounds under
  limits, needing only a topology on $`A`.
* {forward}`Valuation.IsContinuous.le_of_tendsto` and
  {forward}`Valuation.IsContinuous.eq_of_tendsto` : preservation of arbitrary upper bounds and
  eventually constant values under limits under {name}`SeparatelyContinuousAdd` on $`A`.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Definition 7.7 and Remark 7.8.
-/

public section

namespace Valuation

open Filter Topology

variable {A : Type*} [Ring A] [TopologicalSpace A]
  {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

/-- *Attained lower bounds pass to limits.* If {lean}`f` converges to {lean}`x` along a nontrivial
filter and $`v(b) \le v(f(i))` eventually, then {lean}`v b ≤ v x`. -/
theorem IsContinuous.ge_of_tendsto {v : Valuation A Γ₀} (hv : v.IsContinuous) {ι : Type*}
    {l : Filter ι} [l.NeBot] {f : ι → A} {x b : A} (hf : Tendsto f l (𝓝 x))
    (hle : ∀ᶠ i in l, v b ≤ v (f i)) : v b ≤ v x :=
  (hv.isClosed_ge b).mem_of_tendsto hf hle

section SeparatelyContinuousAdd

variable [SeparatelyContinuousAdd A]

/-- *Upper bounds pass to limits.* If {lean}`f` converges to {lean}`x` along a nontrivial filter and
$`v(f(i)) \le \gamma` eventually, then {lean}`v x ≤ γ`. The bound {lean}`γ` may be any element of
{lean}`Γ₀`. -/
theorem IsContinuous.le_of_tendsto {v : Valuation A Γ₀} (hv : v.IsContinuous) {ι : Type*}
    {l : Filter ι} [l.NeBot] {f : ι → A} {x : A} {γ : Γ₀} (hf : Tendsto f l (𝓝 x))
    (hle : ∀ᶠ i in l, v (f i) ≤ γ) : v x ≤ γ :=
  (hv.isClosed_le γ).mem_of_tendsto hf hle

/-- *Eventually constant values pass to limits.* If {lean}`f` converges to {lean}`x` along a
nontrivial filter and $`v(f(i)) = \gamma` eventually, then {lean}`v x = γ`. -/
theorem IsContinuous.eq_of_tendsto {v : Valuation A Γ₀} (hv : v.IsContinuous) {ι : Type*}
    {l : Filter ι} [l.NeBot] {f : ι → A} {x : A} {γ : Γ₀} (hf : Tendsto f l (𝓝 x))
    (heq : ∀ᶠ i in l, v (f i) = γ) : v x = γ := by
  obtain ⟨i₀, rfl⟩ := heq.exists
  exact le_antisymm (hv.le_of_tendsto hf (heq.mono fun _ h ↦ h.le))
    (hv.ge_of_tendsto hf (heq.mono fun _ h ↦ h.ge))

end SeparatelyContinuousAdd

end Valuation
