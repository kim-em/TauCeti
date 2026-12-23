/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Bornology.BoundedOperation
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits at infinity in normed rings and fields

Limits along {name}`Bornology.cobounded`, the filter at infinity of a normed ring.

In a normed ring with multiplicative norm, if $`z \cdot \psi(z)` has a finite limit along a filter
approaching infinity, then $`\psi z` tends to zero. In a normed division ring, if $`\zeta` tends to
infinity then so does the normalized coordinate $`(\zeta - c) / b`, for $`b \ne 0`; in particular so
does $`(q + g^{-1} - c) / b` when $`g` tends to $`0` without vanishing. In a normed field, a finite
product of powers of $`1 - z \cdot w^{-1}` tends to one as $`w` tends to infinity; together with
{name (scope := "TauCeti.Algebra.BigOperators.Field")}`Finset.prod_sub_pow_eq_pow_sum_mul_prod_one_sub_mul_inv_pow`,
this says that a product of powers of $`w - z` behaves like $`w` to the total exponent at infinity.

## Main results

* {forward}`TauCeti.tendsto_zero_of_tendsto_mul_cobounded`: $`z \cdot \psi(z) \to c` at infinity
  forces $`\psi z \to 0`.
* {forward}`TauCeti.tendsto_sub_div_of_tendsto_cobounded`: $`(\zeta - c) / b` tends to infinity with
  $`\zeta`.
* {forward}`TauCeti.tendsto_cobounded_div_of_tendsto_nhdsNE_zero`: $`(q + g^{-1} - c) / b` tends to
  infinity as $`g` tends to $`0` without vanishing.
* {forward}`TauCeti.eventually_inv_pow_ne_zero_cobounded`: $`(z^n)^{-1} \ne 0` eventually along
  $`\operatorname{cobounded}(\mathbb{k})`.
* {forward}`Finset.tendsto_prod_one_sub_mul_inv_pow`:
  $`\prod_{z \in s} (1 - z \cdot w^{-1})^{n(z)} \to 1` at infinity.
-/

public section

open Bornology Filter Topology

namespace TauCeti

/-- If $`z \cdot \psi(z)` has a finite limit along a filter approaching infinity in a normed ring
with multiplicative norm, then $`\psi z` tends to zero. -/
theorem tendsto_zero_of_tendsto_mul_cobounded {𝕜 : Type*} [NormedRing 𝕜] [NormMulClass 𝕜]
    {l : Filter 𝕜} (hl : l ≤ cobounded 𝕜) {ψ : 𝕜 → 𝕜} {c : 𝕜}
    (h : Tendsto (fun z => z * ψ z) l (𝓝 c)) :
    Tendsto ψ l (𝓝 0) := by
  nontriviality 𝕜
  have := NoZeroDivisors.to_isDomain 𝕜
  exact tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded (f := id)
    (by simpa only [id, smul_eq_mul] using h.norm.isBoundedUnder_le) hl

section NormedDivisionRing

variable {𝕜 : Type*} [NormedDivisionRing 𝕜]

/-- If {lean}`ζ` tends to infinity, then so does the normalized coordinate $`(\zeta - c) / b`, for
$`b \ne 0`. -/
theorem tendsto_sub_div_of_tendsto_cobounded {α : Type*} {l : Filter α} {ζ : α → 𝕜} {c b : 𝕜}
    (hb : b ≠ 0) (hζ : Tendsto ζ l (cobounded 𝕜)) :
    Tendsto (fun a => (ζ a - c) / b) l (cobounded 𝕜) := by
  simpa [div_eq_mul_inv, Function.comp_def] using
    (tendsto_mul_right_cobounded (inv_ne_zero hb)).comp ((tendsto_sub_const_cobounded c).comp hζ)

/-- If {lean}`g` tends to $`0` without vanishing, the normalized coordinate $`(q + g^{-1} - c) / b`
of the inverted point $`q + g^{-1}` tends to infinity, for $`b \ne 0`. -/
theorem tendsto_cobounded_div_of_tendsto_nhdsNE_zero {α : Type*} {l : Filter α} {g : α → 𝕜}
    {q c b : 𝕜} (hb : b ≠ 0) (hg : Tendsto g l (𝓝[≠] 0)) :
    Tendsto (fun a => (q + (g a)⁻¹ - c) / b) l (cobounded 𝕜) :=
  tendsto_sub_div_of_tendsto_cobounded hb
    ((tendsto_const_add_cobounded q).comp (tendsto_inv₀_nhdsNE_zero.comp hg))

/-- Along {lean}`Bornology.cobounded 𝕜`, the inverse powers $`(z^n)^{-1}` are eventually nonzero. -/
theorem eventually_inv_pow_ne_zero_cobounded (𝕜 : Type*) [NormedDivisionRing 𝕜] (n : ℕ) :
    ∀ᶠ z : 𝕜 in cobounded 𝕜, (z ^ n)⁻¹ ≠ 0 := by
  filter_upwards [eventually_ne_cobounded (0 : 𝕜)] with z hz
  exact inv_ne_zero (pow_ne_zero n hz)

end NormedDivisionRing

end TauCeti

namespace Finset

/-- A product of powers of $`1 - z \cdot w^{-1}` tends to one as $`w` tends to infinity. -/
theorem tendsto_prod_one_sub_mul_inv_pow {𝕜 : Type*} [NormedField 𝕜] (s : Finset 𝕜)
    (n : 𝕜 → ℕ) :
    Tendsto (fun w ↦ ∏ z ∈ s, (1 - z * w⁻¹) ^ n z) (cobounded 𝕜) (𝓝 1) := by
  have := tendsto_finsetProd s fun z _ ↦
    (tendsto_const_nhds (x := (1 : 𝕜)).sub (tendsto_inv₀_cobounded.const_mul z)).pow (n z)
  simpa only [mul_zero, sub_zero, one_pow, prod_const_one] using this

end Finset

end
