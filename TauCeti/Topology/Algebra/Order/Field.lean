/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered
import scripts.DocRoles

set_option doc.verso true

/-!
# Ratios, reciprocals of vanishing powers and one-sided bounds

Mathlib's {module}`Mathlib.Topology.Algebra.Order.Field` proves
{name}`tendsto_bdd_div_atTop_nhds_zero`: a numerator confined to a fixed interval, divided by a
denominator that diverges to {name (full := Filter.atTop)}`atTop`, tends to $`0`. This file records
the companion statement for a numerator that is _not_ bounded but instead tracks the denominator: if
$`f` agrees with $`g` up to a two-sided additive bounded error and $`g` diverges, then $`f / g`
tends to $`1`.

It also records that the reciprocal of a power of $`x - a` diverges to
{name (full := Filter.atTop)}`atTop` as $`x` tends to $`a` from the right exactly when the exponent
is positive, and likewise for $`a - x` from the left. These are the one-sided blow-ups of
{name}`tendsto_inv_nhdsGT_zero` along a vanishing power, and their consequence that $`x / (a - x)`
diverges as $`x` tends to $`a` from the left exactly when $`a > 0`. Multiplication by a positive
constant maps the right neighbourhoods of $`0` into themselves, and $`r \cdot c` tends to $`0` as
$`r` tends to $`0` from above. More generally, the product of eventually positive convergent scales
and scales tending to $`0` from above tends to $`0` from above, and if $`\varepsilon / \kappa` tends
to $`0` from above with $`\kappa` eventually positive, then any fixed multiple of $`\varepsilon` is
eventually at most any fixed positive multiple of $`\kappa`. Finally, it records the one-sided bound
$`x^n < 1`, for $`n \ne 0`, for $`x` sufficiently close to $`1` from below. A strict bound $`c < a`
persists for $`C^n \cdot c` for some $`C > 1` in a densely ordered topological monoid.

## Main results

* {forward}`TauCeti.tendsto_div_nhds_one_of_le_add_const_of_sub_const_le` — if $`g` tends to
  {name (full := Filter.atTop)}`atTop` along $`l` and, eventually along $`l`,
  $`g - C_2 \le f \le g + C_1` for constants $`C_1` and $`C_2`, then $`f / g` tends to $`1`. No
  property of the denominator beyond divergence is used: the additive error washes out because $`g`
  blows up.
* {forward}`TauCeti.tendsto_inv_pow_sub_nhdsGT_iff`,
  {forward}`TauCeti.tendsto_inv_pow_sub_nhdsLT_iff` — $`((x - a)^k)^{-1}` tends to
  {name (full := Filter.atTop)}`atTop` as $`x` tends to $`a` from the right, and $`((a - x)^k)^{-1}`
  tends to {name (full := Filter.atTop)}`atTop` as $`x` tends to $`a` from the left, if and only if
  $`k \ne 0`.
* {forward}`TauCeti.tendsto_div_sub_nhdsLT_iff` — $`x / (a - x)` tends to
  {name (full := Filter.atTop)}`atTop` as $`x` tends to $`a` from the left if and only if $`0 < a`.
* {forward}`TauCeti.eventually_pow_lt_one_nhdsLT_one` — for $`n \ne 0`, eventually $`x^n < 1` along
  $`\mathcal{N}[<] 1`, in any linearly ordered monoid with zero in which $`0 \le 1` and left
  multiplication by a nonnegative element is monotone.
* {forward}`TauCeti.tendsto_const_mul_nhdsGT_zero` — $`x \mapsto c x` maps $`\mathcal{N}[>] 0` into
  itself for $`c > 0`, in an ordered field and in $`\mathbb{R}\ge0` alike.
* {forward}`TauCeti.tendsto_mul_const_nhdsGT_zero` — $`r \cdot c` tends to $`0` as $`r` tends to
  $`0` from above.
* {forward}`TauCeti.tendsto_mul_nhdsGT_zero` — along eventually positive scales
  $`\varepsilon \to \varepsilon_0` and scales $`\varepsilon' \to 0^+`, the products
  $`\varepsilon \varepsilon'` tend to $`0^+`.
* {forward}`TauCeti.eventually_mul_le_mul_of_tendsto_div` — if $`\varepsilon / \kappa \to 0` and
  $`\kappa` is eventually positive, then $`K \varepsilon \le r \kappa` eventually, for any $`K` and
  any $`r > 0`.
* {forward}`TauCeti.exists_one_lt_pow_mul_lt` — a strict bound persists after multiplication by a
  fixed natural power of a factor greater than one.

## Implementation notes

The two error bounds are taken as separate $`\exists C, \forall^{\mathcal{F}} \ldots` hypotheses
rather than as a single bound on $`|f - g|`, because a caller that derives the two inequalities from
different estimates arrives holding them in that shape and would otherwise have to recombine them.

The two multiplication lemmas only need multiplication to be continuous in each argument
separately ({name}`SeparatelyContinuousMul`).

## References

Adapted from the source's lemma on the ratio of a function to a divergent function with bounded
additive error in [CebotarevDensity/ForMathlib/LogOneDivSubOne.lean][LogOneDivSubOne] of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
Birkbeck--Brasca) at commit [8575c9df1ae0a61120ab5c964c7911414254bec7][chebotarevdensity-8575c9d].
The source states it over $`\mathbb{R}`; the statement here is over an arbitrary linearly ordered
topological field.

[LogOneDivSubOne]: https://github.com/CBirkbeck/chebotarev-density/blob/8575c9df1ae0a61120ab5c964c7911414254bec7/CebotarevDensity/ForMathlib/LogOneDivSubOne.lean
[chebotarevdensity-8575c9d]: https://github.com/CBirkbeck/chebotarev-density/tree/8575c9df1ae0a61120ab5c964c7911414254bec7
-/

public section

namespace TauCeti

open Filter Topology

/-- A ratio whose denominator diverges and whose numerator tracks it up to a two-sided additive
bounded error tends to $`1`. Contrast {name}`tendsto_bdd_div_atTop_nhds_zero`, whose numerator is
confined to a fixed interval and whose ratio tends to $`0`. -/
theorem tendsto_div_nhds_one_of_le_add_const_of_sub_const_le {𝕜 α : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜]
    {l : Filter α} {g f : α → 𝕜}
    (hg : Tendsto g l atTop) (h_le : ∃ C : 𝕜, ∀ᶠ s in l, f s ≤ g s + C)
    (h_lower : ∃ C : 𝕜, ∀ᶠ s in l, g s - C ≤ f s) : Tendsto (fun s ↦ f s / g s) l (𝓝 1) := by
  obtain ⟨C₁, hle⟩ := h_le
  obtain ⟨C₂, hlower⟩ := h_lower
  -- the additive error washes out under division because the denominator blows up
  have h0 : Tendsto (fun s ↦ (f s - g s) / g s) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C₂) (B := C₁)
      (hlower.mono fun s h ↦ by linarith) (hle.mono fun s h ↦ by linarith) hg
  exact (add_zero (1 : 𝕜) ▸ h0.const_add 1).congr' <|
    (hg.eventually_gt_atTop 0).mono fun s h ↦ by grind

/-- A strict bound $`c < a` persists after multiplication by a fixed natural power of some
factor greater than one. -/
theorem exists_one_lt_pow_mul_lt {α : Type*} [Monoid α] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [NoMaxOrder α] [ContinuousMul α]
    {c a : α} (hca : c < a) (n : ℕ) :
    ∃ C : α, 1 < C ∧ C ^ n * c < a := by
  have hcont : ContinuousAt (fun C : α ↦ C ^ n * c) 1 := by fun_prop
  have hnear : ∀ᶠ C in 𝓝 (1 : α), C ^ n * c < a :=
    hcont.eventually_lt_const (by simpa only [one_pow, one_mul] using hca)
  obtain ⟨C, hCa, hC⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    (f := 𝓝[>] (1 : α))
  exact ⟨C, hC, hCa⟩

/-- A nonzero power is strictly less than one sufficiently close to one from below. -/
theorem eventually_pow_lt_one_nhdsLT_one {𝕜 : Type*} [MonoidWithZero 𝕜] [LinearOrder 𝕜]
    [ZeroLEOneClass 𝕜] [PosMulMono 𝕜] [TopologicalSpace 𝕜] [ClosedIicTopology 𝕜] {n : ℕ}
    (hn : n ≠ 0) : ∀ᶠ x : 𝕜 in 𝓝[<] 1, x ^ n < 1 := by
  cases subsingleton_or_nontrivial 𝕜
  · -- In the trivial monoid nothing lies below `1`.
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact absurd (Subsingleton.elim x 1) hx.ne
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact pow_lt_one₀ hx.1.le hx.2 hn

/-- A linear function $`r \mapsto r \cdot c` tends to $`0` as $`r` tends to $`0` from above. -/
theorem tendsto_mul_const_nhdsGT_zero {𝕜 : Type*} [MulZeroClass 𝕜] [Preorder 𝕜]
    [TopologicalSpace 𝕜] [SeparatelyContinuousMul 𝕜] (c : 𝕜) :
    Tendsto (fun r : 𝕜 ↦ r * c) (𝓝[>] 0) (𝓝 0) :=
  ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds

section InvPow

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] {a : 𝕜}

/-- The reciprocal of $`(x - a)^k` tends to $`+\infty` from the right of {lean}`a` if and only if
$`k \ne 0`. -/
theorem tendsto_inv_pow_sub_nhdsGT_iff {k : ℕ} :
    Tendsto (fun x ↦ ((x - a) ^ k)⁻¹) (𝓝[>] a) atTop ↔ k ≠ 0 := by
  refine ⟨?_, fun hk ↦ tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · rintro h rfl
    simp only [pow_zero, inv_one] at h
    exact not_tendsto_const_atTop _ _ h
  · exact (Continuous.tendsto' (f := fun x : 𝕜 ↦ (x - a) ^ k) (by fun_prop) a 0
      (by simp [zero_pow hk])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.2 hx) k

/-- The reciprocal of $`(a - x)^k` tends to $`+\infty` from the left of {lean}`a` if and only if
$`k \ne 0`. -/
theorem tendsto_inv_pow_sub_nhdsLT_iff {k : ℕ} :
    Tendsto (fun x ↦ ((a - x) ^ k)⁻¹) (𝓝[<] a) atTop ↔ k ≠ 0 := by
  refine ⟨?_, fun hk ↦ tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · rintro h rfl
    simp only [pow_zero, inv_one] at h
    exact not_tendsto_const_atTop _ _ h
  · exact (Continuous.tendsto' (f := fun x : 𝕜 ↦ (a - x) ^ k) (by fun_prop) a 0
      (by simp [zero_pow hk])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (sub_pos.2 hx) k

/-- The ratio $`x / (a - x)` tends to $`+\infty` from the left of {lean}`a` if and only if $`0 < a`.
-/
theorem tendsto_div_sub_nhdsLT_iff :
    Tendsto (fun x : 𝕜 ↦ x / (a - x)) (𝓝[<] a) atTop ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · -- Near `a` from the left the denominator is positive, so a positive ratio forces `0 < x < a`.
    obtain ⟨x, hx, hxa⟩ := ((h.eventually_gt_atTop 0).and self_mem_nhdsWithin).exists
    exact ((div_pos_iff_of_pos_right (sub_pos.2 hxa)).1 hx).trans hxa
  · have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pos_mul_atTop ha
      (tendsto_inv_pow_sub_nhdsLT_iff (a := a).2 one_ne_zero)
    simpa [div_eq_mul_inv] using h

end InvPow

/-- Multiplication by a constant $`c > 0` maps the right neighbourhoods of $`0` into themselves.
This is the {name}`Tendsto` form of Mathlib's {name}`eventually_nhdsGT_zero_mul_left`, stated for
any ordered type with a separately continuous strictly monotone multiplication, such as an ordered
field or $`\mathbb{R}\ge0`. -/
theorem tendsto_const_mul_nhdsGT_zero {𝕜 : Type*} [MulZeroClass 𝕜] [Preorder 𝕜]
    [PosMulStrictMono 𝕜] [TopologicalSpace 𝕜] [SeparatelyContinuousMul 𝕜] {c : 𝕜} (hc : 0 < c) :
    Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0) :=
  by simpa only [mul_zero, id_eq] using
    Filter.TendstoNhdsWithinIoi.const_mul hc (tendsto_id (x := 𝓝[>] (0 : 𝕜)))

/-- *Composed scales.* Along eventually positive scales $`\varepsilon \to \varepsilon_0` and scales
$`\varepsilon' \to 0^+`, the composed scales $`\varepsilon \varepsilon'` tend to $`0^+`. -/
theorem tendsto_mul_nhdsGT_zero {𝕜 ι : Type*} [MulZeroClass 𝕜] [Preorder 𝕜]
    [PosMulStrictMono 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜] {l : Filter ι} {ε ε' : ι → 𝕜}
    {ε₀ : 𝕜}
    (hε : ∀ᶠ n in l, 0 < ε n) (hε₀ : Tendsto ε l (𝓝 ε₀)) (hε' : Tendsto ε' l (𝓝[>] 0)) :
    Tendsto (fun n ↦ ε n * ε' n) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨by simpa using hε₀.mul (tendsto_nhds_of_tendsto_nhdsWithin hε'), ?_⟩
  filter_upwards [hε, hε'.eventually self_mem_nhdsWithin] with n h₁ h₂
  exact mul_pos h₁ h₂

/-- *Comparing scales.* If $`\varepsilon_n / \kappa_n` tends to $`0` and $`\kappa_n` is eventually
positive, then $`K \varepsilon_n` is eventually at most $`r \kappa_n`, for any {lean}`K` and any
$`r > 0`. With $`\kappa_n = 1` this says that $`K \varepsilon_n` is eventually at most {lean}`r`
when $`\varepsilon_n \to 0^+`. -/
theorem eventually_mul_le_mul_of_tendsto_div {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {l : Filter ι} {ε κ : ι → 𝕜}
    (hεκ : Tendsto (fun n ↦ ε n / κ n) l (𝓝 0)) (hκ : ∀ᶠ n in l, 0 < κ n) (K : 𝕜) {r : 𝕜}
    (hr : 0 < r) : ∀ᶠ n in l, K * ε n ≤ r * κ n := by
  filter_upwards [(hεκ.const_mul K).eventually_le_const
    (by rwa [mul_zero]), hκ] with n hn hκn
  calc K * ε n = K * (ε n / κ n) * κ n := by field_simp
    _ ≤ r * κ n := mul_le_mul_of_nonneg_right hn hκn.le

end TauCeti
