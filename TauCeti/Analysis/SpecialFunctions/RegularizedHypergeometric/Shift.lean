/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

set_option doc.verso true

/-!
# Shift relations of the regularized hypergeometric series

For multisets of parameters $`a`, $`b` and complex $`a_0`, $`a_1`, $`b_0`, the regularized series
$`\mathbf{F}(a; b; z)`, that is {name}`Complex.regularizedHGFun` applied to $`a`, $`b` and $`z`,
satisfies the two shift relations

```
𝐅(a₁, 𝐚; b₀, 𝐛; z) = (b₀ − a₁) 𝐅(a₁, 𝐚; b₀ + 1, 𝐛; z) + a₁ 𝐅(a₁ + 1, 𝐚; b₀ + 1, 𝐛; z)
𝐅(a₀, 𝐚; b₀, 𝐛; z) = 𝐅(a₀ + 1, 𝐚; b₀, 𝐛; z) − z (𝐚)₁ 𝐅(a₀ + 1, 𝐚 + 1; b₀ + 1, 𝐛 + 1; z)
```

where $`(\mathbf{a})_1` is the product of $`a` ({name}`Multiset.prod`). On the right-hand side,
the first relation raises $`b_0` and leaves the upper parameters $`\mathbf{a}` alone; the second
raises $`a_0`.
Both hold coefficient by coefficient for all parameters, from
$`1/\Gamma(b + n) = (b + n)/\Gamma(b + n + 1)` and
$`(a + 1)_{n+1} - (a)_{n+1} = (n + 1) (a + 1)_n`, and so for the sums wherever the series on the
right converge: on the unit disk when there is at most one more upper than lower parameter. No
pole-avoidance hypothesis on the lower parameters is needed, since $`1/\Gamma` vanishes at the
poles.

These are the relations by which Euler's integral, valid only for
$`\operatorname{Re} b_0 > \operatorname{Re} a_0 > 0`, is continued to all parameters; for the
Gauss function $`{}_2F_1` they are DLMF 15.5.15 and 15.5.16\_5,
{name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss")}`Complex.regularizedGaussHGFun_eq_sub_mul_add_mul`
and
{name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss")}`Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul`

The coefficient and series forms, {name}`Complex.regularizedHGFunCoeff_shift_bottom`,
{name}`Complex.regularizedHGFunCoeff_succ_shift_top`,
{name}`Complex.hasSum_regularizedHGFunCoeff_shift_bottom` and
{name}`Complex.hasSum_regularizedHGFunCoeff_shift_top`, live in
{module}`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic`; the Gauss shift
relations in {module -checked}`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss`
are derived from them. This file states them for
{name (full := Complex.regularizedHGFun)}`regularizedHGFun` on the unit disk.

For the upper parameter $`1` and at most as many upper as lower parameters, raising every lower
parameter by one is a shift of the series itself, valid on the whole plane:

```
𝐅(1; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹ + z 𝐅(1; 𝐛 + 1; z)
```

which is the second relation at $`a_0 = 0` with no further upper parameters, since
$`\mathbf{F}(0; \mathbf{b}; z) = \left(\prod_j \Gamma(b_j)\right)^{-1}`
({name}`Complex.regularizedHGFun_of_zero_mem`).

## Main results

* {forward}`Complex.regularizedHGFun_shift_bottom`, {forward}`Complex.regularizedHGFun_shift_top`:
  the shift relations of {name (full := Complex.regularizedHGFun)}`regularizedHGFun` on the unit
  disk, when $`|a| \le |b| + 1`.
* {forward}`Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`: the shift of all lower
  parameters of $`\mathbf{F}(1; \mathbf{b}; \cdot)` on the whole plane.

## References

* G. E. Andrews, R. Askey, R. Roy, _Special Functions_, Cambridge University Press, 1999, §2.5.
* NIST Digital Library of Mathematical Functions, §16.3, and equations 15.5.15 and 15.5.16\_5.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- The shift relation raising a lower parameter, for the regularized hypergeometric function on the
unit disk (the analogue of DLMF 15.5.15 for $`{}_pF_q`):
$`\mathbf{F}(a_1, \mathbf{a}; b_0, \mathbf{b}; z) = (b_0 - a_1) \mathbf{F}(a_1, \mathbf{a}; b_0 + 1, \mathbf{b}; z) + a_1 \mathbf{F}(a_1 + 1, \mathbf{a}; b_0 + 1, \mathbf{b}; z)`,
for all parameters with at most one more upper than lower parameter. -/
theorem regularizedHGFun_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun (a₁ ::ₘ a) (b₀ ::ₘ b) z =
      (b₀ - a₁) * regularizedHGFun (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) z +
        a₁ * regularizedHGFun ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) z := by
  have hc : ∀ x y : ℂ, (x ::ₘ a).card ≤ (y ::ₘ b).card + 1 := by simpa using h
  exact (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz).unique <|
    hasSum_regularizedHGFunCoeff_shift_bottom
      (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz)
      (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz)

/-- The shift relation raising an upper parameter, for the regularized hypergeometric function on
the unit disk (the analogue of DLMF 15.5.16\_5 for $`{}_pF_q`):
$`\mathbf{F}(a_0, \mathbf{a}; b_0, \mathbf{b}; z) = \mathbf{F}(a_0 + 1, \mathbf{a}; b_0, \mathbf{b}; z) - z (\mathbf{a})_1 \mathbf{F}(a_0 + 1, \mathbf{a} + 1; b_0 + 1, \mathbf{b} + 1; z)`,
where $`(\mathbf{a})_1` = {lean}`a.prod`, for all parameters with at most one more upper than
lower parameter. -/
theorem regularizedHGFun_shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun (a₀ ::ₘ a) (b₀ ::ₘ b) z =
      regularizedHGFun ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) z -
        z * a.prod *
          regularizedHGFun ((a₀ + 1) ::ₘ a.map (· + 1)) ((b₀ + 1) ::ₘ b.map (· + 1)) z := by
  have hc : ∀ x y : ℂ, (x ::ₘ a).card ≤ (y ::ₘ b).card + 1 := by simpa using h
  have hc' : ((a₀ + 1) ::ₘ a.map (· + 1)).card ≤ ((b₀ + 1) ::ₘ b.map (· + 1)).card + 1 := by
    simpa using h
  exact (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz).unique <|
    hasSum_regularizedHGFunCoeff_shift_top
      (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz)
      (hasSum_regularizedHGFun_of_card_le_add_one hc' hz)

/-- The shift of the lower parameters of the entire series with upper parameter $`1`:
$`\mathbf{F}(1; \mathbf{b}; z) = \left(\prod_j \Gamma(b_j)\right)^{-1} + z \mathbf{F}(1; \mathbf{b} + 1; z)`,
for all lower parameters (at least one) and every {lean}`z`. -/
theorem regularizedHGFun_one_left_eq_inv_prod_add_mul {b : Multiset ℂ} (hb : 1 ≤ b.card) (z : ℂ) :
    regularizedHGFun {1} b z =
      ((b.map Gamma).prod)⁻¹ + z * regularizedHGFun {1} (b.map (· + 1)) z := by
  obtain ⟨b₀, hb₀⟩ := Multiset.card_pos_iff_exists_mem.1 hb
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hb₀
  -- the shift raising the upper parameter `0` to `1`, where `𝐅(0; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹`
  have h := (hasSum_regularizedHGFun (by simp) z).unique <|
    hasSum_regularizedHGFunCoeff_shift_top (a₀ := 0) (b₀ := b₀) (a := 0) (b := b)
      (hasSum_regularizedHGFun (by simp) z) (hasSum_regularizedHGFun (by simp) z)
  rw [regularizedHGFun_of_zero_mem (Multiset.mem_cons_self 0 0)] at h
  simp only [zero_add, Multiset.cons_zero, Multiset.map_zero, Multiset.prod_zero, mul_one] at h
  rw [h, Multiset.map_cons]
  ring

end Complex
