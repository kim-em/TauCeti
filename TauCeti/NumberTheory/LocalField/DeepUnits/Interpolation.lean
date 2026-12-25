/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
public import TauCeti.NumberTheory.Padics.Exp.Polynomial
import TauCeti.NumberTheory.LocalField.UnitFiltration.RealAddValuation
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuations of interpolated sums of products of deep-unit powers

Let $`K` be a finite extension of $`\mathbb{Q}_p` with absolute ramification index $`e`, so that its
normalized additive valuation satisfies $`v_K(p) = e`. Let $`\alpha_j` ($`j \in t`) be elements of
$`K` with

```
v_K(αⱼ - 1) > ρ + e / (p - 1)
```

for a real radius parameter $`\rho \ge 0`, and for a finite set $`\Lambda` of integer exponent
vectors let $`x_l = \sum_j l_j \log \alpha_j`. This file bounds below the valuation of the divided
derivatives

```
Φ⁽ᵏ⁾(z) / k! = ∑_l a_l (x_l ^ k / k!) ∏ⱼ αⱼ ^ (lⱼ z)
```

at integers $`z` of the auxiliary function $`\Phi(z) = \sum_l a_l \prod_j \alpha_j^{l_j z}` of the
$`p`-adic method of linear forms in logarithms, when $`\Phi` vanishes to order $`T` on Yu's grid of
the integers $`0 \le b < N` not divisible by an auxiliary integer $`q` prime to $`p`, a grid of $`S`
points. If $`v_K(a_l) \ge \mu` for every $`l`, then

```
v_K(Φ⁽ᵏ⁾(z) / k!) ≥ k ρ + μ + (T - k) ((q - 1) e v_p(⌊N / q⌋!) + S ρ).
```

This is the normed interpolation bound
{name}`TauCeti.norm_sum_mul_prod_zpow_le_mul_norm_factorial_pow` read through the $`p`-adic norm
$`\|x\| = p^{-v_K(x) / e}` of {name}`TauCeti.padicNormedField`, with the radius $`c = p^{\rho / e}`;
the ramification index enters through the valuation $`e v_p(n)` of an integer $`n` in $`K`. The
valuation is {name}`Valuation.normalizedRealAddVal` of {name}`ValuativeRel.valuation` on $`K`, which
is {lean}`(⊤ : WithTop ℝ)` at $`0`, so the bound also covers vanishing values. The logarithm is that
of the given topology of $`K`.

The bound applies to arbitrary units of $`\mathcal{O}[K]` after a residue-field power. If
$`v_K(\alpha_j) = 0` for every $`j`, then $`\beta_j = \alpha_j^M` with
$`M = (\#\mathcal{k}[K] - 1) \, \#\mathcal{k}[K]^m` satisfies $`v_K(\beta_j - 1) \ge m + 1`, so the
bound holds for the $`\beta_j` as soon as $`\rho + e / (p - 1) < m + 1`. This is the form in which a
unit far from $`1` (a root of unity, or any unit when $`p = 2`, where the exponential disc is open
at radius $`1 / 2`) enters the estimate. Writing $`\#\mathcal{k}[K] = p^f` with $`f` the residue
degree, the exponent $`M` is $`(p^f - 1) p^{f m}`.

## Main results

* {forward}`TauCeti.le_normalizedRealAddVal_valuation_sum_mul_prod_zpow`: the valuation bound above.
* {forward}`TauCeti.le_normalizedRealAddVal_valuation_sum_mul_prod_pow_zpow`: the same bound for the
  residue-field powers $`\alpha_j^{(\#\mathcal{k}[K] - 1) \, \#\mathcal{k}[K]^m}` of units
  $`\alpha_j`.

## References

* K. Yu, _Linear forms in p-adic logarithms. II_, Compositio Math. 74 (1990), 15–113, §1.
-/

public section

open Finset NormedSpace ValuativeRel
open scoped Nat

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]

/-- *Valuations of interpolated sums of products of deep-unit powers.* Let {lean}`K` be a finite
extension of $`\mathbb{Q}_p` with absolute ramification index $`e`, $`\rho \ge 0` a radius parameter
and $`\alpha_j` ($`j \in t`) elements with $`v_K(\alpha_j - 1) > \rho + e / (p - 1)`. For a finite
set {lean}`Λ` of integer exponent vectors and coefficients with $`v_K(a_l) \ge \mu`, put
$`x_l = \sum_j l_j \log \alpha_j`, and let {lean}`q` be a positive integer prime to {lean}`p`. If
$`\sum_l a_l x_l^\tau \prod_j \alpha_j^{l_j b} = 0` for every $`\tau < T` and every integer
$`0 \le b < N` not divisible by {lean}`q`, a grid of $`S` points, then for every {lean}`k` and every
integer {lean}`z`

```
v_K(∑_l a_l (x_l ^ k / k!) ∏ⱼ αⱼ ^ (lⱼ z)) ≥ k ρ + μ + (T - k) ((q - 1) e v_p(⌊N / q⌋!) + S ρ).
```

Here $`T - k` and $`q - 1` are natural-number subtractions, truncated at zero. -/
theorem le_normalizedRealAddVal_valuation_sum_mul_prod_zpow {κ : Type*} {t : Finset κ}
    {α : κ → K} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hα : ∀ j ∈ t, ((ρ + absoluteRamificationIndex K p / (p - 1 : ℝ) : ℝ) : WithTop ℝ) <
      (valuation K).normalizedRealAddVal (α j - 1))
    {Λ : Finset (κ → ℤ)} {a : (κ → ℤ) → K} {μ : ℝ}
    (ha : ∀ l ∈ Λ, (μ : WithTop ℝ) ≤ (valuation K).normalizedRealAddVal (a l)) {q : ℕ}
    (hq : p.Coprime q) {N T : ℕ}
    (hzero : ∀ b < N, ¬q ∣ b → ∀ τ < T, ∑ l ∈ Λ,
      a l * (∑ j ∈ t, (l j : K) * log (α j)) ^ τ * ∏ j ∈ t, α j ^ (l j * b) = 0)
    (k : ℕ) (z : ℤ) :
    (((k * ρ + μ + (T - k : ℕ) * ((q - 1 : ℕ) * absoluteRamificationIndex K p *
        padicValNat p (N / q)! + ((range N).filter (¬q ∣ ·)).card * ρ) : ℝ)) : WithTop ℝ) ≤
      (valuation K).normalizedRealAddVal
        (∑ l ∈ Λ, a l * ((∑ j ∈ t, (l j : K) * log (α j)) ^ k / k !) *
        ∏ j ∈ t, α j ^ (l j * z)) := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  set e : ℝ := (absoluteRamificationIndex K p : ℝ) with he_def
  have hP : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hP1 : (p : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt).ne'
  have he : 0 < e := Nat.cast_pos.mpr (absoluteRamificationIndex_pos K p)
  have hc : 1 ≤ (p : ℝ) ^ (ρ / e) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_lt.le) (div_nonneg hρ he.le)
  have hα' (j : κ) (hj : j ∈ t) :
      ‖α j - 1‖ * (p : ℝ) ^ (ρ / e) < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    have h := (padicNormedField_norm_lt_rpow_iff p (α j - 1) _).2 (hα j hj)
    calc ‖α j - 1‖ * (p : ℝ) ^ (ρ / e)
        < (p : ℝ) ^ (-(ρ + e / (p - 1)) / e) * (p : ℝ) ^ (ρ / e) :=
          mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hP _)
      _ = (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
          rw [← Real.rpow_add hP]
          congr 1
          field_simp
          ring
  have ha' (l : κ → ℤ) (hl : l ∈ Λ) : ‖a l‖ ≤ (p : ℝ) ^ (-μ / e) :=
    (padicNormedField_norm_le_rpow_iff p (a l) μ).2 (ha l hl)
  have hfac : ‖(((N / q)! : ℕ) : ℤ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (N / q)! : ℝ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      PadicInt.valuation_natCast, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  have h := norm_sum_mul_prod_zpow_le_mul_norm_factorial_pow hc hα' (by positivity) ha' hq hzero k z
  rw [← padicNormedField_norm_le_rpow_iff p]
  refine h.trans_eq ?_
  have hpow (y : ℝ) (n : ℕ) : ((p : ℝ) ^ y) ^ n = (p : ℝ) ^ (y * n) := by
    rw [Real.rpow_mul hP.le, Real.rpow_natCast]
  rw [hfac, ← Real.rpow_neg hP.le, ← he_def]
  simp only [hpow, ← Real.rpow_sub hP, ← Real.rpow_add hP]
  congr 1
  field_simp
  ring

/-- *Valuations of interpolated sums of products of powers of units.* Let {lean}`K` be a finite
extension of $`\mathbb{Q}_p` with absolute ramification index $`e`, and let $`\alpha_j` ($`j \in t`)
be units of $`\mathcal{O}[K]`, that is, $`v_K(\alpha_j) = 0`. For a radius parameter $`\rho \ge 0`
and a depth {lean}`m` with $`\rho + e / (p - 1) < m + 1`, put
$`M = (\#\mathcal{k}[K] - 1) \, \#\mathcal{k}[K]^m`, so that the powers $`\alpha_j^M` are deep
units. For a finite set {lean}`Λ` of integer exponent vectors and coefficients with
$`v_K(a_l) \ge \mu`, put $`x_l = \sum_j l_j \log(\alpha_j^M)`, and let {lean}`q` be a positive
integer prime to {lean}`p`. If $`\sum_l a_l x_l^\tau \prod_j (\alpha_j^M)^{l_j b} = 0` for every
$`\tau < T` and every integer $`0 \le b < N` not divisible by {lean}`q`, a grid of $`S` points, then
for every {lean}`k` and every integer {lean}`z`

```
v_K(∑_l a_l (x_l ^ k / k!) ∏ⱼ (αⱼ ^ M) ^ (lⱼ z))
  ≥ k ρ + μ + (T - k) ((q - 1) e v_p(⌊N / q⌋!) + S ρ).
```

Here $`T - k` and $`q - 1` are natural-number subtractions, truncated at zero. -/
theorem le_normalizedRealAddVal_valuation_sum_mul_prod_pow_zpow {κ : Type*} {t : Finset κ}
    {α : κ → K}
    (hα : ∀ j ∈ t, (valuation K).normalizedRealAddVal (α j) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ}
    (hm : ρ + absoluteRamificationIndex K p / (p - 1 : ℝ) < m + 1)
    {Λ : Finset (κ → ℤ)} {a : (κ → ℤ) → K} {μ : ℝ}
    (ha : ∀ l ∈ Λ, (μ : WithTop ℝ) ≤ (valuation K).normalizedRealAddVal (a l)) {q : ℕ}
    (hq : p.Coprime q) {N T : ℕ}
    (hzero : ∀ b < N, ¬q ∣ b → ∀ τ < T, ∑ l ∈ Λ,
      a l * (∑ j ∈ t, (l j : K) * log (α j ^ ((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ m))) ^ τ *
        ∏ j ∈ t, (α j ^ ((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ m)) ^ (l j * b) = 0)
    (k : ℕ) (z : ℤ) :
    (((k * ρ + μ + (T - k : ℕ) * ((q - 1 : ℕ) * absoluteRamificationIndex K p *
        padicValNat p (N / q)! + ((range N).filter (¬q ∣ ·)).card * ρ) : ℝ)) : WithTop ℝ) ≤
      (valuation K).normalizedRealAddVal (∑ l ∈ Λ, a l *
        ((∑ j ∈ t, (l j : K) * log (α j ^ ((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ m))) ^ k / k !) *
          ∏ j ∈ t, (α j ^ ((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ m)) ^ (l j * z)) :=
  le_normalizedRealAddVal_valuation_sum_mul_prod_zpow hρ
    (fun j hj ↦ (WithTop.coe_lt_coe.mpr hm).trans_le
      (le_normalizedRealAddVal_valuation_pow_natCard_sub_one_mul_pow_sub_one (hα j hj) m))
    ha hq hzero k z

end TauCeti
