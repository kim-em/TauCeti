/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Valuation.NormNormalization
import TauCeti.RingTheory.RootsOfUnity.Ultrametric
import scripts.DocRoles

set_option doc.verso true

/-!
# Distance from $`1` of powers of prime-power roots of unity

In an ultrametric normed field $`K`, a primitive $`p^{h + 1}`-th root of unity $`\zeta` (with $`p`
prime) satisfies $`\|\zeta - 1\|^{\varphi}(p^{h + 1}) = \|p\|`
({name}`IsPrimitiveRoot.norm'_sub_one_pow_totient_prime_pow`). For any nonzero $`j` with
{forward_lean}`Nat.factorization j p ≤ h`, the power $`\zeta^j` is a primitive
{forward_lean}`p ^ (h - Nat.factorization j p + 1)`-th root of unity, which gives the exact power
identity $`\|\zeta^j - 1\| = \|\zeta - 1\|^{p^{\operatorname{factorization}(j, p)}}`
({name}`IsPrimitiveRoot.norm'_pow_sub_one_eq_pow`, in
{module}`TauCeti.RingTheory.RootsOfUnity.Ultrametric`).

Consequently, if $`\zeta^{p^h} = 1` and $`\|p\| < c \le \|\zeta - 1\|^m`, then
$`c \le \|\zeta^j - 1\|` for all $`1 \le j \le m`
({name}`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`, in the same module). This file gives
the equivalent additive-valuation formulation for {name}`AddValuation.ofNorm`.

## Main results

* {forward}`AddValuation.ofNorm_pow_sub_one_le`: writing $`v_b` for {name}`AddValuation.ofNorm`
  with base $`b`, $`v_b(\zeta^j - 1) \le \rho` whenever $`1 < b`, $`p` is prime,
  $`\zeta^{p^h} = 1`, $`1 \le j \le m`, $`\rho < v_b(p)`, and $`v_b(\zeta - 1) \le \rho / m`.

## Provenance

Adapted from the source's lemma on powers of a primitive root of unity minus one and
the source's general upper bound lemma for such powers in
[grh/src/Lib/General/NumberTheory/GaussValuation.lean][GaussValuation] of
https://github.com/lsernau/grh-lean (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`\operatorname{intQpBar}(\mathcal{l})` to arbitrary ultrametric normed
fields $`K` and formulated both directly in terms of norms and via {name}`AddValuation.ofNorm`.

[GaussValuation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/GaussValuation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Additive-valuation form of {name}`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`: in an
ultrametric normed field, if $`1 < b`, {lean}`p` is prime, $`\zeta^{p^h} = 1`, $`1 \le j \le m`,
{lean}`ρ < AddValuation.ofNorm b hb (p : K)`, and
{lean}`AddValuation.ofNorm b hb (ζ - 1) ≤ ((ρ / m : ℝ) : WithTop ℝ)`, then
{lean}`AddValuation.ofNorm b hb (ζ ^ j - 1) ≤ ρ`. -/
theorem AddValuation.ofNorm_pow_sub_one_le {b : ℝ} (hb : 1 < b) {p h m j : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : ζ ^ p ^ h = 1) (hj : 1 ≤ j) (hjm : j ≤ m) {ρ : ℝ}
    (hρ : (ρ : WithTop ℝ) < AddValuation.ofNorm b hb (p : K))
    (hζρ : AddValuation.ofNorm b hb (ζ - 1) ≤ ((ρ / m : ℝ) : WithTop ℝ)) :
    AddValuation.ofNorm b hb (ζ ^ j - 1) ≤ (ρ : WithTop ℝ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : ‖(p : K)‖ < b ^ (-ρ) := (AddValuation.coe_lt_ofNorm_iff hb).1 hρ
  have hζ_le : b ^ (-(ρ / m)) ≤ ‖ζ - 1‖ := (AddValuation.ofNorm_le_coe_iff hb).1 hζρ
  have hζc : b ^ (-ρ) ≤ ‖ζ - 1‖ ^ m := by
    calc b ^ (-ρ) = (b ^ (-(ρ / m))) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, neg_mul, div_mul_cancel₀ _ hm0]
      _ ≤ ‖ζ - 1‖ ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hζ_le m
  exact (AddValuation.ofNorm_le_coe_iff hb).2
    (TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one hp hζ hj hjm hc hζc)
