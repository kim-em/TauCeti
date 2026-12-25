/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.NormNormalization
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.RootsOfUnity.Ultrametric
import scripts.DocRoles

set_option doc.verso true

/-!
# Values of the normalized valuation on the algebraic p-adic field

The existing {name}`AddValuation.ofNorm` at base $`p` is normalized by $`v(p) = 1`. A primitive
$`p^h`-th root of unity has $`v(\zeta - 1) = 1 / \varphi(p^h)` for every positive exponent $`h`.

## Main results

* {forward}`PadicAlgCl.ofNorm_p`: the normalization at $`p`.
* {forward}`PadicAlgCl.ofNorm_eq_half_of_sq_eq_prime`: a square root of $`p` has valuation one half.
* {forward}`PadicAlgCl.ofNorm_sub_one`: the valuation of a shifted primitive prime-power root.

## Provenance

{forward}`PadicAlgCl.ofNorm_sub_one` adapts the grh-lean lemma on the $`\ell`-adic valuation of
$`\zeta - 1` for a primitive root of unity $`\zeta` in
[src/Lib/General/NumberTheory/GaussValuation.lean][GaussValuation] and the grh-lean lemma expressing
the $`\ell`-adic valuation of $`\zeta - 1` through the root radius in
[src/New/Congruences/Selmer/RootsOfUnity.lean][RootsOfUnity] in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). The primitive-root formula uses the existing norm formula and the untruncated
base-$`p` valuation.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., GTM 83, Chapters 1–2.

[GaussValuation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/GaussValuation.lean
[RootsOfUnity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/RootsOfUnity.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section
namespace PadicAlgCl

variable (p : ℕ) [Fact p.Prime]

/-- The base-{lean}`p` additive valuation of {lean}`p` is one. -/
@[simp]
theorem ofNorm_p :
    AddValuation.ofNorm (p : ℝ) (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
      (p : PadicAlgCl p) = 1 := by
  rw [← WithTop.coe_one, AddValuation.ofNorm_eq_coe_iff, Real.rpow_neg_one,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_extends, Padic.norm_p]

variable {p} in
/-- A square root of the residue prime has normalized additive valuation one half. -/
theorem ofNorm_eq_half_of_sq_eq_prime {a : PadicAlgCl p} (ha : a ^ 2 = p) :
    AddValuation.ofNorm (p : ℝ) (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) a =
      ((1 / 2 : ℝ) : WithTop ℝ) := by
  let v := AddValuation.ofNorm (R := PadicAlgCl p) (p : ℝ)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hv : v (a ^ 2) = ((1 : ℝ) : WithTop ℝ) := by
    simpa only [ha, WithTop.coe_one] using (ofNorm_p p)
  simpa [v] using v.eq_div_of_map_pow_eq_coe (n := 2) (by decide) hv

/-- The base-{lean}`p` additive valuation of a primitive $`p^h`-th root minus one is
$`1 / \varphi(p^h)` for $`h \ge 1`. -/
theorem ofNorm_sub_one {h : ℕ} (hh : 1 ≤ h) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ h)) :
    AddValuation.ofNorm (p : ℝ) (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
      (ζ - 1) = ((Nat.totient (p ^ h) : ℝ)⁻¹ : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hφ := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos (k + 1))
  rw [AddValuation.ofNorm_eq_coe_iff,
    ← Real.pow_rpow_inv_natCast (norm_nonneg (ζ - 1)) hφ.ne',
    hζ.norm'_sub_one_pow_totient_prime_pow,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_extends, Padic.norm_p,
    Real.inv_rpow (Nat.cast_nonneg p), ← Real.rpow_neg (Nat.cast_nonneg p)]

end PadicAlgCl
