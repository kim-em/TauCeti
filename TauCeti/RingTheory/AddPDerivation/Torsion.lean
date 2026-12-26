/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AddPDerivation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion in rings with an additive $`p`-derivation

An additive $`p`-derivation $`\delta` on a commutative ring $`R` strongly constrains torsion:

* $`\delta` preserves the ideal of elements of finite additive order, since $`n \cdot x = 0` implies
  $`n^2 \cdot \delta(x) = 0`; so $`\delta` descends to the torsion-free quotient
  $`R / \operatorname{scalarTorsionIdeal}(\mathbb{Z}, R)`;
* $`p`-power torsion is nilpotent: $`p^d \cdot x = 0` implies $`x^{p + 1^d} = 0`.

No $`p`-locality is needed here; the consequences for $`p`-local rings are in
{module -checked}`TauCeti.RingTheory.AddPDerivation.PLocal`.

## Main results

* {forward}`TauCeti.AddPDerivation.map_mem_scalarTorsionIdeal`: $`\delta` preserves the torsion
  ideal.
* {forward}`TauCeti.AddPDerivation.natCast_pow_mul_pow_succ_eq_zero`: $`p^{d + 1} \cdot x = 0`
  implies $`p^d \cdot x^{p + 1} = 0`.
* {forward}`TauCeti.AddPDerivation.pow_eq_zero_of_natCast_pow_mul_eq_zero`: $`p^d \cdot x = 0`
  implies $`x^{p + 1^d} = 0`.

## References

* S. Carmeli, T. M. Schlank and L. Yanovski, _Ambidexterity in chromatic homotopy theory_,
  Invent. Math. 228 (2022), §4.1: Propositions 4.1.10 and 4.1.13.
-/

public section

namespace TauCeti

variable {p : ℕ} {R : Type*} [CommRing R]

namespace AddPDerivation

variable [hp : Fact p.Prime] (δ : AddPDerivation p R)
include δ

/-- The value of {lean}`δ` at $`p^{d + 1} \cdot x`, by
{name}`TauCeti.AddPDerivation.map_intCast_mul`. -/
private theorem map_natCast_pow_succ_mul (d k : ℕ) (hk : p = k + 2) (x : R) :
    δ ((p : R) ^ (d + 1) * x) = (p : R) ^ (d + 1) * δ x +
      ((p : R) ^ d - (p : R) ^ (d + (d + 1) * (k + 1))) * x ^ p := by
  have h := δ.map_intCast_mul ((p : ℤ) ^ (d + 1)) x
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : ((p : ℤ) ^ (d + 1) - ((p : ℤ) ^ (d + 1)) ^ p) / p =
      (p : ℤ) ^ d - (p : ℤ) ^ (d + (d + 1) * (k + 1)) := by
    -- `(d + 1) * p = 1 + (d + (d + 1) * (k + 1))`, so `p` divides the numerator exactly.
    have he : ((p : ℤ) ^ (d + 1)) ^ p = p * (p : ℤ) ^ (d + (d + 1) * (k + 1)) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      rw [hk]
      ring
    rw [he, pow_succ', ← mul_sub, Int.mul_ediv_cancel_left _ hp0]
  rw [hq] at h
  push_cast at h
  exact h

/-- If $`p^{d + 1} \cdot x = 0`, then $`p^d \cdot x^{p + 1} = 0`: apply {lean}`δ` to
$`p^{d + 1} \cdot x` and multiply by {lean}`x` (Carmeli, Schlank and Yanovski, proof of Proposition
4.1.10). -/
theorem natCast_pow_mul_pow_succ_eq_zero {x : R} {d : ℕ} (h : (p : R) ^ (d + 1) * x = 0) :
    (p : R) ^ d * x ^ (p + 1) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
  have hδ := δ.map_natCast_pow_succ_mul d k hk x
  rw [h, δ.map_zero] at hδ
  -- The term `p ^ (d + (d + 1) * (k + 1)) * x` contains the factor `p ^ (d + 1) * x`.
  have hsplit : (p : R) ^ (d + (d + 1) * (k + 1)) * x ^ (p + 1) =
      (p : R) ^ (d * (k + 1) + k) * x ^ p * ((p : R) ^ (d + 1) * x) := by
    rw [hk]
    ring
  rw [h, mul_zero] at hsplit
  linear_combination -x * hδ - δ x * h + hsplit

/-- {lean}`p`-power torsion is nilpotent in a ring with an additive {lean}`p`-derivation: if
$`p^d \cdot x = 0` then $`x^{p + 1^d} = 0` (Carmeli, Schlank and Yanovski, Proposition 4.1.10). -/
theorem pow_eq_zero_of_natCast_pow_mul_eq_zero {x : R} {d : ℕ} (h : (p : R) ^ d * x = 0) :
    x ^ (p + 1) ^ d = 0 := by
  induction d generalizing x with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', pow_mul]
    exact ih (δ.natCast_pow_mul_pow_succ_eq_zero h)

/-- If $`n \cdot x = 0` for an integer {lean}`n`, then {lean}`n ^ 2 * δ x = 0`: by
{name}`TauCeti.AddPDerivation.map_intCast_mul`, {lean}`n * δ x` is a multiple of $`x^p`, which
{lean}`n` kills (compare Carmeli, Schlank and Yanovski, proof of Proposition 4.1.13). -/
theorem intCast_sq_mul_eq_zero {x : R} {n : ℤ} (h : (n : R) * x = 0) : (n : R) ^ 2 * δ x = 0 := by
  have hδ := δ.map_intCast_mul n x
  rw [h, δ.map_zero] at hδ
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  have hxp : x ^ p = x ^ k * x := by rw [hk, pow_succ]
  set c : R := (((n - n ^ p) / p : ℤ) : R)
  linear_combination (-(n : R)) * hδ - c * x ^ k * h - c * n * hxp

/-- An additive {lean}`p`-derivation preserves the ideal of elements of finite additive order
(Carmeli, Schlank and Yanovski, Proposition 4.1.13, there for {lean}`p`-local rings). Hence it
induces an additive {lean}`p`-derivation
{name (scope := "TauCeti.RingTheory.AddPDerivation.Quotient")}`TauCeti.AddPDerivation.quotient`
of {lean}`δ`, for the ideal {lean}`scalarTorsionIdeal ℤ R`, on the torsion-free quotient,
compatible with the quotient map. -/
theorem map_mem_scalarTorsionIdeal {x : R} (hx : x ∈ scalarTorsionIdeal ℤ R) :
    δ x ∈ scalarTorsionIdeal ℤ R := by
  obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_iff_zsmul_eq_zero.mp
    (mem_scalarTorsionIdeal_int_iff.mp hx))
  refine mem_scalarTorsionIdeal_int_iff.mpr (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
    ⟨n ^ 2, pow_ne_zero 2 hn, ?_⟩)
  rw [zsmul_eq_mul] at hnx ⊢
  rw [Int.cast_pow]
  exact δ.intCast_sq_mul_eq_zero hnx

end AddPDerivation

end TauCeti
