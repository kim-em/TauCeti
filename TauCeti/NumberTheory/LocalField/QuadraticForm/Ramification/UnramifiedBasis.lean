/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.Basic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Defect.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Quadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral basis of $`K(\sqrt{u})` for a unit of maximal quadratic defect

Let $`K` be a nonarchimedean local field with $`2 \ne 0`, $`\pi` a uniformizer, $`e = v_K(2)`, and
$`u` a unit of $`\mathcal{O}[K]` of maximal defect exponent $`\delta(u) = 2e`, that is
$`\mathfrak{d}(u) = 4 \mathcal{O}[K]`. Such a $`u` is not a square, and $`K(\sqrt{u})/K` is the
unramified quadratic extension. An attained square approximation $`b^2` of $`u`, with
$`v_K(u - b^2) = 2e`, gives the element $`\omega = (\sqrt{u} - b)/\pi^e`. It is a root of
$`X^2 + (2b/\pi^e) X + (b^2 - u)/\pi^{2e}`, whose coefficients are integral and whose discriminant
$`4u/\pi^{2e}` is a unit. Hence $`(1, \omega)` is a basis of $`\mathcal{O}[K(\sqrt{u})]` over
$`\mathcal{O}[K]`, by {name}`TauCeti.exists_basis_integerRing_of_sq_eq_of_isUnit_discrim`.

In odd residue characteristic $`e = 0`, every nonsquare unit has defect exponent $`0`, and the
statement gives the basis $`(1, \sqrt{u} - b)` for some $`b` with $`u - b^2` a unit. The trace and
norm of $`\omega` are $`\operatorname{Tr} \omega = -2b/\pi^e` and $`N \omega = (b^2 - u)/\pi^{2e}`,
and the unit norms from $`K(\sqrt{u})` are read off this basis by
{name}`Module.Basis.exists_norm_eq_iff_of_integerRing`.

## Main results

* {forward}`TauCeti.exists_basis_integerRing_of_defectExponent_eq_two_mul_natCastValuation`: the
  basis $`(1, (\sqrt{u} - b)/\pi^e)`, with its trace and norm.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §63A.
-/

public section

open ValuativeRel

namespace TauCeti

/-- The discriminant $`t^2 - 4c` of the integral coefficients $`t = 2b/s`, $`c = (b^2 - u)/s^2` is a
unit, when $`2` has the valuation of $`s \ne 0` and {lean}`u` has valuation $`1`. -/
private theorem isUnit_sq_sub_four_mul_of_valuation_two {K : Type*} [Field K] [ValuativeRel K]
    {s u b : K} (hs : s ≠ 0) (hu : valuation K u = 1) (hv2 : valuation K 2 = valuation K s)
    {t c : 𝒪[K]} (ht : (t : K) = 2 * b / s) (hc : (c : K) = (b ^ 2 - u) / s ^ 2) :
    IsUnit (t ^ 2 - 4 * c) := by
  refine (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation K))).mpr ?_
  have hval : ((t ^ 2 - 4 * c : 𝒪[K]) : K) = 2 ^ 2 * u / s ^ 2 := by
    have h4 : ((4 : 𝒪[K]) : K) = 4 := map_ofNat (algebraMap 𝒪[K] K) 4
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, MulMemClass.coe_mul, h4, ht, hc]
    field_simp
    ring
  rw [Algebra.algebraMap_ofSubsemiring_apply, hval, map_div₀, map_mul, hu, mul_one, map_pow,
    map_pow, hv2]
  exact div_self (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hs))

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Algebra.IsQuadraticExtension K L]

/-- *The integral basis of $`K(\sqrt{u})` for a unit of maximal defect* (O'Meara §63A). Let
{lean}`π` be a uniformizer of {lean}`K`, $`e = v_K(2)`, {lean}`u` a unit of $`\mathcal{O}[K]` with
defect exponent $`2e`, and $`x \in L` a square root of {lean}`u`. Then there is $`b \in K` with
$`v_K(u - b^2) = 2e` such that $`(1, \omega)`, $`\omega = (x - b)/\pi^e`, is a basis of
$`\mathcal{O}[L]` over $`\mathcal{O}[K]`, with $`\operatorname{Tr} \omega = -2b/\pi^e` and
$`N \omega = (b^2 - u)/\pi^{2e}`. -/
theorem exists_basis_integerRing_of_defectExponent_eq_two_mul_natCastValuation
    (h2 : (2 : K) ≠ 0) {π : 𝒪[K]} (hπ : Irreducible π) {u : Kˣ} (hu : valuation K (u : K) = 1)
    (hd : defectExponent u = ((2 * natCastValuation K 2 h2 : ℕ) : ℤ)) {x : L}
    (hx2 : x ^ 2 = algebraMap K L u) :
    ∃ b : K, valuation K ((u : K) - b ^ 2) =
        valuation K (π : K) ^ (2 * natCastValuation K 2 h2) ∧
      ∃ B : Module.Basis (Fin 2) 𝒪[K] 𝒪[L], B 0 = 1 ∧
        (B 1 : L) = (x - algebraMap K L b) / algebraMap K L ((π : K) ^ natCastValuation K 2 h2) ∧
        Algebra.trace K L (B 1 : L) = -(2 * b / (π : K) ^ natCastValuation K 2 h2) ∧
        Algebra.norm K (B 1 : L) = (b ^ 2 - u) / (π : K) ^ (2 * natCastValuation K 2 h2) := by
  set e := natCastValuation K 2 h2
  have hsq := not_isSquare_of_defectExponent_eq hd
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hvπ : valuation K (π : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have hπe : (π : K) ^ e ≠ 0 := pow_ne_zero e hπ0
  have hx := notMem_range_algebraMap_of_sq_eq_of_not_isSquare
    (Units.isSquare_coe_iff.not.mpr hsq) hx2
  -- An attained approximation `b²` of `u`, of order `2e`.
  obtain ⟨b, y, hy, hyd⟩ := exists_defectExponent_eq hsq
  rw [hd, WithTop.coe_inj] at hyd
  have hyv : valuation K (y : K) = valuation K (π : K) ^ (2 * e) := by
    have h := (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
      (normalizedValuation_irreducible hπ) _ y).mp hyd
    simpa only [Units.val_mk0, zpow_natCast] using h
  refine ⟨b, hy ▸ hyv, ?_⟩
  have hv2 : valuation K 2 = valuation K (π : K) ^ e := by
    simpa using valuation_natCast_eq_pow hπ 2 h2
  -- `b` is integral, since `b² = u - (u - b²)` with both terms integral.
  have hyle : valuation K (y : K) ≤ 1 := hyv ▸ pow_le_one₀ zero_le
    (Valuation.integer.v_irreducible_lt_one (v := valuation K) hπ).le
  have hb : valuation K b ≤ 1 := valuation_le_one_of_sub_sq_le_one hu.le (hy ▸ hyle)
  -- The coefficients `t = 2b/π^e` and `c = (b² - u)/π^{2e}` are integral.
  have htv : valuation K (2 * b / (π : K) ^ e) = valuation K b := by
    rw [map_div₀, map_mul, hv2, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hvπ)]
  have hcv : valuation K ((b ^ 2 - u) / (π : K) ^ (2 * e)) = 1 := by
    rw [map_div₀, ← neg_sub, Valuation.map_neg, ← hy, hyv, map_pow,
      div_self (pow_ne_zero _ hvπ)]
  let t : 𝒪[K] := ⟨2 * b / (π : K) ^ e, htv.le.trans hb⟩
  let c : 𝒪[K] := ⟨(b ^ 2 - u) / (π : K) ^ (2 * e), hcv.le⟩
  -- The discriminant `t² - 4c = 4u/π^{2e}` is a unit.
  have hdisc : IsUnit (t ^ 2 - 4 * c) :=
    isUnit_sq_sub_four_mul_of_valuation_two hπe hu (hv2.trans (map_pow _ _ _).symm) rfl
      (by rw [← pow_mul'])
  obtain ⟨B, h0, h1, htr, hn⟩ := exists_basis_integerRing_of_sq_eq_of_isUnit_discrim
    (s := (π : K) ^ e) (t := t) (c := c) hx hx2 (mul_div_cancel₀ (2 * b) hπe).symm
    (by rw [← pow_mul, mul_comm e 2]; exact (mul_div_cancel₀ _ (pow_ne_zero _ hπ0)).symm) hdisc
  exact ⟨B, h0, h1, htr, hn⟩

end TauCeti
