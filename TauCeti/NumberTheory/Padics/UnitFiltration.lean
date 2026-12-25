/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic unit filtration in terms of the norm

For $`i \ge 1`, the unit filtration $`U(\mathbb{Q}_p,i)` of the local field $`\mathbb{Q}_p`, whose
absolute ramification index is one, is the closed disc $`\|x - 1\| \le p^{-i}` about $`1` for
Mathlib's $`p`-adic norm. Together with the results of
{module -checked}`TauCeti.NumberTheory.Padics.Exp.Disc`, this is the input for the logarithm on the
principal units $`1 + q\mathbb{Z}_p`, with $`q = p` for odd $`p` and $`q = 4` for $`p = 2`, in
{module -checked}`TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm`.

When the depth $`i` satisfies $`1 < (p - 1) \cdot i`, that is, $`i \ge 1` for odd $`p` and
$`i \ge 2` for $`p = 2`, this disc lies inside the open disc of radius $`p^{-1 / (p - 1)}`
({name (scope := "TauCeti.NumberTheory.Padics.Distribution.Amice.Norm")}`TauCeti.zpow_neg_lt_amiceRadius_zero`).
The norm, inverse and homomorphism identities of the exponential and logarithm on these discs are
therefore the cases of
{name (scope := "TauCeti.NumberTheory.Padics.Exp.Disc")}`TauCeti.norm_exp_sub_one_of_norm_lt`,
{name (scope := "TauCeti.NumberTheory.Padics.Exp.Disc")}`TauCeti.norm_log_of_norm_sub_one_lt`,
{name (scope := "TauCeti.NumberTheory.Padics.Exp.Disc")}`TauCeti.log_exp_of_norm_lt`,
{name (scope := "TauCeti.NumberTheory.Padics.Exp.Disc")}`TauCeti.exp_log_of_norm_sub_one_lt` and
{name (scope := "TauCeti.NumberTheory.Padics.Exp.Disc")}`TauCeti.log_mul_of_norm_sub_one_lt` given
by that inequality.

The depth-zero step $`U(\mathbb{Q}_p,0)`, the image of $`\mathbb{Z}_p^x` in $`\mathbb{Q}_p^x`, is
the unit circle $`\|x\| = 1`.

## Main results

* {forward}`Padic.mem_unitFiltration_iff_norm_sub_one_le`: the unit filtration $`U(\mathbb{Q}_p,i)`
  is the disc $`\|x - 1\| \le p^{-i}`.
* {forward}`Padic.mem_unitFiltration_zero_iff_norm_eq_one`: the depth-zero step $`U(\mathbb{Q}_p,0)`
  consists of the units of norm one.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, Proposition (5.5).
-/

public section

open ValuativeRel

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- A unit of $`\mathbb{Q}_p` lies in the unit filtration $`U(\mathbb{Q}_p,i)`, $`i \ge 1`, exactly
when $`\|x - 1\| \le p^{-i}`. -/
theorem mem_unitFiltration_iff_norm_sub_one_le {i : ℕ} (hi : i ≠ 0) {x : ℚ_[p]ˣ} :
    x ∈ TauCeti.unitFiltration ℚ_[p] i ↔ ‖(x : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
  rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le hi
    (TauCeti.Padic.irreducible_natCast_self p), valuation_le_valuation_natCast_pow_iff]

/-- A unit of $`\mathbb{Q}_p` lies in the depth-zero step $`U(\mathbb{Q}_p,0)` of the unit
filtration, that is, is a unit of $`\mathbb{Z}_p`, exactly when it has norm one. -/
theorem mem_unitFiltration_zero_iff_norm_eq_one {x : ℚ_[p]ˣ} :
    x ∈ TauCeti.unitFiltration ℚ_[p] 0 ↔ ‖(x : ℚ_[p])‖ = 1 := by
  rw [TauCeti.mem_unitFiltration_zero, ← map_one (ValuativeRel.valuation ℚ_[p]),
    valuation_eq_valuation_iff_norm_eq, norm_one]

end Padic

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- Under the inclusion of integral units in $`\mathbb{Q}_p^x`, the level-{lean}`n` principal units
are exactly the local-field unit filtration at depth {lean}`n`, including depth zero. -/
theorem map_unitsPrincipal_eq_unitFiltration (n : ℕ) :
    (unitsPrincipal p n).map (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom) =
      unitFiltration ℚ_[p] n := by
  have hmem (u : ℤ_[p]ˣ) :
      Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u ∈ unitFiltration ℚ_[p] n ↔
        u ∈ unitsPrincipal p n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Padic.mem_unitFiltration_zero_iff_norm_eq_one, unitsPrincipal_zero]
      simp only [Subgroup.mem_top, iff_true]
      exact (PadicInt.norm_coe _).trans (PadicInt.norm_units u)
    · rw [Padic.mem_unitFiltration_iff_norm_sub_one_le hn, mem_unitsPrincipal_iff_norm,
        PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
      rfl
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun u hu ↦ (hmem u).2 hu) fun x hx ↦ ?_
  have hnorm := Padic.mem_unitFiltration_zero_iff_norm_eq_one.mp
    (unitFiltration_antitone (Nat.zero_le n) hx)
  have heq : Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (PadicInt.mkUnits hnorm) = x :=
    PadicInt.units_map_coe_ringHom_mkUnits hnorm
  exact ⟨PadicInt.mkUnits hnorm, (hmem _).1 (heq.symm ▸ hx), heq⟩

end TauCeti
