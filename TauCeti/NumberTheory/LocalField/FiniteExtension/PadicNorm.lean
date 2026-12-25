/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.RealAddValuation
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic norm of a finite extension of $`\mathbb{Q}_p`

Let $`K` be a finite extension of $`\mathbb{Q}_p`, presented as a nonarchimedean local field with a
{name (full := TauCeti.FinitePadicExtension)}`FinitePadicExtension` structure for $`K` and $`p`,
with absolute ramification index $`e` and normalized additive valuation $`v_K`, so that
$`v_K(p) = e`. The analytic estimates of the $`p`-adic method of linear
forms in logarithms are proved for a normed field extension of $`\mathbb{Q}_p`, in which the norm of
$`p` is $`p^{-1}`, while their arithmetic consumers measure the same quantities by $`v_K`. This file
supplies the norm that connects the two: the spectral norm of $`K/\mathbb{Q}_p`
({name}`TauCeti.algebraicExtensionNormedField`), which extends the norm of $`\mathbb{Q}_p` and
satisfies

$`\|x\| = p^{-v_K(x) / e}`.

Its topology is the given topology of $`K` only propositionally
({name}`TauCeti.algebraicExtensionNormedFieldTopology_eq`). The normed field
{forward}`TauCeti.padicNormedField` (applied to $`K` and $`p`) replaces it by the given topology, so
that the two agree definitionally: the exponential and logarithm series of $`K`, which depend only
on the topology, are then the same for the norm as for the valuation, and normed estimates for them
apply verbatim in the valuation setting.

Consequently a norm bound $`\|x\| \le p^{-r / e}` is the valuation bound $`r \le v_K(x)`, read in
the real-valued valuation {name}`Valuation.normalizedRealAddVal` of {name}`ValuativeRel.valuation`
of $`K`, with $`v_K(0) = \top`.

The structures are named definitions rather than global instances, so that installing them is
always local; they are meant to be used as {tactic}`letI := padicNormedField K p`.

## Main definitions

* {forward}`TauCeti.padicNormedField`: the spectral norm of $`K/\mathbb{Q}_p`, with the given
  topology of $`K`.
* {forward}`TauCeti.padicNormedAlgebra`: the resulting normed $`\mathbb{Q}_p`-algebra structure.

## Main results

* {forward}`TauCeti.padicNormedField_norm_le_norm_iff`: the norm induces the order of the valuation.
* {forward}`TauCeti.mem_unitFiltration_one_iff_padicNormedField_norm_sub_one_lt_one`:
  the principal units are the units whose distance from one is strictly less than one.
* {forward}`TauCeti.padicNormedField_norm_algebraMap`: the norm extends the norm of $`\mathbb{Q}_p`.
* {forward}`TauCeti.norm_eq_algebraicExtensionNormedField_norm_padic`: a caller's norm on an
  algebraic normed extension of $`\mathbb{Q}_p` coincides with the spectral norm.
* {forward}`TauCeti.padicNormedField_norm_eq_rpow`: $`\|x\| = p^{-v_K(x) / e}` for $`x \ne 0`.
* {forward}`TauCeti.padicNormedField_norm_le_rpow_iff`,
  {forward}`TauCeti.padicNormedField_norm_lt_rpow_iff`:
  $`\|x\| \le p^{-r / e} \leftrightarrow r \le v_K(x)`, and the strict form.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, §§4–6.
* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter II, §2.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti

section CallerNorm

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]

/-- The norm on an algebraic normed extension of $`\mathbb{Q}_p` is the spectral norm for the
normalized absolute value on $`\mathbb{Q}_p`. -/
theorem norm_eq_algebraicExtensionNormedField_norm_padic (x : K) :
    ‖x‖ = @norm K (algebraicExtensionNormedField ℚ_[p] K).toNorm x := by
  refine algebraicExtensionNormedField_norm_unique ℚ_[p]
    (f := NormedField.toAbsoluteValue K) (fun a ↦ ?_) x
  rw [NormedField.toAbsoluteValue_apply, norm_algebraMap', ← coe_nnNorm,
    ← Padic.normalizedAbsoluteValue_eq_nnnorm p a]
  norm_cast

end CallerNorm

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The normed-field structure on a finite extension {lean}`K` of $`\mathbb{Q}_p` given by the
spectral norm of $`K/\mathbb{Q}_p`,
$`\operatorname{algebraicExtensionNormedField}(\mathbb{Q}_p, K)`, with its topology replaced by the
given topology of {lean}`K`, which it equals, so that the two agree definitionally. -/
@[expose, implicit_reducible]
def padicNormedField : NormedField K :=
  letI N := algebraicExtensionNormedField ℚ_[p] K
  { N with
    toMetricSpace :=
      N.toMetricSpace.replaceTopology (algebraicExtensionNormedFieldTopology_eq ℚ_[p] K).symm }

/-- The norm of {lean}`padicNormedField K p` is the spectral norm of $`K/\mathbb{Q}_p`. -/
theorem padicNormedField_norm_def (x : K) :
    @norm K (padicNormedField K p).toNorm x =
      @norm K (algebraicExtensionNormedField ℚ_[p] K).toNorm x := (rfl)

variable {K} in
/-- The {lean}`p`-adic norm of a finite extension {lean}`K` of $`\mathbb{Q}_p` induces the order of
the valuation. -/
theorem padicNormedField_norm_le_norm_iff (x y : K) :
    letI := padicNormedField K p
    ‖x‖ ≤ ‖y‖ ↔ valuation K x ≤ valuation K y := by
  rw [padicNormedField_norm_def, padicNormedField_norm_def,
    ← vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] x y, (valuation K).vle_iff_le]

variable {K} in
/-- A unit belongs to the principal unit group exactly when its distance from one in the
spectral norm is strictly less than one. -/
theorem mem_unitFiltration_one_iff_padicNormedField_norm_sub_one_lt_one (u : Kˣ) :
    letI := padicNormedField K p
    u ∈ unitFiltration K 1 ↔ ‖(u : K) - 1‖ < 1 := by
  let _ := padicNormedField K p
  rw [unitFiltration_one, ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring (valuation K)).lt_one_iff_lt_one]
  simpa only [norm_one, map_one] using
    (lt_iff_lt_of_le_iff_le (padicNormedField_norm_le_norm_iff p 1 ((u : K) - 1))).symm

variable {K} in
/-- The {lean}`p`-adic norm of a finite extension {lean}`K` of $`\mathbb{Q}_p` extends the norm of
$`\mathbb{Q}_p`. -/
-- Not `@[simp]`: `simp` already rewrites the left-hand side through
-- `algebraicExtensionNormedField_norm_algebraMap`, so `simpNF` rejects the attribute.
theorem padicNormedField_norm_algebraMap (a : ℚ_[p]) :
    letI := padicNormedField K p
    ‖algebraMap ℚ_[p] K a‖ = ‖a‖ := by
  rw [padicNormedField_norm_def, algebraicExtensionNormedField_norm_algebraMap, ← coe_nnNorm,
    ← Padic.normalizedAbsoluteValue_eq_nnnorm p a]
  norm_cast

variable {K} in
/-- *The {lean}`p`-adic norm in terms of the valuation.* For nonzero {lean}`x` in a finite extension
{lean}`K` of $`\mathbb{Q}_p` with absolute ramification index $`e`, $`\|x\| = p^{-v_K(x) / e}`. -/
theorem padicNormedField_norm_eq_rpow {x : K} (hx : x ≠ 0) :
    letI := padicNormedField K p
    ‖x‖ = (p : ℝ) ^ (-((WithZero.log (normalizedValuationWithZero K x) : ℤ) : ℝ) /
      absoluteRamificationIndex K p) := by
  let _ := padicNormedField K p
  have := FinitePadicExtension.charZero K p
  have hP : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : absoluteRamificationIndex K p ≠ 0 := (absoluteRamificationIndex_pos K p).ne'
  have hm : (normalizedValuation K (Units.mk0 x hx)).toAdd =
      WithZero.log (normalizedValuationWithZero K x) := by
    have h := normalizedValuationWithZero_coe (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    rw [h, ← WithZero.toAdd_unzero_eq_log WithZero.coe_ne_zero, WithZero.unzero_coe]
  -- `x ^ e` and `p ^ v_K(x)` have the same valuation `e v_K(x)`, hence the same norm.
  have hval : valuation K (x ^ absoluteRamificationIndex K p) =
      valuation K ((p : K) ^ WithZero.log (normalizedValuationWithZero K x)) := by
    have h := (toAdd_normalizedValuation_eq_iff_valuation_eq
      (Units.mk0 x hx ^ absoluteRamificationIndex K p)
      (Units.mk0 (p : K) hp ^ WithZero.log (normalizedValuationWithZero K x))).mp (by
        rw [map_pow, map_zpow, toAdd_pow, toAdd_zpow, hm, toAdd_normalizedValuation_natCast,
          ← absoluteRamificationIndex_eq_natCastValuation, smul_eq_mul, nsmul_eq_mul, mul_comm])
    simpa using h
  have hnorm : ‖x‖ ^ absoluteRamificationIndex K p =
      (p : ℝ)⁻¹ ^ WithZero.log (normalizedValuationWithZero K x) := by
    have h : ‖x ^ absoluteRamificationIndex K p‖ =
        ‖(p : K) ^ WithZero.log (normalizedValuationWithZero K x)‖ :=
      le_antisymm ((padicNormedField_norm_le_norm_iff p _ _).2 hval.le)
        ((padicNormedField_norm_le_norm_iff p _ _).2 hval.ge)
    rwa [norm_pow, norm_zpow, ← map_natCast (algebraMap ℚ_[p] K),
      padicNormedField_norm_algebraMap, Padic.norm_p] at h
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg x) he, hnorm, ← Real.rpow_neg_one,
    ← Real.rpow_intCast, ← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le]
  congr 1
  ring

variable {K} in
/-- *Norm bounds are valuation bounds.* In a finite extension {lean}`K` of $`\mathbb{Q}_p` with
absolute ramification index $`e`, $`\|x\| \le p^{-r / e}` exactly when $`r \le v_K(x)`, for every
real {lean}`r`. For $`x = 0` both sides hold, with $`v_K(0) = \top`. -/
theorem padicNormedField_norm_le_rpow_iff (x : K) (r : ℝ) :
    letI := padicNormedField K p
    ‖x‖ ≤ (p : ℝ) ^ (-r / absoluteRamificationIndex K p) ↔
      (r : WithTop ℝ) ≤ (valuation K).normalizedRealAddVal x := by
  let _ := padicNormedField K p
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, AddValuation.map_zero]
    simp only [le_top, iff_true]
    positivity
  have he : (0 : ℝ) < absoluteRamificationIndex K p :=
    Nat.cast_pos.mpr (absoluteRamificationIndex_pos K p)
  rw [padicNormedField_norm_eq_rpow p hx, normalizedRealAddVal_valuation_of_ne_zero hx,
    WithTop.coe_le_coe,
    Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt),
    div_le_div_iff_of_pos_right he, neg_le_neg_iff]

variable {K} in
/-- *Strict norm bounds are strict valuation bounds.* In a finite extension {lean}`K` of
$`\mathbb{Q}_p` with absolute ramification index $`e`, $`\|x\| < p^{-r / e}` exactly when
$`r < v_K(x)`, for every real {lean}`r`. For $`x = 0` both sides hold, with $`v_K(0) = \top`. -/
theorem padicNormedField_norm_lt_rpow_iff (x : K) (r : ℝ) :
    letI := padicNormedField K p
    ‖x‖ < (p : ℝ) ^ (-r / absoluteRamificationIndex K p) ↔
      (r : WithTop ℝ) < (valuation K).normalizedRealAddVal x := by
  let _ := padicNormedField K p
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, AddValuation.map_zero]
    simp only [WithTop.coe_lt_top, iff_true]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have he : (0 : ℝ) < absoluteRamificationIndex K p :=
    Nat.cast_pos.mpr (absoluteRamificationIndex_pos K p)
  rw [padicNormedField_norm_eq_rpow p hx, normalizedRealAddVal_valuation_of_ne_zero hx,
    WithTop.coe_lt_coe,
    Real.rpow_lt_rpow_left_iff (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt),
    div_lt_div_iff_of_pos_right he, neg_lt_neg_iff]

/-- The normed $`\mathbb{Q}_p`-algebra structure on a finite extension {lean}`K` of $`\mathbb{Q}_p`
given by the {lean}`p`-adic norm {lean}`padicNormedField K p` and the algebra structure of
{lean}`FinitePadicExtension K p`. Its underlying algebra is definitionally that of
{lean}`FinitePadicExtension K p`. -/
@[expose, implicit_reducible]
def padicNormedAlgebra :
    letI := padicNormedField K p
    NormedAlgebra ℚ_[p] K :=
  letI := padicNormedField K p
  { FinitePadicExtension.toAlgebra K p with
    norm_smul_le a x := by
      rw [Algebra.smul_def, norm_mul, padicNormedField_norm_algebraMap] }

end TauCeti
