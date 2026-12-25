/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.DenominatorBudget
public import TauCeti.NumberTheory.ThetaLift.LocalDefectBudget
public import TauCeti.NumberTheory.ThetaLift.TwistAllowance
import scripts.DocRoles

set_option doc.verso true

/-!
# The constants of the denominator bound

The denominator bound for theta lifts charges, at each prime $`\mathcal{l}`, four primewise
constants:

* the local loss $`\operatorname{loc}_\ell`, which is {name}`TauCeti.ThetaLift.localDefectBound`;
* the twist allowance $`e'_{\mathcal{l}}`, which is {name}`TauCeti.ThetaLift.twistAllowance`;
* the error term $`e_{\mathcal{l}}`, which is {name}`TauCeti.ThetaLift.denominatorError`, built from
  the odd class bound $`o_D` and the reduction group order $`n_{\mathrm{GL}}`;
* the multiplicity $`v_\ell(n_{\mathrm{GL}})`.

This file collects the numerical parameters of the data that these constants read
({forward}`TauCeti.ThetaLift.ClearingParameters`). It then defines the two composite constants:

* the _clearing bound_
  $`\beta_\ell = \operatorname{loc}_\ell + (1 + 2t)\cdot e'_\ell + e_\ell + v_\ell(n_{\mathrm{GL}})`
  ({forward}`TauCeti.ThetaLift.ClearingParameters.clearingBound`);
* for a descent pair of rank $`r_O` and rank difference $`t_O`, and for real $`\mathrm{ram}` and
  $`\mathrm{sel}`, the valuation bound
  $`\beta(O, \mathrm{ram}, \mathrm{sel}) = \mathrm{sel} + 2t_O\cdot\mathrm{ram} + r_O\cdot\operatorname{loc}_\ell + e_\ell`
  ({forward}`TauCeti.ThetaLift.ClearingParameters.liftValuationBound`).

The two are related by one inequality. When $`1 \le r_O`, $`t_O \le t` and both $`\mathrm{sel}` and
$`\mathrm{ram}` are at most the twist allowance, the valuation bound plus $`v_\ell(n_{\mathrm{GL}})`
is at most $`r_O\cdot\beta_{\mathcal{l}}`
({forward}`TauCeti.ThetaLift.ClearingParameters.liftValuationBound_add_le_mul_clearingBound`). The
global budget for the clearing bounds is
{name (scope := "TauCeti.NumberTheory.ThetaLift.Clearing.Budget")}`TauCeti.ThetaLift.sum_clearing_cost_mul_log_le`
in {module -checked}`TauCeti.NumberTheory.ThetaLift.Clearing.Budget`.

## Main definitions

* {forward}`TauCeti.ThetaLift.ClearingParameters`: the numerical parameters of the data.
* {forward}`TauCeti.ThetaLift.ClearingParameters.clearingBound`: the clearing bound
  $`\beta_{\mathcal{l}}`.
* {forward}`TauCeti.ThetaLift.ClearingParameters.liftValuationBound`: the valuation bound
  $`\beta(O, \mathrm{ram}, \mathrm{sel})`.

## Main results

* {forward}`TauCeti.ThetaLift.ClearingParameters.clearingBound_pos`: the clearing bound is positive.
* {forward}`TauCeti.ThetaLift.ClearingParameters.liftValuationBound_add_le_mul_clearingBound`: the
  valuation bound plus $`v_\ell(n_{\mathrm{GL}})` is at most $`r_O\cdot\beta_{\mathcal{l}}`.

## Provenance

* The definitions are the source's clearing bound definition
  ([New/Congruences/FirstOrder/TraceRelations.lean][TraceRelations]) and the source's valuation
  bound definition ([New/Congruences/FirstOrder/DenominatorBound.lean][DenominatorBound]). The
  inequality is the source's lemma New.Selmer.add_denominatorError_le_mul_clearingBound
  ([TraceRelations.lean][TraceRelations]). All of these are in lsernau/grh-lean
  (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright
  2026 Anthropic, PBC). The original takes values in $`\mathbb{R}\ge0` and $`\mathbb{R}\ge0\infty`.
  Here the values are real numbers, as in the budget files.

[TraceRelations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/TraceRelations.lean
[DenominatorBound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/DenominatorBound.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.ThetaLift

/-- The numerical parameters of the data that enter the constants of the denominator bound. The
field {forward (full := TauCeti.ThetaLift.ClearingParameters.oddClass)}`oddClass` is the odd class
bound $`o_D`: an integer whose valuations bound the lengths of the odd classes at every prime. Its
existence and size are not part of this structure. -/
structure ClearingParameters where
  /-- The number {forward (full := TauCeti.ThetaLift.ClearingParameters.f)}`f` of infinite places of
  the CM field. -/
  f : ℕ
  /-- The chain length {forward (full := TauCeti.ThetaLift.ClearingParameters.m)}`m`. -/
  m : ℕ
  /-- The source rank {forward (full := TauCeti.ThetaLift.ClearingParameters.k)}`k`. -/
  k : ℕ
  /-- The auxiliary level {forward (full := TauCeti.ThetaLift.ClearingParameters.M)}`M`. -/
  M : ℕ
  /-- The half-gap $`h_{\Delta}`. -/
  h : ℕ
  /-- The large weight {forward (full := TauCeti.ThetaLift.ClearingParameters.b)}`b`. -/
  b : ℕ
  /-- The target rank {forward (full := TauCeti.ThetaLift.ClearingParameters.r)}`r`. -/
  r : ℕ
  /-- The spacing parameter {forward (full := TauCeti.ThetaLift.ClearingParameters.t)}`t`:
  consecutive ranks of the chain differ by $`t + 1`. -/
  t : ℕ
  /-- The odd class bound $`o_D`. -/
  oddClass : ℕ
  /-- The product $`n_{\mathrm{GL}}` of the orders of the chosen finite general linear groups. -/
  groupOrder : ℕ

namespace ClearingParameters

variable (P : ClearingParameters)

/-- The clearing bound
$`\beta_\ell = \operatorname{loc}_\ell + (1 + 2t)\cdot e'_\ell + e_\ell + v_\ell(n_{\mathrm{GL}})`
at {lean}`ℓ`. It is charged per unit of rank of a main summand. Here $`\operatorname{loc}_\ell` is
the local defect bound, $`e'_{\mathcal{l}}` the twist allowance, $`e_{\mathcal{l}}` the denominator
error and $`n_{\mathrm{GL}}` the reduction group order. -/
noncomputable def clearingBound (ℓ : ℕ) : ℝ :=
  localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
    (1 + 2 * P.t) * twistAllowance P.f P.r P.groupOrder ℓ +
    denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ + P.groupOrder.factorization ℓ

/-- The clearing bound is the sum of the local defect bound, $`1 + 2t` twist allowances, the
denominator error and the multiplicity of {lean}`ℓ` in the reduction group order. -/
theorem clearingBound_def (ℓ : ℕ) :
    P.clearingBound ℓ =
      localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
        (1 + 2 * P.t) * twistAllowance P.f P.r P.groupOrder ℓ +
        denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ + P.groupOrder.factorization ℓ :=
  (rfl)

/-- The clearing bound is positive at every {lean}`ℓ`, since the twist allowance is. -/
theorem clearingBound_pos (ℓ : ℕ) : 0 < P.clearingBound ℓ := by
  have := twistAllowance_pos P.f P.r P.groupOrder ℓ
  have := localDefectBound_nonneg P.f P.m P.k P.M P.h P.b ℓ
  rw [clearingBound_def]
  positivity

/-- The valuation bound
$`\beta(O, \mathrm{ram}, \mathrm{sel}) = \mathrm{sel} + 2t_O\cdot\mathrm{ram} + r_O\cdot\operatorname{loc}_\ell + e_\ell`
at {lean}`ℓ`, for a descent pair $`O` of rank $`r_O` (that is, {lean}`rO`) and rank difference
$`t_O` (that is, {lean}`tO`). Here {lean}`ram` bounds the ramification of the twist, {lean}`sel` the
lengths of the Selmer groups, $`\operatorname{loc}_\ell` is the local defect bound and
$`e_{\mathcal{l}}` the denominator error. -/
noncomputable def liftValuationBound (rO tO : ℕ) (ram sel : ℝ) (ℓ : ℕ) : ℝ :=
  sel + 2 * tO * ram + rO * localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
    denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ

/-- The valuation bound is
$`\mathrm{sel} + 2t_O\cdot\mathrm{ram} + r_O\cdot\operatorname{loc}_\ell + e_\ell`. -/
theorem liftValuationBound_def (rO tO : ℕ) (ram sel : ℝ) (ℓ : ℕ) :
    P.liftValuationBound rO tO ram sel ℓ =
      sel + 2 * tO * ram + rO * localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
        denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ :=
  (rfl)

/-- The inequality behind {forward}`liftValuationBound_add_le_mul_clearingBound`, for real numbers:
if {lean}`sel ≤ a`, $`t_O\cdot\mathrm{ram} \le t\cdot a`, $`0 \le (1 + 2t)\cdot a + e + v` and
$`1 \le r_O`, then
$`\mathrm{sel} + 2t_O\cdot\mathrm{ram} + r_O\cdot L + e + v \le r_O\cdot(L + (1 + 2t)\cdot a + e + v)`.
-/
private theorem add_le_mul_of_le {sel ram a L e v t tO rO : ℝ} (hsel : sel ≤ a)
    (hram : tO * ram ≤ t * a) (hrest : 0 ≤ (1 + 2 * t) * a + e + v) (hrO : 1 ≤ rO) :
    sel + 2 * tO * ram + rO * L + e + v ≤ rO * (L + (1 + 2 * t) * a + e + v) := by
  nlinarith only [hsel, hram, hrest, hrO]

/-- Let $`1 \le r_O`, $`t_O \le t`, and let {lean}`sel` and {lean}`ram` be at most the twist
allowance $`e'_{\mathcal{l}}`. Then
$`\beta(O, \mathrm{ram}, \mathrm{sel}) + v_\ell(n_{\mathrm{GL}}) \le r_O\cdot\beta_\ell`. Neither
{lean}`sel` nor {lean}`ram` needs to be nonnegative. The condition $`r_O \le r` of the original is
not needed either. -/
theorem liftValuationBound_add_le_mul_clearingBound {ℓ rO tO : ℕ} (hrO : 1 ≤ rO) (htO : tO ≤ P.t)
    {ram sel : ℝ} (hsel : sel ≤ twistAllowance P.f P.r P.groupOrder ℓ)
    (hram : ram ≤ twistAllowance P.f P.r P.groupOrder ℓ) :
    P.liftValuationBound rO tO ram sel ℓ + P.groupOrder.factorization ℓ ≤
      rO * P.clearingBound ℓ := by
  have ha := twistAllowance_pos P.f P.r P.groupOrder ℓ
  rw [liftValuationBound_def, clearingBound_def]
  refine add_le_mul_of_le hsel ?_ (by positivity) (by exact_mod_cast hrO)
  calc
    (tO : ℝ) * ram ≤ tO * twistAllowance P.f P.r P.groupOrder ℓ :=
      mul_le_mul_of_nonneg_left hram (Nat.cast_nonneg _)
    _ ≤ P.t * twistAllowance P.f P.r P.groupOrder ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast htO) ha.le

end ClearingParameters

end TauCeti.ThetaLift
