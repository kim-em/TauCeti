/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroFree
import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ExplicitFormula
import scripts.DocRoles

set_option doc.verso true

/-!
# Riesz remainders of Dirichlet characters in a zero-free half-plane

For a Dirichlet character $`\chi` modulo $`N`, principal or not, primitive or not, write $`E_{\chi}`
for its entire L-function ({name}`DirichletCharacter.entireLFunction`: $`L(s, \chi)`, times $`s - 1`
if $`\chi` is principal) and
$`\mathcal{G}_{\chi}(y) = \operatorname{rieszSum}(\chi \Lambda, y) + y (E_{\chi}'/E_{\chi})(1) - [\chi = 1](y \log y - y)`
for its first Riesz remainder. If $`L(s, \chi)` has no zero in $`\operatorname{Re} s > \sigma`, then
$`\|\mathcal{G}_{\chi}(y)\| \le C y^{\max(\sigma, 1/2)}` for $`y \ge 1`, with $`C` depending on
$`\chi` and $`\sigma`.

For a primitive character this is
{name}`TauCeti.PrimitiveDirichletCharacter.exists_norm_rieszRemainder_le_rpow_of_zeroFreeRightOf`.
In general, raising the level only adds Euler factors that do not vanish in
$`\operatorname{Re} s > 0`, so the primitive character $`\chi^{\circ}` inducing $`\chi` is zero-free
in the same half-plane ({name}`DirichletCharacter.zeroFreeRightOf_LFunction_changeLevel_iff`), and
$`\mathcal{G}_{\chi}` differs from $`\mathcal{G}_{\chi^{\circ}}` by at most $`2 (1 + \log y) \log N`
({name}`DirichletCharacter.norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter_le`),
which is at most $`6 \log N \cdot y^{\max(\sigma, 1/2)}`.

## Main results

* {forward}`DirichletCharacter.exists_norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_le_rpow`:
  if $`\chi`'s {name}`DirichletCharacter.LFunction` is zero-free right of $`\sigma`, then
  $`\|\mathcal{G}_{\chi}(y)\| \le C y^{\max(\sigma, 1/2)}` for $`y \ge 1`.

## References

* David Loeffler and Michael Stoll, {name}`DirichletCharacter.LFunction_changeLevel` in
  {module}`Mathlib.NumberTheory.LSeries.DirichletContinuation`: the Euler factors deleted under a
  change of level, through which zero-freeness passes from $`\chi` to $`\chi^{\circ}`.
-/

public section

open ArithmeticFunction TauCeti

namespace DirichletCharacter

open Classical in
/-- *The Riesz remainder in a zero-free half-plane.* Let {lean}`χ` be a Dirichlet character modulo
$`N \ne 0`, principal or not, primitive or not, whose L-function has no zero in
$`\operatorname{Re} s > \sigma`. Then the first Riesz remainder
$`\operatorname{rieszSum}(\chi \Lambda, y) + y (E_{\chi}'/E_{\chi})(1)`, less $`y \log y - y` when
{lean}`χ` is principal, is at most $`C y^{\max(\sigma, 1/2)}` in norm for every $`y \ge 1`. Here
$`E_{\chi}` is the entire L-function {lean}`χ.entireLFunction`, and $`C` depends on {lean}`χ` and
{lean}`σ`. -/
theorem exists_norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_le_rpow {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : ZeroFreeRightOf σ χ.LFunction) :
    ∃ C : ℝ, ∀ y ≥ 1, ‖rieszSum (fun n ↦ χ n * (Λ n : ℂ)) y + y * logDeriv χ.entireLFunction 1 -
      (if χ = 1 then (y : ℂ) * Real.log y - y else 0)‖ ≤ C * y ^ max σ (1 / 2) := by
  set m := max σ (1 / 2)
  have hm : (1 / 2 : ℝ) ≤ m := le_max_right _ _
  -- the primitive character inducing `χ` is zero-free right of `m ≥ 0`
  have hz : ZeroFreeRightOf m (PrimitiveDirichletCharacter.of χ).character.LFunction := by
    refine ((PrimitiveDirichletCharacter.of χ).character.zeroFreeRightOf_LFunction_changeLevel_iff
      (PrimitiveDirichletCharacter.level_of_dvd χ) (by linarith)).mp ?_
    rw [PrimitiveDirichletCharacter.changeLevel_character_of]
    exact hσ.mono (le_max_left _ _)
  obtain ⟨C, hC⟩ :=
    (PrimitiveDirichletCharacter.of χ).exists_norm_rieszRemainder_le_rpow_of_zeroFreeRightOf hz
  refine ⟨C + 6 * Real.log N, fun y hy ↦ ?_⟩
  have hC' := hC y hy
  rw [max_eq_left hm, PrimitiveDirichletCharacter.rieszRemainder_of] at hC'
  have hb := χ.norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_primitiveCharacter_le hy
  -- `2 (1 + log y) ≤ 6 y ^ m`, from `1 ≤ y ^ m` and `log y ≤ 2 √y ≤ 2 y ^ m`
  have h₁ : 1 ≤ y ^ m := Real.one_le_rpow hy (by linarith)
  have hlog : Real.log y ≤ 2 * y ^ m := by
    calc Real.log y ≤ y ^ (1 / 2 : ℝ) / (1 / 2) :=
          Real.log_le_rpow_div (zero_le_one.trans hy) (by norm_num)
      _ = 2 * y ^ (1 / 2 : ℝ) := by ring
      _ ≤ 2 * y ^ m := by gcongr
  calc _ ≤ 2 * (1 + Real.log y) * Real.log N + C * y ^ m :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hC')
    _ ≤ 6 * y ^ m * Real.log N + C * y ^ m := by
        gcongr ?_ * _ + _
        linarith
    _ = (C + 6 * Real.log N) * y ^ m := by ring

end DirichletCharacter
