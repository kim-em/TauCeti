/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.WeakForm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues.WeakForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate normal form coefficients are weak forms

For $`z \in \mathbb{H}`, the Tate normal form coefficients $`(a(z), b(z))` of
$`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})` with the point $`1 / N` are holomorphic and
$`\Gamma_1(N)`-invariant on $`\mathbb{H}`. This file shows that they grow at most exponentially at
every cusp: they are weak forms of weight $`0` for $`\Gamma_1(N)`.

With $`x = \mathcal{P}(1 / N)`, $`y = \mathcal{P}'(1 / N)` and $`Q = \Psi_3(x)` the value of the
$`3`-division polynomial, $`a = 2 Q (3 x^2 - g_2 / 4) / y^4` and $`b = Q^3 / y^8`
({name}`UpperHalfPlane.tateNormalFormCoeffs_pointedWeierstrassCurve`). The values $`x` and $`y` are
$`N^2` and $`-2 N^3` times Eisenstein series of level $`N`, of weight $`2` and $`3`, and $`g_2`,
$`g_3` are multiples of $`E_4`, $`E_6`. So all four are weak forms for $`\Gamma(N)`
({name}`TauCeti.EisensteinSeries.isWeakForm_weierstrassP_periodPair_div`,
{name}`TauCeti.EisensteinSeries.isWeakForm_derivWeierstrassP_periodPair_div`,
{name}`UpperHalfPlane.isWeakForm_g₂_periodPair`, {name}`UpperHalfPlane.isWeakForm_g₃_periodPair`),
and so are $`a` and $`b`, of weight $`0`: weak forms are closed under sums, products and quotients
by weak forms without zeros on $`\mathbb{H}`, and $`y` has no zeros for $`N \ge 3`. Being
$`\Gamma_1(N)`-invariant, $`a` and $`b` are weak forms for $`\Gamma_1(N)`
({name}`TauCeti.IsWeakForm.of_slash_eq`). No expansion at the cusps is computed. For $`N < 3` the
coefficients vanish.

## Main results

* {forward}`UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve` and
  {forward}`UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve`: the Tate
  coefficients $`a` and $`b` are weak forms of weight $`0` for $`\Gamma_1(N)`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.4 and 4.8.
-/

public section

open CongruenceSubgroup ModularForm PeriodPair TauCeti
open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

variable {N : ℕ}

/-- $`x = \mathcal{P}(1 / N)` is a weak form of weight $`2` for $`\Gamma(N)`. -/
private theorem isWeakForm_weierstrassP_periodPair_one_div :
    IsWeakForm (Gamma N) 2 fun z : ℍ ↦ ℘[z.periodPair] (1 / N) := by
  simpa using EisensteinSeries.isWeakForm_weierstrassP_periodPair_div (N := N) ![0, 1]

/-- $`y = \mathcal{P}'(1 / N)` is a weak form of weight $`3` for $`\Gamma(N)`. -/
private theorem isWeakForm_derivWeierstrassP_periodPair_one_div :
    IsWeakForm (Gamma N) 3 fun z : ℍ ↦ ℘'[z.periodPair] (1 / N) := by
  simpa using EisensteinSeries.isWeakForm_derivWeierstrassP_periodPair_div (N := N) ![0, 1]

/-- The value $`Q = \Psi_3(\mathcal{P}(1 / N))` of the $`3`-division polynomial of $`E_z` is a weak
form of weight $`8` for $`\Gamma(N)`, being $`3 x^4 - (3 / 2) g_2 x^2 - 3 g_3 x - g_2^2 / 16` with
$`x = \mathcal{P}(1 / N)`. -/
private theorem isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div :
    IsWeakForm (Gamma N) 8 fun z : ℍ ↦
      z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / N)) := by
  have hx := isWeakForm_weierstrassP_periodPair_one_div (N := N)
  have hg₂ := isWeakForm_g₂_periodPair.mono (le_top (a := Gamma N))
  have hg₃ := isWeakForm_g₃_periodPair.mono (le_top (a := Gamma N))
  convert ((((hx.pow 4).smul (3 : ℂ)).sub ((hg₂.mul (hx.pow 2)).smul (3 / 2 : ℂ))).sub
    ((hg₃.mul hx).smul (3 : ℂ))).sub ((hg₂.pow 2).smul (1 / 16 : ℂ)) using 1
  · norm_num
  ext z
  simp only [eval_Ψ₃_weierstrassCurve, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
    smul_eq_mul]
  ring

/-- *The Tate coefficient $`a` is a weak form.* The first Tate normal form coefficient $`a(z)` of
$`(E_z, 1 / N)` is a weak form of weight $`0` for $`\Gamma_1(N)`: it is meromorphic at every cusp.
-/
theorem isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve :
    IsWeakForm (Gamma1 N) 0 fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 := by
  obtain hN | hN := lt_or_ge N 3
  · convert isWeakForm_const (Γ := Gamma1 N) 0 using 1
    ext z
    simp [tateNormalFormCoeffs_pointedWeierstrassCurve_of_lt_three hN]
  have : NeZero N := ⟨by omega⟩
  have hx := isWeakForm_weierstrassP_periodPair_one_div (N := N)
  have hQ := isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div (N := N)
  have hg₂ := isWeakForm_g₂_periodPair.mono (le_top (a := Gamma N))
  have ha : IsWeakForm (Gamma N) 0 fun z : ℍ ↦
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 := by
    convert ((hQ.smul (2 : ℂ)).mul (((hx.pow 2).smul (3 : ℂ)).sub (hg₂.smul (1 / 4 : ℂ)))).div
      (isWeakForm_derivWeierstrassP_periodPair_one_div.pow 4)
      (fun z ↦ pow_ne_zero 4 (derivWeierstrassP_periodPair_one_div_ne_zero hN z)) using 1
    · norm_num
    ext z
    rw [tateNormalFormCoeffs_pointedWeierstrassCurve]
    simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  refine ha.of_slash_eq fun γ hγ ↦ ?_
  rw [ModularForm.SL_slash_zero]
  exact funext fun z ↦
    congrArg Prod.fst (tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z)

/-- *The Tate coefficient $`b` is a weak form.* The second Tate normal form coefficient $`b(z)` of
$`(E_z, 1 / N)` is a weak form of weight $`0` for $`\Gamma_1(N)`: it is meromorphic at every cusp.
-/
theorem isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve :
    IsWeakForm (Gamma1 N) 0 fun z : ℍ ↦ (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
  obtain hN | hN := lt_or_ge N 3
  · convert isWeakForm_const (Γ := Gamma1 N) 0 using 1
    ext z
    simp [tateNormalFormCoeffs_pointedWeierstrassCurve_of_lt_three hN]
  have : NeZero N := ⟨by omega⟩
  have hb : IsWeakForm (Gamma N) 0 fun z : ℍ ↦
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 := by
    convert ((isWeakForm_eval_Ψ₃_weierstrassP_periodPair_one_div (N := N)).pow 3).div
      (isWeakForm_derivWeierstrassP_periodPair_one_div.pow 8)
      (fun z ↦ pow_ne_zero 8 (derivWeierstrassP_periodPair_one_div_ne_zero hN z)) using 1
    · norm_num
    ext z
    rw [tateNormalFormCoeffs_pointedWeierstrassCurve]
    simp only [Pi.div_apply, Pi.pow_apply]
  refine hb.of_slash_eq fun γ hγ ↦ ?_
  rw [ModularForm.SL_slash_zero]
  exact funext fun z ↦
    congrArg Prod.snd (tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z)

end UpperHalfPlane
