/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Character
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight-two Eisenstein series with character

For Dirichlet characters $`\psi` modulo $`u` and $`\varphi` modulo $`v` and a level $`N` with
$`u v \mid N`, the Eisenstein series with character of Diamond–Shurman §4.5 in weight two,
$`G_2^{\psi,\varphi}(z) = \sum_{(c, d)} \psi(c) \varphi^{-1}(d) (c v z + d)^{-2}`. In weight
$`k \ge 3` it is {name}`TauCeti.EisensteinSeries.charEisensteinSeriesMF`, the residue-weighted
series of the weight {forward_lean}`TauCeti.EisensteinSeries.charWeight N ψ φ`. In weight two that
series does not converge absolutely, and we use instead the weight-two series
{name}`TauCeti.EisensteinSeries.weightedG2` of the same weight, built from Weierstrass division
values.

Unless $`\psi` and $`\varphi` are both trivial the weight has total mass zero
({name}`TauCeti.EisensteinSeries.sum_charWeight_eq_zero`), so the weight-two series is the series
$`\sum_x w(x) (x_0 z + x_1)^{-2}` over integer pairs itself, summed over the translates of a
fundamental box of residues modulo $`N`, with no regularization
({forward}`TauCeti.EisensteinSeries.hasSum_charG2MF`). When $`\psi` and $`\varphi` are both trivial,
at any moduli, the series over integer pairs is not modular, and
{forward}`TauCeti.EisensteinSeries.charG2MF` is instead the regularized series of
{name}`TauCeti.EisensteinSeries.hasSum_weightedG2`, not the classical $`G_2^{\psi,\varphi}` above.
At level one, the classical series $`\sum (c z + d)^{-2}` is replaced by the corrected combination
{name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic")}`TauCeti.EisensteinSeries.correctedE2`.

The transformation law under $`\Gamma_0(N)` is that of weight $`k \ge 3`, since the slash action on
the weight-two series changes the weight by the same rule: slashing by $`\gamma \in \Gamma_0(N)`
with lower-right entry $`d` multiplies the series by $`\psi(d) \varphi(d)`. Hence the series is a
modular form for $`\Gamma_1(N)` in the nebentypus space $`M_2(N, \psi\varphi)`, zero unless
$`\psi(-1) \varphi(-1) = 1`. Raising by $`t` with $`t u v \mid N`,
$`G_2^{\psi,\varphi,t}(z) = G_2^{\psi,\varphi}(t z)` lies in $`M_2(N, \psi\varphi)` as well.

## Main definitions

* {forward}`TauCeti.EisensteinSeries.charG2MF`: $`G_2^{\psi,\varphi}` as a modular form of weight
  two for $`\Gamma_1(N)`.
* {forward}`TauCeti.EisensteinSeries.charG2MFRaise`: its level raise $`G_2^{\psi,\varphi,t}` to any
  level divisible by $`t u v`.

## Main results

* {forward}`TauCeti.EisensteinSeries.hasSum_charG2MF`: for a nontrivial pair, the series over
  integer pairs.
* {forward}`TauCeti.EisensteinSeries.charG2MF_mem_modFormCharSpace`:
  $`G_2^{\psi,\varphi} \in M_2(N, \psi\varphi)`.
* {forward}`TauCeti.EisensteinSeries.charG2MF_eq_zero`: it vanishes unless
  $`\psi(-1) \varphi(-1) = 1`.
* {forward}`TauCeti.EisensteinSeries.charG2MFRaise_mem_modFormCharSpace`:
  $`G_2^{\psi,\varphi,t} \in M_2(N, \psi\varphi)`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charG2MFRaise_coeff`: raising by $`t` substitutes
  $`q \mapsto q^t`.
* {forward}`TauCeti.EisensteinSeries.isSupportedOnDvd_qExpansion_charG2MFRaise`: the $`q`-expansion
  of the raised series is supported on multiples of $`t`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.5,
  §4.6.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §7.1, §7.2.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open EisensteinSeries

open scoped MatrixGroups

namespace TauCeti.EisensteinSeries

variable {u v N t : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- *The weight-two transformation law*: for $`\gamma \in \Gamma_0(N)` with lower-right entry $`d`,
the weight-two series of the weight {lean}`charWeight N ψ φ` satisfies
$`G \mid[2] \gamma = \psi(d) \varphi(d) \cdot G`. -/
theorem weightedG2_charWeight_slash [NeZero N] (huv : u * v ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    weightedG2 (charWeight N ψ φ) ∣[(2 : ℤ)] γ =
      (ψ (γ 1 1 : ZMod u) * φ (γ 1 1 : ZMod v)) • weightedG2 (charWeight N ψ φ) := by
  rw [weightedG2_slash_apply, ← weightedG2_smul]
  congr 1
  ext a
  rw [charWeight_vecMul_map_inv ψ φ huv hγ, Pi.smul_apply, smul_eq_mul]

variable [NeZero N]

/-- The weight-two Eisenstein series $`G_2^{\psi,\varphi}` with characters {lean}`ψ` modulo
{lean}`u` and {lean}`φ` modulo {lean}`v`, as a modular form of weight two for $`\Gamma_1(N)`, where
$`u v \mid N`: the weight-two series {name}`weightedG2` of the weight {lean}`charWeight N ψ φ`.
Unless {lean}`ψ` and {lean}`φ` are both trivial it is the series
$`\sum_{x \in \mathbb{Z}^2, v \mid x_0} \psi(x_0 / v) \varphi^{-1}(x_1) (x_0 z + x_1)^{-2}` summed
over translates of a box of residues ({forward}`hasSum_charG2MF`). -/
def charG2MF (huv : u * v ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedG2MF (charWeight N ψ φ)) fun _ hγ ↦ by
      rw [coe_weightedG2MF]
      exact slash_Gamma1_eq_self_of_slash_Gamma0_eq ψ φ huv
        (fun _ hg ↦ weightedG2_charWeight_slash ψ φ huv hg) hγ

/-- The weight-two Eisenstein series with character is the weight-two series of
{lean}`charWeight N ψ φ`. -/
@[simp]
lemma coe_charG2MF (huv : u * v ∣ N) : ⇑(charG2MF ψ φ huv) = weightedG2 (charWeight N ψ φ) := by
  rw [charG2MF, ModularForm.coe_ofSlashInvariant, coe_weightedG2MF]

/-- *The weight-two Eisenstein series with character as a series*: unless {lean}`ψ` and {lean}`φ`
are both trivial,
$`G_2^{\psi,\varphi}(z) = \sum_y \sum_a w(\tilde{a} - N y) \left((\tilde{a} - N y)_0 z + (\tilde{a} - N y)_1\right)^{-2}`,
with {forward_lean}`ã` the least nonnegative representatives of the residue pair $`a` and
$`w(x) = \psi(x_0 / v) \varphi^{-1}(x_1)` if $`v \mid x_0` and $`0` otherwise, the series over $`y`
converging absolutely. -/
theorem hasSum_charG2MF (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1) (z : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦ ∑ a : Fin 2 → ZMod N,
        (if (v : ℤ) ∣ (a 0).val - N * y 0 then
          ψ ((((a 0).val - N * y 0 : ℤ) / v : ℤ) : ZMod u) *
            φ⁻¹ (((a 1).val - N * y 1 : ℤ) : ZMod v)
        else 0) * eisSummand 2 ((fun i ↦ ((a i).val : ℤ)) - N • y) z)
      (charG2MF ψ φ huv z) := by
  rw [coe_charG2MF]
  refine (hasSum_weightedG2_of_sum_eq_zero (sum_charWeight_eq_zero ψ φ huv h) z).congr_fun
    fun y ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : ((↑) : ℤ → ZMod N) ∘ ((fun i ↦ ((a i).val : ℤ)) - N • y) = a := by
    ext i
    simp
  conv_rhs => rw [← ha, charWeight_intCast ψ φ huv]
  simp [nsmul_eq_mul]

/-- *The nebentypus of the weight-two Eisenstein series with character*:
$`G_2^{\psi,\varphi} \in M_2(N, \psi\varphi)`, the characters being raised to level {lean}`N`. -/
theorem charG2MF_mem_modFormCharSpace (huv : u * v ∣ N) :
    charG2MF ψ φ huv ∈ modFormCharSpace 2
      (ψ.changeLevel (dvd_of_mul_right_dvd huv) *
        φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  refine mem_modFormCharSpace_of_slash_Gamma0_eq ψ φ huv _ fun _ hg ↦ ?_
  rw [coe_charG2MF]
  exact weightedG2_charWeight_slash ψ φ huv hg

/-- *Parity*: the weight-two Eisenstein series with character vanishes unless
$`\psi(-1) \varphi(-1) = 1`. -/
theorem charG2MF_eq_zero (huv : u * v ∣ N) (h : ψ (-1) * φ (-1) ≠ 1) : charG2MF ψ φ huv = 0 := by
  have hmem := charG2MF_mem_modFormCharSpace ψ φ huv
  rwa [modFormCharSpace_eq_bot_of_char_neg_one_ne, Submodule.mem_bot] at hmem
  simpa [MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_apply_neg_one] using h

/-! ### Raising the level -/

/-- The weight-two Eisenstein series with character and raising parameter {lean}`t`:
$`G_2^{\psi,\varphi,t} = V_t G_2^{\psi,\varphi}`, viewed at any level {lean}`N` divisible by
$`t u v`. The series is formed at its natural level $`u v` and raised directly to level {lean}`N`.
-/
def charG2MFRaise (t : ℕ) (htuv : t * (u * v) ∣ N) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  exact ModularForm.levelRaise t (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)
    (charG2MF ψ φ dvd_rfl)

/-- The raised series is the degeneracy image of the series at its natural level. -/
theorem charG2MFRaise_eq_levelRaise (t : ℕ) (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    charG2MFRaise ψ φ t htuv =
      ModularForm.levelRaise t (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)
        (charG2MF ψ φ dvd_rfl) := (rfl)

/-- The raised series is the series at its natural level evaluated at $`t z`. -/
@[simp]
theorem charG2MFRaise_apply (htuv : t * (u * v) ∣ N) (z : ℍ) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    charG2MFRaise ψ φ t htuv z = charG2MF ψ φ dvd_rfl (scaleGL t • z) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charG2MFRaise, ModularForm.levelRaise_apply]

/-- At $`t = 1`, the raised series is the series at its natural level $`u v` restricted to level
{lean}`N`. -/
@[simp]
theorem charG2MFRaise_one (huv : u * v ∣ N) :
    haveI : NeZero (u * v) := NeZero.of_dvd huv
    charG2MFRaise ψ φ 1 (by simpa using huv) =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd huv) (charG2MF ψ φ dvd_rfl) := by
  rw [charG2MFRaise, ModularForm.levelRaise_one]

/-- *The nebentypus after raising*: at every level {lean}`N` divisible by $`t u v`,
$`G_2^{\psi,\varphi,t} \in M_2(N, \psi\varphi)`, with both characters raised directly to level
{lean}`N`. -/
theorem charG2MFRaise_mem_modFormCharSpace (htuv : t * (u * v) ∣ N) :
    charG2MFRaise ψ φ t htuv ∈ modFormCharSpace 2
      (ψ.changeLevel ((dvd_mul_right u v).trans ((dvd_mul_left (u * v) t).trans htuv)) *
        φ.changeLevel
          ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))).toUnitHom := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charG2MFRaise, DirichletCharacter.changeLevel_trans_mul_toUnitHom ψ φ (dvd_mul_right u v)
    (dvd_mul_left v u)]
  exact ModularForm.levelRaise_mem_modFormCharSpace_of_dvd htuv _
    (charG2MF_mem_modFormCharSpace (N := u * v) ψ φ dvd_rfl)

/-- *Parity after raising*: if $`\psi(-1) \varphi(-1) \ne 1`, every raised series is zero. -/
theorem charG2MFRaise_eq_zero (htuv : t * (u * v) ∣ N) (h : ψ (-1) * φ (-1) ≠ 1) :
    charG2MFRaise ψ φ t htuv = 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charG2MFRaise]
  dsimp only
  rw [charG2MF_eq_zero ψ φ dvd_rfl h, ModularForm.levelRaise_zero]

/-- The $`q`-expansion of $`G_2^{\psi,\varphi,t}` is that of $`G_2^{\psi,\varphi}` with
$`q \mapsto q^t`. -/
@[simp]
theorem qExpansion_charG2MFRaise (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    qExpansion 1 (charG2MFRaise ψ φ t htuv) =
      (qExpansion 1 (charG2MF ψ φ (N := u * v) dvd_rfl)).expand t (NeZero.ne t) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charG2MFRaise]
  exact ModularForm.qExpansion_levelRaise
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _

/-- The coefficients of $`G_2^{\psi,\varphi,t}`:
$`a_n(G_2^{\psi,\varphi,t}) = a_{n/t}(G_2^{\psi,\varphi})` when $`t \mid n`, and $`0` otherwise. -/
theorem qExpansion_charG2MFRaise_coeff (htuv : t * (u * v) ∣ N) (n : ℕ) :
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    (qExpansion 1 (charG2MFRaise ψ φ t htuv)).coeff n =
      if t ∣ n then (qExpansion 1 (charG2MF ψ φ (N := u * v) dvd_rfl)).coeff (n / t)
      else 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charG2MFRaise]
  exact ModularForm.qExpansion_levelRaise_coeff
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _ n

/-- The $`q`-expansion of $`G_2^{\psi,\varphi,t}` is supported on the multiples of {lean}`t`. -/
theorem isSupportedOnDvd_qExpansion_charG2MFRaise (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    PowerSeries.IsSupportedOnDvd t (qExpansion 1 (charG2MFRaise ψ φ t htuv)) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charG2MFRaise]
  exact ModularForm.isSupportedOnDvd_qExpansion_levelRaise
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _

end TauCeti.EisensteinSeries
