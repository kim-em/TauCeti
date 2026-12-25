/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Character
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Weighted
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight-one Eisenstein series with character

For Dirichlet characters $`\psi` modulo $`u` and $`\varphi` modulo $`v` and a level $`N` with
$`u v \mid N`, the Eisenstein series with character of Diamond–Shurman §4.8 in weight one,
$`E_1^{\psi,\varphi}(z) = \sum_{(c, d)} \psi(c) \varphi^{-1}(d) (c v z + d)^{-1}`. In weight
$`k \ge 3` it is {name}`TauCeti.EisensteinSeries.charEisensteinSeriesMF`, the residue-weighted
series of the weight {forward_lean}`TauCeti.EisensteinSeries.charWeight N ψ φ`. In weight one the
series over integer pairs does not converge absolutely, and we use instead the weight-one series
{name}`TauCeti.EisensteinSeries.weightedE1` of the same weight, built from the division values of
the Weierstrass $`\zeta` function corrected by its quasi-periods.

The transformation law under $`\Gamma_0(N)` is that of weight $`k \ge 3`, since the slash action on
the weight-one series changes the weight by the same rule: slashing by $`\gamma \in \Gamma_0(N)`
with lower-right entry $`d` multiplies the series by $`\psi(d) \varphi(d)`. Hence the series is a
modular form for $`\Gamma_1(N)` in the nebentypus space $`M_1(N, \psi\varphi)`. Weight one carries
its own parity constraint: the series is zero unless $`\psi(-1) \varphi(-1) = -1`. Raising by $`t`
with $`t u v \mid N`, $`E_1^{\psi,\varphi,t}(z) = E_1^{\psi,\varphi}(t z)` lies in
$`M_1(N, \psi\varphi)` as well, and its $`q`-expansion is that of $`E_1^{\psi,\varphi}` with
$`q \mapsto q^t`.

## Main definitions

* {forward}`TauCeti.EisensteinSeries.charE1MF`: $`E_1^{\psi,\varphi}` as a modular form of weight
  one for $`\Gamma_1(N)`.
* {forward}`TauCeti.EisensteinSeries.charE1MFRaise`: its level raise $`E_1^{\psi,\varphi,t}` to any
  level divisible by $`t u v`.

## Main results

* {forward}`TauCeti.EisensteinSeries.charE1MF_mem_modFormCharSpace`:
  $`E_1^{\psi,\varphi} \in M_1(N, \psi\varphi)`.
* {forward}`TauCeti.EisensteinSeries.charE1MF_eq_zero`: it vanishes unless
  $`\psi(-1) \varphi(-1) = -1`.
* {forward}`TauCeti.EisensteinSeries.charE1MFRaise_mem_modFormCharSpace`:
  $`E_1^{\psi,\varphi,t} \in M_1(N, \psi\varphi)`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charE1MFRaise_coeff`: raising by $`t` substitutes
  $`q \mapsto q^t`.
* {forward}`TauCeti.EisensteinSeries.isSupportedOnDvd_qExpansion_charE1MFRaise`: the $`q`-expansion
  of the raised series is supported on multiples of $`t`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.8.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §7.1, §7.2.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open EisensteinSeries

open scoped MatrixGroups

namespace TauCeti.EisensteinSeries

variable {u v N t : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- *The weight-one transformation law*: for $`\gamma \in \Gamma_0(N)` with lower-right entry $`d`,
the weight-one series of the weight {lean}`charWeight N ψ φ` satisfies
$`E \mid[1] \gamma = \psi(d) \varphi(d) \cdot E`. -/
theorem weightedE1_charWeight_slash [NeZero N] (huv : u * v ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    weightedE1 (charWeight N ψ φ) ∣[(1 : ℤ)] γ =
      (ψ (γ 1 1 : ZMod u) * φ (γ 1 1 : ZMod v)) • weightedE1 (charWeight N ψ φ) := by
  rw [weightedE1_slash_apply, ← weightedE1_smul]
  congr 1
  ext a
  rw [charWeight_vecMul_map_inv ψ φ huv hγ, Pi.smul_apply, smul_eq_mul]

variable [NeZero N]

/-- The weight-one Eisenstein series $`E_1^{\psi,\varphi}` with characters {lean}`ψ` modulo
{lean}`u` and {lean}`φ` modulo {lean}`v`, as a modular form of weight one for $`\Gamma_1(N)`, where
$`u v \mid N`: the weight-one series {name}`weightedE1` of the weight {lean}`charWeight N ψ φ`, the
regularization by Weierstrass $`\zeta` values of the series
$`\sum_{x \in \mathbb{Z}^2, v \mid x_0} \psi(x_0 / v) \varphi^{-1}(x_1) (x_0 z + x_1)^{-1}`. -/
def charE1MF (huv : u * v ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1 :=
  ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedE1MF (charWeight N ψ φ)) fun _ hγ ↦ by
      rw [coe_weightedE1MF]
      exact slash_Gamma1_eq_self_of_slash_Gamma0_eq ψ φ huv
        (fun _ hg ↦ weightedE1_charWeight_slash ψ φ huv hg) hγ

/-- The weight-one Eisenstein series with character is the weight-one series of
{lean}`charWeight N ψ φ`. -/
@[simp]
lemma coe_charE1MF (huv : u * v ∣ N) : ⇑(charE1MF ψ φ huv) = weightedE1 (charWeight N ψ φ) := by
  rw [charE1MF, ModularForm.coe_ofSlashInvariant, coe_weightedE1MF]

/-- *The nebentypus of the weight-one Eisenstein series with character*:
$`E_1^{\psi,\varphi} \in M_1(N, \psi\varphi)`, the characters being raised to level {lean}`N`. -/
theorem charE1MF_mem_modFormCharSpace (huv : u * v ∣ N) :
    charE1MF ψ φ huv ∈ modFormCharSpace 1
      (ψ.changeLevel (dvd_of_mul_right_dvd huv) *
        φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  refine mem_modFormCharSpace_of_slash_Gamma0_eq ψ φ huv _ fun _ hg ↦ ?_
  rw [coe_charE1MF]
  exact weightedE1_charWeight_slash ψ φ huv hg

/-- *Parity*: the weight-one Eisenstein series with character vanishes unless
$`\psi(-1) \varphi(-1) = -1`. -/
theorem charE1MF_eq_zero (huv : u * v ∣ N) (h : ψ (-1) * φ (-1) ≠ -1) : charE1MF ψ φ huv = 0 := by
  have hmem := charE1MF_mem_modFormCharSpace ψ φ huv
  rwa [modFormCharSpace_eq_bot_of_char_neg_one_ne, Submodule.mem_bot] at hmem
  simpa [MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_apply_neg_one] using h

/-! ### Raising the level -/

/-- The weight-one Eisenstein series with character and raising parameter {lean}`t`:
$`E_1^{\psi,\varphi,t} = V_t E_1^{\psi,\varphi}`, viewed at any level {lean}`N` divisible by
$`t u v`. The series is formed at its natural level $`u v` and raised directly to level {lean}`N`.
-/
def charE1MFRaise (t : ℕ) (htuv : t * (u * v) ∣ N) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 1 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  exact ModularForm.levelRaise t (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)
    (charE1MF ψ φ dvd_rfl)

/-- The raised series is the degeneracy image of the series at its natural level. -/
theorem charE1MFRaise_eq_levelRaise (t : ℕ) (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    charE1MFRaise ψ φ t htuv =
      ModularForm.levelRaise t (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)
        (charE1MF ψ φ dvd_rfl) := (rfl)

/-- The raised series is the series at its natural level evaluated at $`t z`. -/
@[simp]
theorem charE1MFRaise_apply (htuv : t * (u * v) ∣ N) (z : ℍ) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    charE1MFRaise ψ φ t htuv z = charE1MF ψ φ dvd_rfl (scaleGL t • z) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charE1MFRaise, ModularForm.levelRaise_apply]

/-- At $`t = 1`, the raised series is the series at its natural level $`u v` restricted to level
{lean}`N`. -/
@[simp]
theorem charE1MFRaise_one (huv : u * v ∣ N) :
    haveI : NeZero (u * v) := NeZero.of_dvd huv
    charE1MFRaise ψ φ 1 (by simpa using huv) =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd huv) (charE1MF ψ φ dvd_rfl) := by
  rw [charE1MFRaise, ModularForm.levelRaise_one]

/-- *The nebentypus after raising*: at every level {lean}`N` divisible by $`t u v`,
$`E_1^{\psi,\varphi,t} \in M_1(N, \psi\varphi)`, with both characters raised directly to level
{lean}`N`. -/
theorem charE1MFRaise_mem_modFormCharSpace (htuv : t * (u * v) ∣ N) :
    charE1MFRaise ψ φ t htuv ∈ modFormCharSpace 1
      (ψ.changeLevel ((dvd_mul_right u v).trans ((dvd_mul_left (u * v) t).trans htuv)) *
        φ.changeLevel
          ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))).toUnitHom := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charE1MFRaise, DirichletCharacter.changeLevel_trans_mul_toUnitHom ψ φ (dvd_mul_right u v)
    (dvd_mul_left v u)]
  exact ModularForm.levelRaise_mem_modFormCharSpace_of_dvd htuv _
    (charE1MF_mem_modFormCharSpace (N := u * v) ψ φ dvd_rfl)

/-- *Parity after raising*: if $`\psi(-1) \varphi(-1) \ne -1`, every raised series is zero. -/
theorem charE1MFRaise_eq_zero (htuv : t * (u * v) ∣ N) (h : ψ (-1) * φ (-1) ≠ -1) :
    charE1MFRaise ψ φ t htuv = 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charE1MFRaise]
  dsimp only
  rw [charE1MF_eq_zero ψ φ dvd_rfl h, ModularForm.levelRaise_zero]

/-- The $`q`-expansion of $`E_1^{\psi,\varphi,t}` is that of $`E_1^{\psi,\varphi}` with
$`q \mapsto q^t`. -/
@[simp]
theorem qExpansion_charE1MFRaise (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    qExpansion 1 (charE1MFRaise ψ φ t htuv) =
      (qExpansion 1 (charE1MF ψ φ (N := u * v) dvd_rfl)).expand t (NeZero.ne t) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charE1MFRaise]
  exact ModularForm.qExpansion_levelRaise
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _

/-- The coefficients of $`E_1^{\psi,\varphi,t}`:
$`a_n(E_1^{\psi,\varphi,t}) = a_{n/t}(E_1^{\psi,\varphi})` when $`t \mid n`, and $`0` otherwise. -/
theorem qExpansion_charE1MFRaise_coeff (htuv : t * (u * v) ∣ N) (n : ℕ) :
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    (qExpansion 1 (charE1MFRaise ψ φ t htuv)).coeff n =
      if t ∣ n then (qExpansion 1 (charE1MF ψ φ (N := u * v) dvd_rfl)).coeff (n / t)
      else 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charE1MFRaise]
  exact ModularForm.qExpansion_levelRaise_coeff
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _ n

/-- The $`q`-expansion of $`E_1^{\psi,\varphi,t}` is supported on the multiples of {lean}`t`. -/
theorem isSupportedOnDvd_qExpansion_charE1MFRaise (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    PowerSeries.IsSupportedOnDvd t (qExpansion 1 (charE1MFRaise ψ φ t htuv)) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [charE1MFRaise]
  exact ModularForm.isSupportedOnDvd_qExpansion_levelRaise
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _

end TauCeti.EisensteinSeries
