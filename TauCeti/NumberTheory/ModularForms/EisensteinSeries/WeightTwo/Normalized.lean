/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.QExpansion
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized weight-two Eisenstein series with character

For a Dirichlet character $`\psi` modulo $`u` and a primitive character $`\varphi` modulo $`v`, not
both trivial, with $`\psi(-1) \varphi(-1) = 1`, this file normalizes the weight-two Eisenstein
series with character $`G_2^{\psi,\varphi}` ({name}`TauCeti.EisensteinSeries.charG2MF`) so that its
first Fourier coefficient is $`1`. The normalized series $`E_2^{\psi,\varphi}` lies in
$`M_2(N, \psi\varphi)` and has the full $`q`-expansion

$`E_2^{\psi,\varphi} = \delta_{u = 1} \cdot (-B_2,\varphi / 4) + \sum_{n \ge 1} \sigma_1^{\psi,\varphi}(n) q^n`,

where $`B_2,\varphi` is the generalized Bernoulli number and
$`\sigma_1^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n/d) \varphi(d) d` is the twisted divisor sum.
This is the weight-two case of the formula for
{name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized")}`TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF`
in weight $`k \ge 3`, whose constant coefficient is $`\delta_{u = 1} \cdot (-B_k,\varphi / (2k))`.

The raised series $`E_2^{\psi,\varphi,t}(z) = E_2^{\psi,\varphi}(t z)`, at any level $`N` with
$`t u v \mid N`, lies in $`M_2(N, \psi\varphi)`; it has the same constant coefficient, and at
$`n = t m > 0` its coefficient is $`\sigma_1^{\psi,\varphi}(m)`, the other positive coefficients
being zero. For the trivial pair the weight-two series is not modular, and for $`t > 1`
{name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic")}`TauCeti.EisensteinSeries.correctedE2`
takes its place; Mathlib's $`E_2` has constant term one, and
$`\operatorname{correctedE2}(t) = E_2(z) - t E_2(t z)` has constant term $`1 - t` and, for $`t > 1`,
first coefficient $`-24` (for $`t = 1` it is $`0`).

## Main definitions

* {forward}`TauCeti.EisensteinSeries.normalizedCharG2MF`: $`E_2^{\psi,\varphi}`, the series
  normalized to have first Fourier coefficient $`1`.
* {forward}`TauCeti.EisensteinSeries.normalizedCharG2MFRaise`: its level raise
  $`E_2^{\psi,\varphi,t}`.

## Main results

* {forward}`TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MF_coeff`: the positive coefficients
  are the twisted divisor sums $`\sigma_1^{\psi,\varphi}`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MF_coeff_zero`: the constant
  coefficient is $`-B_2,\varphi / 4` when $`u = 1`, and $`0` otherwise.
* {forward}`TauCeti.EisensteinSeries.normalizedCharG2MFRaise_mem_modFormCharSpace`:
  $`E_2^{\psi,\varphi,t} \in M_2(N, \psi\varphi)`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff` and
  {forward}`TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff_zero`: the
  coefficients of the raised series.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.6.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §7.1, §7.2.
* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 4, equation (4.1).
-/

public section

noncomputable section

open Complex ZMod ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I

open scoped Real

namespace TauCeti.EisensteinSeries

variable {u v N t : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The normalized weight-two Eisenstein series with character $`E_2^{\psi,\varphi}`: the series
$`G_2^{\psi,\varphi}` scaled by the inverse of its expected first coefficient
$`-8 \pi^2 g(\varphi^{-1}) / v^2`. When the Gauss sum $`g(\varphi^{-1})` is nonzero (for instance
when {lean}`φ` is primitive), {lean}`ψ` and {lean}`φ` are not both trivial and
$`\psi(-1) \varphi(-1) = 1`, the result has first Fourier coefficient $`1`. -/
def normalizedCharG2MF (huv : u * v ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar)⁻¹ • charG2MF ψ φ huv

/-- The normalized series is $`G_2^{\psi,\varphi}` multiplied by the inverse of its expected first
coefficient. -/
theorem normalizedCharG2MF_def (huv : u * v ∣ N) :
    haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
    normalizedCharG2MF ψ φ huv =
      (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar)⁻¹ • charG2MF ψ φ huv := (rfl)

/-- The expected first coefficient $`-8 \pi^2 g(\varphi^{-1}) / v^2` of $`G_2^{\psi,\varphi}` is
nonzero when the Gauss sum $`g(\varphi^{-1})` is. -/
private lemma normalizedCharG2_scale_ne_zero [NeZero v] (hg : gaussSum φ⁻¹ stdAddChar ≠ 0) :
    (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar : ℂ) ≠ 0 := by
  refine mul_ne_zero (div_ne_zero ?_ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne v)))) hg
  simp [Real.pi_ne_zero]

/-- *The positive coefficients of $`E_2^{\psi,\varphi}`* are the twisted divisor sums
$`\sigma_1^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n/d) \varphi(d) d`. -/
theorem qExpansion_normalizedCharG2MF_coeff (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (normalizedCharG2MF ψ φ huv)).coeff n =
      DirichletCharacter.twistedDivisorSum 1 ψ φ n := by
  let _ : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  rw [normalizedCharG2MF_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, qExpansion_charG2MF_coeff_of_isPrimitive ψ φ huv h hpar hφ hn,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (normalizedCharG2_scale_ne_zero φ
      (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ
        (isPrimitive_stdAddChar v))), one_mul]

/-- When {lean}`ψ` and {lean}`φ` are not both trivial and $`\psi(-1) \varphi(-1) = 1`, the
normalized weight-two Eisenstein series with character has first Fourier coefficient $`1` as soon as
the Gauss sum $`g(\varphi^{-1})` in its normalization is nonzero; {lean}`φ` need not be primitive.
-/
@[simp]
theorem qExpansion_normalizedCharG2MF_coeff_one_of_gaussSum_ne_zero [NeZero v]
    (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1) (hpar : ψ (-1) * φ (-1) = 1)
    (hg : gaussSum φ⁻¹ stdAddChar ≠ 0) :
    (qExpansion 1 (normalizedCharG2MF ψ φ huv)).coeff 1 = 1 := by
  rw [normalizedCharG2MF_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, qExpansion_charG2MF_coeff ψ φ huv h hpar, ite_eq_right one_ne_zero,
    Nat.divisorsAntidiagonal_one, Finset.sum_singleton]
  simp only [Nat.cast_one, map_one, one_mul, mul_one, smul_eq_mul, neg_neg,
    DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, AddChar.mulShift_one]
  exact inv_mul_cancel₀ (normalizedCharG2_scale_ne_zero φ hg)

/-- The normalized weight-two Eisenstein series with character has first Fourier
coefficient $`1`. -/
@[simp]
theorem qExpansion_normalizedCharG2MF_coeff_one (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) :
    (qExpansion 1 (normalizedCharG2MF ψ φ huv)).coeff 1 = 1 :=
  haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  qExpansion_normalizedCharG2MF_coeff_one_of_gaussSum_ne_zero ψ φ huv h hpar
    (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ
      (isPrimitive_stdAddChar v))

/-- *The constant coefficient of $`E_2^{\psi,\varphi}`* is $`-B_2,\varphi / 4` when the first
modulus is one, and zero otherwise. Primitivity is needed only for the second character, and no
parity condition is needed: for the wrong parity both sides vanish. -/
-- Rewrite before simplification turns the zeroth coefficient into a constant coefficient.
@[simp↓]
theorem qExpansion_normalizedCharG2MF_coeff_zero (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hφ : φ.IsPrimitive) :
    haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
    (qExpansion 1 (normalizedCharG2MF ψ φ huv)).coeff 0 =
      if u = 1 then -φ.generalizedBernoulli 2 / 4 else 0 := by
  let _ : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  obtain hpar | hpar := ne_or_eq (ψ (-1) * φ (-1)) 1
  · -- for the wrong parity the series is zero, and `u = 1` forces `φ` odd, so `B₂,φ = 0`
    rw [normalizedCharG2MF_def, charG2MF_eq_zero ψ φ huv hpar, smul_zero, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero]
    split_ifs with hu
    · subst u
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one, one_mul] at hpar
      have hodd : φ (-1) = -(-1) ^ 2 := by
        rw [φ.even_or_odd.resolve_left hpar, neg_one_sq]
      rw [DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg
        (by norm_num) hodd, neg_zero, zero_div]
    · rfl
  rw [normalizedCharG2MF_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, qExpansion_charG2MF_coeff ψ φ huv h hpar, smul_eq_mul]
  simp only [↓reduceIte]
  split_ifs with hu
  · subst u
    have hψ (a : ZMod 1) : ψ a = 1 := by
      rw [Subsingleton.elim a 1, map_one]
    have hB := φ.inv_normalization_mul_tsum_eq_generalizedBernoulli (k := 2) le_rfl hφ
    have hscale : (2 * (-2 * π * I) ^ 2 / (((2 - 1).factorial : ℂ) * (v : ℂ) ^ 2) *
        gaussSum φ⁻¹ ZMod.stdAddChar) = -8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar := by
      push_cast [Nat.factorial_one]
      rw [mul_pow, mul_pow, I_sq]
      ring
    rw [hψ, one_mul]
    push_cast at hB
    rw [hscale] at hB
    norm_num only at hB
    exact hB
  · rw [ψ.map_zero' hu, zero_mul, mul_zero]

/-- When {lean}`ψ` and {lean}`φ` are not both trivial and $`\psi(-1) \varphi(-1) = 1`, a normalized
weight-two Eisenstein series with character is nonzero as soon as the Gauss sum $`g(\varphi^{-1})`
in its normalization is nonzero. -/
theorem normalizedCharG2MF_ne_zero_of_gaussSum_ne_zero [NeZero v] (huv : u * v ∣ N)
    (h : ψ ≠ 1 ∨ φ ≠ 1) (hpar : ψ (-1) * φ (-1) = 1) (hg : gaussSum φ⁻¹ stdAddChar ≠ 0) :
    normalizedCharG2MF ψ φ huv ≠ 0 := by
  intro hzero
  have hcoeff := qExpansion_normalizedCharG2MF_coeff_one_of_gaussSum_ne_zero ψ φ huv h hpar hg
  rw [hzero] at hcoeff
  simp only [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero, zero_ne_one] at hcoeff

/-- A normalized weight-two Eisenstein series with character is nonzero. -/
theorem normalizedCharG2MF_ne_zero (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) : normalizedCharG2MF ψ φ huv ≠ 0 :=
  haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  normalizedCharG2MF_ne_zero_of_gaussSum_ne_zero ψ φ huv h hpar
    (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ
      (isPrimitive_stdAddChar v))

/-- *The nebentypus of $`E_2^{\psi,\varphi}`*: $`E_2^{\psi,\varphi} \in M_2(N, \psi\varphi)`, the
characters being raised to level {lean}`N`. -/
theorem normalizedCharG2MF_mem_modFormCharSpace (huv : u * v ∣ N) :
    normalizedCharG2MF ψ φ huv ∈ modFormCharSpace 2
      (ψ.changeLevel (dvd_of_mul_right_dvd huv) *
        φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  rw [normalizedCharG2MF_def]
  exact (modFormCharSpace 2 _).smul_mem _ (charG2MF_mem_modFormCharSpace ψ φ huv)

/-! ### Raising the level -/

/-- The normalized weight-two Eisenstein series with character and raising parameter {lean}`t`:
$`E_2^{\psi,\varphi,t} = V_t E_2^{\psi,\varphi}`, viewed at any level {lean}`N` divisible by
{lean}`t * (u * v)`. The series is formed at its natural level {lean}`u * v` and raised directly to
level {lean}`N`. -/
def normalizedCharG2MFRaise (t : ℕ) (htuv : t * (u * v) ∣ N) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  ModularForm.levelRaise t (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)
    (normalizedCharG2MF ψ φ dvd_rfl)

/-- The raised normalized series is the degeneracy image of the normalized series at its
natural level. -/
theorem normalizedCharG2MFRaise_eq_levelRaise {t : ℕ} (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    normalizedCharG2MFRaise ψ φ t htuv =
      ModularForm.levelRaise t (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)
        (normalizedCharG2MF ψ φ dvd_rfl) := (rfl)

/-- The raised normalized series is $`G_2^{\psi,\varphi,t}` multiplied by the inverse of the
expected first coefficient of $`G_2^{\psi,\varphi}`. -/
theorem normalizedCharG2MFRaise_eq_smul (htuv : t * (u * v) ∣ N) :
    haveI : NeZero v :=
      NeZero.of_dvd ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))
    normalizedCharG2MFRaise ψ φ t htuv =
      (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar)⁻¹ • charG2MFRaise ψ φ t htuv := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [normalizedCharG2MFRaise_eq_levelRaise, normalizedCharG2MF_def, charG2MFRaise_eq_levelRaise,
    ModularForm.levelRaise_smul]

/-- The raised normalized series is the normalized series at its natural level evaluated at
$`t z`. -/
@[simp]
theorem normalizedCharG2MFRaise_apply (htuv : t * (u * v) ∣ N) (z : ℍ) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    normalizedCharG2MFRaise ψ φ t htuv z = normalizedCharG2MF ψ φ dvd_rfl (scaleGL t • z) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [normalizedCharG2MFRaise_eq_levelRaise, ModularForm.levelRaise_apply]

/-- At $`t = 1`, the raised normalized series is the normalized series at its natural level
{lean}`u * v` restricted to level {lean}`N`. -/
@[simp]
theorem normalizedCharG2MFRaise_one (huv : u * v ∣ N) :
    haveI : NeZero (u * v) := NeZero.of_dvd huv
    normalizedCharG2MFRaise ψ φ 1 (by simpa using huv) =
      ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd huv)
        (normalizedCharG2MF ψ φ dvd_rfl) := by
  rw [normalizedCharG2MFRaise_eq_levelRaise, ModularForm.levelRaise_one]

/-- *The nebentypus of $`E_2^{\psi,\varphi,t}`*: at every level {lean}`N` divisible by $`t u v`,
$`E_2^{\psi,\varphi,t} \in M_2(N, \psi\varphi)`, with both characters raised directly to level
{lean}`N`. -/
theorem normalizedCharG2MFRaise_mem_modFormCharSpace (htuv : t * (u * v) ∣ N) :
    normalizedCharG2MFRaise ψ φ t htuv ∈ modFormCharSpace 2
      (ψ.changeLevel ((dvd_mul_right u v).trans ((dvd_mul_left (u * v) t).trans htuv)) *
        φ.changeLevel
          ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))).toUnitHom := by
  rw [normalizedCharG2MFRaise_eq_smul]
  exact (modFormCharSpace 2 _).smul_mem _ (charG2MFRaise_mem_modFormCharSpace ψ φ htuv)

/-- The $`q`-expansion of $`E_2^{\psi,\varphi,t}` is that of $`E_2^{\psi,\varphi}` with
$`q \mapsto q^t`. -/
@[simp]
theorem qExpansion_normalizedCharG2MFRaise (htuv : t * (u * v) ∣ N) :
    haveI : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
    haveI : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
    qExpansion 1 (normalizedCharG2MFRaise ψ φ t htuv) =
      (qExpansion 1 (normalizedCharG2MF ψ φ (N := u * v) dvd_rfl)).expand t (NeZero.ne t) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [normalizedCharG2MFRaise_eq_levelRaise]
  exact ModularForm.qExpansion_levelRaise
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _

/-- The $`q`-expansion of $`E_2^{\psi,\varphi,t}` is supported on the multiples of {lean}`t`. -/
theorem isSupportedOnDvd_qExpansion_normalizedCharG2MFRaise (htuv : t * (u * v) ∣ N) :
    PowerSeries.IsSupportedOnDvd t (qExpansion 1 (normalizedCharG2MFRaise ψ φ t htuv)) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [normalizedCharG2MFRaise_eq_levelRaise]
  exact ModularForm.isSupportedOnDvd_qExpansion_levelRaise
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) _

/-- *The positive coefficients of $`E_2^{\psi,\varphi,t}`* are the twisted divisor sums
$`\sigma_1^{\psi,\varphi}(n / t)` on the indices divisible by {lean}`t`, and zero on the other
positive indices. -/
theorem qExpansion_normalizedCharG2MFRaise_coeff (htuv : t * (u * v) ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (normalizedCharG2MFRaise ψ φ t htuv)).coeff n =
      if t ∣ n then DirichletCharacter.twistedDivisorSum 1 ψ φ (n / t) else 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [normalizedCharG2MFRaise_eq_levelRaise, ModularForm.qExpansion_levelRaise_coeff
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u * v))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv)]
  split_ifs with htn
  · exact qExpansion_normalizedCharG2MF_coeff ψ φ dvd_rfl h hpar hφ
      (Nat.div_ne_zero_iff.mpr ⟨NeZero.ne t, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) htn⟩)
  · rfl

/-- When {lean}`ψ` and {lean}`φ` are not both trivial and $`\psi(-1) \varphi(-1) = 1`, the
coefficient of $`E_2^{\psi,\varphi,t}` at {lean}`t` is $`1` as soon as the Gauss sum
$`g(\varphi^{-1})` in its normalization is nonzero. -/
@[simp↓]
theorem qExpansion_normalizedCharG2MFRaise_coeff_self_of_gaussSum_ne_zero [NeZero v]
    (htuv : t * (u * v) ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1) (hpar : ψ (-1) * φ (-1) = 1)
    (hg : gaussSum φ⁻¹ stdAddChar ≠ 0) :
    (qExpansion 1 (normalizedCharG2MFRaise ψ φ t htuv)).coeff t = 1 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [qExpansion_normalizedCharG2MFRaise, PowerSeries.coeff_expand, ite_eq_left dvd_rfl,
    Nat.div_self (NeZero.pos t)]
  exact qExpansion_normalizedCharG2MF_coeff_one_of_gaussSum_ne_zero ψ φ dvd_rfl h hpar hg

/-- The coefficient of $`E_2^{\psi,\varphi,t}` at {lean}`t` is $`1`. -/
-- Rewrite before simplification turns the q-expansion into `expand t (...)`.
@[simp↓]
theorem qExpansion_normalizedCharG2MFRaise_coeff_self (htuv : t * (u * v) ∣ N)
    (h : ψ ≠ 1 ∨ φ ≠ 1) (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) :
    (qExpansion 1 (normalizedCharG2MFRaise ψ φ t htuv)).coeff t = 1 :=
  haveI : NeZero v :=
    NeZero.of_dvd ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))
  qExpansion_normalizedCharG2MFRaise_coeff_self_of_gaussSum_ne_zero ψ φ htuv h hpar
    (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ
      (isPrimitive_stdAddChar v))

/-- *The constant coefficient of $`E_2^{\psi,\varphi,t}`* is that of $`E_2^{\psi,\varphi}`:
$`-B_2,\varphi / 4` when the first modulus is one, and zero otherwise, with no parity condition. -/
-- Rewrite before the level-raise q-expansion is expanded.
@[simp↓]
theorem qExpansion_normalizedCharG2MFRaise_coeff_zero (htuv : t * (u * v) ∣ N)
    (h : ψ ≠ 1 ∨ φ ≠ 1) (hφ : φ.IsPrimitive) :
    haveI : NeZero v :=
      NeZero.of_dvd ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))
    (qExpansion 1 (normalizedCharG2MFRaise ψ φ t htuv)).coeff 0 =
      if u = 1 then -φ.generalizedBernoulli 2 / 4 else 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  rw [qExpansion_normalizedCharG2MFRaise, PowerSeries.coeff_expand]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
  exact qExpansion_normalizedCharG2MF_coeff_zero ψ φ dvd_rfl h hφ

/-- When {lean}`ψ` and {lean}`φ` are not both trivial and $`\psi(-1) \varphi(-1) = 1`, a raised
normalized weight-two Eisenstein series with character is nonzero as soon as the Gauss sum
$`g(\varphi^{-1})` in its normalization is nonzero. -/
theorem normalizedCharG2MFRaise_ne_zero_of_gaussSum_ne_zero [NeZero v] (htuv : t * (u * v) ∣ N)
    (h : ψ ≠ 1 ∨ φ ≠ 1) (hpar : ψ (-1) * φ (-1) = 1) (hg : gaussSum φ⁻¹ stdAddChar ≠ 0) :
    normalizedCharG2MFRaise ψ φ t htuv ≠ 0 := by
  intro hzero
  have hcoeff :=
    qExpansion_normalizedCharG2MFRaise_coeff_self_of_gaussSum_ne_zero ψ φ htuv h hpar hg
  rw [hzero] at hcoeff
  simp only [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero, zero_ne_one] at hcoeff

/-- A raised normalized weight-two Eisenstein series with character is nonzero. -/
theorem normalizedCharG2MFRaise_ne_zero (htuv : t * (u * v) ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) :
    normalizedCharG2MFRaise ψ φ t htuv ≠ 0 :=
  haveI : NeZero v :=
    NeZero.of_dvd ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))
  normalizedCharG2MFRaise_ne_zero_of_gaussSum_ne_zero ψ φ htuv h hpar
    (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ
      (isPrimitive_stdAddChar v))

end TauCeti.EisensteinSeries
