/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta
import scripts.DocRoles

set_option doc.verso true

/-!
# The transformation of Siegel functions under $`\operatorname{SL}_2(\mathbb{Z})`

The Siegel functions $`g_r`, $`r \in \mathbb{R}^2` ({name}`TauCeti.ModularForm.siegelFunction`), are
permuted by $`\operatorname{SL}_2(\mathbb{Z})` up to explicit twelfth roots of unity: for every
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}_2(\mathbb{Z})`,

  $`g_r(\gamma \tau) = \varepsilon(\gamma)^2 g_{r \gamma}(\tau)`

for all $`r \in \mathbb{R}^2` and all $`\tau` in the upper half-plane, where $`r \gamma` is the row
vector $`r` multiplied on the right by $`\gamma` and $`\varepsilon(\gamma)`, i.e.
{name}`TauCeti.ModularForm.etaMultiplier` applied to $`\gamma`, is the eta multiplier, so that
$`\varepsilon(\gamma)^2` is the multiplier of $`\eta^2`. The root of unity depends only on
$`\gamma`, not on $`r`. For the generators $`T = [[1, 1], [0, 1]]` and $`S = [[0, -1], [1, 0]]` it
is $`\varepsilon(T)^2 = e^{\pi i / 6}` and $`\varepsilon(S)^2 = -i`:

* $`g_r(\tau + 1) = e^{\pi i / 6} g_{(r_1, r_1 + r_2)}(\tau)`
  ({name (full := TauCeti.ModularForm.siegelFunction_apply_add_one)}`siegelFunction_apply_add_one`),
  and
* $`g_r(-1/\tau) = -i g_{(r_2, -r_1)}(\tau)`
  ({forward (full := TauCeti.ModularForm.siegelFunction_apply_neg_one_div)}`siegelFunction_apply_neg_one_div`).

The law for $`S` is Jacobi's imaginary transformation of the theta product
({name}`TauCeti.qTheta_exp_neg_one_div`) at $`z = r_2 \tau - r_1`; the exponential factors of the
two Siegel functions absorb the exponential factor of that transformation exactly. The general law
follows because $`S` and $`T` generate $`\operatorname{SL}_2(\mathbb{Z})`, the right action
$`r \mapsto r \gamma` composes correctly and $`\varepsilon^2` is a character of
$`\operatorname{SL}_2(\mathbb{Z})`
({name (full := TauCeti.ModularForm.etaMultiplier_mul_sq)}`etaMultiplier_mul_sq`).

The Kronecker-symbol form of the eta multiplier then gives the multiplier in closed form, as in
Kubert and Lang: since $`c` and $`d` are coprime, one of them is odd, and

* $`\varepsilon(\gamma)^2 = \exp(\pi i (b d (1 - c^2) + c (a + d - 3)) / 6)` if $`c` is odd,
* $`\varepsilon(\gamma)^2 = -i \exp(\pi i (a c (1 - d^2) + d (b - c + 3)) / 6)` if $`d` is odd.

These exact phases are what is needed to compute the action of $`\operatorname{SL}_2(\mathbb{Z})` on
a product of Siegel functions, and hence the conjugates of their values at CM points. Together with
the translations of $`r` by $`\mathbb{Z}^2`
({name (full := TauCeti.ModularForm.siegelFunction_add_intCast)}`siegelFunction_add_intCast`), this
is the input for deciding when a product of Siegel functions of level $`N` is a modular function for
$`\Gamma(N)`.

## Main results

* {forward}`TauCeti.ModularForm.siegelFunction_apply_neg_one_div`:
  $`g_r(-1/\tau) = -i g_{(r_2, -r_1)}(\tau)`.
* {forward}`TauCeti.ModularForm.siegelFunction_smul_eq_etaMultiplier_sq_mul`:
  $`g_r(\gamma \tau) = \varepsilon(\gamma)^2 g_{r \gamma}(\tau)` for all $`\gamma`, $`r` and
  $`\tau`.
* {forward}`TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul`: in particular the multiplier is
  a twelfth root of unity.
* {forward}`TauCeti.ModularForm.siegelFunction_smul_eq_exp_mul_of_odd_c`,
  {forward}`TauCeti.ModularForm.siegelFunction_smul_eq_neg_I_mul_exp_mul_of_odd_d`: the
  transformation law with the multiplier in closed form.

## References

* D. S. Kubert, S. Lang, _Modular Units_, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2, §1 (the transformation formula K 1 of Klein forms and its consequence for Siegel
  functions, with the multiplier in closed form).
* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §2,
  Proposition 2.3.
-/

public section

open Complex Matrix
open UpperHalfPlane hiding I
open scoped Real MatrixGroups
open TauCeti.Matrix.SpecialLinearGroup

namespace TauCeti.ModularForm

/-- *The transformation $`\tau \mapsto -1/\tau`*: $`g_r(-1/\tau) = -i g_{r S}(\tau)` on the upper
half-plane, where $`r S = (r_2, -r_1)` is the row vector {lean}`r` multiplied on the right by
$`S = [[0, -1], [1, 0]]`. -/
theorem siegelFunction_apply_neg_one_div (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction r (-1 / τ) = -I * siegelFunction ![r 1, -r 0] τ := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hw : cexp (2 * π * I * (r 0 * (-1 / τ) + r 1)) =
      cexp (2 * π * I * ((r 1 * τ + ((-r 0 : ℝ) : ℂ)) / τ)) := by
    congr 1
    push_cast
    field_simp
    ring
  simp only [siegelFunction_eq_qTheta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hw, qTheta_exp_neg_one_div hτ]
  have he : cexp (π * I * bernoulliFun 2 (r 0) * (-1 / τ)) * cexp (π * I * r 1 * (r 0 - 1)) *
      cexp (π * I * (((r 1 * τ + ((-r 0 : ℝ) : ℂ)) ^ 2 + (r 1 * τ + ((-r 0 : ℝ) : ℂ)) + 1 / 6) / τ +
        τ / 6 - (r 1 * τ + ((-r 0 : ℝ) : ℂ)))) =
      cexp (π * I * bernoulliFun 2 (r 1) * τ) * cexp (π * I * ((-r 0 : ℝ) : ℂ) * (r 1 - 1)) := by
    simp only [← Complex.exp_add, bernoulliFun_two]
    congr 1
    push_cast
    field_simp
    ring
  linear_combination (I * qTheta (cexp (2 * π * I * τ))
    (cexp (2 * π * I * (r 1 * τ + ((-r 0 : ℝ) : ℂ))))) * he

/-- *The transformation of Siegel functions under $`\operatorname{SL}_2(\mathbb{Z})`.* For
$`\gamma \in \operatorname{SL}_2(\mathbb{Z})`,
$`g_r(\gamma \tau) = \varepsilon(\gamma)^2 g_{r \gamma}(\tau)` for every $`r \in \mathbb{R}^2` and
every {lean}`τ` in the upper half-plane, where $`r \gamma` is the row vector {lean}`r` multiplied on
the right by {lean}`γ` and $`\varepsilon(\gamma)` is the eta multiplier, so that
$`\varepsilon(\gamma)^2` is the multiplier of $`\eta^2`. -/
theorem siegelFunction_smul_eq_etaMultiplier_sq_mul (γ : SL(2, ℤ)) (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r ↑(γ • τ) = etaMultiplier γ ^ 2 *
      siegelFunction (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction generalizing r τ with
  | one => simp
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [etaMultiplier_S_sq, vecMul_map_modularGroup_S,
        ← siegelFunction_apply_neg_one_div r τ.im_pos, modular_S_smul, coe_mk, neg_div, one_div,
        inv_neg]
    · rw [etaMultiplier_T_sq, vecMul_map_modularGroup_T, ← siegelFunction_apply_add_one,
        modular_T_smul, coe_vadd, add_comm, ofReal_one]
  | mul g h _ _ hg hh =>
    rw [mul_smul, hg, hh, SpecialLinearGroup.vecMul_map_mul, etaMultiplier_mul_sq, mul_assoc]
  | inv g _ hg =>
    have h := hg (r ᵥ* (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) (g⁻¹ • τ)
    rw [smul_inv_smul, SpecialLinearGroup.vecMul_map_inv_vecMul_map] at h
    have hmul : etaMultiplier g⁻¹ ^ 2 * etaMultiplier g ^ 2 = 1 := by
      rw [← etaMultiplier_mul_sq, inv_mul_cancel, etaMultiplier_one, one_pow]
    rw [h, ← mul_assoc, hmul, one_mul]

/-- The multiplier in the transformation law of the Siegel functions is a twelfth root of unity: for
every $`\gamma \in \operatorname{SL}_2(\mathbb{Z})` there is $`\varepsilon` with
$`\varepsilon^{12} = 1` and $`g_r(\gamma \tau) = \varepsilon g_{r \gamma}(\tau)` for every $`r` and
$`\tau`. -/
theorem exists_siegelFunction_smul_eq_mul (γ : SL(2, ℤ)) :
    ∃ ε : ℂ, ε ^ 12 = 1 ∧ ∀ (r : Fin 2 → ℝ) (τ : ℍ), siegelFunction r ↑(γ • τ) =
      ε * siegelFunction (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ :=
  ⟨etaMultiplier γ ^ 2, by rw [← pow_mul, etaMultiplier_pow_twentyFour],
    siegelFunction_smul_eq_etaMultiplier_sq_mul γ⟩

/-- *The transformation of Siegel functions, odd $`c`* (Kubert–Lang): for
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}_2(\mathbb{Z})` with
$`c` odd, $`g_r(\gamma \tau) = \exp(\pi i (b d (1 - c^2) + c (a + d - 3)) / 6) g_{r \gamma}(\tau)`.
-/
theorem siegelFunction_smul_eq_exp_mul_of_odd_c (γ : SL(2, ℤ)) (hc : Odd (γ 1 0))
    (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r ↑(γ • τ) = cexp (π * I *
      ((γ 0 1 * γ 1 1 * (1 - γ 1 0 ^ 2) + γ 1 0 * (γ 0 0 + γ 1 1 - 3) : ℤ) : ℂ) / 6) *
        siegelFunction (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ := by
  rw [siegelFunction_smul_eq_etaMultiplier_sq_mul, etaMultiplier_sq_eq_exp_of_odd_c γ hc]

/-- *The transformation of Siegel functions, odd $`d`* (Kubert–Lang): for
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}_2(\mathbb{Z})` with
$`d` odd,
$`g_r(\gamma \tau) = -i \exp(\pi i (a c (1 - d^2) + d (b - c + 3)) / 6) g_{r \gamma}(\tau)`. -/
theorem siegelFunction_smul_eq_neg_I_mul_exp_mul_of_odd_d (γ : SL(2, ℤ)) (hd : Odd (γ 1 1))
    (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r ↑(γ • τ) = -I * cexp (π * I *
      ((γ 0 0 * γ 1 0 * (1 - γ 1 1 ^ 2) + γ 1 1 * (γ 0 1 - γ 1 0 + 3) : ℤ) : ℂ) / 6) *
        siegelFunction (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ := by
  rw [siegelFunction_smul_eq_etaMultiplier_sq_mul, etaMultiplier_sq_eq_neg_I_mul_exp_of_odd_d γ hd]

end TauCeti.ModularForm
