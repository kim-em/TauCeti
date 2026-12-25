/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Units
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting modular forms by functions modulo $`M`

For {forward_lean}`(Φ : ZMod M → ℂ)` and a modular form $`f` for $`\Gamma_1(N)` with $`q`-expansion
$`\sum a_n q^n`, the _twist_ $`f \otimes \Phi` is the modular form with $`q`-expansion
$`\sum \Phi(n) a_n q^n`. It is the finite combination of translates

$`(f \otimes \Phi)(\tau) = M^{-1} \sum_{a \bmod M} \mathcal{F}\Phi(a) f(\tau + a / M)`,

where $`\mathcal{F}\Phi` is the discrete Fourier transform of $`\Phi` on {forward_lean}`ZMod M`
({name}`ZMod.dft`): translating by $`a / M` multiplies the $`n`-th coefficient by the root of unity
$`e(an / M)`, and Fourier inversion on {forward_lean}`ZMod M` turns the resulting combination of
roots of unity back into $`\Phi(n)`.

Each translate $`f(\tau + a / M)` is a form for the conjugate of $`\Gamma_1(N)` by
$`[1, a/M; 0, 1]`, and that conjugate contains $`\Gamma_1(L)` as soon as $`N M \mid L` and
$`M^2 \mid L`. So $`f \otimes \Phi` is a modular form of level $`\Gamma_1(L)`, and a cusp form when
$`f` is one; holomorphy and the conditions at the cusps come from mathlib's
{name}`ModularForm.translate` and {name}`CuspForm.translate`. The least such $`L` is
$`M \cdot \operatorname{lcm}(N, M)`.

When $`\Phi = \psi` is a Dirichlet character modulo $`M` and $`f \in M_k(\Gamma_1(N), \chi)`, the
twist lies in $`M_k(\Gamma_1(L), \chi\psi^2)`. Moving $`[1, a/M; 0, 1]` past a matrix
$`\gamma \in \Gamma_0(L)` with lower-right entry $`d` gives a matrix of $`\Gamma_0(N)` whose
lower-right entry agrees with $`d` modulo $`M c`, where $`M^2 c` is the lower-left entry of
$`\gamma`, followed by the translation by $`a d^2 / M`. So $`\chi` takes the value $`\chi(d)` on it
as soon as $`M \cdot \operatorname{cond}(\chi) \mid L`, which holds when $`N M \mid L`. Reindexing
$`a \mapsto a d^2` then multiplies $`\mathcal{F}\psi` by $`\psi(d)^2`. This proves the
transformation law under $`\Gamma_0(L')` for every $`L'` divisible by $`N`,
$`M \cdot \operatorname{cond}(\chi)` and $`M^2`, which can be smaller than $`L`; the module
{module -checked}`TauCeti.NumberTheory.ModularForms.Twist.SharpLevel` uses it to put the twist at
the level of Atkin–Li. No primitivity of $`\psi` is needed. For primitive $`\psi`,
$`\mathcal{F}\psi` is a Gauss-sum multiple of $`\psi^{-1}`
({name}`DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`), and the formula above
becomes the classical expression of the twist through Gauss sums.

## Main definitions

* {forward}`ModularForm.twist`, {forward}`CuspForm.twist`: the twist $`f \otimes \Phi`, from level
  $`\Gamma_1(N)` to level $`\Gamma_1(L)` for $`N \cdot M \mid L` and $`M \cdot M \mid L`, with their
  $`\mathbb{C}`-linear packagings {forward}`ModularForm.twistₗ` and {forward}`CuspForm.twistₗ`.

## Main results

* {forward}`TauCeti.exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom`: moving the
  translation $`[1, a/M; 0, 1]` past $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` with
  $`M^2 \mid \gamma_{10}` yields $`\gamma' [1, a'/M; 0, 1]` for an integral $`\gamma'` and any
  $`a' \equiv a(d^2, \operatorname{mod}(M))`.
* {forward}`TauCeti.Gamma1_map_le_conjAct_upperRightHom`:
  $`\Gamma_1(L) \le [1, a/M; 0, 1]^{-1} \Gamma_1(N) [1, a/M; 0, 1]`.
* {forward}`ModularForm.twist_apply`:
  $`(f \otimes \Phi)(\tau) = M^{-1} \sum_a \mathcal{F}\Phi(a) f(\tau + a / M)`.
* {forward}`ModularForm.twist_coe_cuspForm`: twisting commutes with the inclusion of cusp forms into
  modular forms.
* {forward}`ModularForm.qExpansion_twist_coeff`, {forward}`CuspForm.qExpansion_twist_coeff`:
  $`a_n(f \otimes \Phi) = \Phi(n) a_n(f)`.
* {forward}`ModularForm.coe_twist_mem_functionCharSpace`: the twist of
  $`f \in M_k(\Gamma_1(N), \chi)` by a Dirichlet character $`\psi` modulo $`M` transforms by
  $`\chi\psi^2` under $`\Gamma_0(L')` for every $`L'` divisible by $`N`,
  $`M \cdot \operatorname{cond}(\chi)` and $`M^2`.
* {forward}`ModularForm.twist_mem_modFormCharSpace`,
  {forward}`CuspForm.twist_mem_cuspFormCharSpace`: the twist of $`f \in M_k(\Gamma_1(N), \chi)` by a
  Dirichlet character $`\psi` modulo $`M` lies in $`M_k(\Gamma_1(L), \chi\psi^2)`, and likewise for
  $`S_k`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Proposition 3.64.
* A. O. L. Atkin, W.-C. W. Li, _Twists of newforms and pseudo-eigenvalues of $`W`-operators_,
  Invent. Math. 48 (1978), for the sharper level of the twist.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod
open Matrix.GeneralLinearGroup (upperRightHom)

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {M N L : ℕ} {k : ℤ}

/-- *Moving a translation by $`a / M` past a matrix of $`\Gamma_0(M^2)`.* Let
$`\gamma = [A, B; C, D]` be in $`\operatorname{SL}(2, \mathbb{Z})` with $`C = M^2 c`, and let
$`a' \equiv a(D^2, \operatorname{mod}(M))`. Then $`[1, a/M; 0, 1] \gamma = \gamma' [1, a'/M; 0, 1]`
for some $`\gamma' \in \operatorname{SL}(2, \mathbb{Z})` with lower-left entry $`C`, upper-left
entry $`A + a M c` and lower-right entry $`D - a' M c`.

The congruence on {lean}`a'` is what makes $`\gamma'` integral:
$`A(D) \equiv 1 (\operatorname{mod}(M))`, so $`a(D) \equiv a'(A, \operatorname{mod}(M))`. For
$`M = 0` both translations are the identity ($`a / 0 = 0`) and $`\gamma' = \gamma`. -/
theorem exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom (γ : SL(2, ℤ))
    {c a a' : ℤ} (hc : γ 1 0 = M * M * c) (ha : (a' : ZMod M) = a * (γ 1 1 : ZMod M) ^ 2) :
    ∃ γ' : SL(2, ℤ), γ' 0 0 = γ 0 0 + a * M * c ∧ γ' 1 0 = γ 1 0 ∧
      γ' 1 1 = γ 1 1 - a' * M * c ∧
      upperRightHom ((a : ℝ) / M) * mapGL ℝ γ = mapGL ℝ γ' * upperRightHom ((a' : ℝ) / M) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · exact ⟨γ, by simp, rfl, by simp, by simp⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rwa [Matrix.det_fin_two] at h
  -- `a D ≡ a' A (mod M)`, because `A D ≡ 1 (mod M)`
  obtain ⟨e, he⟩ : (M : ℤ) ∣ a * γ 1 1 - a' * γ 0 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hAD : (γ 0 0 : ZMod M) * γ 1 1 = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod M) hdet
      push_cast [hc, ZMod.natCast_self] at this
      simpa using this
    push_cast
    rw [ha]
    linear_combination (-(a : ZMod M) * γ 1 1) * hAD
  let γ' : SL(2, ℤ) :=
    .mk !![γ 0 0 + a * M * c, γ 0 1 + e - a * a' * c; γ 1 0, γ 1 1 - a' * M * c] (by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + (M * c) * he + (a * a' * c - e) * hc)
  have hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0 + a * M * c, γ 0 1 + e - a * a' * c; γ 1 0, γ 1 1 - a' * M * c] :=
    Matrix.SpecialLinearGroup.coe_mk _
  refine ⟨γ', by simp [hγ'], by simp [hγ'], by simp [hγ'], ?_⟩
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
  have hcR : (γ 1 0 : ℝ) = M * M * c := by exact_mod_cast hc
  have heR : (a : ℝ) * γ 1 1 - a' * γ 0 0 = M * e := by exact_mod_cast he
  -- the `(0, 0)` and `(1, 0)` entries close by `simp`; the `(0, 1)` entry is `a D ≡ a' A`
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix, hγ', hcR] <;>
    field_simp
  · linear_combination heR
  · ring

/-- *The level of a translate by $`a / M`.* For $`N \cdot M \mid L` and $`M \cdot M \mid L`,
$`\Gamma_1(L)` is contained in the conjugate $`[1, a/M; 0, 1]^{-1} \Gamma_1(N) [1, a/M; 0, 1]`, so
the translate $`\tau \mapsto f(\tau + a/M)` of a form for $`\Gamma_1(N)` is a form for
$`\Gamma_1(L)`.
-/
theorem Gamma1_map_le_conjAct_upperRightHom (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (a : ℤ) : (Gamma1 L).map (mapGL ℝ) ≤
      ConjAct.toConjAct (upperRightHom ((a : ℝ) / M))⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨hA, hD, hC⟩ := (Gamma1_mem L γ).mp hγ
  obtain ⟨c, hc, hNc⟩ := CongruenceSubgroup.exists_eq_mul_mul_of_mem_Gamma0 hNL hML
    (Gamma1_le_Gamma0 L hγ)
  have hDM : ((γ 1 1 : ℤ) : ZMod M) = 1 := by
    simpa [map_one] using congrArg (ZMod.castHom (dvd_of_mul_left_dvd hML) (ZMod M)) hD
  obtain ⟨γ', hA', hC', hD', heq⟩ :=
    exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom γ (a := a) (a' := a) hc
      (by rw [hDM]; ring)
  refine ⟨γ', ?_, by rw [heq, mul_inv_cancel_right]⟩
  have hN : ((a * M * c : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [mul_assoc]; exact hNc.mul_left a)
  have hNL' : N ∣ L := dvd_of_mul_right_dvd hNL
  rw [SetLike.mem_coe, Gamma1_mem, hA', hC', hD', Int.cast_add, Int.cast_sub, hN, add_zero,
    sub_zero]
  exact ⟨by simpa [map_one] using congrArg (ZMod.castHom hNL' (ZMod N)) hA,
    by simpa [map_one] using congrArg (ZMod.castHom hNL' (ZMod N)) hD,
    by simpa using congrArg (ZMod.castHom hNL' (ZMod N)) hC⟩

/-- *The twist of a modular form by a function modulo {lean}`M`.* For {lean}`Φ : ZMod M → ℂ` and a
modular form {lean}`f` for $`\Gamma_1(N)`, the modular form $`f \otimes \Phi` for $`\Gamma_1(L)`,
where $`N \cdot M \mid L` and $`M \cdot M \mid L`, given by
$`(f \otimes \Phi)(\tau) = M^{-1} \sum_{a \bmod M} \mathcal{F}\Phi(a) f(\tau + a / M)`
({forward (full := ModularForm.twist_apply)}`twist_apply`). Its $`q`-expansion is
$`\sum \Phi(n) a_n(f) q^n`
({forward (full := ModularForm.qExpansion_twist_coeff)}`qExpansion_twist_coeff`). -/
def _root_.ModularForm.twist [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    _root_.ModularForm ((Gamma1 L).map (mapGL ℝ)) k :=
  (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a •
    _root_.ModularForm.restrict (Gamma1_map_le_conjAct_upperRightHom hNL hML (a.val : ℤ))
      (_root_.ModularForm.translate f (upperRightHom (((a.val : ℤ) : ℝ) / M)))

/-- The defining formula of the twist:
$`(f \otimes \Phi)(\tau) = M^{-1} \sum_a \mathcal{F}\Phi(a) f(\tau + a / M)`. -/
@[simp]
lemma _root_.ModularForm.twist_apply [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (τ : ℍ) :
    ModularForm.twist Φ hNL hML f τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M, 𝓕 Φ a * f (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [ModularForm.twist, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply,
    smul_eq_mul,
    _root_.ModularForm.coe_restrict, _root_.ModularForm.coe_translate,
    ModularForm.slash_upperRightHom_apply, Int.cast_natCast]

/-- The twist by {lean}`Φ`, as a $`\mathbb{C}`-linear map $`M_k(\Gamma_1(N)) \to M_k(\Gamma_1(L))`.
-/
def _root_.ModularForm.twistₗ [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L) :
    _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ]
      _root_.ModularForm ((Gamma1 L).map (mapGL ℝ)) k where
  toFun := ModularForm.twist Φ hNL hML
  map_add' f g := by
    ext τ
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    ext τ
    simp [Finset.mul_sum, mul_left_comm]

@[simp]
lemma _root_.ModularForm.twistₗ_apply [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twistₗ Φ hNL hML f = ModularForm.twist Φ hNL hML f := (rfl)

/-- The twist as a combination of slashes by the translation matrices $`[1, a/M; 0, 1]`. This is
the form in which the transformation law of the twist is computed. -/
private lemma _root_.ModularForm.coe_twist_eq_sum_slash [NeZero M] (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(ModularForm.twist Φ hNL hML f) =
      (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a • (⇑f ∣[k] upperRightHom ((a.val : ℝ) / M)) := by
  ext τ
  simp only [ModularForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ModularForm.slash_upperRightHom_apply]

/-- *The twist of a cusp form by a function modulo {lean}`M`.* For {lean}`Φ : ZMod M → ℂ` and a cusp
form {lean}`f` for $`\Gamma_1(N)`, the cusp form $`f \otimes \Phi` for $`\Gamma_1(L)`, where
$`N \cdot M \mid L` and $`M \cdot M \mid L`, given by
$`(f \otimes \Phi)(\tau) = M^{-1} \sum_{a \bmod M} \mathcal{F}\Phi(a) f(\tau + a / M)`. Its
underlying function is that of the twist of {lean}`f` as a modular form
({forward (full := CuspForm.coe_twist)}`coe_twist`). -/
def _root_.CuspForm.twist [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    _root_.CuspForm ((Gamma1 L).map (mapGL ℝ)) k :=
  (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a •
    _root_.CuspForm.restrict (Gamma1_map_le_conjAct_upperRightHom hNL hML (a.val : ℤ))
      (_root_.CuspForm.translate f (upperRightHom (((a.val : ℤ) : ℝ) / M)))

/-- The defining formula of the twist of a cusp form:
$`(f \otimes \Phi)(\tau) = M^{-1} \sum_a \mathcal{F}\Phi(a) f(\tau + a / M)`. -/
@[simp]
lemma _root_.CuspForm.twist_apply [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (τ : ℍ) :
    CuspForm.twist Φ hNL hML f τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M, 𝓕 Φ a * f (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [CuspForm.twist, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply,
    smul_eq_mul, _root_.CuspForm.coe_restrict, _root_.CuspForm.coe_translate,
    ModularForm.slash_upperRightHom_apply, Int.cast_natCast]

/-- The twist by {lean}`Φ`, as a $`\mathbb{C}`-linear map $`S_k(\Gamma_1(N)) \to S_k(\Gamma_1(L))`.
-/
def _root_.CuspForm.twistₗ [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L) :
    _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ]
      _root_.CuspForm ((Gamma1 L).map (mapGL ℝ)) k where
  toFun := CuspForm.twist Φ hNL hML
  map_add' f g := by
    ext τ
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    ext τ
    simp [Finset.mul_sum, mul_left_comm]

@[simp]
lemma _root_.CuspForm.twistₗ_apply [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    CuspForm.twistₗ Φ hNL hML f = CuspForm.twist Φ hNL hML f := (rfl)

/-- The twist of a cusp form has the same underlying function as the twist of {lean}`f` regarded as
a modular form. -/
@[simp]
lemma _root_.CuspForm.coe_twist [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.twist Φ hNL hML f) =
      ⇑(ModularForm.twist Φ hNL hML (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  ext τ
  simp

/-- The twist of a cusp form, regarded as a modular form, is the twist of the underlying
modular form. -/
theorem _root_.ModularForm.twist_coe_cuspForm [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist Φ hNL hML (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (CuspForm.twist Φ hNL hML f : _root_.ModularForm ((Gamma1 L).map (mapGL ℝ)) k) := by
  ext τ
  simp

section QExpansion

/-- *The $`q`-expansion of a twist.* $`a_n(f \otimes \Phi) = \Phi(n) a_n(f)` for every {lean}`n`. -/
@[simp]
theorem _root_.ModularForm.qExpansion_twist_coeff [NeZero M] (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (ModularForm.twist Φ hNL hML f)).coeff n =
      Φ n * (qExpansion 1 f).coeff n := by
  have : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (one_mem_strictPeriods_Gamma1_map N)⟩
  -- Fourier inversion on `ZMod M` expresses `Φ` through the additive characters
  have hinv (m : ZMod M) : Φ m = (M : ℂ)⁻¹ * ∑ a, 𝓕 Φ a * stdAddChar (a * m) := by
    conv_lhs => rw [← LinearEquiv.symm_apply_apply dft Φ]
    simp [ZMod.invDFT_apply, mul_comm]
  -- translating by `a / M` multiplies `q ^ m` by the root of unity `e(a m / M)`
  have hq (a : ZMod M) (m : ℕ) (τ : ℍ) :
      Function.Periodic.qParam 1 ((((a.val : ℝ) / M) +ᵥ τ : ℍ) : ℂ) ^ m =
        stdAddChar (a * (m : ZMod M)) * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    have ham : a * (m : ZMod M) = ((a.val * m : ℕ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [ham, ZMod.stdAddChar_coe, coe_vadd, Function.Periodic.qParam,
      Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have key : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (Φ m * (qExpansion 1 f).coeff m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (ModularForm.twist Φ hNL hML f τ) := by
    intro τ
    rw [ModularForm.twist_apply]
    refine ((hasSum_sum fun a _ ↦ (_root_.ModularForm.hasSum_qExpansion f one_pos
      (one_mem_strictPeriods_Gamma1_map N) (((a.val : ℝ) / M) +ᵥ τ)).mul_left (𝓕 Φ a)).mul_left
      (M : ℂ)⁻¹).congr_fun fun m ↦ ?_
    rw [hinv, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hq]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma1_map L)
    key n).symm

/-- *The $`q`-expansion of a twisted cusp form.* $`a_n(f \otimes \Phi) = \Phi(n) a_n(f)` for every
{lean}`n`. -/
theorem _root_.CuspForm.qExpansion_twist_coeff [NeZero M] (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (CuspForm.twist Φ hNL hML f)).coeff n =
      Φ n * (qExpansion 1 f).coeff n := by
  rw [CuspForm.coe_twist]
  exact ModularForm.qExpansion_twist_coeff Φ hNL hML _ n

end QExpansion

section Nebentypus

open DirichletCharacter in
/-- One translate of a function with nebentypus {lean}`χ` at level {lean}`N`, slashed by
$`g \in \Gamma_0(L)` with lower-right entry $`d`: the result is $`\chi(d)` times the translate by
$`a d^2 / M`. Besides $`N \mid L` and $`M^2 \mid L`, this needs only
$`M \cdot \operatorname{cond}(\chi) \mid L`: the matrix of $`\Gamma_0(N)` produced by moving the
translation past {lean}`g` has lower-right entry congruent to $`d` modulo $`M c`, where $`M^2 c` is
the lower-left entry of {lean}`g`, hence modulo the conductor of {lean}`χ`. -/
private lemma slash_upperRightHom_slash_mapGL [NeZero M] {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L)
    (hML : M * M ∣ L) (hcL : M * conductor (MulChar.ofUnitHom χ) ∣ L) {f : ℍ → ℂ}
    (hf : ∀ g : Gamma0 N,
      f ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (χ ((Gamma0Map N).toHomUnits g) : ℂ) • f)
    (g : Gamma0 L) (a : ZMod M) :
    (f ∣[k] upperRightHom ((a.val : ℝ) / M)) ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
      (χ (unitsMap hNL ((Gamma0Map L).toHomUnits g)) : ℂ) •
        (f ∣[k] upperRightHom (((a * ((g : SL(2, ℤ)) 1 1 : ZMod M) ^ 2).val : ℝ) / M)) := by
  have hcN := conductor_dvd_level (MulChar.ofUnitHom χ)
  obtain ⟨c, hc, hcc⟩ := CongruenceSubgroup.exists_eq_mul_mul_of_mem_Gamma0
    (by rwa [mul_comm] at hcL) hML g.property
  obtain ⟨γ', -, hC', hD', heq⟩ := exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom
    (g : SL(2, ℤ)) (a := a.val) (a' := (a * ((g : SL(2, ℤ)) 1 1 : ZMod M) ^ 2).val) hc
    (by simp)
  simp only [Int.cast_natCast] at heq
  have hγ' : γ' ∈ Gamma0 N :=
    Gamma0_le_Gamma0_of_dvd hNL (by rw [Gamma0_mem, hC']; exact Gamma0_mem.mp g.property)
  rw [← SlashAction.slash_mul, heq, SlashAction.slash_mul, hf ⟨γ', hγ'⟩]
  have hc0 : ((((a * ((g : SL(2, ℤ)) 1 1 : ZMod M) ^ 2).val : ℤ) * M * c : ℤ) :
      ZMod (conductor (MulChar.ofUnitHom χ))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [mul_assoc]; exact hcc.mul_left _)
  have hχ : χ ((Gamma0Map N).toHomUnits ⟨γ', hγ'⟩) =
      χ (unitsMap hNL ((Gamma0Map L).toHomUnits g)) := by
    -- `χ` factors through its conductor, modulo which the two lower-right entries agree
    obtain ⟨χ₀, hχ₀⟩ := exists_eq_comp_unitsMap_of_factorsThrough hcN
      (factorsThrough_conductor (MulChar.ofUnitHom χ))
    rw [hχ₀, MonoidHom.comp_apply, MonoidHom.comp_apply]
    refine congrArg χ₀ (Units.ext ?_)
    simp only [ZMod.unitsMap_val, MonoidHom.coe_toHomUnits, Gamma0Map_apply, hD', Int.cast_sub,
      ZMod.cast_sub hcN, ZMod.cast_intCast hcN, ZMod.cast_intCast hNL, hc0, sub_zero]
  ext τ
  simp [hχ]

open DirichletCharacter in
/-- The transformation law of the twist, for a bare function {lean}`f` with nebentypus {lean}`χ` at
level {lean}`N`: the twisted function transforms under $`\Gamma_0(L)` by $`\chi\psi^2`, for
$`N \mid L`, $`M^2 \mid L` and $`M \cdot \operatorname{cond}(\chi) \mid L`. -/
private lemma sum_slash_upperRightHom_slash_mapGL [NeZero M] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * conductor (MulChar.ofUnitHom χ) ∣ L) {f : ℍ → ℂ}
    (hf : ∀ g : Gamma0 N,
      f ∣[k] mapGL ℝ (g : SL(2, ℤ)) = (χ ((Gamma0Map N).toHomUnits g) : ℂ) • f)
    (g : Gamma0 L) :
    ((M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 ψ a • (f ∣[k] upperRightHom ((a.val : ℝ) / M))) ∣[k]
        mapGL ℝ (g : SL(2, ℤ)) =
      ((χ.comp (unitsMap hNL) *
          (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2)
          ((Gamma0Map L).toHomUnits g) : ℂ) •
        ((M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 ψ a • (f ∣[k] upperRightHom ((a.val : ℝ) / M))) := by
  set u := unitsMap (dvd_of_mul_left_dvd hML) ((Gamma0Map L).toHomUnits g)
  have hsmul (c : ℂ) (F : ℍ → ℂ) :
      (c • F) ∣[k] mapGL ℝ (g : SL(2, ℤ)) = c • F ∣[k] mapGL ℝ (g : SL(2, ℤ)) :=
    _root_.ModularForm.SL_smul_slash k g F c
  -- `𝓕 ψ (a) = ψ(u) ^ 2 * 𝓕 ψ (a u²)`: the Fourier transform of `ψ` is `ψ⁻¹`-equivariant
  have hF (a : ZMod M) : 𝓕 ψ a = ψ u ^ 2 * 𝓕 ψ (a * (u : ZMod M) ^ 2) := by
    have h := dft_comp_unitMul (⇑ψ) (u ^ 2) (↑(u ^ 2) * a)
    have hfun : (fun j ↦ ψ (↑(u ^ 2) * j)) = ψ ↑(u ^ 2) • ⇑ψ := by
      ext j
      simp
    rw [hfun, _root_.map_smul, Units.inv_mul_cancel_left, Pi.smul_apply, smul_eq_mul] at h
    rw [← h, mul_comm _ a]
    simp [Units.val_pow_eq_pow_val]
  -- reindexing `a ↦ a u²` pulls out `ψ(u) ^ 2`
  have hre (c : ℂ) (F : ZMod M → ℍ → ℂ) :
      ∑ a : ZMod M, 𝓕 ψ a • c • F (a * (u : ZMod M) ^ 2) = (c * ψ u ^ 2) • ∑ a, 𝓕 ψ a • F a := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Units.mulRight (u ^ 2)) _ _ fun a ↦ ?_
    simp only [Units.mulRight_apply, Units.val_pow_eq_pow_val]
    rw [hF a, smul_smul, smul_smul]
    congr 1
    ring
  have hval : ((χ.comp (unitsMap hNL) *
      (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2)
        ((Gamma0Map L).toHomUnits g) : ℂ) =
      χ (unitsMap hNL ((Gamma0Map L).toHomUnits g)) * ψ u ^ 2 := by
    simp [u]
  have hu : (u : ZMod M) = ((g : SL(2, ℤ)) 1 1 : ZMod M) := by
    simp [u, ZMod.unitsMap_val, Gamma0Map_apply, ZMod.cast_intCast (dvd_of_mul_left_dvd hML)]
  rw [hsmul, SlashAction.sum_slash]
  simp_rw [hsmul, slash_upperRightHom_slash_mapGL hNL hML hcL hf g, ← hu]
  rw [hre _ (fun b ↦ f ∣[k] upperRightHom ((b.val : ℝ) / M)), hval, smul_comm]

open DirichletCharacter in
/-- *The nebentypus of a twist, at every admissible level.* For $`f \in M_k(\Gamma_1(N), \chi)` and
a Dirichlet character {lean}`ψ` modulo {lean}`M`, the function $`f \otimes \psi` transforms under
$`\Gamma_0(L')` by $`\chi\psi^2`, both characters read at level {lean}`L'`, for every {lean}`L'`
with $`N \mid L'`, $`M^2 \mid L'` and $`M \cdot \operatorname{cond}(\chi) \mid L'`. This level can
be smaller than the level {lean}`L` at which $`f \otimes \psi` is constructed, which needs
$`N M \mid L`. The least such {lean}`L'` is
$`\operatorname{lcm}(N, M \cdot \operatorname{cond}(\chi), M^2)`, which for primitive {lean}`ψ` is
the level of Atkin–Li. -/
theorem _root_.ModularForm.coe_twist_mem_functionCharSpace [NeZero M]
    (ψ : DirichletCharacter ℂ M) (hNL : N * M ∣ L) (hML : M * M ∣ L) {L' : ℕ} (hNL' : N ∣ L')
    (hML' : M * M ∣ L') {χ : (ZMod N)ˣ →* ℂˣ} (hcL' : M * conductor (MulChar.ofUnitHom χ) ∣ L')
    {f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    ⇑(ModularForm.twist ψ hNL hML f) ∈ functionCharSpace k
      (χ.comp (unitsMap hNL') * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML'))) ^ 2) := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hf
  refine (mem_functionCharSpace_iff _ _ _).mpr fun g ↦ ?_
  rw [ModularForm.coe_twist_eq_sum_slash]
  exact sum_slash_upperRightHom_slash_mapGL ψ hNL' hML' hcL' hf g

/-- *The nebentypus of a twist.* For a Dirichlet character {lean}`ψ` modulo {lean}`M` and
$`f \in M_k(\Gamma_1(N), \chi)`, the twist $`f \otimes \psi` lies in
$`M_k(\Gamma_1(L), \chi\psi^2)`, both characters read at level {lean}`L` along the reduction maps.
-/
theorem _root_.ModularForm.twist_mem_modFormCharSpace [NeZero M]
    (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    ModularForm.twist ψ hNL hML f ∈ modFormCharSpace k
      (χ.comp (unitsMap (dvd_of_mul_right_dvd hNL)) *
        (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) :=
  (coe_mem_functionCharSpace_iff _ _ _).mp <| ModularForm.coe_twist_mem_functionCharSpace ψ hNL
    hML (dvd_of_mul_right_dvd hNL) hML
    ((mul_dvd_mul_left M (DirichletCharacter.conductor_dvd_level _)).trans
      (by rwa [mul_comm] at hNL)) hf

/-- *The nebentypus of a twisted cusp form.* For a Dirichlet character {lean}`ψ` modulo {lean}`M`
and $`f \in S_k(\Gamma_1(N), \chi)`, the twist $`f \otimes \psi` lies in
$`S_k(\Gamma_1(L), \chi\psi^2)`. -/
theorem _root_.CuspForm.twist_mem_cuspFormCharSpace [NeZero M] (ψ : DirichletCharacter ℂ M)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    CuspForm.twist ψ hNL hML f ∈ cuspFormCharSpace k
      (χ.comp (unitsMap (dvd_of_mul_right_dvd hNL)) *
        (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) := by
  rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, CuspForm.coe_twist]
  exact ModularForm.coe_twist_mem_functionCharSpace ψ hNL hML (dvd_of_mul_right_dvd hNL) hML
    ((mul_dvd_mul_left M (DirichletCharacter.conductor_dvd_level _)).trans
      (by rwa [mul_comm] at hNL)) ((coe_mem_modFormCharSpace_iff k χ f).mpr hf)

end Nebentypus

end TauCeti
