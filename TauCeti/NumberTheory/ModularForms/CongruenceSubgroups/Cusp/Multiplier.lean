/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp multipliers of $`\Gamma_0(N)` with a Dirichlet character

Let $`\chi` be a Dirichlet character modulo $`N` and
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})`. The
stabilizer of the cusp $`\gamma \infty` in $`\Gamma_0(N)` is generated, up to sign, by
$`\operatorname{cuspGeneratorGamma0}(N, \gamma) = \gamma T^w \gamma^{-1}`, whose lower-right entry
is $`1 + wac` for {forward_lean}`w = TauCeti.cuspWidthGamma0 N γ`. Its value under $`\chi` is the
_multiplier_ $`\zeta = \chi(1 + wac)` of the cusp: a function $`f` with
$`f(\delta z) = \chi(d_\delta) f(z)` for $`\delta \in \Gamma_0(N)` satisfies
$`f(\gamma (z + w)) = \zeta f(\gamma z)`. The cusp is _regular_ for $`\chi` when $`\zeta = 1`, so
that $`z \mapsto f(\gamma z)` is periodic, and _irregular_ otherwise.

The multiplier is an $`N / w`-th root of unity, since the $`N / w`-th power of the generator is
$`\gamma T^N \gamma^{-1}`, which has lower-right entry $`1` modulo $`N`. It depends only on the cusp
orbit. The cusp $`\infty` is regular for every character, and every cusp is regular for the trivial
character. At level $`9`, the cusp $`1/3` has width $`1` and multiplier $`\chi(4)`; it is irregular
for every character with $`\chi(4) \ne 1`, such as the even characters of order $`3`, and such
characters exist.

## Main declarations

* {forward}`TauCeti.cuspMultiplier`: the multiplier $`\chi(1 + wac)` of the cusp $`\gamma \infty`.
* {forward}`TauCeti.IsRegularCusp`: the multiplier is $`1`.
* {forward}`TauCeti.cuspMultiplier_pow_div_cuspWidthGamma0`: the multiplier is an $`N / w`-th root
  of unity.
* {forward}`TauCeti.cuspMultiplier_eq_of_cuspOrbitOfSL2Z_eq`: it depends only on the cusp orbit.
* {forward}`TauCeti.exists_not_isRegularCusp_nine`: some character modulo $`9` has an irregular
  cusp.

## References

* Henryk Iwaniec, _Spectral Methods of Automorphic Forms_, §2.4 and §3.4.
* Andrew R. Booker, Min Lee and Andreas Strömbergsson, *Twist-minimal trace formulas and the
  Selberg eigenvalue conjecture*, arXiv:1803.06016, §1.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

/-- *The multiplier of the cusp $`\gamma \infty` for the character {lean}`χ`*: the value
$`\chi(1 + wac)` of {lean}`χ` at the lower-right entry of the generator
$`\operatorname{cuspGeneratorGamma0}(N, \gamma) = \gamma T^w \gamma^{-1}` of the stabilizer, where
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix}` and
{forward_lean}`w = cuspWidthGamma0 N γ`. -/
def cuspMultiplier (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) : R :=
  χ (Gamma0Map N (cuspGeneratorGamma0 N γ))

theorem cuspMultiplier_def (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    cuspMultiplier χ γ = χ (Gamma0Map N (cuspGeneratorGamma0 N γ)) := (rfl)

/-- The multiplier of $`\gamma \infty = a / c` is $`\chi(1 + wac)` for
{forward_lean}`w = cuspWidthGamma0 N γ`. -/
theorem cuspMultiplier_eq (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    cuspMultiplier χ γ = χ ((1 + cuspWidthGamma0 N γ * γ 0 0 * γ 1 0 : ℤ) : ZMod N) := by
  rw [cuspMultiplier, Gamma0Map_cuspGeneratorGamma0]

/-- The multiplier of the cusp $`\infty` is $`1`. -/
@[simp]
theorem cuspMultiplier_one_right (χ : DirichletCharacter R N) : cuspMultiplier χ 1 = 1 := by
  rw [cuspMultiplier, Gamma0Map_cuspGeneratorGamma0_one, map_one]

/-- For the trivial character every multiplier is $`1`, since $`1 + wac` is a unit modulo {lean}`N`.
-/
@[simp]
theorem cuspMultiplier_one_left (γ : SL(2, ℤ)) :
    cuspMultiplier (1 : DirichletCharacter R N) γ = 1 := by
  -- the trivial character is `1` on units, and `Gamma0Map` lands in units via `toHomUnits`
  rw [cuspMultiplier, ← MonoidHom.coe_toHomUnits, MulChar.one_apply_coe]

/-- *The multiplier is an $`N / w`-th root of unity*, for {forward_lean}`w = cuspWidthGamma0 N γ`:
the $`N / w`-th power of the generator is $`\gamma T^N \gamma^{-1}`, whose lower-right entry
$`1 + Nac` is $`1` modulo {lean}`N`. -/
theorem cuspMultiplier_pow_div_cuspWidthGamma0 (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    cuspMultiplier χ γ ^ (N / cuspWidthGamma0 N γ) = 1 := by
  have hpow : ((cuspGeneratorGamma0 N γ ^ (N / cuspWidthGamma0 N γ) : Gamma0 N) : SL(2, ℤ)) =
      γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ := by
    rw [Subgroup.coe_pow, coe_cuspGeneratorGamma0, conj_pow, ← zpow_natCast, ← _root_.zpow_mul,
      ← Nat.cast_mul, Nat.mul_div_cancel' (cuspWidthGamma0_dvd N γ)]
  rw [cuspMultiplier, ← map_pow, ← map_pow, Gamma0Map_apply, hpow, γ.coe_conj_T_zpow]
  simp

/-- The multiplier depends only on the cusp orbit. -/
theorem cuspMultiplier_eq_of_cuspOrbitOfSL2Z_eq [NeZero N] (χ : DirichletCharacter R N)
    {γ γ' : SL(2, ℤ)} (h : (Gamma0 N).cuspOrbitOfSL2Z γ = (Gamma0 N).cuspOrbitOfSL2Z γ') :
    cuspMultiplier χ γ' = cuspMultiplier χ γ := by
  rw [cuspMultiplier, Gamma0Map_cuspGeneratorGamma0_eq_of_cuspOrbitOfSL2Z_eq N h, cuspMultiplier]

/-- *A regular cusp for {lean}`χ`*: the cusp $`\gamma \infty` whose multiplier $`\chi(1 + wac)` is
$`1`, so that $`z \mapsto f(\gamma z)` is $`w`-periodic for every $`f` transforming under
$`\Gamma_0(N)` by {lean}`χ`. -/
def IsRegularCusp (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) : Prop :=
  cuspMultiplier χ γ = 1

theorem isRegularCusp_iff (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    IsRegularCusp χ γ ↔ cuspMultiplier χ γ = 1 := Iff.rfl

/-- The cusp $`\infty` is regular for every character. -/
@[simp]
theorem isRegularCusp_one_right (χ : DirichletCharacter R N) : IsRegularCusp χ 1 :=
  cuspMultiplier_one_right χ

/-- Every cusp is regular for the trivial character. -/
@[simp]
theorem isRegularCusp_one_left (γ : SL(2, ℤ)) : IsRegularCusp (1 : DirichletCharacter R N) γ :=
  cuspMultiplier_one_left γ

/-- Regularity depends only on the cusp orbit. -/
theorem isRegularCusp_iff_of_cuspOrbitOfSL2Z_eq [NeZero N] (χ : DirichletCharacter R N)
    {γ γ' : SL(2, ℤ)} (h : (Gamma0 N).cuspOrbitOfSL2Z γ = (Gamma0 N).cuspOrbitOfSL2Z γ') :
    IsRegularCusp χ γ' ↔ IsRegularCusp χ γ := by
  rw [isRegularCusp_iff, isRegularCusp_iff, cuspMultiplier_eq_of_cuspOrbitOfSL2Z_eq χ h]

/-- At level $`9` the cusp $`1/3`, represented by any
$`\gamma = \begin{pmatrix} 1 & b \\ 3 & d \end{pmatrix}`, has width $`1` and multiplier
$`\chi(1 + 1 \cdot 1 \cdot 3) = \chi(4)`. -/
theorem cuspMultiplier_nine (χ : DirichletCharacter R 9) {γ : SL(2, ℤ)} (h₀₀ : γ 0 0 = 1)
    (h₁₀ : γ 1 0 = 3) : cuspMultiplier χ γ = χ 4 := by
  have hw : cuspWidthGamma0 9 γ = 1 := by
    rw [cuspWidthGamma0_def, h₁₀]
    norm_num
  rw [cuspMultiplier_eq, hw, h₀₀, h₁₀]
  norm_num

/-- *An irregular cusp*: some Dirichlet character modulo $`9` has the cusp $`1/3` irregular,
namely any character with $`\chi(4) \ne 1`, which exists because $`4 \ne 1` modulo $`9`. -/
theorem exists_not_isRegularCusp_nine :
    ∃ χ : DirichletCharacter ℂ 9, ∀ γ : SL(2, ℤ), γ 0 0 = 1 → γ 1 0 = 3 → ¬IsRegularCusp χ γ := by
  obtain ⟨χ, hχ⟩ :=
    DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 9) (a := 4) (by decide)
  exact ⟨χ, fun γ h₀₀ h₁₀ ↦ by rwa [isRegularCusp_iff, cuspMultiplier_nine χ h₀₀ h₁₀]⟩

end TauCeti
