/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Critical
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical infinity types of $`\mathbb{Q}(i)`

This file checks the API of critical algebraic infinity types
({name}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCriticalFor`) on $`\mathbb{Q}(i)`, with
its embeddings $`\varphi : i \mapsto I` and $`\operatorname{star}(\varphi) : i \mapsto -I` and the
CM type $`\Phi = \{\varphi\}` of {forward}`TauCeti.GaussianRationalsCMType`.

* The type $`\mu` with $`\mu(\varphi) = -2` and $`\mu(\operatorname{star}(\varphi)) = 1` is critical
  for $`\Phi`, with derivative index $`a = 1` and dual index $`\beta = 1`
  ({forward (full := TauCeti.GaussianRationalsCMType.criticalTwo_isCriticalFor)}`criticalTwo_isCriticalFor`,
  {forward (full := TauCeti.GaussianRationalsCMType.derivIndex_criticalTwo)}`derivIndex_criticalTwo`,
  {forward (full := TauCeti.GaussianRationalsCMType.dualIndex_criticalTwo)}`dualIndex_criticalTwo`).
* A type vanishing at $`\varphi` is not critical for $`\Phi`: criticality for $`\Phi` asks for
  $`a \ge 0`, that is $`\mu(\varphi) \le -1`
  ({forward (full := TauCeti.GaussianRationalsCMType.not_isCriticalFor_of_apply_φ_eq_zero)}`not_isCriticalFor_of_apply_φ_eq_zero`).
* The constant type $`-1`, of weight $`-2`, is not critical: its negative support contains both
  embeddings
  ({forward (full := TauCeti.GaussianRationalsCMType.not_isCritical_const_neg_one)}`not_isCritical_const_neg_one`).
* For a Hecke character with $`\chi((\lambda)) = \lambda^{-4}`, the ideal exponent is $`-4` at
  $`\varphi` and $`0` at {forward_lean (ns := TauCeti.GaussianRationalsCMType)}`star φ`; it is
  critical with CM type $`\Phi`, value index $`\alpha = 4` and dual index $`\beta = 0`
  ({forward (full := TauCeti.GaussianRationalsCMType.criticalCMType_idealFour)}`criticalCMType_idealFour`,
  {forward (full := TauCeti.GaussianRationalsCMType.valueIndex_idealFour)}`valueIndex_idealFour`,
  {forward (full := TauCeti.GaussianRationalsCMType.dualIndex_idealFour)}`dualIndex_idealFour`). Its
  negative, the idelic exponent $`4` at $`\varphi`, has empty negative support and is not critical
  ({forward (full := TauCeti.GaussianRationalsCMType.not_isCritical_neg_idealFour)}`not_isCritical_neg_idealFour`).

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1, Definition 1.2.
-/

public section

open TauCeti.GlobalNumberFields AlgebraicInfinityType

namespace TauCeti.GaussianRationalsCMType

open Classical in
/-- The algebraic infinity type of $`\mathbb{Q}(i)` with exponent $`-2` at $`\varphi : i \mapsto I`
and $`1` at $`\operatorname{star}(\varphi) : i \mapsto -I`. -/
noncomputable def criticalTwo : AlgebraicInfinityType K :=
  fun σ ↦ if σ = φ then -2 else 1

@[simp]
theorem criticalTwo_φ : criticalTwo φ = -2 := by
  simp [criticalTwo]

@[simp]
theorem criticalTwo_star_φ : criticalTwo (star φ) = 1 := by
  simp [criticalTwo, star_φ_ne_self]

/-- The type $`\mu = (-2, 1)` is critical for $`\{i \mapsto I\}`. -/
theorem criticalTwo_isCriticalFor : criticalTwo.IsCriticalFor Φ := by
  refine isCriticalFor_def.2 fun σ ↦ ?_
  rcases eq_or_eq_star σ with rfl | rfl <;> simp [mem_Φ_iff]

/-- The derivative index of $`\mu = (-2, 1)` is $`a = 1`. -/
theorem derivIndex_criticalTwo : criticalTwo.derivIndex Φ = fun _ ↦ 1 := by
  funext σ
  rw [derivIndex_def, valueIndex_def, mem_Φ_iff.1 σ.property, criticalTwo_φ]
  rfl

/-- The dual index of $`\mu = (-2, 1)` is $`\beta = 1`. -/
theorem dualIndex_criticalTwo : criticalTwo.dualIndex Φ = fun _ ↦ 1 := by
  funext σ
  rw [dualIndex_def, mem_star_Φ_iff.1 σ.property, criticalTwo_star_φ]
  rfl

/-- A type vanishing at {name}`φ` is not critical for $`\{i \mapsto I\}`: criticality needs
$`\mu(\varphi) \le -1`. -/
theorem not_isCriticalFor_of_apply_φ_eq_zero {μ : AlgebraicInfinityType K} (h : μ φ = 0) :
    ¬μ.IsCriticalFor Φ := fun hμ ↦ by
  have := hμ.apply_neg (mem_Φ_iff.2 rfl)
  omega

/-- *The constant type $`-1` is not critical*, although it is negative on $`\{i \mapsto I\}`: its
negative support is both embeddings, not a CM type. -/
theorem not_isCritical_const_neg_one : ¬IsCritical (fun _ ↦ -1 : AlgebraicInfinityType K) :=
  not_isCritical_of_apply_star_eq (μ := fun _ ↦ -1) φ rfl

open Classical in
/-- The ideal exponent of a Hecke character of $`\mathbb{Q}(i)` with
$`\chi((\lambda)) = \lambda^{-4}`: $`-4` at {name}`φ` and $`0` at {lean}`star φ`. -/
noncomputable def idealFour : AlgebraicInfinityType K :=
  fun σ ↦ if σ = φ then -4 else 0

@[simp]
theorem idealFour_φ : idealFour φ = -4 := by
  simp [idealFour]

@[simp]
theorem idealFour_star_φ : idealFour (star φ) = 0 := by
  simp [idealFour, star_φ_ne_self]

theorem idealFour_isCriticalFor : idealFour.IsCriticalFor Φ := by
  refine isCriticalFor_def.2 fun σ ↦ ?_
  rcases eq_or_eq_star σ with rfl | rfl <;> simp [mem_Φ_iff]

/-- The CM type of the ideal exponent $`(-4, 0)` is $`\{i \mapsto I\}`. -/
theorem criticalCMType_idealFour :
    idealFour.criticalCMType idealFour_isCriticalFor.isCritical = Φ :=
  ((isCriticalFor_iff_eq_criticalCMType _).1 idealFour_isCriticalFor).symm

/-- The value index of the ideal exponent $`(-4, 0)` is $`\alpha = 4`. -/
theorem valueIndex_idealFour : idealFour.valueIndex Φ = fun _ ↦ 4 := by
  funext σ
  rw [valueIndex_def, mem_Φ_iff.1 σ.property, idealFour_φ]
  rfl

/-- The dual index of the ideal exponent $`(-4, 0)` is $`\beta = 0`. -/
theorem dualIndex_idealFour : idealFour.dualIndex Φ = fun _ ↦ 0 := by
  funext σ
  rw [dualIndex_def, mem_star_Φ_iff.1 σ.property, idealFour_star_φ]
  rfl

/-- *The idelic exponent $`(4, 0)` is not critical*: reading the idelic exponent as the ideal
exponent would make the negative support empty and reject the critical character. -/
theorem not_isCritical_neg_idealFour : ¬(-idealFour).IsCritical := fun h ↦ by
  have := isCritical_iff.1 h φ
  simp only [Pi.neg_apply, idealFour_φ, idealFour_star_φ] at this
  omega

end TauCeti.GaussianRationalsCMType
