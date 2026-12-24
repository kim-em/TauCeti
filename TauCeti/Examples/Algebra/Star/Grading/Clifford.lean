/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.LinearCombination
public import TauCeti.Algebra.Star.Grading.Clifford
public import TauCeti.Analysis.Fourier.Winding

set_option doc.verso true

/-!
# Off-diagonal blocks in the matrix model of $`\operatorname{Cl}_2`

In the matrix model of $`\operatorname{Cl}_2` in $`M_2(\mathbb{C})` ({forward}`TauCeti.Clifford₂`),
graded by $`\operatorname{diag}(1, -1)`, an odd element $`s e_2 + t e_1` maps the even summand to
the odd one by multiplication with $`t - i s`, which is $`-i z` for $`z = s + i t`. For real
$`s, t`, the element $`s e_1 + t e_2` does so by $`s - i t`, the complex conjugate of $`z`. Also, an
identity between sign exponents in {lean}`ZMod 2`.

Along the unit circle, $`z = s + i t = \exp(2 \pi i x)` for $`x` in {name}`UnitAddCircle`, the block
$`t - i s = -i z` of $`s e_2 + t e_1` winds once positively around $`0`, while the block
$`s - i(t) = \operatorname{conj}(z)` of $`s e_1 + t e_2` has winding number $`-1`; the winding
numbers are computed with {name}`ContinuousMap.windingNumber`.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti.Clifford₂

/-- The even-to-odd block of `s e₂ + t e₁` is `t - i s = -i (s + i t)`. -/
example (s t : ℂ) : (s • e₂ + t • e₁) 1 0 = t - I * s ∧ t - I * s = -I * (s + I * t) := by
  refine ⟨?_, by linear_combination t * I_mul_I⟩
  simp [e₁_def, e₂_def]
  ring

/-- The even-to-odd block of `s e₁ + t e₂` is `s - i t`, the conjugate of `s + i t` for real
`s, t`. -/
example (s t : ℝ) : ((s : ℂ) • e₁ + (t : ℂ) • e₂) 1 0 = starRingEnd ℂ (s + I * t) := by
  simp [e₁_def, e₂_def, conj_ofReal, conj_I]
  ring

/-- In `ZMod 2`, `p q + (p + q) r = q r + p (q + r)`: the two ways of collecting the sign
exponents of a threefold product of graded elements agree modulo two. -/
example : ∀ p q r : ZMod 2, p * q + (p + q) * r = q * r + p * (q + r) := by decide

/-- Along the unit circle, the even-to-odd block of `s e₂ + t e₁` is `-i z`. -/
example (x : UnitAddCircle) :
    (((AddCircle.fourier 1 x).re : ℂ) • e₂ + ((AddCircle.fourier 1 x).im : ℂ) • e₁) 1 0 =
      ((-I) • AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) x := by
  rw [smul_apply]
  generalize AddCircle.fourier 1 x = z
  apply Complex.ext <;> simp [e₁_def, e₂_def]

/-- The block `-i z` of `s e₂ + t e₁` has winding number `1`. -/
example (h : ∀ x, ((-I) • AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) x ≠ 0) :
    ((-I) • AddCircle.fourier 1 : C(UnitAddCircle, ℂ)).windingNumber h = 1 := by
  rw [ContinuousMap.windingNumber_smul (neg_ne_zero.2 I_ne_zero) _ (fourier_apply_ne_zero 1),
    ContinuousMap.windingNumber_fourier]

/-- Along the unit circle, the even-to-odd block of `s e₁ + t e₂` is `conj z = z⁻¹`, the Fourier
monomial of degree `-1`. -/
example (x : UnitAddCircle) :
    (((AddCircle.fourier 1 x).re : ℂ) • e₁ + ((AddCircle.fourier 1 x).im : ℂ) • e₂) 1 0 =
      AddCircle.fourier (-1) x := by
  rw [AddCircle.fourier_neg]
  generalize AddCircle.fourier 1 x = z
  apply Complex.ext <;> simp [e₁_def, e₂_def]

/-- The block `conj z` of `s e₁ + t e₂` has winding number `-1`. -/
example (h : ∀ x, (AddCircle.fourier (-1) : C(UnitAddCircle, ℂ)) x ≠ 0) :
    (AddCircle.fourier (-1) : C(UnitAddCircle, ℂ)).windingNumber h = -1 :=
  ContinuousMap.windingNumber_fourier (-1) h

end TauCeti.Clifford₂
