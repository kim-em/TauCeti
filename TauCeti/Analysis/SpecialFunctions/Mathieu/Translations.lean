/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Complex.EvenAnalytic
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations of Mathieu's equation and the half-period identities

The coefficient $`a - 2q \cos 2z` of Mathieu's equation has period $`\pi`, and a translation by
$`\pi / 2` changes the sign of $`q`. So $`z \mapsto w (z \pm \pi)` solves the equation with the same
parameters as $`w` does, and $`z \mapsto w (z \pm \pi / 2)` solves the one with $`q` replaced by
$`-q` (DLMF 28.2.4). Expanding these translates in the basic solutions $`w_I`, $`w_{II}` gives the
translation formulas DLMF 28.2.7 and 28.2.8, and the identities DLMF 28.2.9 to 28.2.13, which
express the values of $`w_I`, $`w_{II}` and their derivatives at the period $`\pi` by those at the
half-period $`\pi / 2`.

## Main results

* {forward}`TauCeti.IsMathieuSolution.comp_add_pi`,
  {forward}`TauCeti.IsMathieuSolution.comp_sub_pi`: the translates $`z \mapsto w (z \pm \pi)` of a
  solution are solutions.
* {forward}`TauCeti.IsMathieuSolution.comp_add_pi_div_two`,
  {forward}`TauCeti.IsMathieuSolution.comp_sub_pi_div_two`: the translates
  $`z \mapsto w (z \pm \pi / 2)` solve Mathieu's equation with parameters $`a`, $`-q`.
* {forward}`TauCeti.IsMathieuSolution.apply_add_pi`,
  {forward}`TauCeti.IsMathieuSolution.apply_sub_pi`:
  $`w(z \pm \pi) = w(\pm\pi) w_I(z) + w'(\pm\pi) w_{II}(z)` for every solution $`w`.
* {forward}`TauCeti.IsMathieuSolution.apply_add_pi_div_two`,
  {forward}`TauCeti.IsMathieuSolution.deriv_apply_add_pi_div_two`,
  {forward}`TauCeti.IsMathieuSolution.apply_pi_div_two_sub`,
  {forward}`TauCeti.IsMathieuSolution.deriv_apply_pi_div_two_sub`: the expansions of
  $`w (\pi / 2 \pm z)` and $`w' (\pi / 2 \pm z)` in the basic solutions with parameters $`a`, $`-q`.
* {forward}`TauCeti.mathieuWI_pi_div_two_neg`, {forward}`TauCeti.mathieuWII_pi_div_two_neg`,
  {forward}`TauCeti.deriv_mathieuWI_pi_div_two_neg`,
  {forward}`TauCeti.deriv_mathieuWII_pi_div_two_neg`: the values at $`\pi / 2` of the basic
  solutions with parameters $`a`, $`-q` and of their derivatives:
  $`w_I(\pi/2; a, -q) = w_{II}'(\pi/2; a, q)`, $`w_{II}(\pi/2; a, -q) = w_{II}(\pi/2; a, q)`,
  $`w_I'(\pi/2; a, -q) = w_I'(\pi/2; a, q)`, $`w_{II}'(\pi/2; a, -q) = w_I(\pi/2; a, q)`.
* {forward}`TauCeti.mathieuWI_add_pi`, {forward}`TauCeti.mathieuWI_sub_pi`,
  {forward}`TauCeti.mathieuWII_add_pi`, {forward}`TauCeti.mathieuWII_sub_pi`: the translation
  formulas DLMF 28.2.7 and 28.2.8.
* {forward}`TauCeti.mathieuWI_pi`, {forward}`TauCeti.deriv_mathieuWII_pi`,
  {forward}`TauCeti.mathieuWI_pi_eq_deriv_mathieuWII_pi`, {forward}`TauCeti.mathieuWI_pi_sub_one`,
  {forward}`TauCeti.mathieuWI_pi_add_one`, {forward}`TauCeti.deriv_mathieuWI_pi`,
  {forward}`TauCeti.mathieuWII_pi`: the half-period identities DLMF 28.2.9 to 28.2.13.
* {forward}`TauCeti.mathieuWI_pi_neg`: $`w_I(\pi; a, -q) = w_I(\pi; a, q)` (DLMF 28.2.16, second
  equality).
* {forward}`TauCeti.exists_analyticOnNhd_mathieuWI_pi_eq_comp_sq`: $`w_I(\pi; a, q)` is an entire
  function of $`(a, q^2)`.

## References

* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §19.3, Example 3, p. 411.
* _NIST Digital Library of Mathematical Functions_, equations 28.2.4, 28.2.7–28.2.13 and 28.2.16.

The statements follow B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), the file
DLMF/Mathieu/Basic/Properties.lean (the source's lemma for the translate of a solution by $`\pi`,
its lemma for the translate by $`\pi / 2`,
{forward (full := TauCeti.mathieuWI_add_pi)}`mathieuWI_add_pi`,
{forward (full := TauCeti.mathieuWI_pi_sub_one)}`mathieuWI_pi_sub_one`, its lemma on
$`w_I(\pi/2; a, -q)` and their companions) and the file DLMF/Mathieu/Basic/Floquet.lean (the
source's lemma $`w_I(\pi; a, q) = w_I(\pi; a, -q)`). The proofs here expand the half-period
translate (by $`\pi / 2`) of a solution in the basic solutions with parameters $`a`, $`-q`.
-/

public section

open Complex Set
open scoped Real

namespace TauCeti

variable {a q : ℂ} {w : ℂ → ℂ}

section Translations

/-- If the translation by {lean}`c` turns the coefficient $`q \cos 2z` into $`q' \cos 2z`, then the
translate $`z \mapsto w (z + c)` of a solution of Mathieu's equation with parameters {lean}`a`,
{lean}`q` solves the equation with parameters {lean}`a`, {lean}`q'`. -/
private theorem IsMathieuSolution.comp_add_const (hw : IsMathieuSolution a q w) {c q' : ℂ}
    (hc : ∀ z, q * Complex.cos (2 * (z + c)) = q' * Complex.cos (2 * z)) :
    IsMathieuSolution a q' fun z ↦ w (z + c) := by
  refine .mk (hw.differentiable.comp (differentiable_id.add_const c)) fun z ↦ ?_
  have h : deriv (fun z ↦ w (z + c)) = fun z ↦ deriv w (z + c) :=
    funext fun z ↦ deriv_comp_add_const w c z
  rw [h, deriv_comp_add_const (deriv w) c z]
  linear_combination hw.deriv_deriv_add (z + c) + 2 * w (z + c) * hc z

/-- The translate $`z \mapsto w (z + \pi)` of a solution of Mathieu's equation is a solution, since
the coefficient $`a - 2q \cos 2z` has period $`\pi` (DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_add_pi (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a q fun z ↦ w (z + π) :=
  hw.comp_add_const fun z ↦ by rw [mul_add, Complex.cos_add_two_pi]

/-- The translate $`z \mapsto w (z - \pi)` of a solution of Mathieu's equation is a solution
(DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_sub_pi (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a q fun z ↦ w (z - π) := by
  simpa only [sub_eq_add_neg] using hw.comp_add_const (c := -π) (q' := q) fun z ↦ by
    rw [mul_add, mul_neg, ← sub_eq_add_neg, Complex.cos_sub_two_pi]

/-- The translate $`z \mapsto w (z + \pi / 2)` of a solution of Mathieu's equation with parameters
{lean}`a`, {lean}`q` solves the equation with parameters {lean}`a`, $`-q`, since
$`\cos (2z + \pi) = -\cos 2z` (DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_add_pi_div_two (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a (-q) fun z ↦ w (z + π / 2) :=
  hw.comp_add_const fun z ↦ by
    rw [mul_add, mul_div_cancel₀ _ (two_ne_zero' ℂ), Complex.cos_add_pi, mul_neg, neg_mul]

/-- The translate $`z \mapsto w (z - \pi / 2)` of a solution of Mathieu's equation with parameters
{lean}`a`, {lean}`q` solves the equation with parameters {lean}`a`, $`-q` (DLMF 28.2.4). -/
theorem IsMathieuSolution.comp_sub_pi_div_two (hw : IsMathieuSolution a q w) :
    IsMathieuSolution a (-q) fun z ↦ w (z - π / 2) := by
  simpa only [sub_eq_add_neg] using hw.comp_add_const (c := -(π / 2)) (q' := -q) fun z ↦ by
    rw [mul_add, mul_neg, mul_div_cancel₀ _ (two_ne_zero' ℂ), ← sub_eq_add_neg,
      Complex.cos_sub_pi, mul_neg, neg_mul]

/-- The translate by $`\pi` of a solution {lean}`w` of Mathieu's equation in the basic solutions:
$`w(z + \pi) = w(\pi) w_I(z) + w'(\pi) w_{II}(z)`. -/
theorem IsMathieuSolution.apply_add_pi (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π) = w π * mathieuWI a q z + deriv w π * mathieuWII a q z := by
  simpa only [zero_add, deriv_comp_add_const] using hw.comp_add_pi.eq_add z

/-- The translate by $`-\pi` of a solution {lean}`w` of Mathieu's equation in the basic solutions:
$`w(z - \pi) = w(-\pi) w_I(z) + w'(-\pi) w_{II}(z)`. -/
theorem IsMathieuSolution.apply_sub_pi (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z - π) = w (-π) * mathieuWI a q z + deriv w (-π) * mathieuWII a q z := by
  simpa only [zero_sub, deriv_comp_sub_const] using hw.comp_sub_pi.eq_add z

/-- The translate by $`\pi / 2` of a solution {lean}`w` of Mathieu's equation with parameters
{lean}`a`, {lean}`q` in the basic solutions with parameters {lean}`a`, $`-q`:
$`w(z + \pi/2) = w(\pi/2) w_I(z; a, -q) + w'(\pi/2) w_{II}(z; a, -q)`. -/
theorem IsMathieuSolution.apply_add_pi_div_two (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π / 2) =
      w (π / 2) * mathieuWI a (-q) z + deriv w (π / 2) * mathieuWII a (-q) z := by
  simpa only [zero_add, deriv_comp_add_const] using hw.comp_add_pi_div_two.eq_add z

/-- The derivative of a solution {lean}`w` of Mathieu's equation with parameters {lean}`a`,
{lean}`q` at $`z + \pi / 2` in the basic solutions with parameters {lean}`a`, $`-q`:
$`w'(z + \pi/2) = w(\pi/2) w_I'(z; a, -q) + w'(\pi/2) w_{II}'(z; a, -q)`. -/
theorem IsMathieuSolution.deriv_apply_add_pi_div_two (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv w (z + π / 2) =
      w (π / 2) * deriv (mathieuWI a (-q)) z + deriv w (π / 2) * deriv (mathieuWII a (-q)) z := by
  simpa only [zero_add, deriv_comp_add_const] using hw.comp_add_pi_div_two.deriv_eq_add z

/-- The reflection in $`\pi / 4` of a solution {lean}`w` of Mathieu's equation with parameters
{lean}`a`, {lean}`q` in the basic solutions with parameters {lean}`a`, $`-q`:
$`w(\pi/2 - z) = w(\pi/2) w_I(z; a, -q) - w'(\pi/2) w_{II}(z; a, -q)`. -/
theorem IsMathieuSolution.apply_pi_div_two_sub (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (π / 2 - z) =
      w (π / 2) * mathieuWI a (-q) z - deriv w (π / 2) * mathieuWII a (-q) z := by
  rw [sub_eq_neg_add, hw.apply_add_pi_div_two, mathieuWI_neg, mathieuWII_neg, mul_neg,
    sub_eq_add_neg]

/-- The derivative of a solution {lean}`w` of Mathieu's equation with parameters {lean}`a`,
{lean}`q` at $`\pi / 2 - z` in the basic solutions with parameters {lean}`a`, $`-q`:
$`w'(\pi/2 - z) = -w(\pi/2) w_I'(z; a, -q) + w'(\pi/2) w_{II}'(z; a, -q)`. -/
theorem IsMathieuSolution.deriv_apply_pi_div_two_sub (hw : IsMathieuSolution a q w) (z : ℂ) :
    deriv w (π / 2 - z) =
      -(w (π / 2) * deriv (mathieuWI a (-q)) z) +
        deriv w (π / 2) * deriv (mathieuWII a (-q)) z := by
  rw [sub_eq_neg_add, hw.deriv_apply_add_pi_div_two, deriv_mathieuWI_neg, deriv_mathieuWII_neg,
    mul_neg]

end Translations

section HalfPeriod

variable (a q)

/-- $`w_I(\pi/2; a, -q) = w_{II}'(\pi/2; a, q)`. -/
theorem mathieuWI_pi_div_two_neg :
    mathieuWI a (-q) (π / 2) = deriv (mathieuWII a q) (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).apply_pi_div_two_sub (π / 2)
  rw [sub_self, mathieuWI_zero] at hI
  rw [sub_self, mathieuWII_zero] at hII
  linear_combination deriv (mathieuWI a q) (π / 2) * hII -
    deriv (mathieuWII a q) (π / 2) * hI -
    mathieuWI a (-q) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- $`w_{II}(\pi/2; a, -q) = w_{II}(\pi/2; a, q)`. -/
@[simp]
theorem mathieuWII_pi_div_two_neg :
    mathieuWII a (-q) (π / 2) = mathieuWII a q (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).apply_pi_div_two_sub (π / 2)
  rw [sub_self, mathieuWI_zero] at hI
  rw [sub_self, mathieuWII_zero] at hII
  linear_combination mathieuWI a q (π / 2) * hII - mathieuWII a q (π / 2) * hI -
    mathieuWII a (-q) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- $`w_I'(\pi/2; a, -q) = w_I'(\pi/2; a, q)`. -/
@[simp]
theorem deriv_mathieuWI_pi_div_two_neg :
    deriv (mathieuWI a (-q)) (π / 2) = deriv (mathieuWI a q) (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).deriv_apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).deriv_apply_pi_div_two_sub (π / 2)
  rw [sub_self, deriv_mathieuWI_zero] at hI
  rw [sub_self, deriv_mathieuWII_zero] at hII
  linear_combination deriv (mathieuWII a q) (π / 2) * hI -
    deriv (mathieuWI a q) (π / 2) * hII -
    deriv (mathieuWI a (-q)) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- $`w_{II}'(\pi/2; a, -q) = w_I(\pi/2; a, q)`. -/
theorem deriv_mathieuWII_pi_div_two_neg :
    deriv (mathieuWII a (-q)) (π / 2) = mathieuWI a q (π / 2) := by
  have hI := (isMathieuSolution_mathieuWI a q).deriv_apply_pi_div_two_sub (π / 2)
  have hII := (isMathieuSolution_mathieuWII a q).deriv_apply_pi_div_two_sub (π / 2)
  rw [sub_self, deriv_mathieuWI_zero] at hI
  rw [sub_self, deriv_mathieuWII_zero] at hII
  linear_combination mathieuWII a q (π / 2) * hI - mathieuWI a q (π / 2) * hII -
    deriv (mathieuWII a (-q)) (π / 2) * wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- $`w_I(\pi) = w_I(\pi/2) w_{II}'(\pi/2) + w_I'(\pi/2) w_{II}(\pi/2)`. -/
theorem mathieuWI_pi :
    mathieuWI a q π = mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) +
      deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2) := by
  have h := (isMathieuSolution_mathieuWI a q).apply_add_pi_div_two (π / 2)
  rwa [add_halves, mathieuWI_pi_div_two_neg, mathieuWII_pi_div_two_neg] at h

/-- $`w_{II}'(\pi) = w_I(\pi/2) w_{II}'(\pi/2) + w_I'(\pi/2) w_{II}(\pi/2)`. -/
theorem deriv_mathieuWII_pi :
    deriv (mathieuWII a q) π = mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) +
      deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2) := by
  have h := (isMathieuSolution_mathieuWII a q).deriv_apply_add_pi_div_two (π / 2)
  rw [add_halves, deriv_mathieuWI_pi_div_two_neg, deriv_mathieuWII_pi_div_two_neg] at h
  linear_combination h

/-- *DLMF 28.2.9*: $`w_I(\pi) = w_{II}'(\pi)`. -/
theorem mathieuWI_pi_eq_deriv_mathieuWII_pi :
    mathieuWI a q π = deriv (mathieuWII a q) π := by
  rw [mathieuWI_pi, deriv_mathieuWII_pi]

/-- *DLMF 28.2.10*: $`w_I(\pi) - 1 = 2 w_I'(\pi/2) w_{II}(\pi/2)`. -/
theorem mathieuWI_pi_sub_one :
    mathieuWI a q π - 1 = 2 * deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2) := by
  linear_combination mathieuWI_pi a q + wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- *DLMF 28.2.11*: $`w_I(\pi) + 1 = 2 w_I(\pi/2) w_{II}'(\pi/2)`. -/
theorem mathieuWI_pi_add_one :
    mathieuWI a q π + 1 = 2 * mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) := by
  linear_combination mathieuWI_pi a q - wronskian_mathieuWI_mathieuWII a q (π / 2)

/-- *DLMF 28.2.12*: $`w_I'(\pi) = 2 w_I(\pi/2) w_I'(\pi/2)`. -/
theorem deriv_mathieuWI_pi :
    deriv (mathieuWI a q) π = 2 * mathieuWI a q (π / 2) * deriv (mathieuWI a q) (π / 2) := by
  have h := (isMathieuSolution_mathieuWI a q).deriv_apply_add_pi_div_two (π / 2)
  rw [add_halves, deriv_mathieuWI_pi_div_two_neg, deriv_mathieuWII_pi_div_two_neg] at h
  linear_combination h

/-- *DLMF 28.2.13*: $`w_{II}(\pi) = 2 w_{II}(\pi/2) w_{II}'(\pi/2)`. -/
theorem mathieuWII_pi :
    mathieuWII a q π = 2 * mathieuWII a q (π / 2) * deriv (mathieuWII a q) (π / 2) := by
  have h := (isMathieuSolution_mathieuWII a q).apply_add_pi_div_two (π / 2)
  rw [add_halves, mathieuWI_pi_div_two_neg, mathieuWII_pi_div_two_neg] at h
  linear_combination h

/-- *DLMF 28.2.16*, second equality: $`w_I(\pi; a, -q) = w_I(\pi; a, q)`. The identity holds at
$`z = \pi` and not for all $`z`. -/
@[simp]
theorem mathieuWI_pi_neg : mathieuWI a (-q) π = mathieuWI a q π := by
  rw [mathieuWI_pi a (-q), mathieuWI_pi_div_two_neg, mathieuWII_pi_div_two_neg,
    deriv_mathieuWI_pi_div_two_neg, deriv_mathieuWII_pi_div_two_neg, mathieuWI_pi a q]
  ring

/-- $`w_I(\pi; a, q)` is an entire function of $`(a, q^2)`: there is $`F`, analytic on
$`\mathbb{C} \times \mathbb{C}`, with $`w_I(\pi; a, q) = F(a, q^2)` for all $`a` and $`q`. -/
theorem exists_analyticOnNhd_mathieuWI_pi_eq_comp_sq :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ a q, mathieuWI a q π = F (a, q ^ 2) := by
  have hf : AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ mathieuWI x.1 x.2 π) univ := fun x _ ↦
    AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ ↦ mathieuWI p.2.1 p.2.2 p.1)
      (f := fun x : ℂ × ℂ ↦ ((π : ℂ), x.1, x.2)) (analyticOnNhd_mathieuWI _ (mem_univ _))
      (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))
  obtain ⟨F, hF, h⟩ := hf.exists_comp_sq_eq_of_even fun a q ↦ mathieuWI_pi_neg a q
  exact ⟨F, hF, fun a q ↦ (h a q).symm⟩

end HalfPeriod

section TranslationFormulas

variable (a q)

/-- *DLMF 28.2.7*, upper sign: $`w_I(z + \pi) = w_I(\pi) w_I(z) + w_I'(\pi) w_{II}(z)`. -/
theorem mathieuWI_add_pi (z : ℂ) :
    mathieuWI a q (z + π) =
      mathieuWI a q π * mathieuWI a q z + deriv (mathieuWI a q) π * mathieuWII a q z :=
  (isMathieuSolution_mathieuWI a q).apply_add_pi z

/-- *DLMF 28.2.7*, lower sign: $`w_I(z - \pi) = w_I(\pi) w_I(z) - w_I'(\pi) w_{II}(z)`. -/
theorem mathieuWI_sub_pi (z : ℂ) :
    mathieuWI a q (z - π) =
      mathieuWI a q π * mathieuWI a q z - deriv (mathieuWI a q) π * mathieuWII a q z := by
  rw [(isMathieuSolution_mathieuWI a q).apply_sub_pi, mathieuWI_neg, deriv_mathieuWI_neg,
    neg_mul, sub_eq_add_neg]

/-- *DLMF 28.2.8*, upper sign: $`w_{II}(z + \pi) = w_{II}(\pi) w_I(z) + w_{II}'(\pi) w_{II}(z)`. -/
theorem mathieuWII_add_pi (z : ℂ) :
    mathieuWII a q (z + π) =
      mathieuWII a q π * mathieuWI a q z + deriv (mathieuWII a q) π * mathieuWII a q z :=
  (isMathieuSolution_mathieuWII a q).apply_add_pi z

/-- *DLMF 28.2.8*, lower sign: $`w_{II}(z - \pi) = -w_{II}(\pi) w_I(z) + w_{II}'(\pi) w_{II}(z)`. -/
theorem mathieuWII_sub_pi (z : ℂ) :
    mathieuWII a q (z - π) =
      -(mathieuWII a q π * mathieuWI a q z) + deriv (mathieuWII a q) π * mathieuWII a q z := by
  rw [(isMathieuSolution_mathieuWII a q).apply_sub_pi, mathieuWII_neg, deriv_mathieuWII_neg,
    neg_mul]

end TranslationFormulas

end TauCeti
