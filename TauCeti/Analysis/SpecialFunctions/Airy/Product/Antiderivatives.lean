/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import scripts.DocRoles

set_option doc.verso true

/-!
# Antiderivatives of products of solutions of Airy's equation

Let $`f` and $`g` be entire solutions of Airy's equation $`w'' = z w`, and let
$`\mathcal{W} = f g' - f' g` be their Wronskian, which is constant. Then closed-form antiderivatives
exist for the products $`f g`, $`f g'`, $`f' g'`, $`z f g`, $`z f g'` and $`z f' g'` (DLMF
9.11.5–9.11.10). For the quotient $`g / f` there is a substitution formula (DLMF 9.11.11): if
$`\mathcal{W} \ne 0`, $`f(z) \ne 0` and $`F` has derivative $`F'` at $`g(z) / f(z)`, then
$`F(g / f) / \mathcal{W}` has derivative $`F' / f(z)^2` at $`z`. In the statements the Wronskian is
written out at the origin as
$`f(0) \cdot \operatorname{deriv}(g, 0) - \operatorname{deriv}(f, 0) \cdot g(0)`; its constancy is
{name}`TauCeti.wronskian_eq_of_airy_ode`. For $`f = \operatorname{Ai}`, $`g = \operatorname{Bi}`,
whose Wronskian is $`1/\pi`, it gives antiderivatives of $`1/\operatorname{Ai}^2` and
$`1/(\operatorname{Ai} \operatorname{Bi})`; a direct computation gives one of
$`\operatorname{Ai} \operatorname{Bi}/(\operatorname{Ai}^2 + \operatorname{Bi}^2)^2` (DLMF
9.11.12–9.11.14).

## Main results

* {forward}`TauCeti.hasDerivAt_antiderivative_mul_of_airy_ode`: $`-f' g' + z f g` is an
  antiderivative of $`f g` (DLMF 9.11.5);
* {forward}`TauCeti.hasDerivAt_antiderivative_mul_deriv_of_airy_ode`: $`(f g + \mathcal{W} z) / 2`
  is an antiderivative of $`f g'` (DLMF 9.11.6);
* {forward}`TauCeti.hasDerivAt_antiderivative_deriv_mul_deriv_of_airy_ode`:
  $`(f g' + f' g + z f' g' - z^2 f g) / 3` is an antiderivative of $`f' g'` (DLMF 9.11.7);
* {forward}`TauCeti.hasDerivAt_antiderivative_id_mul_mul_of_airy_ode`:
  $`(f g' + f' g) / 6 - (z f' g' - z^2 f g) / 3` is an antiderivative of $`z f g` (DLMF 9.11.8);
* {forward}`TauCeti.hasDerivAt_antiderivative_id_mul_mul_deriv_of_airy_ode`:
  $`f' g' / 2 + \mathcal{W} z^2 / 4` is an antiderivative of $`z f g'` (DLMF 9.11.9);
* {forward}`TauCeti.hasDerivAt_antiderivative_id_mul_deriv_mul_deriv_of_airy_ode`:
  $`(3/10)(-f g + z f g' + z f' g) + (z^2 f' g' - z^3 f g) / 5` is an antiderivative of $`z f' g'`
  (DLMF 9.11.10);
* {forward}`TauCeti.hasDerivAt_comp_div_div_wronskian_of_airy_ode`: if $`\mathcal{W} \ne 0`,
  $`f(z) \ne 0` and $`F` has derivative $`F'` at $`g(z) / f(z)`, then $`F(g / f) / \mathcal{W}` has
  derivative $`F' / f(z)^2` at $`z` (DLMF 9.11.11);
* {forward}`TauCeti.hasDerivAt_antiderivative_inv_airyAi_sq`: where $`\operatorname{Ai}(z) \ne 0`,
  $`\pi \operatorname{Bi}/\operatorname{Ai}` is an antiderivative of $`1/\operatorname{Ai}^2` (DLMF
  9.11.12);
* {forward}`TauCeti.hasDerivAt_antiderivative_inv_airyAi_mul_airyBi`: where
  $`\operatorname{Bi}(z)/\operatorname{Ai}(z)` lies in the slit plane,
  $`\pi \log(\operatorname{Bi}/\operatorname{Ai})` is an antiderivative of
  $`1/(\operatorname{Ai} \operatorname{Bi})` (DLMF 9.11.13);
* {forward}`TauCeti.hasDerivAt_antiderivative_airyAi_mul_airyBi_div_sq`: where
  $`\operatorname{Ai}(z)^2 + \operatorname{Bi}(z)^2 \ne 0`,
  $`(\pi/2) \operatorname{Bi}^2/(\operatorname{Ai}^2 + \operatorname{Bi}^2)` is an antiderivative of
  $`\operatorname{Ai} \operatorname{Bi}/(\operatorname{Ai}^2 + \operatorname{Bi}^2)^2` (DLMF
  9.11.14).

## References

* NIST Digital Library of Mathematical Functions, §9.11(iv), {url}`https://dlmf.nist.gov/9.11.iv`.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`),
file
[DLMF/Airy/Products.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Products.lean)
(for DLMF 9.11.12–9.11.14: the source's antiderivative lemma for $`1/\operatorname{Ai}^2`, the
source's antiderivative lemma for $`1/(\operatorname{Ai} \operatorname{Bi})` and the source's
antiderivative lemma for
$`\operatorname{Ai} \operatorname{Bi}/(\operatorname{Ai}^2 + \operatorname{Bi}^2)^2`).
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {f g : ℂ → ℂ}

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation, $`-f' g' + z f g` is an
antiderivative of $`f g` (DLMF 9.11.5). -/
theorem hasDerivAt_antiderivative_mul_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    HasDerivAt (fun t => -deriv f t * deriv g t + t * f t * g t) (f z * g z) z := by
  have h := ((hasDerivAt_deriv_of_airy_ode hf hf' z).neg.mul
    (hasDerivAt_deriv_of_airy_ode hg hg' z)).add
      (((hasDerivAt_id z).mul (hf z).hasDerivAt).mul (hg z).hasDerivAt)
  exact h.congr_deriv (by simp only [id, Pi.mul_apply, Pi.neg_apply]; ring)

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation with Wronskian
$`\mathcal{W} = f g' - f' g`, $`(f g + \mathcal{W} z) / 2` is an antiderivative of $`f g'` (DLMF
9.11.6). -/
theorem hasDerivAt_antiderivative_mul_deriv_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    HasDerivAt (fun t => (f t * g t + t * (f 0 * deriv g 0 - deriv f 0 * g 0)) / 2)
      (f z * deriv g z) z := by
  have h := (((hf z).hasDerivAt.mul (hg z).hasDerivAt).add
    ((hasDerivAt_id z).mul_const (f 0 * deriv g 0 - deriv f 0 * g 0))).div_const 2
  have hW := wronskian_eq_of_airy_ode hf hg hf' hg' z 0
  exact h.congr_deriv (by linear_combination -hW / 2)

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation,
$`(f g' + f' g + z f' g' - z^2 f g) / 3` is an antiderivative of $`f' g'` (DLMF 9.11.7). -/
theorem hasDerivAt_antiderivative_deriv_mul_deriv_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    HasDerivAt (fun t => (f t * deriv g t + deriv f t * g t + t * deriv f t * deriv g t -
      t ^ 2 * f t * g t) / 3) (deriv f z * deriv g z) z := by
  have hf₁ := (hf z).hasDerivAt
  have hg₁ := (hg z).hasDerivAt
  have hf₂ := hasDerivAt_deriv_of_airy_ode hf hf' z
  have hg₂ := hasDerivAt_deriv_of_airy_ode hg hg' z
  have h := ((((hf₁.mul hg₂).add (hf₂.mul hg₁)).add (((hasDerivAt_id z).mul hf₂).mul hg₂)).sub
    (((hasDerivAt_pow 2 z).mul hf₁).mul hg₁)).div_const 3
  exact h.congr_deriv (by simp only [id, Pi.mul_apply]; ring)

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation,
$`(f g' + f' g) / 6 - (z f' g' - z^2 f g) / 3` is an antiderivative of $`z f g` (DLMF 9.11.8). -/
theorem hasDerivAt_antiderivative_id_mul_mul_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    HasDerivAt (fun t => (f t * deriv g t + deriv f t * g t) / 6 -
      (t * deriv f t * deriv g t - t ^ 2 * f t * g t) / 3) (z * f z * g z) z := by
  have hf₁ := (hf z).hasDerivAt
  have hg₁ := (hg z).hasDerivAt
  have hf₂ := hasDerivAt_deriv_of_airy_ode hf hf' z
  have hg₂ := hasDerivAt_deriv_of_airy_ode hg hg' z
  have h := (((hf₁.mul hg₂).add (hf₂.mul hg₁)).div_const 6).sub
    (((((hasDerivAt_id z).mul hf₂).mul hg₂).sub
      (((hasDerivAt_pow 2 z).mul hf₁).mul hg₁)).div_const 3)
  exact h.congr_deriv (by simp only [id, Pi.mul_apply]; ring)

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation with Wronskian
$`\mathcal{W} = f g' - f' g`, $`f' g' / 2 + \mathcal{W} z^2 / 4` is an antiderivative of $`z f g'`
(DLMF 9.11.9). -/
theorem hasDerivAt_antiderivative_id_mul_mul_deriv_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    HasDerivAt (fun t => deriv f t * deriv g t / 2 +
      t ^ 2 * (f 0 * deriv g 0 - deriv f 0 * g 0) / 4) (z * f z * deriv g z) z := by
  have h := (((hasDerivAt_deriv_of_airy_ode hf hf' z).mul
    (hasDerivAt_deriv_of_airy_ode hg hg' z)).div_const 2).add
      (((hasDerivAt_pow 2 z).mul_const (f 0 * deriv g 0 - deriv f 0 * g 0)).div_const 4)
  have hW := wronskian_eq_of_airy_ode hf hg hf' hg' z 0
  exact h.congr_deriv (by linear_combination -(z / 2) * hW)

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation,
$`(3/10)(-f g + z f g' + z f' g) + (z^2 f' g' - z^3 f g) / 5` is an antiderivative of $`z f' g'`
(DLMF 9.11.10). -/
theorem hasDerivAt_antiderivative_id_mul_deriv_mul_deriv_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) (z : ℂ) :
    HasDerivAt (fun t => 3 / 10 * (-f t * g t + t * f t * deriv g t + t * deriv f t * g t) +
      (t ^ 2 * deriv f t * deriv g t - t ^ 3 * f t * g t) / 5)
      (z * deriv f z * deriv g z) z := by
  have hf₁ := (hf z).hasDerivAt
  have hg₁ := (hg z).hasDerivAt
  have hf₂ := hasDerivAt_deriv_of_airy_ode hf hf' z
  have hg₂ := hasDerivAt_deriv_of_airy_ode hg hg' z
  have h₁ := ((hf₁.neg.mul hg₁).add (((hasDerivAt_id z).mul hf₁).mul hg₂)).add
    (((hasDerivAt_id z).mul hf₂).mul hg₁)
  have h₂ := (((hasDerivAt_pow 2 z).mul hf₂).mul hg₂).sub (((hasDerivAt_pow 3 z).mul hf₁).mul hg₁)
  have h := (h₁.const_mul (3 / 10 : ℂ)).add (h₂.div_const 5)
  exact h.congr_deriv (by simp only [id, Pi.mul_apply, Pi.neg_apply]; ring)

/-- For entire solutions {lean}`f`, {lean}`g` of Airy's equation with nonzero Wronskian
$`\mathcal{W} = f g' - f' g`, if $`f(z) \ne 0` and {lean}`F` has derivative {lean}`F'` at
$`g(z) / f(z)`, then $`F(g / f) / \mathcal{W}` has derivative $`F' / f(z)^2` at {lean}`z` (DLMF
9.11.11). -/
theorem hasDerivAt_comp_div_div_wronskian_of_airy_ode (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf' : ∀ z, deriv^[2] f z = z * f z)
    (hg' : ∀ z, deriv^[2] g z = z * g z) {F : ℂ → ℂ} {F' z : ℂ}
    (hF : HasDerivAt F F' (g z / f z)) (hfz : f z ≠ 0)
    (hW : f 0 * deriv g 0 - deriv f 0 * g 0 ≠ 0) :
    HasDerivAt (fun t => F (g t / f t) / (f 0 * deriv g 0 - deriv f 0 * g 0))
      (F' / f z ^ 2) z := by
  have h := (hF.comp z ((hg z).hasDerivAt.div (hf z).hasDerivAt hfz)).div_const
    (f 0 * deriv g 0 - deriv f 0 * g 0)
  have he : deriv g z * f z - g z * deriv f z = f 0 * deriv g 0 - deriv f 0 * g 0 := by
    linear_combination wronskian_eq_of_airy_ode hf hg hf' hg' z 0
  exact h.congr_deriv (by rw [he]; field_simp)

/-- Where $`\operatorname{Ai}(z) \ne 0`, $`\pi \operatorname{Bi}/\operatorname{Ai}` is an
antiderivative of $`1/\operatorname{Ai}^2` (DLMF 9.11.12). -/
theorem hasDerivAt_antiderivative_inv_airyAi_sq {z : ℂ} (hz : airyAi z ≠ 0) :
    HasDerivAt (fun t => π * airyBi t / airyAi t) (airyAi z ^ 2)⁻¹ z := by
  -- DLMF 9.11.11 with `F = id`, since `𝒲{Ai, Bi} = 1/π`.
  have h := hasDerivAt_comp_div_div_wronskian_of_airy_ode differentiable_airyAi
    differentiable_airyBi airyAi_ode airyBi_ode (hasDerivAt_id _) hz
    (by rw [wronskian_airyAi_airyBi]; simp)
  simp only [id, wronskian_airyAi_airyBi, one_div] at h
  exact h.congr_of_eventuallyEq (.of_eq (funext fun t => by field_simp))

/-- Where $`\operatorname{Bi}(z)/\operatorname{Ai}(z)` lies in the slit plane,
$`\pi \log(\operatorname{Bi}/\operatorname{Ai})` is an antiderivative of
$`1/(\operatorname{Ai} \operatorname{Bi})` (DLMF 9.11.13). The slit-plane condition forces
$`\operatorname{Ai}(z) \ne 0` and $`\operatorname{Bi}(z) \ne 0`. -/
theorem hasDerivAt_antiderivative_inv_airyAi_mul_airyBi {z : ℂ}
    (hz : airyBi z / airyAi z ∈ slitPlane) :
    HasDerivAt (fun t => π * log (airyBi t / airyAi t)) (airyAi z * airyBi z)⁻¹ z := by
  obtain ⟨-, ha⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hz)
  -- DLMF 9.11.11 with `F = log`, since `𝒲{Ai, Bi} = 1/π`.
  have h := hasDerivAt_comp_div_div_wronskian_of_airy_ode differentiable_airyAi
    differentiable_airyBi airyAi_ode airyBi_ode (hasDerivAt_log hz) ha
    (by rw [wronskian_airyAi_airyBi]; simp)
  simp only [wronskian_airyAi_airyBi] at h
  refine (h.congr_of_eventuallyEq (.of_eq (funext fun t => by
    rw [div_inv_eq_mul, mul_comm]))).congr_deriv ?_
  field_simp

/-- Where $`\operatorname{Ai}(z)^2 + \operatorname{Bi}(z)^2 \ne 0`,
$`(\pi/2) \operatorname{Bi}^2/(\operatorname{Ai}^2 + \operatorname{Bi}^2)` is an antiderivative of
$`\operatorname{Ai} \operatorname{Bi}/(\operatorname{Ai}^2 + \operatorname{Bi}^2)^2` (DLMF 9.11.14).
-/
theorem hasDerivAt_antiderivative_airyAi_mul_airyBi_div_sq {z : ℂ}
    (hz : airyAi z ^ 2 + airyBi z ^ 2 ≠ 0) :
    HasDerivAt (fun t => π / 2 * airyBi t ^ 2 / (airyAi t ^ 2 + airyBi t ^ 2))
      (airyAi z * airyBi z / (airyAi z ^ 2 + airyBi z ^ 2) ^ 2) z := by
  have hA := (differentiable_airyAi z).hasDerivAt
  have hB := (differentiable_airyBi z).hasDerivAt
  have h := ((hB.pow 2).const_mul (π / 2 : ℂ)).div ((hA.pow 2).add (hB.pow 2)) hz
  simp only [Pi.pow_apply, Pi.add_apply] at h
  refine h.congr_deriv ?_
  field_simp
  linear_combination 2 * airyAi z * airyBi z * pi_mul_wronskian_airyAi_airyBi z

end TauCeti
