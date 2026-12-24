/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import Mathlib.Algebra.Ring.Identities
import TauCeti.Analysis.SpecialFunctions.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Modulus and phase of the Airy functions

On the real line the Airy functions are written in modulus–phase form (DLMF §9.8),
$`\operatorname{Ai}(x) = M(x) \sin \theta(x)`, $`\operatorname{Bi}(x) = M(x) \cos \theta(x)`,
$`\operatorname{Ai}'(x) = N(x) \sin \varphi(x)`, $`\operatorname{Bi}'(x) = N(x) \cos \varphi(x)`.
These four representations are the motivation only: this file does not prove them. It defines the
moduli $`M = (\operatorname{Ai}^2 + \operatorname{Bi}^2)^{1/2}` (DLMF 9.8.3) and
$`N = (\operatorname{Ai}'^2 + \operatorname{Bi}'^2)^{1/2}` (DLMF 9.8.7), and the phases as the
integrals of their derivatives (DLMF 9.8.14), normalized by $`\theta(0) = \pi/6` and
$`\varphi(0) = -\pi/6`:

$`\theta(x) = \pi/6 - \pi^{-1} \int_0^x M(t)^{-2} \, dt`,
$`\varphi(x) = -\pi/6 + \pi^{-1} \int_0^x t N(t)^{-2} \, dt`,

and proves the derivative formulas of the moduli and the phases. So $`\theta` and $`\varphi` are
continuous on all of $`\mathbb{R}`, unlike the arctangents of $`\operatorname{Ai}/\operatorname{Bi}`
and $`\operatorname{Ai}'/\operatorname{Bi}'`, which jump at the zeros of $`\operatorname{Bi}` and
$`\operatorname{Bi}'`. The Wronskian
$`\operatorname{Ai} \operatorname{Bi}' - \operatorname{Ai}' \operatorname{Bi} = 1/\pi` (DLMF 9.2.7)
gives Lagrange's identity
$`M^2 N^2 = (\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')^2 + \pi^{-2}`,
so $`M > 0` and $`N > 0`.

## Main definitions

* {forward}`Real.airyModulus`, {forward}`Real.airyDerivModulus`: the moduli $`M` and $`N` (DLMF
  9.8.3, 9.8.7).
* {forward}`Real.airyPhase`, {forward}`Real.airyDerivPhase`: the phases $`\theta` and $`\varphi`
  (DLMF 9.8.14).

## Main results

* {forward}`Real.airyModulus_sq_mul_airyDerivModulus_sq`:
  $`M^2 N^2 = (\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')^2 + \pi^{-2}`,
  hence {forward}`Real.airyModulus_sq_mul_airyDerivModulus_sq_pos` ($`M^2 N^2 > 0`).
* {forward}`Real.airyModulus_pos`, {forward}`Real.airyDerivModulus_pos`: $`M > 0` and $`N > 0`.
* {forward}`TauCeti.airyModulus_zero`, {forward}`TauCeti.airyDerivModulus_zero`:
  $`M(0) = 2 \operatorname{Ai}(0)`, $`N(0) = -2 \operatorname{Ai}'(0)`.
* {forward}`Real.hasDerivAt_airyModulus`, {forward}`Real.hasDerivAt_airyDerivModulus`:
  $`M' = (\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')/M` and
  $`N' = x (\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')/N`.
* {forward}`TauCeti.airy_modulus_phase_deriv`: $`\theta' = -1/(\pi M^2)` and
  $`\varphi' = x/(\pi N^2)` (DLMF 9.8.14), with {forward}`Real.airyModulus_sq_mul_deriv_airyPhase`
  ($`M^2 \theta' = -1/\pi`), {forward}`Real.airyDerivModulus_sq_mul_deriv_airyDerivPhase`
  ($`N^2 \varphi' = x/\pi`) and {forward}`Real.airyDerivModulus_mul_deriv_airyDerivModulus`
  ($`N N' = x M M'`).
* {forward}`TauCeti.eq_airyPhase_of_hasDerivAt`, {forward}`TauCeti.eq_airyDerivPhase_of_hasDerivAt`:
  a function with the value at $`0` and the derivative of $`\theta` (of $`\varphi`) is $`\theta` (is
  $`\varphi`).
* {forward}`TauCeti.strictAnti_airyPhase`: $`\theta` is strictly decreasing on $`\mathbb{R}`;
  {forward}`TauCeti.strictAntiOn_airyDerivPhase`, {forward}`TauCeti.strictMonoOn_airyDerivPhase`:
  $`\varphi` is strictly decreasing on $`(-\infty, 0]` and strictly increasing on $`[0, \infty)`.

## References

* NIST Digital Library of Mathematical Functions, §9.8, {url}`https://dlmf.nist.gov/9.8`.

The definitions and the derivative formulas are adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Airy/Basic/ModulusPhase.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/Airy/Basic/ModulusPhase.lean)
({forward (full := Real.airyModulus)}`airyModulus`,
{forward (full := Real.airyDerivModulus)}`airyDerivModulus`,
{forward (full := Real.airyPhase)}`airyPhase`,
{forward (full := Real.airyDerivPhase)}`airyDerivPhase`,
{forward (full := Real.airyModulus_pos)}`airyModulus_pos`,
{forward (full := Real.hasDerivAt_airyModulus)}`hasDerivAt_airyModulus`,
{forward (full := Real.hasDerivAt_airyDerivModulus)}`hasDerivAt_airyDerivModulus`,
{forward (full := Real.hasDerivAt_airyPhase)}`hasDerivAt_airyPhase`,
{forward (full := Real.hasDerivAt_airyDerivPhase)}`hasDerivAt_airyDerivPhase`, the source's Lagrange
identity lemma), and file
[DLMF/Airy/ModulusPhase/Representations.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/Airy/ModulusPhase/Representations.lean)
(the source's theorem on the modulus and phase derivatives). Positivity of $`M` and $`N` is derived
here from Lagrange's identity; the values at $`0`, the uniqueness of the phases and their
monotonicity are new.
-/

public section

noncomputable section

open Set
open scoped Real

namespace TauCeti

/-! ### The moduli -/

/-- The modulus $`M = (\operatorname{Ai}^2 + \operatorname{Bi}^2)^{1/2}` of the Airy functions on
the real line (DLMF 9.8.3). -/
def _root_.Real.airyModulus (x : ℝ) : ℝ := √(Real.airyAi x ^ 2 + Real.airyBi x ^ 2)

/-- The defining expression of {name}`Real.airyModulus`. -/
theorem _root_.Real.airyModulus_def (x : ℝ) :
    Real.airyModulus x = √(Real.airyAi x ^ 2 + Real.airyBi x ^ 2) := (rfl)

/-- The modulus $`N = (\operatorname{Ai}'^2 + \operatorname{Bi}'^2)^{1/2}` of the Airy derivatives
on the real line (DLMF 9.8.7). -/
def _root_.Real.airyDerivModulus (x : ℝ) : ℝ :=
  √(deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2)

/-- The defining expression of {name}`Real.airyDerivModulus`. -/
theorem _root_.Real.airyDerivModulus_def (x : ℝ) :
    Real.airyDerivModulus x = √(deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2) := (rfl)

/-- $`M^2 = \operatorname{Ai}^2 + \operatorname{Bi}^2`. -/
@[simp]
theorem _root_.Real.airyModulus_sq (x : ℝ) :
    Real.airyModulus x ^ 2 = Real.airyAi x ^ 2 + Real.airyBi x ^ 2 := by
  rw [Real.airyModulus_def]
  exact Real.sq_sqrt (by positivity)

/-- $`N^2 = \operatorname{Ai}'^2 + \operatorname{Bi}'^2`. -/
@[simp]
theorem _root_.Real.airyDerivModulus_sq (x : ℝ) :
    Real.airyDerivModulus x ^ 2 = deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2 := by
  rw [Real.airyDerivModulus_def]
  exact Real.sq_sqrt (by positivity)

/-- *Lagrange's identity* for the Airy moduli:
$`M^2 N^2 = (\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')^2 + \pi^{-2}`,
the Wronskian $`\operatorname{Ai} \operatorname{Bi}' - \operatorname{Ai}' \operatorname{Bi} = 1/\pi`
supplying the second square. -/
theorem _root_.Real.airyModulus_sq_mul_airyDerivModulus_sq (x : ℝ) :
    Real.airyModulus x ^ 2 * Real.airyDerivModulus x ^ 2 =
      (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x) ^ 2 +
        π⁻¹ ^ 2 := by
  -- The two-square identity for `(Ai, −Bi)` and `(Ai′, Bi′)`; its second square is the
  -- Wronskian.
  rw [Real.airyModulus_sq, Real.airyDerivModulus_sq, ← neg_sq (Real.airyBi x),
    sq_add_sq_mul_sq_add_sq, ← Real.wronskian_airyAi_airyBi x]
  ring

/-- $`M^2 N^2 > 0`, by Lagrange's identity. -/
theorem _root_.Real.airyModulus_sq_mul_airyDerivModulus_sq_pos (x : ℝ) :
    0 < Real.airyModulus x ^ 2 * Real.airyDerivModulus x ^ 2 := by
  rw [Real.airyModulus_sq_mul_airyDerivModulus_sq]
  positivity

/-- $`M(x) > 0`: $`\operatorname{Ai}` and $`\operatorname{Bi}` have no common real zero. -/
theorem _root_.Real.airyModulus_pos (x : ℝ) : 0 < Real.airyModulus x := by
  rw [Real.airyModulus_def, Real.sqrt_pos, ← Real.airyModulus_sq]
  exact pos_of_mul_pos_left (Real.airyModulus_sq_mul_airyDerivModulus_sq_pos x) (sq_nonneg _)

/-- $`N(x) > 0`: $`\operatorname{Ai}'` and $`\operatorname{Bi}'` have no common real zero. -/
theorem _root_.Real.airyDerivModulus_pos (x : ℝ) : 0 < Real.airyDerivModulus x := by
  rw [Real.airyDerivModulus_def, Real.sqrt_pos, ← Real.airyDerivModulus_sq]
  exact pos_of_mul_pos_right (Real.airyModulus_sq_mul_airyDerivModulus_sq_pos x) (sq_nonneg _)

/-- $`M(0) = 2 \operatorname{Ai}(0)`. -/
@[simp]
theorem airyModulus_zero : Real.airyModulus 0 = 2 * Real.airyAi 0 := by
  -- `Ai(0)² + Bi(0)² = (2 Ai(0))²`, cast down from `TauCeti.airyAi_zero_sq_add_airyBi_zero_sq`.
  have h : Real.airyAi 0 ^ 2 + Real.airyBi 0 ^ 2 = (2 * Real.airyAi 0) ^ 2 := by
    have h := airyAi_zero_sq_add_airyBi_zero_sq
    rw [← Complex.ofReal_zero, ← Real.ofReal_real_airyAi, ← Real.ofReal_real_airyBi] at h
    rw [mul_pow]
    exact_mod_cast h
  rw [Real.airyModulus_def, h, Real.sqrt_sq (by linarith [realAiryAi_zero_pos])]

/-- $`N(0) = -2 \operatorname{Ai}'(0)`. -/
@[simp]
theorem airyDerivModulus_zero : Real.airyDerivModulus 0 = -(2 * deriv Real.airyAi 0) := by
  rw [Real.airyDerivModulus_def, deriv_realAiryBi_zero,
    ← Real.sqrt_sq (by linarith [deriv_realAiryAi_zero_neg] : 0 ≤ -(2 * deriv Real.airyAi 0))]
  congr 1
  rw [mul_pow, neg_sq, Real.sq_sqrt (by norm_num)]
  ring

/-- The derivative of $`M` is
$`(\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')/M`. -/
theorem _root_.Real.hasDerivAt_airyModulus (x : ℝ) :
    HasDerivAt Real.airyModulus
      ((Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x) /
        Real.airyModulus x) x := by
  have h : Real.airyAi x ^ 2 + Real.airyBi x ^ 2 ≠ 0 := by
    rw [← Real.airyModulus_sq]
    exact (pow_pos (Real.airyModulus_pos x) 2).ne'
  rw [funext Real.airyModulus_def]
  exact (Real.differentiable_airyAi x).hasDerivAt.sqrt_sq_add_sq
    (Real.differentiable_airyBi x).hasDerivAt h

/-- The derivative of $`N` is
$`x (\operatorname{Ai} \operatorname{Ai}' + \operatorname{Bi} \operatorname{Bi}')/N`. -/
theorem _root_.Real.hasDerivAt_airyDerivModulus (x : ℝ) :
    HasDerivAt Real.airyDerivModulus
      (x * (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x) /
        Real.airyDerivModulus x) x := by
  have h : deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2 ≠ 0 := by
    rw [← Real.airyDerivModulus_sq]
    exact (pow_pos (Real.airyDerivModulus_pos x) 2).ne'
  rw [funext Real.airyDerivModulus_def]
  exact ((Real.hasDerivAt_deriv_airyAi x).sqrt_sq_add_sq
    (Real.hasDerivAt_deriv_airyBi x) h).congr_deriv (by ring)

/-- $`M` is differentiable. -/
theorem differentiable_airyModulus : Differentiable ℝ Real.airyModulus := fun x =>
  (Real.hasDerivAt_airyModulus x).differentiableAt

/-- $`N` is differentiable. -/
theorem differentiable_airyDerivModulus : Differentiable ℝ Real.airyDerivModulus := fun x =>
  (Real.hasDerivAt_airyDerivModulus x).differentiableAt

/-- $`N N' = x M M'` (DLMF 9.8.14). -/
theorem _root_.Real.airyDerivModulus_mul_deriv_airyDerivModulus (x : ℝ) :
    Real.airyDerivModulus x * deriv Real.airyDerivModulus x =
      x * (Real.airyModulus x * deriv Real.airyModulus x) := by
  rw [(Real.hasDerivAt_airyModulus x).deriv, (Real.hasDerivAt_airyDerivModulus x).deriv]
  field_simp [(Real.airyModulus_pos x).ne', (Real.airyDerivModulus_pos x).ne']

/-! ### The phases -/

/-- The phase $`\theta` of the Airy functions on the real line, the continuous function with
$`\theta(0) = \pi/6` and $`M^2 \theta' = -1/\pi` (DLMF 9.8.14). -/
def _root_.Real.airyPhase (x : ℝ) : ℝ :=
  π / 6 - π⁻¹ * ∫ t in (0 : ℝ)..x, (Real.airyModulus t ^ 2)⁻¹

/-- The defining expression of {name}`Real.airyPhase`. -/
theorem _root_.Real.airyPhase_def (x : ℝ) :
    Real.airyPhase x = π / 6 - π⁻¹ * ∫ t in (0 : ℝ)..x, (Real.airyModulus t ^ 2)⁻¹ := (rfl)

/-- The phase $`\varphi` of the Airy derivatives on the real line, the continuous function with
$`\varphi(0) = -\pi/6` and $`N^2 \varphi' = x/\pi` (DLMF 9.8.14). -/
def _root_.Real.airyDerivPhase (x : ℝ) : ℝ :=
  -(π / 6) + π⁻¹ * ∫ t in (0 : ℝ)..x, t / Real.airyDerivModulus t ^ 2

/-- The defining expression of {name}`Real.airyDerivPhase`. -/
theorem _root_.Real.airyDerivPhase_def (x : ℝ) :
    Real.airyDerivPhase x =
      -(π / 6) + π⁻¹ * ∫ t in (0 : ℝ)..x, t / Real.airyDerivModulus t ^ 2 := (rfl)

/-- $`\theta(0) = \pi/6`. -/
@[simp]
theorem airyPhase_zero : Real.airyPhase 0 = π / 6 := by
  simp [Real.airyPhase_def]

/-- $`\varphi(0) = -\pi/6`. -/
@[simp]
theorem airyDerivPhase_zero : Real.airyDerivPhase 0 = -(π / 6) := by
  simp [Real.airyDerivPhase_def]

/-- $`\theta' = -1/(\pi M^2)` (DLMF 9.8.14). -/
theorem _root_.Real.hasDerivAt_airyPhase (x : ℝ) :
    HasDerivAt Real.airyPhase (-(π * Real.airyModulus x ^ 2)⁻¹) x := by
  have hc : Continuous fun t => (Real.airyModulus t ^ 2)⁻¹ :=
    (differentiable_airyModulus.continuous.pow 2).inv₀ fun t =>
      (pow_pos (Real.airyModulus_pos t) 2).ne'
  rw [funext Real.airyPhase_def]
  refine (((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul π⁻¹).const_sub
    (π / 6)).congr_deriv ?_
  rw [mul_inv]

/-- $`\varphi' = x/(\pi N^2)` (DLMF 9.8.14). -/
theorem _root_.Real.hasDerivAt_airyDerivPhase (x : ℝ) :
    HasDerivAt Real.airyDerivPhase (x / (π * Real.airyDerivModulus x ^ 2)) x := by
  have hc : Continuous fun t => t / Real.airyDerivModulus t ^ 2 :=
    continuous_id.div (differentiable_airyDerivModulus.continuous.pow 2) fun t =>
      (pow_pos (Real.airyDerivModulus_pos t) 2).ne'
  rw [funext Real.airyDerivPhase_def]
  refine (((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul π⁻¹).const_add
    (-(π / 6))).congr_deriv ?_
  ring

/-- *DLMF 9.8.14*: $`\theta' = -1/(\pi M^2)` and $`\varphi' = x/(\pi N^2)`. -/
theorem airy_modulus_phase_deriv (x : ℝ) :
    HasDerivAt Real.airyPhase (-(π * Real.airyModulus x ^ 2)⁻¹) x ∧
      HasDerivAt Real.airyDerivPhase (x / (π * Real.airyDerivModulus x ^ 2)) x :=
  ⟨Real.hasDerivAt_airyPhase x, Real.hasDerivAt_airyDerivPhase x⟩

/-- $`\theta` is differentiable. -/
theorem differentiable_airyPhase : Differentiable ℝ Real.airyPhase := fun x =>
  (Real.hasDerivAt_airyPhase x).differentiableAt

/-- $`\varphi` is differentiable. -/
theorem differentiable_airyDerivPhase : Differentiable ℝ Real.airyDerivPhase := fun x =>
  (Real.hasDerivAt_airyDerivPhase x).differentiableAt

/-- *Uniqueness of $`\theta`*: a function {lean}`f` with $`f(0) = \pi/6` and $`f' = -1/(\pi M^2)` on
$`\mathbb{R}` is the phase $`\theta`. -/
theorem eq_airyPhase_of_hasDerivAt {f : ℝ → ℝ} (h0 : f 0 = π / 6)
    (hf : ∀ x, HasDerivAt f (-(π * Real.airyModulus x ^ 2)⁻¹) x) : f = Real.airyPhase :=
  eq_of_fderiv_eq (fun x => (hf x).differentiableAt) differentiable_airyPhase
    (fun x => by rw [(hf x).hasFDerivAt.fderiv, (Real.hasDerivAt_airyPhase x).hasFDerivAt.fderiv])
    0 (by rw [h0, airyPhase_zero])

/-- *Uniqueness of $`\varphi`*: a function {lean}`f` with $`f(0) = -\pi/6` and $`f' = x/(\pi N^2)`
on $`\mathbb{R}` is the phase $`\varphi`. -/
theorem eq_airyDerivPhase_of_hasDerivAt {f : ℝ → ℝ} (h0 : f 0 = -(π / 6))
    (hf : ∀ x, HasDerivAt f (x / (π * Real.airyDerivModulus x ^ 2)) x) :
    f = Real.airyDerivPhase :=
  eq_of_fderiv_eq (fun x => (hf x).differentiableAt) differentiable_airyDerivPhase
    (fun x => by
      rw [(hf x).hasFDerivAt.fderiv, (Real.hasDerivAt_airyDerivPhase x).hasFDerivAt.fderiv])
    0 (by rw [h0, airyDerivPhase_zero])

/-- $`M^2 \theta' = -1/\pi` (DLMF 9.8.14). -/
theorem _root_.Real.airyModulus_sq_mul_deriv_airyPhase (x : ℝ) :
    Real.airyModulus x ^ 2 * deriv Real.airyPhase x = -π⁻¹ := by
  rw [(Real.hasDerivAt_airyPhase x).deriv]
  field_simp [(Real.airyModulus_pos x).ne']

/-- $`N^2 \varphi' = x/\pi` (DLMF 9.8.14). -/
theorem _root_.Real.airyDerivModulus_sq_mul_deriv_airyDerivPhase (x : ℝ) :
    Real.airyDerivModulus x ^ 2 * deriv Real.airyDerivPhase x = x / π := by
  rw [(Real.hasDerivAt_airyDerivPhase x).deriv]
  field_simp [(Real.airyDerivModulus_pos x).ne']

/-- $`\theta` is strictly decreasing on $`\mathbb{R}`. -/
theorem strictAnti_airyPhase : StrictAnti Real.airyPhase :=
  strictAnti_of_deriv_neg fun x => by
    rw [(Real.hasDerivAt_airyPhase x).deriv, neg_lt_zero, inv_pos]
    exact mul_pos Real.pi_pos (pow_pos (Real.airyModulus_pos x) 2)

/-- $`\varphi` is strictly decreasing on $`(-\infty, 0]`. -/
theorem strictAntiOn_airyDerivPhase : StrictAntiOn Real.airyDerivPhase (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0) differentiable_airyDerivPhase.continuous.continuousOn
    fun x hx => by
      rw [interior_Iic, mem_Iio] at hx
      rw [(Real.hasDerivAt_airyDerivPhase x).deriv]
      exact div_neg_of_neg_of_pos hx
        (mul_pos Real.pi_pos (pow_pos (Real.airyDerivModulus_pos x) 2))

/-- $`\varphi` is strictly increasing on $`[0, \infty)`. -/
theorem strictMonoOn_airyDerivPhase : StrictMonoOn Real.airyDerivPhase (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) differentiable_airyDerivPhase.continuous.continuousOn
    fun x hx => by
      rw [interior_Ici, mem_Ioi] at hx
      rw [(Real.hasDerivAt_airyDerivPhase x).deriv]
      exact div_pos hx (mul_pos Real.pi_pos (pow_pos (Real.airyDerivModulus_pos x) 2))

end TauCeti
