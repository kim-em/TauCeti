/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
import TauCeti.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Airy functions on the real line

The series $`{}_0F_1(; b; z)` has real coefficients for real $`b`, so $`\operatorname{Ai}` and
$`\operatorname{Bi}` commute with complex conjugation:
$`\operatorname{Ai}(\overline{z}) = \overline{\operatorname{Ai}(z)}` and
$`\operatorname{Bi}(\overline{z}) = \overline{\operatorname{Bi}(z)}`, and so do their derivatives.
Hence $`\operatorname{Ai}`, $`\operatorname{Bi}`, $`\operatorname{Ai}'`, $`\operatorname{Bi}'` are
real on the real line, and the real restrictions {forward}`Real.airyAi`, given by
$`x \mapsto \operatorname{Re}\operatorname{Ai}(x)` and {forward}`Real.airyBi`, given by
$`x \mapsto \operatorname{Re}\operatorname{Bi}(x)` recover the complex values. Since
$`\operatorname{Gi} = \operatorname{Bi} - \operatorname{Hi}` and $`\operatorname{Hi}` is real on the
real line, so is $`\operatorname{Gi}`.

On $`[0, \infty)` the series of $`\operatorname{Bi}` and $`\operatorname{Bi}'` have positive terms,
so $`\operatorname{Bi} > 0` and $`\operatorname{Bi}' > 0` there, and
$`\operatorname{Bi}(x) \ge 3^{-5/6} x / \Gamma(4/3)` gives $`\operatorname{Bi}(x) \to \infty` as
$`x \to \infty`.

## Main results

* {forward}`Complex.airyAi_conj`, {forward}`Complex.airyBi_conj`,
  {forward}`Complex.deriv_airyAi_conj`, {forward}`Complex.deriv_airyBi_conj` — conjugation symmetry.
* {forward}`Real.airyAi`, {forward}`Real.airyBi` — the real restrictions, with
  {forward}`Real.ofReal_real_airyAi`, {forward}`Real.ofReal_real_airyBi` — $`\operatorname{Ai}(x)`
  and $`\operatorname{Bi}(x)` are the casts of their real restrictions.
* {forward}`Real.hasDerivAt_airyAi`, {forward}`Real.hasDerivAt_airyBi` — the derivatives of the real
  restrictions, and {forward}`Real.ofReal_deriv_real_airyAi`,
  {forward}`Real.ofReal_deriv_real_airyBi` — $`\operatorname{Ai}'(x)` and $`\operatorname{Bi}'(x)`
  are real.
* {forward}`Real.ofReal_real_scorerGi` — $`\operatorname{Gi}(x)` is the cast of its real
  restriction; and {forward}`Real.hasDerivAt_deriv_scorerGi` — $`\operatorname{Gi}'` has derivative
  $`x \operatorname{Gi}(x) - 1/\pi` at $`x`, the real form of DLMF 9.12.3. The equation
  {forward_lean}`deriv^[2] Real.scorerGi x = x * Real.scorerGi x - π⁻¹` is
  {forward_lean}`(Real.hasDerivAt_deriv_scorerGi x).deriv` after
  {tactic}`rw [Function.iterate_succ_apply', Function.iterate_one]`.
* {forward}`TauCeti.hasDerivAt_deriv_re_of_airy_ode` — Airy's equation for the real restriction of
  an entire solution $`w` of $`w'' = z w`, and its cases {forward}`Real.hasDerivAt_deriv_airyAi`,
  {forward}`Real.hasDerivAt_deriv_airyBi`: the derivatives of $`\operatorname{Ai}'` and
  $`\operatorname{Bi}'` are $`x \operatorname{Ai}(x)` and $`x \operatorname{Bi}(x)`, so
  $`\operatorname{Ai}'` and $`\operatorname{Bi}'` are differentiable
  ({forward}`Real.differentiable_deriv_airyAi`, {forward}`Real.differentiable_deriv_airyBi`).
* {forward}`Real.wronskian_airyAi_airyBi` — the Wronskian
  $`\operatorname{Ai} \operatorname{Bi}' - \operatorname{Ai}' \operatorname{Bi} = 1/\pi` on the real
  line.
* {forward}`TauCeti.eq_real_airy_combination` — every real solution of $`w'' = x w` is
  $`\pi \mathcal{W}\{w, \operatorname{Bi}\}(0) \operatorname{Ai} + \pi \mathcal{W}\{\operatorname{Ai}, w\}(0) \operatorname{Bi}`.
* {forward}`TauCeti.realAiryAi_zero`, {forward}`TauCeti.deriv_realAiryAi_zero`,
  {forward}`TauCeti.realAiryAi_zero_pos`, {forward}`TauCeti.deriv_realAiryAi_zero_neg` —
  $`\operatorname{Ai}(0) = 3^{-2/3}/\Gamma(2/3) > 0` and
  $`\operatorname{Ai}'(0) = -3^{-1/3}/\Gamma(1/3) < 0` for the real restriction.
* {forward}`TauCeti.realAiryBi_zero`, {forward}`TauCeti.deriv_realAiryBi_zero` —
  $`\operatorname{Bi}(0) = \sqrt{3} \operatorname{Ai}(0)` and
  $`\operatorname{Bi}'(0) = -\sqrt{3} \operatorname{Ai}'(0)` for the real restrictions.
* {forward}`Real.airyBi_pos`, {forward}`Real.deriv_airyBi_pos` — $`\operatorname{Bi} > 0` and
  $`\operatorname{Bi}' > 0` on $`[0, \infty)`.
* {forward}`Real.tendsto_airyBi_atTop` — $`\operatorname{Bi}(x) \to \infty` as $`x \to \infty`.

## References

* NIST Digital Library of Mathematical Functions, §§9.2, 9.4, {url}`https://dlmf.nist.gov/9.2`,
  {url}`https://dlmf.nist.gov/9.4`.

The conjugation symmetry is adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Airy/Basic/Properties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Basic/Properties.lean),
and Airy's equation and the Wronskian on the real line from its file
[DLMF/Airy/Basic/ModulusPhase.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Basic/ModulusPhase.lean)
(its lemmas on the derivatives of $`\operatorname{Ai}'` and $`\operatorname{Bi}'` and on the
real Wronskian). The positivity of $`\operatorname{Bi}` and $`\operatorname{Bi}'` and the limit of
$`\operatorname{Bi}` are proved here from the series, rather than through the zero locations
([DLMF/Airy/Zeros/RealAndAi.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Zeros/RealAndAi.lean),
[DLMF/Airy/RealOrderProperties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/RealOrderProperties.lean))
and convexity
([DLMF/Airy/Products.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Products.lean))
used in lean-DLMF.
-/

public section

noncomputable section

open Complex Filter
open scoped ComplexConjugate Real

namespace TauCeti

/-! ### Conjugation symmetry -/

/-- For real {lean}`b`, $`z \mapsto {}_0F_1(; b; z^3/9)` commutes with conjugation. -/
private theorem airy_hypergeometric_conj (b : ℝ) (z : ℂ) :
    regularizedHGFun 0 {(b : ℂ)} (conj z ^ 3 / 9) =
      conj (regularizedHGFun 0 {(b : ℂ)} (z ^ 3 / 9)) := by
  rw [← regularizedHGFun_zero_ofReal_singleton_conj, map_div₀, map_pow, map_ofNat]

/-- $`\operatorname{Ai}(\overline{z}) = \overline{\operatorname{Ai}(z)}`. -/
theorem _root_.Complex.airyAi_conj (z : ℂ) : airyAi (conj z) = conj (airyAi z) := by
  have h1 := airy_hypergeometric_conj (2 / 3) z
  have h2 := airy_hypergeometric_conj (4 / 3) z
  push_cast at h1 h2
  simp [airyAi_def, ← ofNat_cpow_conj, h1, h2, map_div₀, map_ofNat]

/-- $`\operatorname{Bi}(\overline{z}) = \overline{\operatorname{Bi}(z)}`. -/
theorem _root_.Complex.airyBi_conj (z : ℂ) : airyBi (conj z) = conj (airyBi z) := by
  have h1 := airy_hypergeometric_conj (2 / 3) z
  have h2 := airy_hypergeometric_conj (4 / 3) z
  push_cast at h1 h2
  simp [airyBi_def, ← ofNat_cpow_conj, h1, h2, map_div₀, map_ofNat]

/-- $`\operatorname{Ai}'(\overline{z}) = \overline{\operatorname{Ai}'(z)}`. -/
theorem _root_.Complex.deriv_airyAi_conj (z : ℂ) :
    deriv airyAi (conj z) = conj (deriv airyAi z) :=
  deriv_conj_of_forall_conj airyAi_conj z

/-- $`\operatorname{Bi}'(\overline{z}) = \overline{\operatorname{Bi}'(z)}`. -/
theorem _root_.Complex.deriv_airyBi_conj (z : ℂ) :
    deriv airyBi (conj z) = conj (deriv airyBi z) :=
  deriv_conj_of_forall_conj airyBi_conj z

/-! ### The real restrictions -/

/-- The real restriction of $`\operatorname{Ai}`. -/
def _root_.Real.airyAi (x : ℝ) : ℝ := (TauCeti.airyAi x).re

/-- The defining expression of the real restriction of $`\operatorname{Ai}`. -/
theorem _root_.Real.airyAi_def (x : ℝ) : Real.airyAi x = (TauCeti.airyAi x).re := (rfl)

/-- The real restriction of $`\operatorname{Bi}`. -/
def _root_.Real.airyBi (x : ℝ) : ℝ := (TauCeti.airyBi x).re

/-- The defining expression of the real restriction of $`\operatorname{Bi}`. -/
theorem _root_.Real.airyBi_def (x : ℝ) : Real.airyBi x = (TauCeti.airyBi x).re := (rfl)

/-- On the real line $`\operatorname{Ai}` is real: $`\operatorname{Ai}(x)` is the cast of
{lean}`Real.airyAi x`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_real_airyAi (x : ℝ) : ((Real.airyAi x : ℝ) : ℂ) = airyAi x :=
  ofReal_re_apply_of_forall_conj airyAi_conj x

/-- On the real line $`\operatorname{Bi}` is real: $`\operatorname{Bi}(x)` is the cast of
{lean}`Real.airyBi x`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_real_airyBi (x : ℝ) : ((Real.airyBi x : ℝ) : ℂ) = airyBi x :=
  ofReal_re_apply_of_forall_conj airyBi_conj x

/-- On the real line $`\operatorname{Gi}` is real: $`\operatorname{Gi}(x)` is the cast of
{lean}`Real.scorerGi x`. -/
@[simp, norm_cast]
theorem _root_.Real.ofReal_real_scorerGi (x : ℝ) : ((Real.scorerGi x : ℝ) : ℂ) = scorerGi x := by
  rw [Real.scorerGi_def, Complex.scorerGi_def, Real.scorerHi_ofReal, ← Real.ofReal_real_airyBi,
    ← ofReal_sub, ofReal_re]

/-- The derivative of the real restriction of $`\operatorname{Ai}` is
$`\operatorname{Re} \operatorname{Ai}'(x)`. -/
theorem _root_.Real.hasDerivAt_airyAi (x : ℝ) :
    HasDerivAt Real.airyAi (deriv TauCeti.airyAi x).re x :=
  (TauCeti.differentiable_airyAi (x : ℂ)).hasDerivAt.real_of_complex

/-- The derivative of the real restriction of $`\operatorname{Bi}` is
$`\operatorname{Re} \operatorname{Bi}'(x)`. -/
theorem _root_.Real.hasDerivAt_airyBi (x : ℝ) :
    HasDerivAt Real.airyBi (deriv TauCeti.airyBi x).re x :=
  (TauCeti.differentiable_airyBi (x : ℂ)).hasDerivAt.real_of_complex

/-- The real restriction of $`\operatorname{Ai}` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_airyAi : Differentiable ℝ Real.airyAi := fun x =>
  (Real.hasDerivAt_airyAi x).differentiableAt

/-- The real restriction of $`\operatorname{Bi}` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_airyBi : Differentiable ℝ Real.airyBi := fun x =>
  (Real.hasDerivAt_airyBi x).differentiableAt

/-- On the real line $`\operatorname{Ai}'` is real: $`\operatorname{Ai}'(x)` is the cast of the
derivative of {name}`Real.airyAi`.
-/
@[simp, norm_cast]
theorem _root_.Real.ofReal_deriv_real_airyAi (x : ℝ) :
    ((deriv Real.airyAi x : ℝ) : ℂ) = deriv airyAi x := by
  rw [(Real.hasDerivAt_airyAi x).deriv]
  exact ofReal_re_apply_of_forall_conj deriv_airyAi_conj x

/-- On the real line $`\operatorname{Bi}'` is real: $`\operatorname{Bi}'(x)` is the cast of the
derivative of {name}`Real.airyBi`.
-/
@[simp, norm_cast]
theorem _root_.Real.ofReal_deriv_real_airyBi (x : ℝ) :
    ((deriv Real.airyBi x : ℝ) : ℂ) = deriv airyBi x := by
  rw [(Real.hasDerivAt_airyBi x).deriv]
  exact ofReal_re_apply_of_forall_conj deriv_airyBi_conj x

/-- *The inhomogeneous Airy equation for $`\operatorname{Gi}` on the real line*, as a derivative
witness: the derivative of the real restriction {name}`Real.scorerGi` has derivative
$`x \operatorname{Gi}(x) - 1/\pi` at {lean}`x` (DLMF 9.12.3). -/
theorem _root_.Real.hasDerivAt_deriv_scorerGi (x : ℝ) :
    HasDerivAt (deriv Real.scorerGi) (x * Real.scorerGi x - π⁻¹) x := by
  have hGi : Real.scorerGi = fun y : ℝ => (scorerGi y).re := funext Real.scorerGi_def
  have h : HasDerivAt (iteratedDeriv 1 Real.scorerGi) (iteratedDeriv 2 Real.scorerGi x) x := by
    rw [hGi]
    exact (differentiable_scorerGi.contDiff (n := 2)).real_of_complex.hasDerivAt_iteratedDeriv
      (by norm_num) x
  rw [iteratedDeriv_one] at h
  refine h.congr_deriv ?_
  simpa only [hGi, differentiable_scorerGi.iteratedDeriv_re_comp_ofReal, iteratedDeriv_eq_iterate,
    sub_re, re_ofReal_mul, ← ofReal_inv, ofReal_re] using congrArg re (Complex.scorerGi_ode x)

/-! ### Airy's equation, the Wronskian and the values at the origin on the real line -/

/-- Airy's equation on the real line for an entire solution {lean}`w` of $`w'' = z w`: the
derivative of the real restriction $`x \mapsto \operatorname{Re} w(x)` has derivative
$`x \operatorname{Re} w(x)` at {lean}`x`.
-/
theorem hasDerivAt_deriv_re_of_airy_ode {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hw' : ∀ z, deriv^[2] w z = z * w z) (x : ℝ) :
    HasDerivAt (deriv fun t : ℝ => (w t).re) (x * (w x).re) x := by
  have h := (hasDerivAt_deriv_of_airy_ode hw hw' x).real_of_complex
  rw [re_ofReal_mul] at h
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (hw t).hasDerivAt.real_of_complex.deriv)

/-- Airy's equation on the real line: $`\operatorname{Ai}'` has derivative $`x \operatorname{Ai}(x)`
at {lean}`x`. -/
theorem _root_.Real.hasDerivAt_deriv_airyAi (x : ℝ) :
    HasDerivAt (deriv Real.airyAi) (x * Real.airyAi x) x := by
  simpa only [← Real.airyAi_def] using
    hasDerivAt_deriv_re_of_airy_ode TauCeti.differentiable_airyAi airyAi_ode x

/-- Airy's equation on the real line: $`\operatorname{Bi}'` has derivative $`x \operatorname{Bi}(x)`
at {lean}`x`. -/
theorem _root_.Real.hasDerivAt_deriv_airyBi (x : ℝ) :
    HasDerivAt (deriv Real.airyBi) (x * Real.airyBi x) x := by
  simpa only [← Real.airyBi_def] using
    hasDerivAt_deriv_re_of_airy_ode TauCeti.differentiable_airyBi airyBi_ode x

/-- The derivative of the real restriction of $`\operatorname{Ai}` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_deriv_airyAi : Differentiable ℝ (deriv Real.airyAi) :=
  fun x => (Real.hasDerivAt_deriv_airyAi x).differentiableAt

/-- The derivative of the real restriction of $`\operatorname{Bi}` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_deriv_airyBi : Differentiable ℝ (deriv Real.airyBi) :=
  fun x => (Real.hasDerivAt_deriv_airyBi x).differentiableAt

/-- *The Wronskian* on the real line:
$`\operatorname{Ai}(x) \operatorname{Bi}'(x) - \operatorname{Ai}'(x) \operatorname{Bi}(x) = 1/\pi`
(DLMF 9.2.7). -/
theorem _root_.Real.wronskian_airyAi_airyBi (x : ℝ) :
    Real.airyAi x * deriv Real.airyBi x - deriv Real.airyAi x * Real.airyBi x = π⁻¹ := by
  have h := TauCeti.wronskian_airyAi_airyBi x
  rw [← Real.ofReal_real_airyAi, ← Real.ofReal_real_airyBi, ← Real.ofReal_deriv_real_airyAi,
    ← Real.ofReal_deriv_real_airyBi] at h
  exact_mod_cast h

/-- Every real solution of Airy's equation $`w'' = x w` is
$`\pi (w(0) \operatorname{Bi}'(0) - w'(0) \operatorname{Bi}(0)) \operatorname{Ai} + \pi (w'(0) \operatorname{Ai}(0) - w(0) \operatorname{Ai}'(0)) \operatorname{Bi}`.
-/
theorem eq_real_airy_combination {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hw' : ∀ x, HasDerivAt (deriv w) (x * w x) x) :
    w = fun x => π * (w 0 * deriv Real.airyBi 0 - deriv w 0 * Real.airyBi 0) * Real.airyAi x +
      π * (deriv w 0 * Real.airyAi 0 - w 0 * deriv Real.airyAi 0) * Real.airyBi x := by
  funext x
  have hwr {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : ∀ x, HasDerivAt (deriv φ) (x * φ x) x) :=
    wronskian_eq_of_hasDerivAt (q := fun t => t) isOpen_univ isPreconnected_univ
      (fun t _ => (hφ t).hasDerivAt) (fun t _ => hφ' t) (fun t _ => (hw t).hasDerivAt)
      (fun t _ => hw' t) (Set.mem_univ x) (Set.mem_univ 0)
  have hA := hwr Real.differentiable_airyAi Real.hasDerivAt_deriv_airyAi
  have hB := hwr Real.differentiable_airyBi Real.hasDerivAt_deriv_airyBi
  have hπ : π * π⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  linear_combination (π * Real.airyAi x) * hB - (π * Real.airyBi x) * hA -
    (π * w x) * Real.wronskian_airyAi_airyBi x - w x * hπ

/-- $`\operatorname{Ai}(0) = 3^{-2/3}/\Gamma(2/3)` for the real restriction of $`\operatorname{Ai}`
(DLMF 9.2.3). -/
@[simp]
theorem realAiryAi_zero : Real.airyAi 0 = 3 ^ (-2 / 3 : ℝ) / Real.Gamma (2 / 3) := by
  apply ofReal_injective
  rw [Real.ofReal_real_airyAi, ofReal_zero, TauCeti.airyAi_zero, ofReal_div,
    ofReal_cpow (by norm_num), ← Gamma_ofReal]
  norm_num

/-- $`\operatorname{Ai}'(0) = -3^{-1/3}/\Gamma(1/3)` for the real restriction of
$`\operatorname{Ai}` (DLMF 9.2.4). -/
@[simp]
theorem deriv_realAiryAi_zero :
    deriv Real.airyAi 0 = -(3 ^ (-1 / 3 : ℝ) / Real.Gamma (1 / 3)) := by
  apply ofReal_injective
  rw [Real.ofReal_deriv_real_airyAi, ofReal_zero, TauCeti.deriv_airyAi_zero, ofReal_neg, ofReal_div,
    ofReal_cpow (by norm_num), ← Gamma_ofReal]
  push_cast
  ring

/-- $`\operatorname{Ai}(0) > 0` for the real restriction of $`\operatorname{Ai}`. -/
theorem realAiryAi_zero_pos : 0 < Real.airyAi 0 := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  rw [realAiryAi_zero]
  positivity

/-- $`\operatorname{Ai}'(0) < 0` for the real restriction of $`\operatorname{Ai}`. -/
theorem deriv_realAiryAi_zero_neg : deriv Real.airyAi 0 < 0 := by
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  rw [deriv_realAiryAi_zero, neg_lt_zero]
  positivity

/-- $`\operatorname{Bi}(0) = \sqrt{3} \operatorname{Ai}(0)` for the real restrictions of the Airy
functions. -/
@[simp]
theorem realAiryBi_zero : Real.airyBi 0 = √3 * Real.airyAi 0 := by
  apply ofReal_injective
  rw [ofReal_mul, Real.ofReal_real_airyBi, Real.ofReal_real_airyAi, ofReal_zero,
    ofReal_sqrt_eq_cpow zero_le_three, ofReal_ofNat, airyBi_zero_eq_cpow_mul_airyAi_zero]

/-- $`\operatorname{Bi}'(0) = -\sqrt{3} \operatorname{Ai}'(0)` for the real restrictions of the Airy
functions. -/
@[simp]
theorem deriv_realAiryBi_zero : deriv Real.airyBi 0 = -√3 * deriv Real.airyAi 0 := by
  apply ofReal_injective
  rw [ofReal_mul, ofReal_neg, Real.ofReal_deriv_real_airyBi, Real.ofReal_deriv_real_airyAi,
    ofReal_zero, ofReal_sqrt_eq_cpow zero_le_three, ofReal_ofNat,
    deriv_airyBi_zero_eq_neg_cpow_mul_deriv_airyAi_zero]

/-! ### Positivity and growth of $`\operatorname{Bi}` -/

/-- $`\operatorname{Re} (3^s \cdot w) = 3^s \cdot \operatorname{Re} w` for real {lean}`s`. -/
private theorem re_three_cpow_mul (s : ℝ) (w : ℂ) :
    ((3 : ℂ) ^ (s : ℂ) * w).re = (3 : ℝ) ^ s * w.re := by
  rw [← ofReal_ofNat 3, ← ofReal_cpow (by norm_num), re_ofReal_mul]

/-- {name}`Real.airyBi` through the real parts of the $`{}_0F_1` series. -/
private theorem real_airyBi_eq (x : ℝ) :
    Real.airyBi x = (3 : ℝ) ^ (-1 / 6 : ℝ) * (regularizedHGFun 0 {((2 / 3 : ℝ) : ℂ)}
      ((x ^ 3 / 9 : ℝ) : ℂ)).re + (3 : ℝ) ^ (-5 / 6 : ℝ) * x *
      (regularizedHGFun 0 {((4 / 3 : ℝ) : ℂ)} ((x ^ 3 / 9 : ℝ) : ℂ)).re := by
  have h := re_three_cpow_mul (-1 / 6)
  have h' := re_three_cpow_mul (-5 / 6)
  push_cast at h h' ⊢
  rw [Real.airyBi, airyBi_def, add_re, h, mul_assoc, h', re_ofReal_mul, mul_assoc]

/-- The derivative of {name}`Real.airyBi` through the real parts of the $`{}_0F_1` series. -/
private theorem deriv_real_airyBi_eq (x : ℝ) :
    deriv Real.airyBi x = (3 : ℝ) ^ (1 / 6 : ℝ) * (regularizedHGFun 0 {((1 / 3 : ℝ) : ℂ)}
      ((x ^ 3 / 9 : ℝ) : ℂ)).re + (3 : ℝ) ^ (-1 / 6 : ℝ) * (x ^ 2 / 3) *
      (regularizedHGFun 0 {((5 / 3 : ℝ) : ℂ)} ((x ^ 3 / 9 : ℝ) : ℂ)).re := by
  have h := re_three_cpow_mul (1 / 6)
  have h' := re_three_cpow_mul (-1 / 6)
  push_cast at h h' ⊢
  have hx : (x : ℂ) ^ 2 / 3 = ((x ^ 2 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [(Real.hasDerivAt_airyBi x).deriv, deriv_airyBi, add_re, h, mul_assoc, h', hx,
    re_ofReal_mul, mul_assoc]

/-- $`\operatorname{Bi}(x) > 0` for $`x \ge 0`. -/
theorem _root_.Real.airyBi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.airyBi x := by
  rw [real_airyBi_eq]
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 2 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 4 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  positivity

/-- $`\operatorname{Bi}'(x) > 0` for $`x \ge 0`. -/
theorem _root_.Real.deriv_airyBi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < deriv Real.airyBi x := by
  rw [deriv_real_airyBi_eq]
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 1 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 5 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  positivity

/-- $`\operatorname{Bi}(x) \to \infty` as $`x \to \infty`. -/
theorem _root_.Real.tendsto_airyBi_atTop : Tendsto Real.airyBi atTop atTop := by
  -- For `x ≥ 0`, dropping the first series and bounding `₀F₁(; 4/3; x³/9) ≥ 1/Γ(4/3)` gives
  -- the linear lower bound `Bi(x) ≥ 3^{−5/6} Γ(4/3)⁻¹ x`.
  have hc : 0 < (3 : ℝ) ^ (-5 / 6 : ℝ) * (Real.Gamma (4 / 3))⁻¹ := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    positivity
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun x hx => ?_)
    (tendsto_id.const_mul_atTop hc)
  have h1 := regularizedHGFun_zero_singleton_ofReal_re_pos (b := 2 / 3) (y := x ^ 3 / 9)
    (by norm_num) (by positivity)
  have h2 := inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re (b := 4 / 3)
    (y := x ^ 3 / 9) (by norm_num) (by positivity)
  rw [real_airyBi_eq, id]
  have : 0 ≤ (3 : ℝ) ^ (-5 / 6 : ℝ) * x := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 this, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3)
    (-1 / 6 : ℝ)]

end TauCeti
