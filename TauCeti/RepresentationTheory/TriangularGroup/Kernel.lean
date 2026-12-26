/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.RepresentationTheory.TriangularGroup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mellin kernels of the triangular group and their power values

The representation $`T_{\chi}(g) f(x) = e^{\omega\tau + \sigma(dx + b)} f(e^{\tau} x + a)` of the
triangular group ({name}`TauCeti.triangularAction`) acts on the pair of signed Mellin transforms
$`F_{\varepsilon}(\lambda) = \int_0^\infty x^{\lambda - 1} f(\varepsilon x)\, dx`,
$`\varepsilon = \pm1`, by a $`2 \times 2` matrix of integral operators along vertical lines. Writing
$`f(y) = f(\eta|y|)` with $`\eta` the sign of $`y` and inverting the Mellin transform $`F_{\eta}` at
$`|y|` gives the kernels

$`K_{\varepsilon\eta}(\lambda, \mu; g) = (2\pi i)^{-1} \int x^{\lambda - 1} e^{\omega\tau + \sigma(d\varepsilon x + b)} |e^{\tau} \varepsilon x + a|^{-\mu}\, dx`,

the integral running over the $`x > 0` with $`\eta(e^{\tau} \varepsilon x + a) > 0`
(Vilenkin–Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1, §5.1.3 (4)–(5),
p. 210). This file defines these kernels ({forward}`TauCeti.triangularKernel`), with the multiplier
written as {name}`TauCeti.triangularCocycle` at the point $`\varepsilon x`.

On the translations $`g_+(t)` and the modulations $`g_-(t)` the kernels are Beta and Gamma
integrals, and their values are quotients of Gamma functions times powers of $`t`
(Vilenkin–Klimyk, Vol. 1, §5.1.4 (1)–(6), pp. 211–212): for $`t > 0`,

* $`K_{++}(\lambda, \mu; g_+(t)) = \Gamma(\mu - \lambda) \Gamma(\lambda) t^{\lambda - \mu} / (2\pi i \Gamma(\mu))`
  for $`0 < \operatorname{Re} \lambda < \operatorname{Re} \mu`;
* $`K_{-+}(\lambda, \mu; g_+(t)) = \Gamma(\lambda) \Gamma(1 - \mu) t^{\lambda - \mu} / (2\pi i \Gamma(\lambda - \mu + 1))`
  for $`\operatorname{Re} \lambda > 0`, $`\operatorname{Re} \mu < 1`;
* $`K_{--}(\lambda, \mu; g_+(t)) = \Gamma(1 - \mu) \Gamma(\mu - \lambda) t^{\lambda - \mu} / (2\pi i \Gamma(1 - \lambda))`
  for $`\operatorname{Re} \lambda < \operatorname{Re} \mu < 1`;
* $`K_{++}(\lambda, \mu; g_-(t)) = \Gamma(\lambda - \mu) (-\sigma t)^{\mu - \lambda} / (2\pi i)` for
  $`\operatorname{Re}(\sigma t) < 0`, $`\operatorname{Re} \lambda > \operatorname{Re} \mu`.

The kernels whose sign indices differ vanish whenever $`x > 0` never moves
$`e^{\tau} \varepsilon x + a` to the other side of $`0`, that is whenever $`\varepsilon a \ge 0`
({forward}`TauCeti.triangularKernel_neg_eq_zero`). This gives $`K_{+-}(g_+(t)) = 0` for $`t \ge 0`,
and $`K_{+-}(g) = K_{-+}(g) = 0` for every $`g` with $`a = 0`, in particular for the modulations
$`g_-(t)`.

Klimyk–Vilenkin's survey (Chapter 4, §1.4 (14)–(17), p. 206) states the same values; its (15) and
(16) omit the factor $`1/(2\pi i)` that (14) and (17) carry, and the kernels here carry it
throughout.

## Main definitions

* {forward_lean}`TauCeti.triangularKernel σ ω ε η w z g`: the kernel $`K_{\varepsilon\eta}(w, z; g)`
  of $`T_{\chi}(g)`, $`\chi = (\sigma, \omega)`, on the signed Mellin transforms.

## Main results

* {forward}`TauCeti.triangularKernel_neg_eq_zero`: $`K_{\varepsilon,-\varepsilon}(g) = 0` when
  $`\varepsilon a \ge 0`.
* {forward}`TauCeti.triangularKernel_translationElement_eq_integral`: $`K_{\varepsilon\eta}(g_+(t))`
  as an integral of $`x^{w - 1} |\varepsilon x + t|^{-z}`.
* {forward}`TauCeti.triangularKernel_one_one_translationElement`,
  {forward}`TauCeti.triangularKernel_neg_one_one_translationElement`,
  {forward}`TauCeti.triangularKernel_neg_one_neg_one_translationElement`: the power kernels of
  $`g_+(t)`.
* {forward}`TauCeti.triangularKernel_one_one_modulationElement`: the power kernel of $`g_-(t)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §5.1.3–§5.1.4.
* A. U. Klimyk and N. Ja. Vilenkin, _Representations of Lie groups and special functions_, in
  _Representation Theory and Noncommutative Harmonic Analysis II_, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.4.

The definition of the kernel and the statements of its power values follow the conventions and names
of the lean-SFVK project (B. Braams, [bjbraams/lean-SFVK](https://github.com/bjbraams/lean-SFVK),
{url}`https://github.com/bjbraams/lean-SFVK`), the file SFVK/AffineHeisenberg/Basic/Models.lean
({forward (full := TauCeti.triangularKernel)}`triangularKernel`) and the file
SFVK/AffineHeisenberg/TriangularKernels.lean; here the multiplier is written through
{name}`TauCeti.triangularCocycle`, and the values are derived from Mathlib's scaled Beta integral
and Tau Ceti's shifted Beta integral and Gamma integral with a complex rate.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

open TriangularGroup

/-- The kernel $`K_{\varepsilon\eta}(w, z; g)` of the representation $`T_{\chi}(g)`,
$`\chi = (\sigma, \omega)`, of the triangular group on the signed Mellin transforms, for signs
$`\varepsilon, \eta = \pm1`:
$`(2\pi i)^{-1} \int x^{w - 1} e^{\omega\tau + \sigma(d\varepsilon x + b)} |e^{\tau} \varepsilon x + a|^{-z}\, dx`,
the integral running over the $`x > 0` with $`\eta(e^{\tau} \varepsilon x + a) > 0`. The multiplier
is $`\operatorname{triangularCocycle}(\sigma, \omega, g, \varepsilon x)`. -/
def triangularKernel (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (g : TriangularGroup) : ℂ :=
  (∫ x in {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
    (x : ℂ) ^ (w - 1) * triangularCocycle σ ω g (ε * x) *
      ((|Real.exp g.τ * (ε * x) + g.a| : ℝ) : ℂ) ^ (-z)) / (2 * π * I)

/-- The defining formula of {name}`TauCeti.triangularKernel`. -/
theorem triangularKernel_def (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (g : TriangularGroup) :
    triangularKernel σ ω ε η w z g =
      (∫ x in {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
        (x : ℂ) ^ (w - 1) * triangularCocycle σ ω g (ε * x) *
          ((|Real.exp g.τ * (ε * x) + g.a| : ℝ) : ℂ) ^ (-z)) / (2 * π * I) := (rfl)

/-- The kernels with opposite sign indices vanish when $`\varepsilon a \ge 0`: then
$`e^{\tau} \varepsilon x + a` has the sign {lean}`ε` (or vanishes) for every $`x > 0`, so the domain
of integration of $`K_{\varepsilon,-\varepsilon}(g)` is empty. -/
theorem triangularKernel_neg_eq_zero (σ ω : ℂ) (ε : ℤˣ) (w z : ℂ) {g : TriangularGroup}
    (h : 0 ≤ (ε : ℝ) * g.a) : triangularKernel σ ω ε (-ε) w z g = 0 := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((-ε : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hx, hpos⟩ ↦ ?_
    have he := Real.exp_pos g.τ
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h hpos <;>
      nlinarith
  rw [triangularKernel_def, hS, Measure.restrict_empty, integral_zero_measure, zero_div]

/-- On the translations $`g_+(t)` the multiplier is $`1` and
$`e^{\tau} \varepsilon x + a = \varepsilon x + t`, so
$`K_{\varepsilon\eta}(w, z; g_+(t)) = (2\pi i)^{-1} \int x^{w - 1} |\varepsilon x + t|^{-z}\, dx`
over the $`x > 0` with $`\eta(\varepsilon x + t) > 0`. -/
theorem triangularKernel_translationElement_eq_integral (σ ω : ℂ) (ε η : ℤˣ) (w z : ℂ) (t : ℝ) :
    triangularKernel σ ω ε η w z (translationElement t) =
      (∫ x in {x : ℝ | 0 < x ∧ 0 < η * (ε * x + t)},
        (x : ℂ) ^ (w - 1) * ((|ε * x + t| : ℝ) : ℂ) ^ (-z)) / (2 * π * I) := by
  simp [triangularKernel_def, triangularCocycle_def]

/-- *Power kernel $`K_{++}` of $`g_+(t)`*: for $`t > 0` and
$`0 < \operatorname{Re} w < \operatorname{Re} z`,
$`K_{++}(w, z; g_+(t)) = \Gamma(z - w) \Gamma(w) t^{w - z} / (2\pi i \Gamma(z))`. -/
theorem triangularKernel_one_one_translationElement (σ ω : ℂ) {w z : ℂ} {t : ℝ} (ht : 0 < t)
    (hw : 0 < w.re) (hwz : w.re < z.re) :
    triangularKernel σ ω 1 1 w z (translationElement t) =
      Gamma (z - w) * Gamma w * (t : ℂ) ^ (w - z) / (2 * π * I * Gamma z) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * ((1 : ℤˣ) * x + t)} = Ioi 0 := by
    ext x
    simpa using fun hx : 0 < x ↦ by linarith
  rw [triangularKernel_translationElement_eq_integral, hS, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * ((t + x : ℝ) : ℂ) ^ (-(w + (z - w)))) ?_,
    integral_cpow_mul_add_cpow hw (by simpa using hwz) ht, neg_sub, add_sub_cancel]
  · field_simp
  · intro x hx
    simp [add_comm, abs_of_pos (show 0 < t + x by linarith [mem_Ioi.mp hx])]

/-- *Power kernel $`K_{-+}` of $`g_+(t)`*: for $`t > 0`, $`\operatorname{Re} w > 0` and
$`\operatorname{Re} z < 1`,
$`K_{-+}(w, z; g_+(t)) = \Gamma(w) \Gamma(1 - z) t^{w - z} / (2\pi i \Gamma(w - z + 1))`.
-/
theorem triangularKernel_neg_one_one_translationElement (σ ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 < t) (hw : 0 < w.re) (hz : z.re < 1) :
    triangularKernel σ ω (-1) 1 w z (translationElement t) =
      Gamma w * Gamma (1 - z) * (t : ℂ) ^ (w - z) / (2 * π * I * Gamma (w - z + 1)) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (((-1 : ℤˣ) : ℝ) * x + t)} = Ioo 0 t := by
    ext x
    simp [sub_pos, neg_add_eq_sub]
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  rw [triangularKernel_translationElement_eq_integral, hS, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * ((t : ℂ) - x) ^ (1 - z - 1)),
    betaIntegral_scaled w (1 - z) ht, betaIntegral_eq_Gamma_mul_div w (1 - z) hw hz']
  · rw [show w + (1 - z) - 1 = w - z by ring, show w + (1 - z) = w - z + 1 by ring]
    field_simp
  · intro x hx
    rw [uIcc_of_le ht.le, mem_Icc] at hx
    simp [neg_add_eq_sub, abs_of_nonneg (sub_nonneg.mpr hx.2)]

/-- *Power kernel $`K_{--}` of $`g_+(t)`*: for $`t > 0` and
$`\operatorname{Re} w < \operatorname{Re} z < 1`,
$`K_{--}(w, z; g_+(t)) = \Gamma(1 - z) \Gamma(z - w) t^{w - z} / (2\pi i \Gamma(1 - w))`. -/
theorem triangularKernel_neg_one_neg_one_translationElement (σ ω : ℂ) {w z : ℂ} {t : ℝ}
    (ht : 0 < t) (hwz : w.re < z.re) (hz : z.re < 1) :
    triangularKernel σ ω (-1) (-1) w z (translationElement t) =
      Gamma (1 - z) * Gamma (z - w) * (t : ℂ) ^ (w - z) / (2 * π * I * Gamma (1 - w)) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) * (((-1 : ℤˣ) : ℝ) * x + t)} =
      Ioi (0 + t) := by
    ext x
    simpa using fun hx : t < x ↦ by linarith
  have hz' : 0 < (1 - z).re := by simp only [sub_re, one_re]; linarith
  -- shift the half-line `(t, ∞)` to `(0, ∞)` by `x = y + t`
  rw [triangularKernel_translationElement_eq_integral, hS, ← integral_comp_add_right_Ioi,
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun y : ℝ ↦ (y : ℂ) ^ (1 - z - 1) * ((t + y : ℝ) : ℂ) ^ (-(1 - z + (z - w)))) ?_,
    integral_cpow_mul_add_cpow hz' (by simpa using hwz) ht, neg_sub,
    show 1 - z + (z - w) = 1 - w by ring]
  · field_simp
  · intro y hy
    rw [show 1 - z - 1 = -z by ring, show -(1 - z + (z - w)) = w - 1 by ring]
    simp [abs_of_pos (mem_Ioi.mp hy), add_comm t y, mul_comm]

/-- *Power kernel $`K_{++}` of $`g_-(t)`*: for $`\operatorname{Re}(\sigma t) < 0` and
$`\operatorname{Re} z < \operatorname{Re} w`,
$`K_{++}(w, z; g_-(t)) = \Gamma(w - z) (-\sigma t)^{z - w} / (2\pi i)`. -/
theorem triangularKernel_one_one_modulationElement {σ : ℂ} (ω : ℂ) {w z : ℂ} {t : ℝ}
    (hσt : (σ * t).re < 0) (hzw : z.re < w.re) :
    triangularKernel σ ω 1 1 w z (modulationElement t) =
      Gamma (w - z) * (-σ * t) ^ (z - w) / (2 * π * I) := by
  have hS : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) *
      (Real.exp (modulationElement t).τ * ((1 : ℤˣ) * x) + (modulationElement t).a)} =
      Ioi 0 := by
    ext x
    simp
  have hwz : 0 < (w - z).re := by simp only [sub_re]; linarith
  have hσ : 0 < (-σ * t).re := by simpa [neg_mul] using hσt
  rw [triangularKernel_def, hS, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (x : ℂ) ^ (w - z - 1) * exp (-((-σ * t) * x))) ?_,
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hwz hσ, neg_sub]
  · intro x hx
    simp only [mem_Ioi] at hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    simp only [triangularCocycle_def, modulationElement_τ, modulationElement_a,
      modulationElement_b, modulationElement_d, Real.exp_zero, Units.val_one, Int.cast_one,
      one_mul, add_zero, abs_of_pos hx, ofReal_zero, mul_zero, zero_add]
    rw [show w - z - 1 = (w - 1) + -z by ring, cpow_add _ _ hx0]
    ring_nf

end TauCeti
