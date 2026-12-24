/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Recurrences
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import scripts.DocRoles

set_option doc.verso true

/-!
# The second-order differential equation of $`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))`

For $`\tau \in \mathbb{C}`, real $`n` and $`m = n + k` with $`k \in \mathbb{Z}`, the matrix element
$`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t)) =`
{forward_lean}`TauCeti.SU11.boostMatrixElement τ m n t` satisfies, as a function of
$`z = \operatorname{cosh}(t) > 1`, the equation

$`(z^2 - 1) w'' + 2z w' - \frac{m^2 + n^2 - 2mnz}{z^2 - 1} \cdot w = \tau(\tau + 1) w`

\[VK, §6.7.2 (5), p. 335; (9), p. 336\]. Its left side is the radial part of the Casimir operator of
$`\operatorname{SU}(1,1)` on functions of weights $`m`, $`n` under the left and right rotations, and
$`\tau(\tau + 1)` is the eigenvalue of the Casimir operator on the principal series of degree
$`\tau`. At $`m = n = 0` it is Legendre's equation $`(1 - z^2) w'' - 2z w' + \tau(\tau + 1) w = 0`
of degree $`\tau`, so $`\mathfrak{P}^{\tau}_{00}(z)` is a solution of Legendre's equation on
$`(1, \infty)`. The equation in $`z` is what the Mehler–Fock transform uses to control the decay of
transforms of the $`\mathfrak{P}^{\tau}_{mn}`.

## Main results

* {forward}`TauCeti.SU11.boostMatrixElement_ode`: the equation in the rapidity $`t`,
  $`\operatorname{sinh}^2(t) \cdot \mathfrak{P}'' + \operatorname{sinh}(t) \operatorname{cosh}(t) \cdot \mathfrak{P}' - (m^2 + n^2 - 2mn \operatorname{cosh}(t)) \mathfrak{P} = \tau(\tau + 1) \operatorname{sinh}^2(t) \cdot \mathfrak{P}`,
  for every real $`t`.
* {forward}`TauCeti.SU11.boostMatrixElement_arcosh_ode`: the equation in
  $`z = \operatorname{cosh}(t)`, for $`z > 1`.
* {forward}`TauCeti.SU11.boostMatrixElement_zero_zero_arcosh_ode`: Legendre's equation for
  $`\mathfrak{P}^{\tau}_{00}(z)`, for $`z > 1`.

## Implementation notes

The derivative of $`\mathfrak{P}^{\tau}_{mn}` lowers and raises the second index
({name}`TauCeti.SU11.hasDerivAt_boostMatrixElement_right`), so the second derivative is a
combination of $`\mathfrak{P}^{\tau}_{m,n+j}` for $`j = -2, 0, 2`. The three-term recurrence in the
second index ({name}`TauCeti.SU11.boostMatrixElement_recurrence_right`), at $`n - 1`, $`n` and
$`n + 1`, eliminates $`\mathfrak{P}^{\tau}_{m,n\pm2}` and $`\mathfrak{P}^{\tau}_{m,n\pm1}` in favour
of $`\mathfrak{P}^{\tau}_{mn}` and its derivative. Cleared of the denominator
$`\operatorname{sinh}(t)`, the recurrence holds also at $`t = 0`, where
$`\mathfrak{P}^{\tau}_{n+k,n}(1) = \delta_{k_0}`, so the equation in $`t` holds for every real $`t`.
The equation in $`z` is the change of variable
$`\frac{d}{dz} = (\operatorname{sinh}(t))^{-1} \frac{d}{dt}` through {name}`Real.arcosh`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.7.2.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti.SU11

/-- The three-term recurrence in the second index, cleared of {lean}`sinh t`, which also holds at
$`t = 0`. -/
private theorem sinh_mul_boostMatrixElement_recurrence (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    (Real.sinh t : ℂ) * ((τ + n) * boostMatrixElement τ (n + k) (n - 1) t -
        (τ - n) * boostMatrixElement τ (n + k) (n + 1) t) =
      2 * ((n * Real.cosh t - (n + k) : ℝ) : ℂ) * boostMatrixElement τ (n + k) n t := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [boostMatrixElement_zero]
    split_ifs with hk <;> simp [hk]
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ht)
  rw [← boostMatrixElement_recurrence_right τ n k t ht]
  push_cast at hs ⊢
  field_simp

/-- The cleared recurrence at a second index $`n + j`, $`j \in \mathbb{Z}`, with first index
$`n + k`. -/
private theorem sinh_mul_boostMatrixElement_recurrence_shift (τ : ℂ) (n : ℝ) (j k : ℤ) (t : ℝ) :
    (Real.sinh t : ℂ) * ((τ + (n + j : ℝ)) * boostMatrixElement τ (n + k) (n + j - 1) t -
        (τ - (n + j : ℝ)) * boostMatrixElement τ (n + k) (n + j + 1) t) =
      2 * (((n + j) * Real.cosh t - (n + k) : ℝ) : ℂ) * boostMatrixElement τ (n + k) (n + j) t := by
  have h := sinh_mul_boostMatrixElement_recurrence τ (n + j) (k - j) t
  rwa [show n + (j : ℝ) + ((k - j : ℤ) : ℝ) = n + k by push_cast; ring] at h

/-- The derivative through the second index at a second index $`n + j`, $`j \in \mathbb{Z}`, with
first index $`n + k`. -/
private theorem hasDerivAt_boostMatrixElement_shift (τ : ℂ) (n : ℝ) (j k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => boostMatrixElement τ (n + k) (n + j) s)
      ((τ + (n + j : ℝ)) / 2 * boostMatrixElement τ (n + k) (n + j - 1) t +
        (τ - (n + j : ℝ)) / 2 * boostMatrixElement τ (n + k) (n + j + 1) t) t := by
  have h := hasDerivAt_boostMatrixElement_right τ (n + j) (k - j) t
  rwa [show n + (j : ℝ) + ((k - j : ℤ) : ℝ) = n + k by push_cast; ring] at h

/-- The derivative of $`t \mapsto \mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))` as a function:
it lowers and raises the second index. -/
private theorem deriv_boostMatrixElement (τ : ℂ) (n : ℝ) (k : ℤ) :
    deriv (fun s => boostMatrixElement τ (n + k) n s) = fun s =>
      (τ + n) / 2 * boostMatrixElement τ (n + k) (n - 1) s +
        (τ - n) / 2 * boostMatrixElement τ (n + k) (n + 1) s :=
  funext fun s => (hasDerivAt_boostMatrixElement_right τ n k s).deriv

/-- The second derivative of $`t \mapsto \mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))`, a
combination of $`\mathfrak{P}^{\tau}_{m,n-2}`, $`\mathfrak{P}^{\tau}_{mn}` and
$`\mathfrak{P}^{\tau}_{m,n+2}`. -/
private theorem hasDerivAt_deriv_boostMatrixElement (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (deriv fun s => boostMatrixElement τ (n + k) n s)
      ((τ + n) / 2 * ((τ + (n - 1)) / 2 * boostMatrixElement τ (n + k) (n - 1 - 1) t +
          (τ - (n - 1)) / 2 * boostMatrixElement τ (n + k) n t) +
        (τ - n) / 2 * ((τ + (n + 1)) / 2 * boostMatrixElement τ (n + k) n t +
          (τ - (n + 1)) / 2 * boostMatrixElement τ (n + k) (n + 1 + 1) t)) t := by
  have hl := hasDerivAt_boostMatrixElement_shift τ n (-1) k t
  have hr := hasDerivAt_boostMatrixElement_shift τ n 1 k t
  simp only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, sub_add_cancel, add_sub_cancel_right,
    ofReal_sub, ofReal_add, ofReal_one] at hl hr
  rw [deriv_boostMatrixElement]
  exact (hl.const_mul _).add (hr.const_mul _)

/-- *The differential equation in the rapidity* \[VK, §6.7.2 (5), p. 335\]. For real {lean}`n`,
$`m = n + k` with $`k \in \mathbb{Z}`, and every real {lean}`t`,
$`\operatorname{sinh}^2(t) \cdot \mathfrak{P}'' + \operatorname{sinh}(t) \operatorname{cosh}(t) \cdot \mathfrak{P}' - (m^2 + n^2 - 2mn \operatorname{cosh}(t)) \mathfrak{P} = \tau(\tau + 1) \operatorname{sinh}^2(t) \cdot \mathfrak{P}`,
where $`\mathfrak{P} = \mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))` and the derivatives are in
{lean}`t`. For $`t \ne 0` it is
$`\mathfrak{P}'' + \operatorname{coth}(t) \cdot \mathfrak{P}' - \frac{m^2 + n^2 - 2mn \operatorname{cosh}(t)}{\operatorname{sinh}^2(t)} \cdot \mathfrak{P} = \tau(\tau + 1) \mathfrak{P}`.
-/
theorem boostMatrixElement_ode (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    (Real.sinh t : ℂ) ^ 2 * deriv^[2] (fun s => boostMatrixElement τ (n + k) n s) t +
        (Real.sinh t * Real.cosh t : ℝ) * deriv (fun s => boostMatrixElement τ (n + k) n s) t -
        (((n + k) ^ 2 + n ^ 2 - 2 * (n + k) * n * Real.cosh t : ℝ) : ℂ) *
          boostMatrixElement τ (n + k) n t =
      τ * (τ + 1) * (Real.sinh t : ℂ) ^ 2 * boostMatrixElement τ (n + k) n t := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_boostMatrixElement τ n k t).deriv,
    (hasDerivAt_boostMatrixElement_right τ n k t).deriv]
  have h0 := sinh_mul_boostMatrixElement_recurrence τ n k t
  have hl := sinh_mul_boostMatrixElement_recurrence_shift τ n (-1) k t
  have hr := sinh_mul_boostMatrixElement_recurrence_shift τ n 1 k t
  simp only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, sub_add_cancel,
    add_sub_cancel_right] at hl hr
  have hunit := congrArg ((↑) : ℝ → ℂ) (Real.cosh_sq_sub_sinh_sq t)
  push_cast at h0 hl hr hunit ⊢
  linear_combination (sinh (t : ℂ) * (τ + n) / 4) * hl -
    (sinh (t : ℂ) * (τ - n) / 4) * hr + ((n * cosh (t : ℂ) - (n + k)) / 2) * h0 +
    (n : ℂ) ^ 2 * boostMatrixElement τ (n + k) n t * hunit

/-- The derivative of $`z \mapsto \mathfrak{P}^{\tau}_{mn}(z)` at $`z = \operatorname{cosh}(t) > 1`
is {forward_lean}`(sinh t)⁻¹` times the derivative in $`t`. -/
private theorem hasDerivAt_boostMatrixElement_arcosh (τ : ℂ) (n : ℝ) (k : ℤ) {x : ℝ}
    (hx : 1 < x) :
    HasDerivAt (fun y => boostMatrixElement τ (n + k) n (Real.arcosh y))
      (((Real.sinh (Real.arcosh x))⁻¹ : ℝ) *
        deriv (fun s => boostMatrixElement τ (n + k) n s) (Real.arcosh x)) x := by
  have hf := (hasDerivAt_boostMatrixElement_right τ n k (Real.arcosh x)).differentiableAt
  have h := hf.hasDerivAt.scomp x (Real.hasDerivAt_arcosh hx)
  rwa [← Real.sinh_arcosh hx.le, real_smul] at h

/-- The second derivative of $`z \mapsto \mathfrak{P}^{\tau}_{mn}(z)` at
$`z = \operatorname{cosh}(t) > 1`, in terms of the first two derivatives in $`t`. -/
private theorem hasDerivAt_deriv_boostMatrixElement_arcosh (τ : ℂ) (n : ℝ) (k : ℤ) {z : ℝ}
    (hz : 1 < z) :
    HasDerivAt (deriv fun y => boostMatrixElement τ (n + k) n (Real.arcosh y))
      (((Real.sinh (Real.arcosh z))⁻¹ : ℝ) *
        (((Real.sinh (Real.arcosh z))⁻¹ : ℝ) *
            deriv^[2] (fun s => boostMatrixElement τ (n + k) n s) (Real.arcosh z) -
          ((Real.cosh (Real.arcosh z) / Real.sinh (Real.arcosh z) ^ 2 : ℝ) : ℂ) *
            deriv (fun s => boostMatrixElement τ (n + k) n s) (Real.arcosh z))) z := by
  have hs : Real.sinh (Real.arcosh z) ≠ 0 := (Real.arcosh_pos hz).ne' ∘ Real.sinh_eq_zero.mp
  -- In the variable `t`, the first derivative in `z` is `t ↦ (sinh t)⁻¹ f'(t)`.
  have hq : HasDerivAt
      (fun t => (((Real.sinh t)⁻¹ : ℝ) : ℂ) * deriv (fun s => boostMatrixElement τ (n + k) n s) t)
      ((((Real.sinh (Real.arcosh z))⁻¹ : ℝ) : ℂ) *
          deriv^[2] (fun s => boostMatrixElement τ (n + k) n s) (Real.arcosh z) -
        ((Real.cosh (Real.arcosh z) / Real.sinh (Real.arcosh z) ^ 2 : ℝ) : ℂ) *
          deriv (fun s => boostMatrixElement τ (n + k) n s) (Real.arcosh z)) (Real.arcosh z) := by
    have hinv := ((Real.hasDerivAt_sinh _).inv hs).ofReal_comp
    have hd := (hasDerivAt_deriv_boostMatrixElement τ n k (Real.arcosh z)).differentiableAt
    convert hinv.mul hd.hasDerivAt using 1
    rw [Function.iterate_succ_apply', Function.iterate_one, Pi.inv_apply]
    push_cast
    ring
  have h := hq.scomp z (Real.hasDerivAt_arcosh hz)
  rw [← Real.sinh_arcosh hz.le, real_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hz] with x hx
  exact (hasDerivAt_boostMatrixElement_arcosh τ n k hx).deriv

/-- *The differential equation in {forward_lean}`z = cosh t`* \[VK, §6.7.2 (5), p. 335\]. For real
{lean}`n`, $`m = n + k` with $`k \in \mathbb{Z}`, and $`z > 1`, the function
$`w(z) = \mathfrak{P}^{\tau}_{mn}(z)`, the matrix element at the rapidity
$`\operatorname{arcosh}(z)`, satisfies
$`(z^2 - 1) w'' + 2z w' - \frac{m^2 + n^2 - 2mnz}{z^2 - 1} \cdot w = \tau(\tau + 1) w`. -/
theorem boostMatrixElement_arcosh_ode (τ : ℂ) (n : ℝ) (k : ℤ) {z : ℝ} (hz : 1 < z) :
    ((z ^ 2 - 1 : ℝ) : ℂ) *
          deriv^[2] (fun x => boostMatrixElement τ (n + k) n (Real.arcosh x)) z +
        ((2 * z : ℝ) : ℂ) * deriv (fun x => boostMatrixElement τ (n + k) n (Real.arcosh x)) z -
        ((((n + k) ^ 2 + n ^ 2 - 2 * (n + k) * n * z) / (z ^ 2 - 1) : ℝ) : ℂ) *
          boostMatrixElement τ (n + k) n (Real.arcosh z) =
      τ * (τ + 1) * boostMatrixElement τ (n + k) n (Real.arcosh z) := by
  have h := boostMatrixElement_ode τ n k (Real.arcosh z)
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_boostMatrixElement_arcosh τ n k hz).deriv,
    (hasDerivAt_boostMatrixElement_arcosh τ n k hz).deriv]
  have hs : Real.sinh (Real.arcosh z) ≠ 0 := (Real.arcosh_pos hz).ne' ∘ Real.sinh_eq_zero.mp
  -- With `t = arcosh z`: `cosh t = z` and `sinh² t = z² - 1`.
  have hc := Real.cosh_arcosh hz.le
  have hs2 : z ^ 2 - 1 = Real.sinh (Real.arcosh z) ^ 2 := by
    rw [← hc, ← Real.cosh_sq_sub_sinh_sq (Real.arcosh z), hc]
    ring
  have hsC : sinh (Real.arcosh z : ℂ) ≠ 0 := by rw [← ofReal_sinh]; exact ofReal_ne_zero.mpr hs
  rw [hc] at h
  rw [hs2, hc]
  push_cast at h ⊢
  field_simp
  linear_combination h

/-- *Legendre's equation.* For $`z > 1`, $`w(z) = \mathfrak{P}^{\tau}_{00}(z)`, the matrix element
at the rapidity $`\operatorname{arcosh}(z)`, satisfies
$`(1 - z^2) w'' - 2z w' + \tau(\tau + 1) w = 0`. -/
theorem boostMatrixElement_zero_zero_arcosh_ode (τ : ℂ) {z : ℝ} (hz : 1 < z) :
    (1 - (z : ℂ) ^ 2) * deriv^[2] (fun x => boostMatrixElement τ 0 0 (Real.arcosh x)) z -
        2 * z * deriv (fun x => boostMatrixElement τ 0 0 (Real.arcosh x)) z +
      τ * (τ + 1) * boostMatrixElement τ 0 0 (Real.arcosh z) = 0 := by
  have h := boostMatrixElement_arcosh_ode τ 0 0 hz
  simp only [Int.cast_zero, add_zero, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero,
    zero_div, ofReal_zero, zero_mul] at h
  push_cast at h
  linear_combination -h

end TauCeti.SU11
