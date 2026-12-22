/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Identities
import scripts.DocRoles

set_option doc.verso true

/-!
# Taylor's estimate for the linearisation of a polynomial

By the binomial expansion $`f(x + h) = f(x) + f'(x) h + c h^2`, the derivative $`f'(t)` at a point
$`t` linearises $`f` near $`t` up to an error controlled by divisibility: if $`d \mid x - t`,
$`d \mid e` and $`e \mid x' - x`, then $`f(x') - f(x) - f'(t) (x' - x)` is divisible by
$`d \cdot e`. With $`d = \pi^{k + 1}` and $`e = \pi^n`, $`n \ge k + 1`, this is the estimate behind
Hensel's lemma with a derivative dividing $`\pi^k`.

## Main results

* {forward}`Polynomial.mul_dvd_eval_sub_eval_sub_mul`: Taylor's estimate
  $`d \cdot e \mid f(x') - f(x) - f'(t) (x' - x)`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- *Taylor's estimate.* If $`d \mid x - t`, $`d \mid e` and $`e \mid x' - x`, then the derivative
at {lean}`t` linearises the polynomial {lean}`f` from {lean}`x` to {lean}`x'` up to an error
divisible by $`d \cdot e`. -/
theorem mul_dvd_eval_sub_eval_sub_mul (f : R[X]) {d e t x x' : R} (hx : d ∣ x - t) (hde : d ∣ e)
    (hxx' : e ∣ x' - x) :
    d * e ∣ f.eval x' - f.eval x - f.derivative.eval t * (x' - x) := by
  obtain ⟨c, hc⟩ := f.binom_expansion x (x' - x)
  rw [add_sub_cancel] at hc
  have h : f.eval x' - f.eval x - f.derivative.eval t * (x' - x) =
      (f.derivative.eval x - f.derivative.eval t) * (x' - x) + c * ((x' - x) * (x' - x)) := by
    rw [hc]
    ring
  rw [h]
  exact dvd_add (mul_dvd_mul (hx.trans (sub_dvd_eval_sub _ _ _)) hxx')
    (dvd_mul_of_dvd_right (mul_dvd_mul (hde.trans hxx') hxx') c)

end Polynomial
