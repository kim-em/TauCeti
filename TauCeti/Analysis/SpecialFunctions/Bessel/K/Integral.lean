/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.ShiftedProduct
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral $`\int_0^\infty s^{p-1} e^{-s - x/s} \, ds` as a series

For $`x > 0` and real $`p` the integral

$`\int_0^\infty s^{p - 1} e^{-s - x/s} \, ds = 2 x^{p/2} K_p(2 \sqrt{x})`

is the Macdonald function in the reduced form of DLMF 10.32.10. This file proves that for
$`0 < p < 1` it is the combination of reduced Bessel series

$`\int_0^\infty s^{p - 1} e^{-s - x/s} \, ds = \frac{\pi}{\sin p\pi} \left(\mathbf{F}(1 - p, x) - x^p \mathbf{F}(1 + p, x)\right)`,

where $`\mathbf{F}(b, x) = \sum_n \frac{x^n}{n! \, \Gamma(b + n)}` is Mathlib's regularized
$`{}_0F_1`, {forward_lean}`Complex.regularizedHGFun 0 {b}`. In Bessel notation this is
$`K_p = \frac{\pi (I_{-p} - I_p)}{2 \sin p\pi}` (DLMF 10.27.4) at the argument $`2 \sqrt{x}`, with
$`I_{\pm p}(2 \sqrt{x}) = x^{\pm p/2} \mathbf{F}(1 \pm p, x)`. Integrals of this shape arise from
$`\int_0^\infty e^{-\zeta \cosh u} \cosh(pu) \, du` by the substitution $`s = (\zeta/2) e^u`, with
$`x = \zeta^2/4`; this is how integral representations of the form
$`z^{1/2} \int_0^\infty e^{-\zeta \cosh u} \cosh(pu) \, du`, such as that of the generalized Airy
functions with $`p = 1/(n + 2)`, reduce to series in $`\mathbf{F}`.

The proof combines the Mellin–Barnes inversion formula {name}`Complex.mellinInv_Gamma_mul_Gamma_add`
({module}`TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral`) at $`\sigma = 1` with the general
complex-parameter residue evaluation
{name}`Complex.mellinInv_Gamma_mul_Gamma_add_eq_regularizedHGFun`
({module}`TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.ShiftedProduct`).

## Main results

* {forward}`Complex.integral_cpow_mul_exp_neg_add_div_Ioi`: the series evaluation above for
  $`0 < p < 1`.

## References

* G. N. Watson, _A Treatise on the Theory of Bessel Functions_, 2nd ed., Cambridge University
  Press, 1944, §3.7 (6) and §6.22 (15).
* _NIST Digital Library of Mathematical Functions_, 10.27.4, 10.32.10 and 10.43.19,
  {url}`https://dlmf.nist.gov/10`.
-/

public section

noncomputable section

open Set
open scoped Real

namespace Complex

/-- *The integral $`\int_0^\infty s^{p - 1} e^{-s - x/s} \, ds` as a combination of $`{}_0F_1`
series.* For $`0 < p < 1` and $`x > 0`,
$`\int_0^\infty s^{p - 1} e^{-s - x/s} \, ds = \frac{\pi}{\sin p\pi} \left(\mathbf{F}(1 - p, x) - x^p \mathbf{F}(1 + p, x)\right)`,
where $`\mathbf{F}(b, x) = \sum_n \frac{x^n}{n! \, \Gamma(b + n)}` is the regularized $`{}_0F_1`. In
Bessel notation both sides are $`2 x^{p/2} K_p(2 \sqrt{x})`, the right side being
$`\frac{\pi}{\sin p\pi} x^{p/2} \left(I_{-p}(2 \sqrt{x}) - I_p(2 \sqrt{x})\right)`. -/
theorem integral_cpow_mul_exp_neg_add_div_Ioi {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ((p : ℂ) - 1) * Real.exp (-(s + x / s)) =
      ((π / Real.sin (π * p) : ℝ) : ℂ) * (regularizedHGFun 0 {1 - (p : ℂ)} x -
        (x : ℂ) ^ (p : ℂ) * regularizedHGFun 0 {1 + (p : ℂ)} x) := by
  have hp : ∀ m : ℤ, (p : ℂ) ≠ m := fun m h ↦
    TauCeti.ne_intCast_of_mem_Ioo_zero_one ⟨hp0, hp1⟩ m (by simpa using congrArg re h)
  have h := (mellinInv_Gamma_mul_Gamma_add (a := (p : ℂ)) one_pos
    (by rw [ofReal_re]; linarith) hx).symm.trans
    (mellinInv_Gamma_mul_Gamma_add_eq_regularizedHGFun hp one_pos
      (by rw [ofReal_re]; linarith) hx)
  refine h.trans ?_
  rw [← ofReal_mul, ← ofReal_sin, ← ofReal_div]

end Complex

end
