/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation of Tricomi's function across the sheets of the logarithm

Tricomi's function on the logarithmic plane, {name}`Complex.kummerULog`, with
$`\operatorname{kummerULog}(a, b, w) = U(a, b, e^w)`, is entire in $`w`; the principal branch
{name}`Complex.kummerU` is its restriction to $`-\pi < \operatorname{Im} w \le \pi`. Moving $`w` by
$`2\pi i m` gives the analytic continuation of $`U` to the other sheets (DLMF 13.2.12): for
$`b \notin \mathbb{Z}`, every integer $`m` and every complex $`w`,

$`U(a, b, e^{w + 2\pi i m}) = \frac{2\pi i e^{-\pi i b m} \sin(\pi b m)}{\Gamma(1 + a - b) \sin(\pi b)} \mathbf{M}(a, b, e^w) + e^{-2\pi i b m} U(a, b, e^w)`,

and at an integer $`b = n` the coefficient of $`\mathbf{M}` becomes its limit
$`2\pi i m (-1)^n / \Gamma(1 + a - n)`, while $`e^{-2\pi i n m} = 1`.

Both rest on the behaviour of the bracket $`F` of {name}`Complex.kummerUBracket` under
$`w \mapsto w + 2\pi i m`: $`\mathbf{M}(a, b, e^w)` is $`2\pi i`-periodic in $`w` and
$`e^{(1 - b) w}` gains the factor $`e^{-2\pi i b m}`, so
$`F(a, b, w + 2\pi i m) = e^{-2\pi i b m} F(a, b, w) + (1 - e^{-2\pi i b m}) \mathbf{M}(a, b, e^w) / \Gamma(a - b + 1)`
for all parameters. At integer $`b` the derivative prescription of {name}`Complex.kummerULog` then
gives the integer case, since $`F(a, n, w) = 0`.

## Main results

* {forward}`Complex.kummerULog_add_two_pi_mul_I` — DLMF 13.2.12 for $`b \notin \mathbb{Z}`.
* {forward}`Complex.kummerULog_intCast_add_two_pi_mul_I` — DLMF 13.2.12 at integer $`b`.

## References

* NIST Digital Library of Mathematical Functions, 13.2.12, {url}`https://dlmf.nist.gov/13.2.E12`.

The noninteger case follows the source's analytic-continuation theorem for $`U` and its auxiliary
lemma on $`1 - e^{-2\pi i x}` in the file
DLMF/Confluent/BasicProperties/IntegerParametersAndLimits.lean of B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), adapted to the bracket form of
{name}`Complex.kummerULog`.
-/

public section

noncomputable section

open scoped Real

namespace Complex

/-- *Tricomi's bracket on the other sheets*: for all complex {lean}`a`, {lean}`b`, {lean}`w` and
every integer {lean}`m`,
$`F(a, b, w + 2\pi i m) = e^{-2\pi i b m} F(a, b, w) + (1 - e^{-2\pi i b m}) \mathbf{M}(a, b, e^w) / \Gamma(a - b + 1)`.
-/
private theorem kummerUBracket_add_two_pi_mul_I (a b w : ℂ) (m : ℤ) :
    kummerUBracket a b (w + 2 * π * I * m) =
      exp (-(2 * π * I * b * m)) * kummerUBracket a b w +
        (1 - exp (-(2 * π * I * b * m))) *
          (regularizedHGFun {a} {b} (exp w) / Gamma (a - b + 1)) := by
  have h₁ : exp (w + 2 * π * I * m) = exp w := by
    -- put the shift in the form `m * (2πi)` of `exp_int_mul_two_pi_mul_I`
    rw [show w + 2 * π * I * m = w + m * (2 * π * I) by ring, exp_add, exp_int_mul_two_pi_mul_I,
      mul_one]
  have h₂ : exp ((1 - b) * (w + 2 * π * I * m)) =
      exp (-(2 * π * I * b * m)) * exp ((1 - b) * w) := by
    -- split off the period `m * (2πi)` so that `exp_add` and `exp_int_mul_two_pi_mul_I` apply
    rw [show (1 - b) * (w + 2 * π * I * m) =
        -(2 * π * I * b * m) + (1 - b) * w + m * (2 * π * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]
  rw [kummerUBracket_def, kummerUBracket_def, h₁, h₂]
  ring

/-- *DLMF 13.2.12* for $`b \notin \mathbb{Z}`: for every complex {lean}`a` and {lean}`w` and every
integer {lean}`m`,
$`U(a, b, e^{w + 2\pi i m}) = \frac{2\pi i e^{-\pi i b m} \sin(\pi b m)}{\Gamma(1 + a - b) \sin(\pi b)} \mathbf{M}(a, b, e^w) + e^{-2\pi i b m} U(a, b, e^w)`,
with $`1 / \Gamma` read as $`0` at the poles of $`\Gamma`. -/
theorem kummerULog_add_two_pi_mul_I (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (w : ℂ) (m : ℤ) :
    kummerULog a b (w + 2 * π * I * m) =
      2 * π * I * exp (-(π * I * b * m)) * sin (π * b * m) /
          (Gamma (1 + a - b) * sin (π * b)) * regularizedHGFun {a} {b} (exp w) +
        exp (-(2 * π * I * b * m)) * kummerULog a b w := by
  have hs : sin (π * b) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hb n hn.symm)
  have he : 1 - exp (-(2 * π * I * b * m)) =
      2 * I * exp (-(π * I * b * m)) * sin (π * b * m) := by
    -- write both exponents as multiples `2iθ` and `iθ` of `θ = -πbm`, the form of
    -- `one_sub_exp_two_mul_I_mul`
    rw [show -(2 * π * I * b * m) = 2 * I * -(π * b * m) by ring,
      show -(π * I * b * m) = I * -(π * b * m) by ring, one_sub_exp_two_mul_I_mul, sin_neg]
    ring
  -- `kummerUBracket` writes `Γ(a - b + 1)`; the statement writes `Γ(1 + a - b)`
  rw [kummerULog_eq_div_sin _ hb, kummerULog_eq_div_sin _ hb, kummerUBracket_add_two_pi_mul_I,
    he, show a - b + 1 = 1 + a - b by ring]
  field_simp
  ring

/-- *DLMF 13.2.12* at integer $`b = n`: for every complex {lean}`a` and {lean}`w` and every integer
{lean}`m`,
$`U(a, n, e^{w + 2\pi i m}) = 2\pi i m (-1)^n \Gamma(1 + a - n)^{-1} \mathbf{M}(a, n, e^w) + U(a, n, e^w)`.
The coefficient of $`\mathbf{M}` is the limit of the noninteger coefficient as $`b \to n`. -/
theorem kummerULog_intCast_add_two_pi_mul_I (a : ℂ) (n : ℤ) (w : ℂ) (m : ℤ) :
    kummerULog a n (w + 2 * π * I * m) =
      2 * π * I * m * (-1) ^ n * (Gamma (1 + a - n))⁻¹ * regularizedHGFun {a} {(n : ℂ)} (exp w) +
        kummerULog a n w := by
  have hEn : exp (-(2 * π * I * n * m)) = 1 := by
    -- the exponent is the integer multiple `-(nm)` of `2πi`
    rw [show -(2 * π * I * n * m) = (-(n * m) : ℤ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
  have hE : HasDerivAt (fun b : ℂ => exp (-(2 * π * I * b * m))) (-(2 * π * I * m)) n := by
    have h := (((hasDerivAt_id (n : ℂ)).const_mul (-(2 * π * I * m))).cexp)
    simp only [id, mul_one] at h
    convert h using 2 with b
    · ring_nf
    · -- Normalize the derivative's exponent to reuse the integer-period value.
      rw [show -(2 * π * I * m) * n = -(2 * π * I * n * m) by ring, hEn, one_mul]
  have hF : DifferentiableAt ℂ (fun b => kummerUBracket a b w) n := by fun_prop
  have hG : DifferentiableAt ℂ
      (fun b => regularizedHGFun {a} {b} (exp w) / Gamma (a - b + 1)) n := by
    simp only [div_eq_mul_inv]
    exact (DifferentiableAt.regularizedHGFun_singleton (by fun_prop) (by fun_prop)
      (by fun_prop)).mul (differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ
        fun b : ℂ => a - b + 1) _)
  have hsum : HasDerivAt (fun b : ℂ => exp (-(2 * π * I * b * m)) * kummerUBracket a b w +
      (1 - exp (-(2 * π * I * b * m))) *
        (regularizedHGFun {a} {b} (exp w) / Gamma (a - b + 1))) _ n :=
    (hE.mul hF.hasDerivAt).add ((hE.const_sub 1).mul hG.hasDerivAt)
  -- `kummerUBracket` writes `Γ(a - n + 1)`; the statement writes `Γ(1 + a - n)`
  rw [kummerULog_intCast, kummerULog_intCast,
    funext fun b => kummerUBracket_add_two_pi_mul_I a b w m, hsum.deriv, hEn,
    kummerUBracket_intCast, show a - n + 1 = 1 + a - n by ring]
  ring

end Complex
