/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import TauCeti.LinearAlgebra.Lagrange
import scripts.DocRoles

set_option doc.verso true

/-!
# Runge's function and its interpolation error

Runge's function is $`f(x) = 1 / (1 + 25 x^2)` ({forward}`TauCeti.rungeFunction`); the usual form
$`1 / (1 + x^2)` on $`[-5, 5]` is the same function after the substitution $`x \mapsto 5 x`. In
Runge's example its interpolants at equally spaced points of $`[-1, 1]` diverge near $`\pm1`
({name (scope := "TauCeti.Analysis.Polynomial.Runge.Equispaced")}`TauCeti.pow_div_le_abs_rungeFunction_sub_interpolate_equispaced`),
while those at the Chebyshev points converge to it geometrically
({name (scope := "TauCeti.Analysis.Polynomial.Runge.Chebyshev")}`TauCeti.abs_rungeFunction_sub_interpolate_chebyshevRoot_le`).

Both behaviours are read off an exact formula for the interpolation error. For real $`t`,
$`f(t) = \operatorname{Im}((t - i / 5)^{-1}) / 5`, so the real interpolant of $`f` at real nodes is
$`1 / 5` times the imaginary part of the complex interpolant of the Cauchy kernel
$`t \mapsto (t - i / 5)^{-1}`, whose error is known exactly
({name}`Lagrange.X_sub_C_mul_interpolate_inv_sub`). With $`\omega` the node polynomial and
$`z = i / 5`, this gives $`f(x) - p(x) = \omega(x) \operatorname{Im}((\omega(z) (x - z))^{-1}) / 5`,
and since $`|x - z| \ge 1 / 5`, the bound $`|f(x) - p(x)| \le |\omega(x)| / |\omega(z)|`.

## Main declarations

* {forward}`TauCeti.rungeFunction`: Runge's function $`x \mapsto 1 / (1 + 25 x^2)`.
* {forward}`TauCeti.rungeFunction_eq_im_inv`: $`f(x) = \operatorname{Im}((x - i / 5)^{-1}) / 5`.
* {forward}`TauCeti.rungeFunction_sub_eval_interpolate`: the exact interpolation error of $`f` at
  real nodes distinct on $`s`.
* {forward}`TauCeti.abs_rungeFunction_sub_eval_interpolate_le`: the error at $`x` is at most
  $`|\omega(x)| / |\omega(i / 5)|`.

## References

* C. Runge, _Über empirische Funktionen und die Interpolation zwischen äquidistanten Ordinaten_,
  Z. Math. Phys. 46 (1901), 224–243.
* S. Bossoney and M. Troyanov, _A direct approach to Hermite interpolation_, arXiv:2607.17998,
  eqs. (4.3)–(4.4): the exact error of interpolating a Cauchy kernel.
-/

public section

noncomputable section

namespace TauCeti

open Complex Polynomial

/-- Runge's function $`x \mapsto 1 / (1 + 25 x^2)`, the function of Runge's example of polynomial
interpolation on $`[-1, 1]`. It has poles at $`\pm i / 5`. -/
def rungeFunction (x : ℝ) : ℝ :=
  1 / (1 + 25 * x ^ 2)

/-- The defining formula of {name}`rungeFunction`. -/
theorem rungeFunction_def (x : ℝ) : rungeFunction x = 1 / (1 + 25 * x ^ 2) :=
  (rfl)

/-- Runge's function is $`1 / 5` times the imaginary part of the Cauchy kernel $`(x - i / 5)^{-1}`.
-/
theorem rungeFunction_eq_im_inv (x : ℝ) : rungeFunction x = ((x - I / 5 : ℂ)⁻¹).im / 5 := by
  rw [rungeFunction_def, inv_im, normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, I_re, I_im]
  field_simp
  ring

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

/-- The interpolant of Runge's function at real nodes $`v(i)`, $`i \in s`, is $`1 / 5` times the
imaginary part of the complex interpolant of the Cauchy kernel $`t \mapsto (t - i / 5)^{-1}`. -/
theorem eval_interpolate_rungeFunction (x : ℝ) :
    (Lagrange.interpolate s v fun i ↦ rungeFunction (v i)).eval x =
      ((Lagrange.interpolate s (fun i ↦ (v i : ℂ)) fun i ↦ ((v i : ℂ) - I / 5)⁻¹).eval
        (x : ℂ)).im / 5 := by
  have hb (i : ι) : (Lagrange.basis s (fun i ↦ (v i : ℂ)) i).eval (x : ℂ) =
      (((Lagrange.basis s v i).eval x : ℝ) : ℂ) :=
    Lagrange.eval_map_basis ofRealHom s v i x
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, hb, im_sum,
    Finset.sum_div, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, rungeFunction_eq_im_inv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The interpolation error of Runge's function $`f` at real nodes $`v(i)` distinct on {lean}`s`:
with $`\omega = \operatorname{nodal}(s, v)` the node polynomial, $`p` the interpolant and
$`z = i / 5`, $`f(x) - p(x) = \omega(x) \operatorname{Im}((\omega(z) (x - z))^{-1}) / 5`, where
$`\omega(z)` is computed over $`\mathbb{C}`. -/
theorem rungeFunction_sub_eval_interpolate (hv : Set.InjOn v s) (x : ℝ) :
    rungeFunction x - (Lagrange.interpolate s v fun i ↦ rungeFunction (v i)).eval x =
      (Lagrange.nodal s v).eval x *
        (((Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5) * (x - I / 5))⁻¹).im / 5 := by
  have hvC : Set.InjOn (fun i ↦ (v i : ℂ)) s := ofReal_injective.comp_injOn hv
  have hz : ∀ i ∈ s, (v i : ℂ) ≠ I / 5 := fun i _ h ↦ by
    simpa using congrArg im h
  have hxz : (x : ℂ) - I / 5 ≠ 0 := fun h ↦ by
    simpa using congrArg im h
  have hω : (Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (x : ℂ) = (Lagrange.nodal s v).eval x :=
    Lagrange.eval_map_nodal ofRealHom s v x
  have hp := congrArg (eval (x : ℂ)) (Lagrange.X_sub_C_mul_interpolate_inv_sub hvC hz)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, hω] at hp
  have hpC : (Lagrange.interpolate s (fun i ↦ (v i : ℂ)) fun i ↦ ((v i : ℂ) - I / 5)⁻¹).eval
      (x : ℂ) = ((x : ℂ) - I / 5)⁻¹ - (Lagrange.nodal s v).eval x *
        ((Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5) * (x - I / 5))⁻¹ := by
    refine mul_left_cancel₀ hxz ?_
    rw [hp]
    generalize (x : ℂ) - I / 5 = a at hxz ⊢
    field_simp
  rw [eval_interpolate_rungeFunction, rungeFunction_eq_im_inv, hpC, sub_im, im_ofReal_mul]
  ring

/-- The interpolation error of Runge's function at real nodes $`v(i)` distinct on {lean}`s` is at
most $`|\omega(x)| / |\omega(i / 5)|`, where $`\omega = \operatorname{nodal}(s, v)` is the node
polynomial and $`\omega(i / 5)` is computed over $`\mathbb{C}`. -/
theorem abs_rungeFunction_sub_eval_interpolate_le (hv : Set.InjOn v s) (x : ℝ) :
    |rungeFunction x - (Lagrange.interpolate s v fun i ↦ rungeFunction (v i)).eval x| ≤
      |(Lagrange.nodal s v).eval x| / ‖(Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5)‖ := by
  set W := (Lagrange.nodal s fun i ↦ (v i : ℂ)).eval (I / 5)
  have hxz : (5 : ℝ)⁻¹ ≤ ‖(x : ℂ) - I / 5‖ := by
    simpa using abs_im_le_norm ((x : ℂ) - I / 5)
  rw [rungeFunction_sub_eval_interpolate hv, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  calc |(Lagrange.nodal s v).eval x| * |((W * (x - I / 5))⁻¹).im| / 5
      ≤ |(Lagrange.nodal s v).eval x| * ‖(W * (x - I / 5))⁻¹‖ / 5 := by
        gcongr
        exact abs_im_le_norm _
    _ = |(Lagrange.nodal s v).eval x| / ‖W‖ * (‖(x : ℂ) - I / 5‖⁻¹ / 5) := by
        rw [norm_inv, norm_mul, mul_inv]
        ring
    _ ≤ |(Lagrange.nodal s v).eval x| / ‖W‖ * 1 := by
        gcongr
        rw [div_le_one (by norm_num)]
        exact inv_le_of_inv_le₀ (by norm_num) hxz
    _ = |(Lagrange.nodal s v).eval x| / ‖W‖ := mul_one _

end TauCeti
