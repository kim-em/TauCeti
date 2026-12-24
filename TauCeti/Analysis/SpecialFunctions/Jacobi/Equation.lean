/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi equation

The Jacobi operator $`L u = u'' + ((2\alpha + 1) \coth t + (2\beta + 1) \tanh t) u'` is the radial
part of the Laplace–Beltrami operator of a rank-one symmetric space, and the Jacobi function
$`\varphi_\lambda^{(\alpha,\beta)}` is its eigenfunction:
$`L \varphi_\lambda = -(\lambda^2 + \rho^2) \varphi_\lambda` away from the origin, where
$`\rho = \alpha + \beta + 1`.

The substitution $`z = -\sinh^2 t` turns $`L` into $`-4` times Gauss’s hypergeometric operator
$`z (1 - z) d^2/dz^2 + (c - (a + b + 1) z) d/dz` with $`a = (\rho + i\lambda)/2`,
$`b = (\rho - i\lambda)/2`, $`c = \alpha + 1`, and $`ab = (\lambda^2 + \rho^2)/4`. The Jacobi
function is $`\Gamma(\alpha + 1)` times the continuation of $`\mathbf{F}(a, b; c; \cdot)` given by
Pfaff’s transformation on the half-plane {forward_lean (ns := Complex)}`re z < 1/2`, which contains
every $`-\sinh^2 t`; that continuation solves Gauss’s equation there
({name}`Complex.one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_ode`).

## Main definitions

* {forward_lean}`Complex.jacobiOperator α β u t`: the Jacobi operator applied to
  $`u : \mathbb{R} \to \mathbb{C}` at $`t`.

## Main results

* {forward}`Complex.jacobiOperator_jacobiFunction`: the Jacobi equation
  $`L \varphi_\lambda = -(\lambda^2 + \rho^2) \varphi_\lambda` at every $`t \ne 0`, for all complex
  $`\alpha`, $`\beta`, $`\lambda`.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, 15.9.11 and 15.10.1.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1, (8.3).
* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 2,
  §11.4.1, (3).
-/

public section

namespace Complex

/-- The Jacobi operator $`L u = u'' + ((2\alpha + 1) \coth t + (2\beta + 1) \tanh t) u'` applied to
$`u : \mathbb{R} \to \mathbb{C}` at {lean}`t`. At $`t = 0` the value uses Mathlib’s
{lean}`Real.coth 0 = 0`. -/
noncomputable def jacobiOperator (α β : ℂ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (deriv u) t + ((2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t) * deriv u t

/-- The Jacobi operator in terms of the first two derivatives of {lean}`u`. -/
theorem jacobiOperator_def (α β : ℂ) (u : ℝ → ℂ) (t : ℝ) :
    jacobiOperator α β u t =
      deriv (deriv u) t + ((2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t) * deriv u t :=
  (rfl)

/-- The Jacobi operator at real parameters, with its first-order coefficient as a real function. -/
theorem jacobiOperator_ofReal (α β : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    jacobiOperator α β u t = deriv (deriv u) t +
      (((2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t : ℝ) : ℂ) * deriv u t := by
  rw [jacobiOperator_def]
  push_cast
  ring

/-- The Jacobi operator applied to any function is measurable. -/
@[fun_prop]
theorem measurable_jacobiOperator (α β : ℂ) (u : ℝ → ℂ) : Measurable (jacobiOperator α β u) := by
  simp only [funext (jacobiOperator_def α β u), funext Real.coth_eq_cosh_div_sinh]
  exact (measurable_deriv _).add (by fun_prop)

/-- The Jacobi operator annihilates constants. -/
@[simp]
theorem jacobiOperator_const (α β k : ℂ) (t : ℝ) :
    jacobiOperator α β (fun _ => k) t = 0 := by
  simp [jacobiOperator_def]

/-- The derivative of $`s \mapsto -\sinh^2 s`, the variable of the Gauss function in
$`\varphi_\lambda`. -/
private theorem hasDerivAt_neg_ofReal_sinh_sq (s : ℝ) :
    HasDerivAt (fun s : ℝ => -(Real.sinh s : ℂ) ^ 2) (-(2 * Real.sinh s * Real.cosh s : ℂ)) s :=
  ((Real.hasDerivAt_sinh s).ofReal_comp.pow 2).neg.congr_deriv (by push_cast; ring)

/-- The derivative of $`s \mapsto -2 \sinh s \cosh s`, the second derivative of
$`s \mapsto -\sinh^2 s`. -/
private theorem hasDerivAt_neg_two_mul_ofReal_sinh_mul_ofReal_cosh (s : ℝ) :
    HasDerivAt (fun s : ℝ => -(2 * Real.sinh s * Real.cosh s : ℂ))
      (-(2 * ((Real.cosh s : ℂ) ^ 2 + (Real.sinh s : ℂ) ^ 2))) s :=
  (((Real.hasDerivAt_sinh s).ofReal_comp.const_mul 2).mul
    (Real.hasDerivAt_cosh s).ofReal_comp).neg.congr_deriv (by ring)

/-- *The Jacobi equation*: $`L \varphi_\lambda = -(\lambda^2 + \rho^2) \varphi_\lambda` with
$`\rho = \alpha + \beta + 1`, at every $`t \ne 0` and for all complex {lean}`α`, {lean}`β`,
$`\lambda`. At the poles $`\alpha + 1 \in \{0, -1, -2, \dots\}` of $`\Gamma` both sides are $`0`. -/
theorem jacobiOperator_jacobiFunction (α β lam : ℂ) {t : ℝ} (ht : t ≠ 0) :
    jacobiOperator α β (jacobiFunction α β lam) t =
      -(lam ^ 2 + (α + β + 1) ^ 2) * jacobiFunction α β lam t := by
  -- `φ_λ(s) = Γ(α + 1) U(g s)`, with `U` Pfaff's continuation and `g s = -sinh² s`.
  set a := (α + β + 1 + I * lam) / 2
  set b := (α + β + 1 - I * lam) / 2
  set U := fun z : ℂ => (1 - z) ^ (-a) * regularizedGaussHGFun a (α + 1 - b) (α + 1) (z / (z - 1))
  have hU := analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one a (α + 1 - b) (α + 1)
  set g : ℝ → ℂ := fun s => -(Real.sinh s : ℂ) ^ 2
  have hφ : jacobiFunction α β lam = fun s => Gamma (α + 1) * U (g s) :=
    funext fun s => by rw [jacobiFunction_def, mul_left_comm]
  have hg' := hasDerivAt_neg_ofReal_sinh_sq
  have hg'' := hasDerivAt_neg_two_mul_ofReal_sinh_mul_ofReal_cosh t
  -- The first two derivatives of `φ_λ`, by the chain rule through `U`.
  have hd1 : deriv (fun s => Gamma (α + 1) * U (g s)) =
      fun s => Gamma (α + 1) * (deriv U (g s) * -(2 * Real.sinh s * Real.cosh s : ℂ)) :=
    funext fun s => (((hU _ (re_neg_ofReal_sinh_sq_lt_one_half s)).differentiableAt.hasDerivAt.comp
      s (hg' s)).const_mul _).deriv
  have hd2 : deriv (fun s => Gamma (α + 1) * (deriv U (g s) *
      -(2 * Real.sinh s * Real.cosh s : ℂ))) t = Gamma (α + 1) *
        (deriv^[2] U (g t) * -(2 * Real.sinh t * Real.cosh t : ℂ) *
          -(2 * Real.sinh t * Real.cosh t : ℂ) +
          deriv U (g t) * -(2 * ((Real.cosh t : ℂ) ^ 2 + (Real.sinh t : ℂ) ^ 2))) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact ((((hU.deriv _ (re_neg_ofReal_sinh_sq_lt_one_half t)).differentiableAt.hasDerivAt.comp
      t (hg' t)).mul hg'').const_mul _).deriv
  -- Gauss's equation for `U` at `z = -sinh² t`, and the identities relating `sinh`, `cosh`,
  -- `coth`, `tanh`.
  have hode : g t * (1 - g t) * deriv^[2] U (g t) + (α + 1 - (a + b + 1) * g t) * deriv U (g t) -
      a * b * U (g t) = 0 :=
    one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_ode a b (α + 1)
      (re_neg_ofReal_sinh_sq_lt_one_half t)
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ht)
  have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hcs : (Real.cosh t : ℂ) ^ 2 = 1 + (Real.sinh t : ℂ) ^ 2 := by
    exact_mod_cast Real.cosh_sq t |>.trans (by ring)
  have hcoth : (Real.coth t : ℂ) * Real.sinh t = Real.cosh t := by
    rw [Real.coth_eq_cosh_div_sinh, ofReal_div, div_mul_cancel₀ _ hs]
  have htanh : (Real.tanh t : ℂ) * Real.cosh t = Real.sinh t := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div, div_mul_cancel₀ _ hc]
  rw [hφ, jacobiOperator_def, hd1, hd2]
  linear_combination (-4 * Gamma (α + 1)) * hode +
    Gamma (α + 1) * (4 * (Real.sinh t : ℂ) ^ 2 * deriv^[2] U (g t) -
      4 * (α + 1) * deriv U (g t)) * hcs -
    2 * (2 * α + 1) * Gamma (α + 1) * Real.cosh t * deriv U (g t) * hcoth -
    2 * (2 * β + 1) * Gamma (α + 1) * Real.sinh t * deriv U (g t) * htanh +
    Gamma (α + 1) * lam ^ 2 * U (g t) * I_sq

end Complex
