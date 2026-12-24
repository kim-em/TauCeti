/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.TestFunction.ConvolutionSupport
public import TauCeti.Geometry.Lie.TestFunction.Topology
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Lie.RightInvariantVectorField
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign in $`R(X) R(a) = R(-L_X a)` on the real line

On $`G = (\mathbb{R}, +)`, written multiplicatively, with $`X = d/dx`
({forward (full := TauCeti.LieTestFunctionChecks.unitVector)}`unitVector`), the left derivative of a
test function is its ordinary derivative, $`L_X a = a'`
({forward (full := TauCeti.LieTestFunctionChecks.leftDeriv_unitVector_apply)}`leftDeriv_unitVector_apply`,
from
{forward (full := TauCeti.LieTestFunctionChecks.leftDeriv_apply_eq_mul_deriv)}`leftDeriv_apply_eq_mul_deriv`
for every $`v \in \operatorname{Lie}(G) = \mathbb{R}`). For the unbounded smooth function
$`f(g) = g` and a test function $`b`, the right action against Lebesgue measure is
$`R(b) f(g) = \int b(y) (g + y) \, dy = g \int b + \int y \, b(y) \, dy`
({forward (full := TauCeti.LieTestFunctionChecks.rightActionId)}`rightActionId`,
{forward (full := TauCeti.LieTestFunctionChecks.rightActionId_eq)}`rightActionId_eq`). So:

* $`R(X) R(a) f = \int a`: the derivative of $`R(a) f` is the constant $`\int a`
  ({forward (full := TauCeti.LieTestFunctionChecks.hasDerivAt_rightActionId)}`hasDerivAt_rightActionId`);
* $`R(-L_X a) f = -\int a'(y) (g + y) \, dy = \int a` by integration by parts, the same value
  ({forward (full := TauCeti.LieTestFunctionChecks.rightActionId_neg_leftDeriv)}`rightActionId_neg_leftDeriv`);
* $`R(L_X a) f = -\int a`
  ({forward (full := TauCeti.LieTestFunctionChecks.rightActionId_leftDeriv)}`rightActionId_leftDeriv`),
  which differs from $`\int a` whenever $`\int a \ne 0`, for instance for the bump $`\psi` of
  {name}`TauCeti.LieTestFunctionChecks.unitBump`
  ({forward (full := TauCeti.LieTestFunctionChecks.rightActionId_leftDeriv_unitBump_ne)}`rightActionId_leftDeriv_unitBump_ne`).

This fixes the sign in $`R(X) R(a) = R(-L_X a)`, where
$`L_X a(y) = \frac{d}{dt}\Big|_0 a(\exp(tX) y)`.

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_,
  Israel J. Math. 199 (2014), §2.4.2–§2.4.3.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.LieTestFunctionChecks

/-- *Left differentiation on the real line.* On $`G = (\mathbb{R}, +)`, written multiplicatively,
the left derivative $`L_v a` of a test function along $`v \in \operatorname{Lie}(G) = \mathbb{R}` is
{lean}`v` times the ordinary derivative: $`L_v a (g) = v \cdot a'(g)`. -/
theorem leftDeriv_apply_eq_mul_deriv (v : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ))
    (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (g : Multiplicative ℝ) :
    LieTestFunction.leftDeriv v a g =
      ((@id ℝ v : ℝ) : ℂ) * deriv (fun x : ℝ ↦ a (Multiplicative.ofAdd x)) g.toAdd := by
  rw [LieTestFunction.leftDeriv_apply]
  -- The right-invariant vector field of `v` is the constant `v`: right multiplication by `g` is
  -- the translation `x ↦ x + g`.
  have hv : (mulRightInvariantVectorField v g : ℝ) = v := by
    rw [mulRightInvariantVectorField_apply,
      Multiplicative.mfderiv_apply_eq_fderiv_apply_multiplicative]
    simp [toAdd_mul, fderiv_add_const]
    -- `@id ℝ v` is `v : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ)` read in its model space `ℝ`.
    rfl
  rw [Multiplicative.mvfderiv_apply_eq_smul_deriv, hv, Complex.real_smul]

/-- The unit vector $`d/dx` of the Lie algebra $`\mathbb{R}` of $`(\mathbb{R}, +)`. -/
def unitVector : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ) := (1 : ℝ)

/-- $`L_{d/dx} a = a'`. -/
theorem leftDeriv_unitVector_apply (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ))
    (g : Multiplicative ℝ) :
    LieTestFunction.leftDeriv unitVector a g =
      deriv (fun x : ℝ ↦ a (Multiplicative.ofAdd x)) g.toAdd := by
  rw [leftDeriv_apply_eq_mul_deriv]
  simp [unitVector]

/-- The right action $`R(b) f(g) = \int b(y) f(g + y) \, dy` of a test function {lean}`b` on the
unbounded smooth function $`f(g) = g` of the real line, against Lebesgue measure. -/
def rightActionId (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) : ℂ :=
  ∫ y : ℝ, b (Multiplicative.ofAdd y) * ((t + y : ℝ) : ℂ)

private theorem continuous_coe (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) :
    Continuous fun y : ℝ ↦ b (Multiplicative.ofAdd y) :=
  b.contMDiff.continuous.comp continuous_ofAdd

private theorem hasCompactSupport_coe (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) :
    HasCompactSupport fun y : ℝ ↦ b (Multiplicative.ofAdd y) :=
  b.hasCompactSupport.comp_homeomorph Homeomorph.ofAdd

private theorem contDiff_coe (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) :
    ContDiff ℝ ∞ fun y : ℝ ↦ b (Multiplicative.ofAdd y) :=
  -- `Multiplicative ℝ` keeps the charts of `ℝ` (`Multiplicative.chartedSpace`), so `b` read
  -- through `ofAdd` is smooth on the normed space `ℝ` exactly when `b` is smooth on the manifold.
  contMDiff_iff_contDiff.1 b.contMDiff

private theorem integrable_mul (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) {u : ℝ → ℂ}
    (hu : Continuous u) : Integrable fun y : ℝ ↦ b (Multiplicative.ofAdd y) * u y :=
  ((continuous_coe b).mul hu).integrable_of_hasCompactSupport
    ((hasCompactSupport_coe b).mul_right)

/-- $`R(b) f(t) = t \int b + \int y \, b(y) \, dy`. -/
theorem rightActionId_eq (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId b t = t * (∫ y : ℝ, b (Multiplicative.ofAdd y)) +
      ∫ y : ℝ, b (Multiplicative.ofAdd y) * (y : ℂ) := by
  rw [rightActionId, ← integral_const_mul, ← integral_add
    ((integrable_mul b continuous_const).congr (.of_forall fun y ↦ by ring))
    (integrable_mul b Complex.continuous_ofReal)]
  congr 1
  ext y
  push_cast
  ring

/-- *$`R(X) R(a) f = \int a`*: the derivative of $`R(a) f` is the constant $`\int a`. -/
theorem hasDerivAt_rightActionId (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rightActionId a s) (∫ y : ℝ, a (Multiplicative.ofAdd y)) t := by
  simp_rw [rightActionId_eq]
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
    (∫ y : ℝ, a (Multiplicative.ofAdd y))
  simpa using h.add_const (∫ y : ℝ, a (Multiplicative.ofAdd y) * (y : ℂ))

/-- *$`R(L_X a) f = -\int a`*, by integration by parts: $`\int a'(y) (t + y) \, dy = -\int a`. -/
theorem rightActionId_leftDeriv (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId (LieTestFunction.leftDeriv unitVector a) t =
      -∫ y : ℝ, a (Multiplicative.ofAdd y) := by
  set V : ℝ → ℂ := fun y ↦ a (Multiplicative.ofAdd y)
  have hV := contDiff_coe a
  have hV' : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hVc : HasCompactSupport (deriv V) := (hasCompactSupport_coe a).deriv
  have hU : Continuous fun y : ℝ ↦ ((t + y : ℝ) : ℂ) := by fun_prop
  simp_rw [rightActionId, leftDeriv_unitVector_apply, toAdd_ofAdd]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ)
    (u := fun y : ℝ ↦ ((t + y : ℝ) : ℂ)) (u' := fun _ ↦ 1) (v := V) (v' := deriv V)
    (fun x _ ↦ by simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_add (t : ℂ)))
    (fun x _ ↦ (hV.differentiable (by simp) x).hasDerivAt)
    ((hU.mul hV').integrable_of_hasCompactSupport hVc.mul_left)
    ((integrable_mul a continuous_const (u := fun _ ↦ (1 : ℂ))).congr
      (.of_forall fun y ↦ by simp [V]))
    ((integrable_mul a hU).congr
      (.of_forall fun y ↦ by simp [V, mul_comm]))
  simpa [mul_comm] using h

/-- $`R(-b) f = -R(b) f`: negating the test function {lean}`b` negates the right action on
$`f(g) = g`. -/
theorem rightActionId_neg (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId (-b) t = -rightActionId b t := by
  simp_rw [rightActionId, neg_apply, neg_mul, integral_neg]

/-- *$`R(-L_X a) f = \int a = R(X) R(a) f`.* -/
theorem rightActionId_neg_leftDeriv (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId (-LieTestFunction.leftDeriv unitVector a) t =
      ∫ y : ℝ, a (Multiplicative.ofAdd y) := by
  rw [rightActionId_neg, rightActionId_leftDeriv, neg_neg]

/-- The bump $`\psi` has positive integral, so $`\int \psi \ne 0`. -/
theorem integral_unitBump_ne_zero : ∫ y : ℝ, unitBump (Multiplicative.ofAdd y) ≠ 0 := by
  simp_rw [unitBump_apply, toAdd_ofAdd]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact (bump.integral_pos (μ := volume)).ne'

/-- *The opposite sign is wrong*: for the bump $`\psi`, $`R(L_X \psi) f = -\int \psi` differs from
$`R(X) R(\psi) f = \int \psi`. -/
theorem rightActionId_leftDeriv_unitBump_ne (t : ℝ) :
    rightActionId (LieTestFunction.leftDeriv unitVector unitBump) t ≠
      ∫ y : ℝ, unitBump (Multiplicative.ofAdd y) := by
  rw [rightActionId_leftDeriv]
  intro h
  exact integral_unitBump_ne_zero (by linear_combination -h / 2)

end TauCeti.LieTestFunctionChecks
