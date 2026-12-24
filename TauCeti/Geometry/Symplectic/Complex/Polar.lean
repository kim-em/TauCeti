/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Analysis.Complex.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The area form of the complex line in polar coordinates

The standard area form
$`\omega(v, w) = \operatorname{Re} v \operatorname{Im} w - \operatorname{Im} v \operatorname{Re} w`
of $`\mathbb{C}` ({name}`TauCeti.stdComplexSymplecticForm`) is
$`\rho \, d\rho \wedge d\varphi = d(\rho^2 / 2) \wedge d\varphi` in polar coordinates
$`z = \rho e^{i\varphi}`. This file records two forms of this fact.

* *At a point.* At a nonzero $`z`, the differential of $`|z|^2 / 2` is
  $`v \mapsto \langle z, v \rangle` and that of the angle is $`v \mapsto \operatorname{Im} (v / z)`,
  and
  $`\omega(v, w) = \langle z, v \rangle \operatorname{Im} (w / z) - \operatorname{Im} (v / z) \langle z, w \rangle`
  ({forward}`TauCeti.stdComplexSymplecticForm_apply_eq_polar`).
* *For maps in polar form.* A map $`f = e^{i\theta} r` from a real normed space, with real-valued
  angle $`\theta` and radius $`r` differentiable at $`x`, has differential
  $`df_x v = e^{i\theta(x)} (dr_x v + i r(x) \, d\theta_x v)`
  ({name}`TauCeti.fderiv_circleExp_mul_ofReal_apply`, in
  {module}`TauCeti.Analysis.Complex.Circle.Basic`), and so pulls the area form back to
  $`r \, dr \wedge d\theta`:
  $`\omega(df_x v, df_x w) = r(x) (dr_x v \, d\theta_x w - d\theta_x v \, dr_x w)`
  ({forward}`TauCeti.stdComplexSymplecticForm_fderiv_circleExp_mul_ofReal`). The factor
  $`e^{i\theta(x)}` drops out because rotations preserve the area form
  ({name}`TauCeti.stdComplexSymplecticForm_mul_mul`).

These formulas compute the pullback of the area form along maps given by a modulus and an
argument, such as the changes of slice charts of circle quotients.
-/

public section

open Complex
open scoped InnerProductSpace

namespace TauCeti

open scoped InnerProductSpace in
/-- *The area form in polar coordinates.* At a nonzero {lean}`z`, the area form is
$`d(|z|^2 / 2) \wedge d\varphi`: the differential of $`|z|^2 / 2` at {lean}`z` is
$`v \mapsto \langle z, v \rangle`, and that of the angle $`\varphi` is
$`v \mapsto \operatorname{Im} (v / z)`, so
$`\omega(v, w) = \langle z, v \rangle \operatorname{Im} (w / z) - \operatorname{Im} (v / z) \langle z, w \rangle`.
-/
theorem stdComplexSymplecticForm_apply_eq_polar {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    stdComplexSymplecticForm v w = ⟪z, v⟫_ℝ * (w / z).im - (v / z).im * ⟪z, w⟫_ℝ := by
  have hz' : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr hz
  simp only [stdComplexSymplecticForm_apply, Complex.inner, Complex.div_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  field_simp
  rw [Complex.normSq_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ r : E → ℝ}
  {θ' r' : E →L[ℝ] ℝ} {x : E}

/-- *Maps in polar form pull the area form back to $`r \, dr \wedge d\theta`.* If the angle
{lean}`θ` and the radius {lean}`r` are differentiable at {lean}`x`, then $`f = e^{i\theta} r`
satisfies $`\omega(df_x v, df_x w) = r(x) (dr_x v \, d\theta_x w - d\theta_x v \, dr_x w)`. -/
theorem stdComplexSymplecticForm_fderiv_circleExp_mul_ofReal (hθ : HasFDerivAt θ θ' x)
    (hr : HasFDerivAt r r' x) (v w : E) :
    stdComplexSymplecticForm (fderiv ℝ (fun y ↦ (Circle.exp (θ y) : ℂ) * (r y : ℂ)) x v)
        (fderiv ℝ (fun y ↦ (Circle.exp (θ y) : ℂ) * (r y : ℂ)) x w) =
      r x * (r' v * θ' w - θ' v * r' w) := by
  rw [fderiv_circleExp_mul_ofReal_apply hθ hr, fderiv_circleExp_mul_ofReal_apply hθ hr,
    stdComplexSymplecticForm_mul_mul, Circle.norm_coe, one_pow, one_mul,
    stdComplexSymplecticForm_apply]
  simp
  ring

end TauCeti
