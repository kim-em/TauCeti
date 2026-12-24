/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Prod.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphs of holomorphic functions are symplectic curves

The standard symplectic form of $`\mathbb{C}^2` is the direct sum $`\omega \oplus \omega` of two
copies of the area form {forward_lean (ns := TauCeti)}`ω = stdComplexSymplecticForm` of
$`\mathbb{C}`. The graph $`z \mapsto (z, g z)` of a function $`g : \mathbb{C} \to \mathbb{C}` has
derivative $`v \mapsto (v, Dg(v))`. When $`g` is complex-differentiable at $`z` with derivative
$`c`, the form $`\omega \oplus \omega` evaluates on the images $`(1, c)` and $`(I, c I)` of the
oriented frame $`(1, I)` as $`1 + |c|^2 > 0`. So the graph of a holomorphic function is a symplectic
curve in $`\mathbb{C}^2`. The same holds for every map $`u : \mathbb{C} \to \mathbb{C}^2` with a
nonzero complex derivative $`c`: the form evaluates on the images of $`(1, I)` as
$`|c_1|^2 + |c_2|^2`.

## Main declarations

* {forward}`TauCeti.prod_stdComplexSymplecticForm_one_I`: $`\omega \oplus \omega` on the vectors
  $`(1, a)` and $`(I, b)` is $`1 + \operatorname{Im}(\operatorname{conj}(a, b))`.
* {forward}`HasDerivAt.prod_stdComplexSymplecticForm_fderiv`: if $`g` has complex derivative $`c` at
  $`z`, then $`\omega \oplus \omega` on $`(1, Dg(1))` and $`(I, Dg(I))` is $`1 + |c|^2`.
* {forward}`DifferentiableAt.prod_stdComplexSymplecticForm_fderiv_pos`: the graph of a
  complex-differentiable function is a symplectic curve.
* {forward}`HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I`,
  {forward}`HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I_pos`: more generally, a map
  $`u : \mathbb{C} \to \mathbb{C}^2` with complex derivative $`c` pulls $`\omega \oplus \omega` back
  to $`|c_1|^2 + |c_2|^2` times the area form, which is positive when $`c \ne 0`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 2.1 (the standard structures on $`\mathbb{C}^n`).
-/

public section

open scoped ComplexConjugate

namespace TauCeti

/-- The standard symplectic form $`\omega \oplus \omega` of $`\mathbb{C}^2` on the vectors $`(1, a)`
and $`(I, b)` is $`1 + \operatorname{Im}(\operatorname{conj}(a, b))`. -/
theorem prod_stdComplexSymplecticForm_one_I (a b : ℂ) :
    stdComplexSymplecticForm.prod stdComplexSymplecticForm (1, a) (Complex.I, b) =
      1 + (conj a * b).im := by
  rw [SymplecticForm.prod_apply, stdComplexSymplecticForm_eq_im_conj_mul,
    stdComplexSymplecticForm_eq_im_conj_mul]
  simp

end TauCeti

open TauCeti

/-- *A holomorphic map to $`\mathbb{C}^2` pulls $`\omega \oplus \omega` back to its energy density.*
If $`u : \mathbb{C} \to \mathbb{C} \times \mathbb{C}` has complex derivative {lean}`c` at {lean}`z`,
the standard symplectic form $`\omega \oplus \omega` of $`\mathbb{C}^2` evaluates on the images
$`Du(1)` and $`Du(I)` of the oriented frame $`(1, I)` as $`|c_1|^2 + |c_2|^2`. -/
theorem HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I {u : ℂ → ℂ × ℂ} {c : ℂ × ℂ}
    {z : ℂ} (h : HasDerivAt u c z) :
    stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      Complex.normSq c.1 + Complex.normSq c.2 := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv, SymplecticForm.prod_apply,
    stdComplexSymplecticForm_eq_im_conj_mul, stdComplexSymplecticForm_eq_im_conj_mul]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm (conj _),
    ← Complex.normSq_eq_conj_mul_self]
  simp

/-- *A holomorphic map to $`\mathbb{C}^2` with nonzero derivative is a symplectic immersion there.*
If $`u : \mathbb{C} \to \mathbb{C} \times \mathbb{C}` has a nonzero complex derivative at {lean}`z`,
the standard symplectic form $`\omega \oplus \omega` of $`\mathbb{C}^2` is positive on the images
$`Du(1)` and $`Du(I)` of the oriented frame $`(1, I)`. -/
theorem HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I_pos {u : ℂ → ℂ × ℂ} {c : ℂ × ℂ}
    {z : ℂ} (h : HasDerivAt u c z) (hc : c ≠ 0) :
    0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) := by
  rw [h.prod_stdComplexSymplecticForm_fderiv_one_I]
  rcases ne_or_eq c.1 0 with h₁ | h₁
  · linarith [Complex.normSq_pos.2 h₁, Complex.normSq_nonneg c.2]
  · have h₂ : c.2 ≠ 0 := fun h₂ ↦ hc (Prod.ext h₁ h₂)
    linarith [Complex.normSq_pos.2 h₂, Complex.normSq_nonneg c.1]

/-- *The graph of a holomorphic function is a symplectic curve, quantitatively.* If
$`g : \mathbb{C} \to \mathbb{C}` has complex derivative {lean}`c` at {lean}`z`, the standard
symplectic form $`\omega \oplus \omega` of $`\mathbb{C}^2` evaluates on the images $`(1, Dg(1))` and
$`(I, Dg(I))` of the oriented frame $`(1, I)` under the derivative of the graph
$`z \mapsto (z, g z)` as $`1 + |c|^2`. -/
theorem HasDerivAt.prod_stdComplexSymplecticForm_fderiv {g : ℂ → ℂ} {c z : ℂ}
    (h : HasDerivAt g c z) :
    stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (1, fderiv ℝ g z 1) (Complex.I, fderiv ℝ g z Complex.I) =
      1 + Complex.normSq c := by
  have hu := ((hasDerivAt_id z).prodMk h).prod_stdComplexSymplecticForm_fderiv_one_I
  rwa [DifferentiableAt.fderiv_prodMk differentiableAt_id
    (h.differentiableAt.restrictScalars ℝ), fderiv_id, Complex.normSq_one] at hu

/-- *The graph of a holomorphic function is a symplectic curve.* If $`g : \mathbb{C} \to \mathbb{C}`
is complex-differentiable at {lean}`z`, the standard symplectic form $`\omega \oplus \omega` of
$`\mathbb{C}^2` is positive on the images $`(1, Dg(1))` and $`(I, Dg(I))` of the oriented frame
$`(1, I)` under the derivative of the graph $`z \mapsto (z, g z)`. -/
theorem DifferentiableAt.prod_stdComplexSymplecticForm_fderiv_pos {g : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ g z) :
    0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (1, fderiv ℝ g z 1) (Complex.I, fderiv ℝ g z Complex.I) := by
  rw [h.hasDerivAt.prod_stdComplexSymplecticForm_fderiv]
  linarith [Complex.normSq_nonneg (deriv g z)]
