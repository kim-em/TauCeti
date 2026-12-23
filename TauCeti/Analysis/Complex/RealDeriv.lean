/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import TauCeti.Analysis.Complex.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# Real derivatives of complex differentiable maps

The real derivative of a map $`f : \mathbb{C} \to \mathbb{C}` complex differentiable at $`z` is
multiplication by the complex derivative,
$`\operatorname{fderiv}(\mathbb{R}, f, z, w) = w \cdot \operatorname{deriv}(f, z)`
({name}`DifferentiableAt.fderiv_restrictScalars_eq_smul_deriv`), so its determinant is
$`\|\operatorname{deriv}(f, z)\|^2` ({forward}`DifferentiableAt.det_complexToReal_fderiv`). For
$`\operatorname{deriv}(f, z) = a + b(i)`, a real-linear map $`D` precomposed with it satisfies the
Cauchy–Riemann combination identity
$`D(f'(1)) + A(D(f'(i))) = a(D(1) + A(D(i))) + b(D(i) - A(D(1)))`
({forward}`DifferentiableAt.comp_fderiv_apply_one_add_apply_I`). For $`F` with complex derivative
$`F'` at $`z`, the real derivatives of $`\operatorname{Re} F` and $`\operatorname{Im} F` send $`v`
to $`\operatorname{Re}(F'(v))` and $`\operatorname{Im}(F'(v))`
({forward}`HasDerivAt.fderiv_re_apply`, {forward}`HasDerivAt.fderiv_im_apply`), and the real
derivative of $`\operatorname{conj} \circ F` is
$`v \mapsto \operatorname{conj}(F') \cdot \operatorname{conj}(v)`
({forward}`HasDerivAt.complexToReal_fderiv_conj`).

Complex conjugation is real differentiable (Mathlib's {name}`Complex.differentiable_conj`), but its
real derivative {forward_lean (ns := Complex)}`conjCLE` is not complex linear: it sends $`1` to $`1`
and $`I` to $`-I`. Hence conjugation, and the reflection $`z \mapsto -\operatorname{conj}(z)` across
the imaginary axis, are complex differentiable at no point. The real derivative is computed by
{forward}`Complex.fderiv_conj` and {forward}`Complex.fderiv_conj_apply`. For the same reason, if
$`K` is complex differentiable at $`w` and $`v \mapsto K(\operatorname{conj}(v))` is complex
differentiable at $`\operatorname{conj}(w)`, then $`\operatorname{deriv}(K, w) = 0`
({forward}`DifferentiableAt.deriv_eq_zero_of_differentiableAt_comp_conj`).
-/

public section

open scoped ComplexConjugate

namespace DifferentiableAt

variable {f : ℂ → ℂ} {z : ℂ}

/-- *The Jacobian of a complex differentiable map.* The real derivative of a map complex
differentiable at {lean}`z` has determinant {lean}`‖deriv f z‖ ^ 2`. -/
theorem det_complexToReal_fderiv (hf : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := by
  rw [hf.fderiv_restrictScalars ℝ, hf.hasDerivAt.hasFDerivAt.fderiv,
    ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.det_restrictScalars_smulRight_one]

/-- *The Cauchy–Riemann combination along a complex derivative.* For {lean}`f` complex
differentiable at {lean}`z` with $`\operatorname{deriv}(f, z) = a + b(i)`, a real-linear map
{lean}`D` precomposed with the real derivative of {lean}`f` satisfies
$`D(f'(1)) + A(D(f'(i))) = a(D(1) + A(D(i))) + b(D(i) - A(D(1)))`. -/
theorem comp_fderiv_apply_one_add_apply_I {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (hf : DifferentiableAt ℂ f z) (D : ℂ →L[ℝ] F) (A : F →L[ℝ] F) :
    (D ∘L fderiv ℝ f z) 1 + A ((D ∘L fderiv ℝ f z) Complex.I) =
      (deriv f z).re • (D 1 + A (D Complex.I)) + (deriv f z).im • (D Complex.I - A (D 1)) := by
  rw [← ContinuousLinearMap.apply_mul_one_add_apply_mul_I]
  simp [hf.fderiv_restrictScalars_eq_smul_deriv ℝ, mul_comm]

end DifferentiableAt

namespace HasDerivAt

variable {F : ℂ → ℂ} {F' z : ℂ}

/-- The real derivative of the real part of a function with complex derivative {lean}`F'` sends
{lean}`v` to $`\operatorname{Re}(F'(v))`. -/
theorem fderiv_re_apply (h : HasDerivAt F F' z) (v : ℂ) :
    fderiv ℝ (fun w => (F w).re) z v = (F' * v).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  simp only [Function.comp_def, Complex.reCLM_apply] at hd
  simp [hd.fderiv, mul_comm]

/-- The real derivative of the imaginary part of a function with complex derivative {lean}`F'` sends
{lean}`v` to $`\operatorname{Im}(F'(v))`. -/
theorem fderiv_im_apply (h : HasDerivAt F F' z) (v : ℂ) :
    fderiv ℝ (fun w => (F w).im) z v = (F' * v).im := by
  have hd := Complex.imCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  simp only [Function.comp_def, Complex.imCLM_apply] at hd
  simp [hd.fderiv, mul_comm]

/-- If {lean}`F` has complex derivative {lean}`F'` at {lean}`z`, then {lean}`conj ∘ F` has real
derivative $`v \mapsto \operatorname{conj}(F') \cdot \operatorname{conj}(v)` at {lean}`z`. -/
theorem complexToReal_fderiv_conj (h : HasDerivAt F F' z) :
    HasFDerivAt (fun w ↦ conj (F w)) (conj F' • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
  h.complexToReal_fderiv.star.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)

end HasDerivAt

namespace Complex

/-- The real derivative of conjugation at any point is the real-linear map {name}`conjCLE`. -/
@[simp]
theorem fderiv_conj (z : ℂ) : fderiv ℝ conj z = (conjCLE : ℂ →L[ℝ] ℂ) := by
  have hconj : (conj : ℂ → ℂ) = conjCLE := funext fun x => (conjCLE_apply x).symm
  rw [hconj, conjCLE.fderiv]

/-- Applied form of {name}`Complex.fderiv_conj`: {lean}`fderiv ℝ conj z w = conj w`. -/
theorem fderiv_conj_apply (z w : ℂ) : fderiv ℝ conj z w = conj w := by
  rw [fderiv_conj, ContinuousLinearEquiv.coe_coe, conjCLE_apply]

/-- Complex conjugation is not complex differentiable at any point. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (fun w : ℂ ↦ conj w) z := by
  intro hd
  -- The complex derivative, viewed as a real-linear map, must be the real derivative `conjCLE`.
  have hL := (hd.hasFDerivAt.restrictScalars ℝ).unique conjCLE.hasFDerivAt
  have h1 : fderiv ℂ (fun w : ℂ ↦ conj w) z 1 = 1 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hL
  have hI : fderiv ℂ (fun w : ℂ ↦ conj w) z I = -I := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) hL
  have hlin : fderiv ℂ (fun w : ℂ ↦ conj w) z I = I * fderiv ℂ (fun w : ℂ ↦ conj w) z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hI, h1, mul_one] at hlin
  have him := congrArg im hlin
  norm_num at him

/-- The reflection $`z \mapsto -\operatorname{conj}(z)` is not complex differentiable at any point.
-/
theorem not_differentiableAt_neg_conj (z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w : ℂ ↦ -conj w) z := fun hd ↦
  not_differentiableAt_conj z (by simpa using hd.neg)

end Complex

namespace DifferentiableAt

variable {K : ℂ → ℂ} {w : ℂ}

/-- If {lean}`K` is complex differentiable at {lean}`w` and $`v \mapsto K(\operatorname{conj}(v))`
is complex differentiable at {lean}`conj w`, then the derivative of {lean}`K` at {lean}`w` vanishes.
-/
theorem deriv_eq_zero_of_differentiableAt_comp_conj (hK : DifferentiableAt ℂ K w)
    (hG : DifferentiableAt ℂ (fun v ↦ K (conj v)) (conj w)) : deriv K w = 0 := by
  -- The real derivative of `K = (K ∘ conj) ∘ conj` at `w` is both complex linear and
  -- conjugate linear; comparing its values at `1` and `I` forces it to vanish.
  have h2 := (hG.hasFDerivAt.restrictScalars ℝ).comp w (Complex.conjCLE.hasFDerivAt (x := w))
  have h := (hK.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique
    (by simpa [Function.comp_def] using h2)
  have h1 : deriv K w = deriv (fun v ↦ K (conj v)) (conj w) := by
    simpa using DFunLike.congr_fun h 1
  have hI : Complex.I * deriv K w = -(Complex.I * deriv (fun v ↦ K (conj v)) (conj w)) := by
    simpa using DFunLike.congr_fun h Complex.I
  have : 2 * Complex.I * deriv K w = 0 := by linear_combination hI + Complex.I * h1
  simpa [Complex.I_ne_zero] using this

end DifferentiableAt
