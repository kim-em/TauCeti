/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.NegOfRealMulI
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Special Lagrangian linear algebra on complex Euclidean space

On complex Euclidean space $`\mathbb{C}^n` = {forward_lean}`EuclideanSpace ℂ (Fin n)`, the
holomorphic volume form $`\Omega = dz_1 \land \cdots \land dz_n` sends an $`n`-tuple of vectors $`v`
to the complex determinant of the $`n \times n` matrix whose rows are the complex coordinate vectors
of $`v`. Viewed on the underlying real inner product space of dimension $`2n`, $`\Omega` is a
continuous $`\mathbb{R}`-alternating $`n`-form with values in $`\mathbb{C}`
({forward}`TauCeti.standardComplexVolume`), complex-linear in each argument individually.

Rotating $`\Omega` by a phase $`e^{-i\theta}` and taking the real part produces the *special
Lagrangian form*
$`\varphi_{\theta} v = \operatorname{Re}(e^{-i\theta} \Omega v) = \cos \theta \operatorname{Re}(\Omega v) + \sin \theta \operatorname{Im}(\Omega v)`
({forward}`TauCeti.standardSpecialLagrangianForm`), a real continuous alternating $`n`-form on
$`\mathbb{C}^n`.

By Hadamard's inequality in the standard complex orthonormal basis of $`\mathbb{C}^n`, any
$`\mathbb{R}`-orthonormal $`n`-frame $`v` satisfies $`\|\Omega v\| \le \prod_i \|v_i\| = 1`, so
$`|\varphi_{\theta} v| \le \|\Omega v\| \le 1` and $`\|\varphi_{\theta}\| \le 1` in every dimension
$`n`. When $`1 \le n`, rotating the first vector of the standard basis by $`e^{i\theta}` produces a
unitary (hence $`\mathbb{R}`-orthonormal) frame on which $`\varphi_{\theta}` evaluates to $`1`, so
$`\varphi_{\theta}` has comass $`\|\varphi_{\theta}\| = 1`
({forward}`TauCeti.norm_standardSpecialLagrangianForm`). By contrast, in degree zero $`\Omega`
{lean}`![]` $`= 1` and $`\varphi_{\theta}` {lean}`![]` $`= \cos \theta` has norm $`|\cos \theta|`
({forward}`TauCeti.norm_standardSpecialLagrangianForm_zero`), so $`1 \le n` is sharp.

Equality in Hadamard's inequality characterizes the calibrated planes
({forward}`TauCeti.specialLagrangianFrame_iff`): an $`\mathbb{R}`-orthonormal $`n`-frame $`v` (for
every $`n`, including $`n = 0`) satisfies $`\varphi_{\theta} v = 1` if and only if
$`\Omega v = e^{i\theta}`
({forward}`TauCeti.standardSpecialLagrangianForm_apply_eq_one_iff_standardComplexVolume_eq`),
equivalently:
1. $`\operatorname{Im} \langle v_i, v_j \rangle_{\mathbb{C}} = 0` for all $`i, j` (the real span of
   $`v` is Lagrangian, making $`v` unitary and forcing $`\|\Omega v\| = 1`);
2. $`\operatorname{Im}(e^{-i\theta} \Omega v) = 0` (the phase matches $`\theta` modulo $`\pi`); and
3. $`0 < \operatorname{Re}(e^{-i\theta} \Omega v)` (the orientation agrees with the positive branch
   rather than $`-1`).

For $`2 \le n`, all three conditions are independent: non-Lagrangian frames can have real positive
$`e^{-i\theta} \Omega v` with modulus strictly below $`1`, Lagrangian frames of intermediate phases
can satisfy $`0 < \operatorname{Re}(e^{-i\theta} \Omega v)` while
$`\operatorname{Im}(e^{-i\theta} \Omega v) \ne 0`, and reversing orientation negates
$`e^{-i\theta} \Omega v` while preserving the first two equations. In low dimensions condition (1)
degenerates: for $`n = 1` every real line in $`\mathbb{C}^1` is automatically Lagrangian
($`\operatorname{Im} \langle v_0, v_0 \rangle_{\mathbb{C}} = 0`) while conditions (2) and (3) remain
independent across unit vectors, and for $`n = 0` condition (1) is vacuous and the unique frame
{lean}`![]` fixes $`\Omega` {lean}`![]` $`= 1`. For an arbitrary $`\mathbb{R}`-linearly independent
$`n`-frame $`v`, Gram–Schmidt reduction on its real span yields the coordinate-free calibrated-plane
criterion $`\varphi_{\theta} v = \|v_1 \land \cdots \land v_n\|` under the same three conditions
({forward}`TauCeti.standardSpecialLagrangianForm_apply_eq_norm_ιMulti_iff`).

## Main declarations

* {forward}`TauCeti.standardComplexVolume`: the complex volume form $`\Omega` on
  {forward_lean}`EuclideanSpace ℂ (Fin n)` as an $`\mathbb{R}`-continuous alternating $`n`-form with
  values in $`\mathbb{C}`.
* {forward}`TauCeti.norm_standardComplexVolume`:
  {forward_lean (ns := TauCeti)}`‖standardComplexVolume n‖ = 1` for every $`n`.
* {forward}`TauCeti.phaseRe`: the real part of the phase rotation
  $`z \mapsto \operatorname{Re}(e^{-i\theta} z)`, with its phase shifts
  {forward}`TauCeti.phaseRe_add_pi`, {forward}`TauCeti.phaseRe_add_pi_div_two_apply` and the bound
  {forward}`TauCeti.abs_phaseRe_apply_le_norm`.
* {forward}`TauCeti.standardSpecialLagrangianForm`: the phase-$`\theta` special Lagrangian
  calibration form $`\varphi_{\theta} v = \operatorname{Re}(e^{-i\theta} \Omega v)` on
  {forward_lean}`EuclideanSpace ℂ (Fin n)`.
* {forward}`TauCeti.norm_standardSpecialLagrangianForm`:
  {forward_lean (ns := TauCeti)}`‖standardSpecialLagrangianForm n θ‖ = 1` for $`1 \le n`.
* {forward}`TauCeti.specialLagrangianFrame_iff`: characterization of $`\mathbb{R}`-orthonormal
  frames with $`\varphi_{\theta} v = 1` in every dimension $`n`.
* {forward}`TauCeti.standardSpecialLagrangianForm_apply_eq_norm_ιMulti_iff`: characterization of
  arbitrary $`\mathbb{R}`-linearly independent $`n`-frames achieving equality
  $`\varphi_{\theta} v = \|v_1 \land \cdots \land v_n\|`.

## References

* R. Harvey and H. B. Lawson, _Calibrated geometries_, Acta Math. *148* (1982), 47–157,
  Theorem III.1.10 and Corollary III.1.11.
* R. C. McLean, _Deformations of calibrated submanifolds_, Comm. Anal. Geom. *6* (1998),
  705–747, Proposition 3.2.
* D. Joyce, _Lectures on special Lagrangian geometry_, in _Global Theory of Minimal Surfaces_,
  Clay Math. Proc. *2*, AMS, 2005, Propositions 2.3 and 2.4.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace TauCeti

/-! ### The standard complex volume form -/

/-- The complex volume form $`\Omega = dz_1 \land \cdots \land dz_n` on $`\mathbb{C}^n` as a real
continuous alternating {lean}`n`-form with values in $`\mathbb{C}`: $`\Omega v` is the determinant
of the complex matrix whose rows are the coordinate vectors of $`v`. -/
def standardComplexVolume (n : ℕ) : EuclideanSpace ℂ (Fin n) [⋀^Fin n]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.restrictScalars ℝ
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.continuousDet

/-- {lean}`standardComplexVolume n` agrees with the complex coordinate determinant in the standard
orthonormal basis {lean}`EuclideanSpace.basisFun (Fin n) ℂ`. -/
theorem standardComplexVolume_eq_det_basisFun (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardComplexVolume n v = (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det v := by
  rw [standardComplexVolume, ContinuousAlternatingMap.coe_restrictScalars,
    Module.Basis.continuousDet_apply]

/-- Evaluating {lean}`standardComplexVolume n` on an {lean}`n`-tuple gives the determinant of the
complex matrix of its row coordinates. -/
theorem standardComplexVolume_apply (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardComplexVolume n v = (Matrix.of fun i j ↦ v i j).det := by
  rw [standardComplexVolume_eq_det_basisFun, ← Matrix.basisFun_toBasis_det_toLp]
  refine congrArg _ (funext fun i ↦ ?_)
  have h : (v i).ofLp = Matrix.of (fun i j ↦ v i j) i := by
    funext j
    rw [Matrix.of_apply]
  rw [← h, WithLp.toLp_ofLp]

/-- On the standard complex orthonormal basis of $`\mathbb{C}^n`, the complex volume form evaluates
to $`1`. -/
@[simp]
theorem standardComplexVolume_basisFun (n : ℕ) :
    standardComplexVolume n (EuclideanSpace.basisFun (Fin n) ℂ) = 1 := by
  rw [standardComplexVolume_eq_det_basisFun]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det_self

/-- In dimension zero, {lean}`standardComplexVolume 0` is the constant $`1`. -/
@[simp]
theorem standardComplexVolume_zero_apply (v : Fin 0 → EuclideanSpace ℂ (Fin 0)) :
    standardComplexVolume 0 v = 1 := by
  simp [standardComplexVolume_apply]

/-- In complex dimension one, {lean}`standardComplexVolume 1` reads the single complex coordinate.
-/
theorem standardComplexVolume_one_apply (v : Fin 1 → EuclideanSpace ℂ (Fin 1)) :
    standardComplexVolume 1 v = v 0 0 := by
  simp [standardComplexVolume_apply]

/-- Although typed as an $`\mathbb{R}`-multilinear map, {lean}`standardComplexVolume n` is
$`\mathbb{C}`-linear in every slot. -/
@[simp]
theorem standardComplexVolume_update_smul (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin n))
    (i : Fin n) (c : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    standardComplexVolume n (Function.update v i (c • x)) =
      c * standardComplexVolume n (Function.update v i x) := by
  rw [standardComplexVolume_eq_det_basisFun, standardComplexVolume_eq_det_basisFun,
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det.map_update_smul, smul_eq_mul]

/-- Scaling each vector of an {lean}`n`-frame by a complex scalar multiplies
{lean}`standardComplexVolume n` by the product of the scalars. -/
theorem standardComplexVolume_smul_univ (n : ℕ) (c : Fin n → ℂ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardComplexVolume n (fun i ↦ c i • v i) = (∏ i, c i) * standardComplexVolume n v := by
  rw [standardComplexVolume_eq_det_basisFun, standardComplexVolume_eq_det_basisFun,
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det.map_smul_univ, smul_eq_mul]

/-- Pulling {lean}`standardComplexVolume n` back along a complex-linear endomorphism {lean}`L`
multiplies by the complex determinant {lean}`LinearMap.det L`. -/
theorem standardComplexVolume_comp_linearMap (n : ℕ)
    (L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardComplexVolume n (L ∘ v) = LinearMap.det L * standardComplexVolume n v := by
  rw [standardComplexVolume_eq_det_basisFun, standardComplexVolume_eq_det_basisFun,
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det_comp]

/-- *Hadamard's inequality for the complex volume form*: $`\|\Omega v\| \le \prod_i \|v_i\|`. -/
theorem norm_standardComplexVolume_apply_le_prod_norm (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    ‖standardComplexVolume n v‖ ≤ ∏ i, ‖v i‖ := by
  rw [standardComplexVolume_eq_det_basisFun]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).norm_det_le_prod_norm v

/-- Equality $`\|\Omega v\| = \prod_i \|v_i\|` holds if and only if some vector is zero or the
vectors are pairwise $`\mathbb{C}`-orthogonal. -/
theorem norm_standardComplexVolume_apply_eq_prod_norm_iff (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    ‖standardComplexVolume n v‖ = ∏ i, ‖v i‖ ↔
      (∃ i, v i = 0) ∨ Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0 := by
  rw [standardComplexVolume_eq_det_basisFun]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).norm_det_eq_prod_norm_iff v

/-- For an {lean}`n`-tuple of vectors of norm at most $`1` in $`\mathbb{C}^n`, $`\|\Omega v\| = 1`
if and only if {lean}`v` is $`\mathbb{C}`-orthonormal (unitary). -/
theorem norm_standardComplexVolume_apply_eq_one_iff_orthonormal_complex (n : ℕ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖standardComplexVolume n v‖ = 1 ↔ Orthonormal ℂ v := by
  rw [standardComplexVolume_eq_det_basisFun]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).norm_det_eq_one_iff_orthonormal hv

/-- When every vector of {lean}`v` has norm at most $`1`, the complex volume form has modulus at
most $`1`. -/
theorem norm_standardComplexVolume_apply_le_one (n : ℕ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖standardComplexVolume n v‖ ≤ 1 := by
  calc ‖standardComplexVolume n v‖
      ≤ ∏ i, ‖v i‖ := norm_standardComplexVolume_apply_le_prod_norm n v
    _ ≤ ∏ _i : Fin n, (1 : ℝ) := by gcongr with i; exact hv i
    _ = 1 := by simp

/-- On an $`\mathbb{R}`-orthonormal {lean}`n`-frame {lean}`v` in $`\mathbb{C}^n`,
$`\|\Omega v\| = 1` if and only if the span of {lean}`v` is Lagrangian
($`\operatorname{Im} \langle v_i, v_j \rangle_{\mathbb{C}} = 0` for all $`i, j`). -/
theorem norm_standardComplexVolume_apply_eq_one_iff (n : ℕ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℝ v) :
    ‖standardComplexVolume n v‖ = 1 ↔ ∀ i j, (⟪v i, v j⟫_ℂ).im = 0 := by
  rw [norm_standardComplexVolume_apply_eq_one_iff_orthonormal_complex n fun i ↦ (hv.1 i).le,
    hv.complex_iff_forall_im_inner_eq_zero]

/-- The operator norm (comass) of {lean}`standardComplexVolume n` equals $`1` in every dimension
{lean}`n`, including $`n = 0`. -/
@[simp]
theorem norm_standardComplexVolume (n : ℕ) : ‖standardComplexVolume n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (ContinuousAlternatingMap.opNorm_le_iff_le_orthonormal zero_le_one).mpr fun v hv ↦
      norm_standardComplexVolume_apply_le_one n fun i ↦ (hv.1 i).le
  · let b : Fin n → EuclideanSpace ℂ (Fin n) := EuclideanSpace.basisFun (Fin n) ℂ
    have hb : ∀ i, ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.1
    simpa [b, hb] using (standardComplexVolume n).le_opNorm b

/-- The modulus of $`\Omega v` is bounded by the real {lean}`n`-dimensional parallelepiped volume
$`\|v_1 \land \cdots \land v_n\|` of {lean}`v`. -/
theorem norm_standardComplexVolume_apply_le_norm_ιMulti (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    ‖standardComplexVolume n v‖ ≤ ‖exteriorPower.ιMulti ℝ n v‖ := by
  simpa using (standardComplexVolume n).le_opNorm_mul_norm_ιMulti v

/-! ### Phase rotation -/

/-- The real part of the phase rotation by $`e^{-i\theta}`,
$`z \mapsto \operatorname{Re}(e^{-i\theta} z)`, as a real-linear map {lean}`ℂ →L[ℝ] ℝ`. Applied to
the values of a complex-valued form it gives the special Lagrangian form of phase {lean}`θ`. -/
def phaseRe (θ : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-(θ : ℂ) * Complex.I)))

/-- Pointwise formula for {name}`phaseRe`:
$`\operatorname{phaseRe}(\theta, z) = \operatorname{Re}(e^{-i\theta} z)`. -/
@[simp]
theorem phaseRe_apply (θ : ℝ) (z : ℂ) :
    phaseRe θ z = (Complex.exp (-(θ : ℂ) * Complex.I) * z).re := by
  simp [phaseRe]

/-- Trigonometric expansion
$`\operatorname{Re}(e^{-i\theta} z) = \cos \theta \operatorname{Re} z + \sin \theta \operatorname{Im} z`.
-/
theorem phaseRe_apply_eq_cos_mul_re_add_sin_mul_im (θ : ℝ) (z : ℂ) :
    phaseRe θ z = Real.cos θ * z.re + Real.sin θ * z.im := by
  rw [phaseRe_apply, Complex.mul_re, neg_mul, Complex.exp_neg_ofReal_mul_I_re,
    Complex.exp_neg_ofReal_mul_I_im]
  ring

/-- Shifting the phase by $`\pi` negates {name}`phaseRe`. -/
@[simp]
theorem phaseRe_add_pi (θ : ℝ) : phaseRe (θ + Real.pi) = -phaseRe θ :=
  ContinuousLinearMap.ext fun z ↦ by
    simp only [neg_apply, phaseRe_apply_eq_cos_mul_re_add_sin_mul_im,
      Real.cos_add_pi, Real.sin_add_pi]
    ring

/-- {lean}`phaseRe θ` is $`2\pi`-periodic in the phase {lean}`θ`. -/
@[simp]
theorem phaseRe_add_two_pi (θ : ℝ) : phaseRe (θ + 2 * Real.pi) = phaseRe θ :=
  ContinuousLinearMap.ext fun z ↦ by
    simp only [phaseRe_apply_eq_cos_mul_re_add_sin_mul_im, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

/-- Shifting the phase by $`\pi / 2` gives the imaginary part:
$`\operatorname{phaseRe}(\theta + \pi / 2, z) = \operatorname{Im}(e^{-i\theta} z)`. -/
theorem phaseRe_add_pi_div_two_apply (θ : ℝ) (z : ℂ) :
    phaseRe (θ + Real.pi / 2) z = (Complex.exp (-(θ : ℂ) * Complex.I) * z).im := by
  rw [phaseRe_apply_eq_cos_mul_re_add_sin_mul_im, Complex.mul_im, neg_mul,
    Complex.exp_neg_ofReal_mul_I_re, Complex.exp_neg_ofReal_mul_I_im, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  ring

/-- Taking the real part of a phase rotation does not increase the modulus:
{lean}`|phaseRe θ z| ≤ ‖z‖`. -/
theorem abs_phaseRe_apply_le_norm (θ : ℝ) (z : ℂ) : |phaseRe θ z| ≤ ‖z‖ := by
  have hnorm : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by simp
  rw [phaseRe_apply]
  calc |(Complex.exp (-(θ : ℂ) * Complex.I) * z).re|
      ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * z‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, hnorm, one_mul]

/-! ### The standard special Lagrangian calibration form -/

/-- The special Lagrangian form of phase {lean}`θ` on $`\mathbb{C}^n`:
$`\varphi_{\theta} v = \operatorname{Re}(e^{-i\theta} \Omega v)`.
-/
def standardSpecialLagrangianForm (n : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
  (phaseRe θ).compContinuousAlternatingMap (standardComplexVolume n)

/-- {lean}`standardSpecialLagrangianForm n θ` is {lean}`phaseRe θ` applied to the values of
{lean}`standardComplexVolume n`: $`\varphi_{\theta}(v) = \operatorname{phaseRe}(\theta, \Omega(v))`.
-/
theorem standardSpecialLagrangianForm_apply_eq_phaseRe (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n θ v = phaseRe θ (standardComplexVolume n v) := by
  simp [standardSpecialLagrangianForm]

/-- Pointwise formula for {name}`standardSpecialLagrangianForm`:
$`\varphi_{\theta} v = \operatorname{Re}(e^{-i\theta} \Omega v)`. -/
theorem standardSpecialLagrangianForm_apply (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n θ v =
      (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).re := by
  simp [standardSpecialLagrangianForm]

/-- Trigonometric expansion
$`\varphi_{\theta} v = \cos \theta \operatorname{Re}(\Omega v) + \sin \theta \operatorname{Im}(\Omega v)`.
-/
theorem standardSpecialLagrangianForm_apply_eq_cos_mul_re_add_sin_mul_im (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n θ v =
      Real.cos θ * (standardComplexVolume n v).re +
        Real.sin θ * (standardComplexVolume n v).im := by
  rw [standardSpecialLagrangianForm_apply_eq_phaseRe]
  exact phaseRe_apply_eq_cos_mul_re_add_sin_mul_im θ _

/-- At phase $`0`, {lean}`standardSpecialLagrangianForm n 0` is $`\operatorname{Re} \Omega`. -/
@[simp]
theorem standardSpecialLagrangianForm_zero_right_apply (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n 0 v = (standardComplexVolume n v).re := by
  simp [standardSpecialLagrangianForm_apply]

/-- Shifting the phase by $`\pi` reverses the sign of {name}`standardSpecialLagrangianForm`. -/
@[simp]
theorem standardSpecialLagrangianForm_add_pi (n : ℕ) (θ : ℝ) :
    standardSpecialLagrangianForm n (θ + Real.pi) = -standardSpecialLagrangianForm n θ := by
  ext v
  simp [standardSpecialLagrangianForm_apply_eq_phaseRe]

/-- {lean}`standardSpecialLagrangianForm n θ` is $`2\pi`-periodic in the phase {lean}`θ`. -/
@[simp]
theorem standardSpecialLagrangianForm_add_two_pi (n : ℕ) (θ : ℝ) :
    standardSpecialLagrangianForm n (θ + 2 * Real.pi) = standardSpecialLagrangianForm n θ := by
  rw [standardSpecialLagrangianForm, phaseRe_add_two_pi, standardSpecialLagrangianForm]

/-- Shifting the phase by $`\pi / 2` gives the imaginary part
$`\operatorname{Im}(e^{-i\theta} \Omega v)`. -/
theorem standardSpecialLagrangianForm_add_pi_div_two_apply (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n (θ + Real.pi / 2) v =
      (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).im := by
  rw [standardSpecialLagrangianForm_apply_eq_phaseRe]
  exact phaseRe_add_pi_div_two_apply θ _

/-- At phase $`\pi / 2`, {forward_lean}`standardSpecialLagrangianForm n (π / 2)` is
$`\operatorname{Im} \Omega`. -/
@[simp]
theorem standardSpecialLagrangianForm_pi_div_two_apply (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n (Real.pi / 2) v = (standardComplexVolume n v).im := by
  simpa using standardSpecialLagrangianForm_add_pi_div_two_apply n 0 v

/-- In dimension zero, {lean}`standardSpecialLagrangianForm 0 θ` is the constant $`\cos \theta`. -/
@[simp]
theorem standardSpecialLagrangianForm_zero_left_apply (θ : ℝ)
    (v : Fin 0 → EuclideanSpace ℂ (Fin 0)) :
    standardSpecialLagrangianForm 0 θ v = Real.cos θ := by
  simp [standardSpecialLagrangianForm_apply_eq_cos_mul_re_add_sin_mul_im]

/-- In complex dimension one, {lean}`standardSpecialLagrangianForm 1 θ` evaluates to
$`\operatorname{Re}(e^{-i\theta} v(0)(0))`. -/
theorem standardSpecialLagrangianForm_one_apply (θ : ℝ)
    (v : Fin 1 → EuclideanSpace ℂ (Fin 1)) :
    standardSpecialLagrangianForm 1 θ v =
      (Complex.exp (-(θ : ℂ) * Complex.I) * v 0 0).re := by
  rw [standardSpecialLagrangianForm_apply, standardComplexVolume_one_apply]

/-- Pulling {lean}`standardSpecialLagrangianForm n θ` back along a complex-linear endomorphism
{lean}`L` with $`\det L = e^{i\alpha}` shifts the phase to $`\theta - \alpha`. -/
theorem standardSpecialLagrangianForm_comp_linearMap_of_det_eq_exp (n : ℕ) (θ α : ℝ)
    {L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hL : LinearMap.det L = Complex.exp ((α : ℂ) * Complex.I))
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n θ (L ∘ v) =
      standardSpecialLagrangianForm n (θ - α) v := by
  have hexp :
      -(θ : ℂ) * Complex.I + (α : ℂ) * Complex.I = -((θ - α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  simp only [standardSpecialLagrangianForm_apply, standardComplexVolume_comp_linearMap, hL,
    ← mul_assoc, ← Complex.exp_add, hexp]

/-- $`\operatorname{SL}(n, \mathbb{C})`-invariance (and hence $`\operatorname{SU}(n)`-invariance) of
{name}`standardSpecialLagrangianForm`: pulling back along a complex-linear endomorphism of complex
determinant $`1` preserves $`\varphi_{\theta}`. -/
theorem standardSpecialLagrangianForm_comp_linearMap_of_det_eq_one (n : ℕ) (θ : ℝ)
    {L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hL : LinearMap.det L = 1)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    standardSpecialLagrangianForm n θ (L ∘ v) =
      standardSpecialLagrangianForm n θ v := by
  simpa using standardSpecialLagrangianForm_comp_linearMap_of_det_eq_exp n θ 0
    (by simpa using hL) v

/-- Pointwise bound $`|\varphi_{\theta} v| \le \|\Omega v\|`. -/
theorem abs_standardSpecialLagrangianForm_apply_le_norm_standardComplexVolume (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    |standardSpecialLagrangianForm n θ v| ≤ ‖standardComplexVolume n v‖ := by
  rw [standardSpecialLagrangianForm_apply_eq_phaseRe]
  exact abs_phaseRe_apply_le_norm θ _

/-- *Linear calibration bound* for {name}`standardSpecialLagrangianForm` against the real wedge
volume: $`|\varphi_{\theta} v| \le \|v_1 \land \cdots \land v_n\|`. -/
theorem abs_standardSpecialLagrangianForm_apply_le_norm_ιMulti (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    |standardSpecialLagrangianForm n θ v| ≤ ‖exteriorPower.ιMulti ℝ n v‖ :=
  (abs_standardSpecialLagrangianForm_apply_le_norm_standardComplexVolume n θ v).trans
    (norm_standardComplexVolume_apply_le_norm_ιMulti n v)

/-- The operator norm (comass) of {lean}`standardSpecialLagrangianForm n θ` is at most $`1` in every
dimension {lean}`n`, including $`n = 0`. -/
theorem norm_standardSpecialLagrangianForm_le_one (n : ℕ) (θ : ℝ) :
    ‖standardSpecialLagrangianForm n θ‖ ≤ 1 := by
  refine (ContinuousAlternatingMap.opNorm_le_iff_le_orthonormal zero_le_one).mpr fun v hv ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_standardSpecialLagrangianForm_apply_le_norm_standardComplexVolume n θ v).trans
    (norm_standardComplexVolume_apply_le_one n fun i ↦ (hv.1 i).le)

/-- In dimension zero, {lean}`standardSpecialLagrangianForm 0 θ` has operator norm $`|\cos \theta|`,
showing that $`1 \le n` is required in {forward}`norm_standardSpecialLagrangianForm`. -/
@[simp]
theorem norm_standardSpecialLagrangianForm_zero (θ : ℝ) :
    ‖standardSpecialLagrangianForm 0 θ‖ = |Real.cos θ| := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousAlternatingMap.opNorm_le_iff_le_orthonormal (abs_nonneg _)).mpr fun v _ ↦ ?_
    simp
  · simpa using (standardSpecialLagrangianForm 0 θ).le_opNorm ![]

/-- When $`1 \le n`, there exists a $`\mathbb{C}`-orthonormal {lean}`n`-frame in $`\mathbb{C}^n` on
which {lean}`standardSpecialLagrangianForm n θ` evaluates to $`1`. -/
theorem exists_orthonormal_complex_standardSpecialLagrangianForm_apply_eq_one
    {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ∃ v : Fin n → EuclideanSpace ℂ (Fin n),
      Orthonormal ℂ v ∧ standardSpecialLagrangianForm n θ v = 1 := by
  -- Rotate the first vector of the standard complex basis by `e^(iθ)`.
  let b : Fin n → EuclideanSpace ℂ (Fin n) := EuclideanSpace.basisFun (Fin n) ℂ
  have hb : Orthonormal ℂ b := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal
  let i₀ : Fin n := ⟨0, hn⟩
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let v : Fin n → EuclideanSpace ℂ (Fin n) := Function.update b i₀ (u • b i₀)
  refine ⟨v, ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [v, norm_smul, hu, hb.1 i₀]
    · simp [v, hi, hb.1 i]
  · dsimp only
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact absurd (hi.trans hj.symm) hij
    · subst hi; simp [v, hj, inner_smul_left, hb.2 hij]
    · subst hj; simp [v, hi, inner_smul_right, hb.2 hij]
    · simp [v, hi, hj, hb.2 hij]
  · have hΩ : standardComplexVolume n v = u := by
      dsimp only [v]
      rw [standardComplexVolume_update_smul, Function.update_eq_self]
      simp [b]
    have hmul : Complex.exp (-(θ : ℂ) * Complex.I) * u = 1 := by
      dsimp only [u]
      rw [← Complex.exp_add]
      simp
    rw [standardSpecialLagrangianForm_apply, hΩ, hmul, Complex.one_re]

/-- For $`n \ge 1` the special Lagrangian form of every phase has comass one
(Harvey–Lawson 1982, Theorem III.1.10). -/
theorem norm_standardSpecialLagrangianForm (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    ‖standardSpecialLagrangianForm n θ‖ = 1 := by
  refine le_antisymm (norm_standardSpecialLagrangianForm_le_one n θ) ?_
  obtain ⟨v, hv, hval⟩ := exists_orthonormal_complex_standardSpecialLagrangianForm_apply_eq_one hn θ
  have hle := (standardSpecialLagrangianForm n θ).le_opNorm v
  simpa [hv.1, hval] using hle

/-- Simp version of {name}`norm_standardSpecialLagrangianForm` for positive dimensions $`n + 1`. -/
@[simp]
theorem norm_standardSpecialLagrangianForm_succ (n : ℕ) (θ : ℝ) :
    ‖standardSpecialLagrangianForm (n + 1) θ‖ = 1 :=
  norm_standardSpecialLagrangianForm (n + 1) (Nat.succ_pos n) θ

/-! ### Characterization of special Lagrangian frames and planes -/

/-- For an {lean}`n`-tuple {lean}`v` in $`\mathbb{C}^n` with $`\|\Omega v\| \le 1`,
$`\varphi_{\theta} v = 1` if and only if its complex determinant $`\Omega v` equals $`e^{i\theta}`.
Holds in every dimension {lean}`n`, including $`n = 0`. -/
theorem standardSpecialLagrangianForm_apply_eq_one_iff_standardComplexVolume_eq (n : ℕ) (θ : ℝ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : ‖standardComplexVolume n v‖ ≤ 1) :
    standardSpecialLagrangianForm n θ v = 1 ↔
      standardComplexVolume n v = Complex.exp ((θ : ℂ) * Complex.I) := by
  set z : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v
  have hexp_mul :
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hexp_mul' :
      Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [mul_comm]
    exact hexp_mul
  refine ⟨fun hre ↦ ?_, fun hΩ ↦ ?_⟩
  · have hnorm_z : ‖z‖ ≤ 1 := by
      have hnorm : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by simp
      dsimp only [z]
      rw [norm_mul, hnorm, one_mul]
      exact hv
    have hre' : z.re = 1 := by simpa [standardSpecialLagrangianForm_apply, z] using hre
    have hz : z = 1 := by
      simpa [hre'] using (RCLike.re_eq_self_of_le (K := ℂ) (hnorm_z.trans_eq hre'.symm)).symm
    calc
      standardComplexVolume n v
        = Complex.exp ((θ : ℂ) * Complex.I) * z := by
            dsimp only [z]
            rw [← mul_assoc, hexp_mul, one_mul]
      _ = Complex.exp ((θ : ℂ) * Complex.I) := by rw [hz, mul_one]
  · rw [standardSpecialLagrangianForm_apply, hΩ, hexp_mul', Complex.one_re]

/-- The equality planes of the special Lagrangian form: a real-orthonormal ordered frame {lean}`v`
of {lean}`n` vectors in $`\mathbb{C}^n` satisfies $`\varphi_{\theta} v = 1` exactly when it spans a
Lagrangian plane ($`\operatorname{Im} \langle v_i, v_j \rangle_{\mathbb{C}} = 0` for all $`i, j`),
$`\operatorname{Im}(e^{-i\theta} \Omega v) = 0`, and the orientation is positive,
$`\operatorname{Re}(e^{-i\theta} \Omega v) > 0` (Harvey–Lawson 1982, Cor. III.1.11; Joyce 2005,
Propositions 2.3 and 2.4). Holds for every {lean}`n`, including $`n = 0`. -/
theorem specialLagrangianFrame_iff (n : ℕ) (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) (hv : Orthonormal ℝ v) :
    standardSpecialLagrangianForm n θ v = 1 ↔
      (∀ i j, (inner ℂ (v i) (v j)).im = 0) ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).im = 0 ∧
      0 < (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).re := by
  set z : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v with hz_def
  have hnorm_exp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by simp
  refine ⟨fun h1 ↦ ?_, fun ⟨hlag, him, hpos⟩ ↦ ?_⟩
  · have hΩ :=
      (standardSpecialLagrangianForm_apply_eq_one_iff_standardComplexVolume_eq n θ
        (norm_standardComplexVolume_apply_le_one n fun i ↦ (hv.1 i).le)).mp h1
    have hnorm_Ω : ‖standardComplexVolume n v‖ = 1 := by
      rw [hΩ]
      exact Complex.norm_exp_ofReal_mul_I θ
    have hz : z = 1 := by
      rw [hz_def, hΩ, ← Complex.exp_add]
      simp
    exact ⟨(norm_standardComplexVolume_apply_eq_one_iff n hv).mp hnorm_Ω,
      by simp [hz], by simp [hz]⟩
  · have hnorm_Ω : ‖standardComplexVolume n v‖ = 1 :=
      (norm_standardComplexVolume_apply_eq_one_iff n hv).mpr hlag
    have hnorm_z : ‖z‖ = 1 := by
      rw [hz_def, norm_mul, hnorm_exp, hnorm_Ω, mul_one]
    rw [standardSpecialLagrangianForm_apply, ← hz_def]
    simpa [abs_of_pos hpos, hnorm_z] using Complex.abs_re_eq_norm.mpr him

/-- *Calibrated-plane criterion for arbitrary linearly independent frames*: an
$`\mathbb{R}`-linearly independent {lean}`n`-frame {lean}`v` in $`\mathbb{C}^n` achieves equality
$`\varphi_{\theta} v = \|v_1 \land \cdots \land v_n\|` in the calibration inequality if and only if
$`\operatorname{Im} \langle v_i, v_j \rangle_{\mathbb{C}} = 0` for all $`i, j`,
$`\operatorname{Im}(e^{-i\theta} \Omega v) = 0`, and
$`0 < \operatorname{Re}(e^{-i\theta} \Omega v)`. -/
theorem standardSpecialLagrangianForm_apply_eq_norm_ιMulti_iff (n : ℕ) (θ : ℝ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : LinearIndependent ℝ v) :
    standardSpecialLagrangianForm n θ v = ‖exteriorPower.ιMulti ℝ n v‖ ↔
      (∀ i j, (⟪v i, v j⟫_ℂ).im = 0) ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).im = 0 ∧
      0 < (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).re := by
  obtain ⟨u, hu_orth, hspan, hι⟩ :=
    exteriorPower.exists_orthonormal_span_eq_and_ιMulti_eq_norm_smul hv
  have hdet_pos : 0 < ‖exteriorPower.ιMulti ℝ n v‖ :=
    norm_pos_iff.mpr ((exteriorPower.ιMulti_ne_zero_iff v).mpr hv)
  have hΩ_scale : standardComplexVolume n v =
      (‖exteriorPower.ιMulti ℝ n v‖ : ℂ) * standardComplexVolume n u := by
    have h := congrArg
      (exteriorPower.alternatingMapLinearEquiv (standardComplexVolume n).toAlternatingMap) hι
    simpa [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Complex.real_smul] using h
  have hz_scale :
      Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v =
        (‖exteriorPower.ιMulti ℝ n v‖ : ℂ) *
          (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n u) := by
    rw [hΩ_scale]; ring
  have hlag_iff : (∀ i j, (⟪v i, v j⟫_ℂ).im = 0) ↔ ∀ i j, (⟪u i, u j⟫_ℂ).im = 0 :=
    ⟨fun h i j ↦ (Pairwise.range_pairwise (f := v) fun a b _ ↦ h a b).im_inner_eq_zero_of_mem_span
        (hspan ▸ Submodule.subset_span (Set.mem_range_self i))
        (hspan ▸ Submodule.subset_span (Set.mem_range_self j)),
      fun h i j ↦ (Pairwise.range_pairwise (f := u) fun a b _ ↦ h a b).im_inner_eq_zero_of_mem_span
        (hspan.symm ▸ Submodule.subset_span (Set.mem_range_self i))
        (hspan.symm ▸ Submodule.subset_span (Set.mem_range_self j))⟩
  have hφ_scale : standardSpecialLagrangianForm n θ v =
      ‖exteriorPower.ιMulti ℝ n v‖ * standardSpecialLagrangianForm n θ u := by
    rw [standardSpecialLagrangianForm_apply, standardSpecialLagrangianForm_apply, hz_scale,
      Complex.re_ofReal_mul]
  have him_iff :
      (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).im = 0 ↔
        (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n u).im = 0 := by
    rw [hz_scale, Complex.im_ofReal_mul, mul_eq_zero_iff_left hdet_pos.ne']
  have hre_iff :
      0 < (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n v).re ↔
        0 < (Complex.exp (-(θ : ℂ) * Complex.I) * standardComplexVolume n u).re := by
    rw [hz_scale, Complex.re_ofReal_mul, mul_pos_iff_of_pos_left hdet_pos]
  rw [hφ_scale, mul_eq_left₀ hdet_pos.ne', specialLagrangianFrame_iff n θ u hu_orth,
    hlag_iff, him_iff, hre_iff]

end TauCeti

end
