/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Basic.Complex.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Complex
import TauCeti.Topology.Algebra.Support.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The nonnegative Laplacian on complex functions

On a Riemannian manifold, the nonnegative Laplacian of a complex function $`u` is
$`\Delta u = -(\Delta_g(\operatorname{Re} u) + i \Delta_g(\operatorname{Im} u))`
({forward}`TauCeti.Manifold.complexNegLaplacian`), where
$`\Delta_g = \operatorname{div} \circ \operatorname{grad}` is
{name}`TauCeti.Manifold.laplaceBeltrami`. The pointwise Hermitian pairing of the differentials
({forward}`TauCeti.Manifold.gradientPairing`) is
$`\langle dv, du\rangle_g = g(\nabla \operatorname{Re} v, \nabla \operatorname{Re} u) + g(\nabla \operatorname{Im} v, \nabla \operatorname{Im} u) + i (g(\nabla \operatorname{Re} v, \nabla \operatorname{Im} u) - g(\nabla \operatorname{Im} v, \nabla \operatorname{Re} u))`,
conjugate-linear in $`v`.

On a manifold without boundary, Green's formula reads
$`\int \operatorname{conj}(v) \Delta u \, dV = \int \langle dv, du\rangle_g \, dV` for a $`C^2`
function $`u` and a $`C^1` function $`v`, one of them compactly supported
({forward}`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian`), and hence
$`\int \operatorname{conj}(v) \Delta u \, dV = \int \operatorname{conj}(\Delta v) u \, dV` when both
are $`C^2` and one of them is compactly supported
({forward}`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian_right_eq_left`).

## Main definitions

* {forward}`TauCeti.Manifold.complexNegLaplacian` applied to $`I` and $`u`: the nonnegative
  Laplacian $`-\operatorname{div} \operatorname{grad}` of a complex function, applied to its real
  and imaginary parts.
* {forward}`TauCeti.Manifold.gradientPairing` applied to $`I`, $`v` and $`u`: the pointwise
  Hermitian pairing $`\langle dv, du\rangle_g`.

## Main results

* {forward}`TauCeti.Manifold.complexNegLaplacian_add`,
  {forward (full := TauCeti.Manifold.complexNegLaplacian_smul)}`complexNegLaplacian_smul`,
  {forward (full := TauCeti.Manifold.complexNegLaplacian_neg)}`complexNegLaplacian_neg`,
  {forward (full := TauCeti.Manifold.complexNegLaplacian_sub)}`complexNegLaplacian_sub`: complex
  linearity on $`C^2` functions;
  {forward (full := TauCeti.Manifold.complexNegLaplacian_conj)}`complexNegLaplacian_conj`:
  commutation with complex conjugation. Each has a form assuming only $`C^2` regularity at the
  point:
  {forward}`TauCeti.Manifold.complexNegLaplacian_add_of_contMDiffAt`,
  {forward}`TauCeti.Manifold.complexNegLaplacian_smul_of_contMDiffAt`,
  {forward}`TauCeti.Manifold.complexNegLaplacian_neg_of_contMDiffAt`,
  {forward}`TauCeti.Manifold.complexNegLaplacian_sub_of_contMDiffAt` and
  {forward}`TauCeti.Manifold.complexNegLaplacian_conj_of_contMDiffAt`.
  {forward (full := TauCeti.Manifold.complexNegLaplacian_const)}`complexNegLaplacian_const`:
  constants are killed.
* {forward}`TauCeti.Manifold.contMDiff_complexNegLaplacian`,
  {forward (full := TauCeti.Manifold.continuous_complexNegLaplacian)}`continuous_complexNegLaplacian`,
  {forward}`HasCompactSupport.complexNegLaplacian`: like
  {name (full := TauCeti.Manifold.laplaceBeltrami)}`laplaceBeltrami`, the nonnegative Laplacian
  loses two derivatives and preserves compact support.
* {forward}`TauCeti.Manifold.gradientPairing_add_left`,
  {forward (full := TauCeti.Manifold.gradientPairing_add_right)}`gradientPairing_add_right`,
  {forward (full := TauCeti.Manifold.gradientPairing_smul_left)}`gradientPairing_smul_left`,
  {forward (full := TauCeti.Manifold.gradientPairing_smul_right)}`gradientPairing_smul_right`: the
  pairing is conjugate-linear in $`v` and linear in $`u` at points where the functions are
  differentiable.
* {forward}`TauCeti.Manifold.gradientPairing_self`:
  $`\langle du, du\rangle_g = |\nabla \operatorname{Re} u|^2 + |\nabla \operatorname{Im} u|^2`.
* {forward}`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian`: Green's formula.
* {forward}`TauCeti.Manifold.integral_conj_mul_complexNegLaplacian_right_eq_left`: symmetry of
  $`\Delta`.

## References

* A. Grigor'yan, _Heat Kernel and Analysis on Manifolds_, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3 (the Laplace operator and Green's formula).
-/

public section

noncomputable section

open Bundle MeasureTheory ComplexConjugate
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section GradientPairing

variable [IsManifold I 1 M]

/-- The pointwise Hermitian pairing $`\langle dv, du\rangle_g` of the differentials of two complex
functions, conjugate-linear in {lean}`v`:
$`g(\nabla \operatorname{Re} v, \nabla \operatorname{Re} u) + g(\nabla \operatorname{Im} v, \nabla \operatorname{Im} u)`
plus $`i` times
$`g(\nabla \operatorname{Re} v, \nabla \operatorname{Im} u) - g(\nabla \operatorname{Im} v, \nabla \operatorname{Re} u)`.
-/
def gradientPairing (v u : M → ℂ) (x : M) : ℂ :=
  ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
      inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) : ℝ) : ℂ) +
    Complex.I *
      ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) : ℝ) : ℂ)

/-- Unfolding {name}`gradientPairing` into inner products of the gradients of the real and imaginary
parts. -/
theorem gradientPairing_def (v u : M → ℂ) (x : M) :
    gradientPairing I v u x =
      ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
          inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) : ℝ) :
        ℂ) + Complex.I *
        ((inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
          inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) : ℝ) :
        ℂ) := by
  rw [gradientPairing]

/-- The real part of $`\langle dv, du\rangle_g` is
$`g(\nabla \operatorname{Re} v, \nabla \operatorname{Re} u) + g(\nabla \operatorname{Im} v, \nabla \operatorname{Im} u)`.
-/
@[simp]
theorem re_gradientPairing (v u : M → ℂ) (x : M) :
    (gradientPairing I v u x).re =
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).re) x) +
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).im) x) := by
  simp [gradientPairing_def]

/-- The imaginary part of $`\langle dv, du\rangle_g` is
$`g(\nabla \operatorname{Re} v, \nabla \operatorname{Im} u) - g(\nabla \operatorname{Im} v, \nabla \operatorname{Re} u)`.
-/
@[simp]
theorem im_gradientPairing (v u : M → ℂ) (x : M) :
    (gradientPairing I v u x).im =
      inner ℝ (mgradient I (fun y ↦ (v y).re) x) (mgradient I (fun y ↦ (u y).im) x) -
        inner ℝ (mgradient I (fun y ↦ (v y).im) x) (mgradient I (fun y ↦ (u y).re) x) := by
  simp [gradientPairing_def]

/-- The pairing is Hermitian:
$`\operatorname{conj} \langle du, dv\rangle_g = \langle dv, du\rangle_g`. -/
@[simp]
theorem conj_gradientPairing (v u : M → ℂ) (x : M) :
    conj (gradientPairing I u v x) = gradientPairing I v u x := by
  have h₁ := real_inner_comm (mgradient I (fun y ↦ (u y).re) x) (mgradient I (fun y ↦ (v y).re) x)
  have h₂ := real_inner_comm (mgradient I (fun y ↦ (u y).im) x) (mgradient I (fun y ↦ (v y).im) x)
  have h₃ := real_inner_comm (mgradient I (fun y ↦ (u y).re) x) (mgradient I (fun y ↦ (v y).im) x)
  have h₄ := real_inner_comm (mgradient I (fun y ↦ (u y).im) x) (mgradient I (fun y ↦ (v y).re) x)
  apply Complex.ext
  · simp only [Complex.conj_re, re_gradientPairing]
    linarith
  · simp only [Complex.conj_im, im_gradientPairing]
    linarith

/-- $`\langle du, du\rangle_g = |\nabla \operatorname{Re} u|^2 + |\nabla \operatorname{Im} u|^2`, a
nonnegative real number. -/
theorem gradientPairing_self (u : M → ℂ) (x : M) :
    gradientPairing I u u x =
      ((‖mgradient I (fun y ↦ (u y).re) x‖ ^ 2 + ‖mgradient I (fun y ↦ (u y).im) x‖ ^ 2 : ℝ) :
        ℂ) := by
  apply Complex.ext <;> simp only [re_gradientPairing, im_gradientPairing, Complex.ofReal_re,
    Complex.ofReal_im, real_inner_self_eq_norm_sq, real_inner_comm, sub_self]

/-- The pairing is additive in its second argument at a point where both functions are
differentiable. -/
theorem gradientPairing_add_right (v : M → ℂ) {u w : M → ℂ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x) (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w x) :
    gradientPairing I v (u + w) x = gradientPairing I v u x + gradientPairing I v w x := by
  have hre : mgradient I (fun y ↦ ((u + w) y).re) x =
      mgradient I (fun y ↦ (u y).re) x + mgradient I (fun y ↦ (w y).re) x := by
    simp only [Pi.add_apply, Complex.add_re]
    exact mgradient_add_apply hu.re hw.re
  have him : mgradient I (fun y ↦ ((u + w) y).im) x =
      mgradient I (fun y ↦ (u y).im) x + mgradient I (fun y ↦ (w y).im) x := by
    simp only [Pi.add_apply, Complex.add_im]
    exact mgradient_add_apply hu.im hw.im
  apply Complex.ext <;> simp only [re_gradientPairing, im_gradientPairing, Complex.add_re,
    Complex.add_im, hre, him, inner_add_right] <;> ring

/-- The pairing is linear over $`\mathbb{C}` in its second argument at a point where the function is
differentiable. -/
theorem gradientPairing_smul_right (v : M → ℂ) (c : ℂ) {u : M → ℂ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x) :
    gradientPairing I v (c • u) x = c * gradientPairing I v u x := by
  have hre : mgradient I (fun y ↦ ((c • u) y).re) x =
      c.re • mgradient I (fun y ↦ (u y).re) x - c.im • mgradient I (fun y ↦ (u y).im) x := by
    rw [Complex.re_comp_smul, mgradient_add_apply (hu.re.const_smul _) (hu.im.const_smul _),
      mgradient_smul, mgradient_smul]
    simp [sub_eq_add_neg]
  have him : mgradient I (fun y ↦ ((c • u) y).im) x =
      c.re • mgradient I (fun y ↦ (u y).im) x + c.im • mgradient I (fun y ↦ (u y).re) x := by
    rw [Complex.im_comp_smul, mgradient_add_apply (hu.im.const_smul _) (hu.re.const_smul _),
      mgradient_smul, mgradient_smul]
    simp
  apply Complex.ext <;> simp only [re_gradientPairing, im_gradientPairing, Complex.mul_re,
    Complex.mul_im, hre, him, inner_add_right, inner_sub_right, inner_smul_right] <;> ring

/-- The pairing is additive in its first argument at a point where both functions are
differentiable. -/
theorem gradientPairing_add_left {v w : M → ℂ} {x : M} (hv : MDifferentiableAt I 𝓘(ℝ, ℂ) v x)
    (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w x) (u : M → ℂ) :
    gradientPairing I (v + w) u x = gradientPairing I v u x + gradientPairing I w u x := by
  rw [← conj_gradientPairing, gradientPairing_add_right I u hv hw, map_add, conj_gradientPairing,
    conj_gradientPairing]

/-- The pairing is conjugate-linear in its first argument at a point where the function is
differentiable. -/
theorem gradientPairing_smul_left (c : ℂ) {v : M → ℂ} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ, ℂ) v x) (u : M → ℂ) :
    gradientPairing I (c • v) u x = conj c * gradientPairing I v u x := by
  rw [← conj_gradientPairing, gradientPairing_smul_right I u c hv, map_mul, conj_gradientPairing]

end GradientPairing

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The nonnegative Laplacian $`\Delta u = -\operatorname{div} \operatorname{grad} u` of a complex
function on a Riemannian manifold: minus {name}`laplaceBeltrami` applied to the real and imaginary
parts. -/
def complexNegLaplacian (u : M → ℂ) (x : M) : ℂ :=
  -((laplaceBeltrami I (fun y ↦ (u y).re) x : ℂ) +
    Complex.I * (laplaceBeltrami I (fun y ↦ (u y).im) x : ℂ))

/-- Unfolding {name}`complexNegLaplacian` into the Laplace–Beltrami operator of the real and
imaginary parts. -/
theorem complexNegLaplacian_def (u : M → ℂ) (x : M) :
    complexNegLaplacian I u x =
      -((laplaceBeltrami I (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (laplaceBeltrami I (fun y ↦ (u y).im) x : ℂ)) := by
  rw [complexNegLaplacian]

/-- The real part of $`\Delta u` is $`-\Delta_g(\operatorname{Re} u)`. -/
@[simp]
theorem re_complexNegLaplacian (u : M → ℂ) (x : M) :
    (complexNegLaplacian I u x).re = -laplaceBeltrami I (fun y ↦ (u y).re) x := by
  simp [complexNegLaplacian_def]

/-- The imaginary part of $`\Delta u` is $`-\Delta_g(\operatorname{Im} u)`. -/
@[simp]
theorem im_complexNegLaplacian (u : M → ℂ) (x : M) :
    (complexNegLaplacian I u x).im = -laplaceBeltrami I (fun y ↦ (u y).im) x := by
  simp [complexNegLaplacian_def]

/-- The nonnegative Laplacian vanishes on constants. -/
@[simp]
theorem complexNegLaplacian_const (c : ℂ) (x : M) :
    complexNegLaplacian I (fun _ ↦ c) x = 0 := by
  simp [complexNegLaplacian_def]

/-- The nonnegative Laplacian is additive at a point where both functions are $`C^2`. -/
theorem complexNegLaplacian_add_of_contMDiffAt {u v : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) 2 u x) (hv : ContMDiffAt I 𝓘(ℝ, ℂ) 2 v x) :
    complexNegLaplacian I (u + v) x = complexNegLaplacian I u x + complexNegLaplacian I v x := by
  have hre : (fun y ↦ ((u + v) y).re) = (fun y ↦ (u y).re) + fun y ↦ (v y).re := by
    funext y; simp
  have him : (fun y ↦ ((u + v) y).im) = (fun y ↦ (u y).im) + fun y ↦ (v y).im := by
    funext y; simp
  apply Complex.ext <;> simp only [re_complexNegLaplacian, im_complexNegLaplacian,
    Complex.add_re, Complex.add_im, hre, him,
    laplaceBeltrami_add_of_contMDiffAt I (hu.re) (hv.re),
    laplaceBeltrami_add_of_contMDiffAt I (hu.im) (hv.im)] <;> ring

/-- The nonnegative Laplacian is additive on $`C^2` functions. -/
theorem complexNegLaplacian_add {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (x : M) :
    complexNegLaplacian I (u + v) x = complexNegLaplacian I u x + complexNegLaplacian I v x :=
  complexNegLaplacian_add_of_contMDiffAt I (hu x) (hv x)

/-- The nonnegative Laplacian commutes with multiplication by a complex scalar at a point where
the function is $`C^2`. -/
theorem complexNegLaplacian_smul_of_contMDiffAt (c : ℂ) {u : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) 2 u x) :
    complexNegLaplacian I (c • u) x = c * complexNegLaplacian I u x := by
  have hsm (a : ℝ) {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
      ContMDiffAt I 𝓘(ℝ) 2 (a • f) x := by
    simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def] using contMDiffAt_const.mul hf
  have hsr := laplaceBeltrami_add_of_contMDiffAt I (hsm c.re (hu.re)) (hsm (-c.im) (hu.im))
  have hsi := laplaceBeltrami_add_of_contMDiffAt I (hsm c.re (hu.im)) (hsm c.im (hu.re))
  apply Complex.ext <;>
    simp only [re_complexNegLaplacian, im_complexNegLaplacian, Complex.mul_re, Complex.mul_im]
  · rw [Complex.re_comp_smul, hsr, laplaceBeltrami_smul_of_contMDiffAt I _ (hu.re),
      laplaceBeltrami_smul_of_contMDiffAt I _ (hu.im)]
    ring
  · rw [Complex.im_comp_smul, hsi, laplaceBeltrami_smul_of_contMDiffAt I _ (hu.im),
      laplaceBeltrami_smul_of_contMDiffAt I _ (hu.re)]
    ring

/-- The nonnegative Laplacian commutes with multiplication by a complex scalar on $`C^2`
functions. -/
theorem complexNegLaplacian_smul (c : ℂ) {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (c • u) x = c * complexNegLaplacian I u x :=
  complexNegLaplacian_smul_of_contMDiffAt I c (hu x)

/-- The nonnegative Laplacian commutes with negation at a point where the function is $`C^2`. -/
theorem complexNegLaplacian_neg_of_contMDiffAt {u : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) 2 u x) :
    complexNegLaplacian I (-u) x = -complexNegLaplacian I u x := by
  simpa using complexNegLaplacian_smul_of_contMDiffAt I (-1) hu

/-- The nonnegative Laplacian commutes with negation on $`C^2` functions. -/
theorem complexNegLaplacian_neg {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (-u) x = -complexNegLaplacian I u x :=
  complexNegLaplacian_neg_of_contMDiffAt I (hu x)

/-- The nonnegative Laplacian commutes with subtraction at a point where both functions are
$`C^2`. -/
theorem complexNegLaplacian_sub_of_contMDiffAt {u v : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) 2 u x) (hv : ContMDiffAt I 𝓘(ℝ, ℂ) 2 v x) :
    complexNegLaplacian I (u - v) x = complexNegLaplacian I u x - complexNegLaplacian I v x := by
  have hv' : ContMDiffAt I 𝓘(ℝ, ℂ) 2 (-v) x := hv.neg
  rw [sub_eq_add_neg, complexNegLaplacian_add_of_contMDiffAt I hu hv',
    complexNegLaplacian_neg_of_contMDiffAt I hv, sub_eq_add_neg]

/-- The nonnegative Laplacian commutes with subtraction on $`C^2` functions. -/
theorem complexNegLaplacian_sub {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v) (x : M) :
    complexNegLaplacian I (u - v) x = complexNegLaplacian I u x - complexNegLaplacian I v x :=
  complexNegLaplacian_sub_of_contMDiffAt I (hu x) (hv x)

/-- The nonnegative Laplacian commutes with complex conjugation at a point where the function is
$`C^2`. -/
theorem complexNegLaplacian_conj_of_contMDiffAt {u : M → ℂ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℂ) 2 u x) :
    complexNegLaplacian I (fun y ↦ conj (u y)) x = conj (complexNegLaplacian I u x) := by
  apply Complex.ext <;> simp only [re_complexNegLaplacian, im_complexNegLaplacian,
    Complex.conj_re, Complex.conj_im]
  rw [← Pi.neg_def,
    I.laplaceBeltrami_neg_of_mdifferentiableAt_mgradient (mdifferentiableAt_mgradient hu.im)]

/-- The nonnegative Laplacian commutes with complex conjugation on $`C^2` functions. -/
theorem complexNegLaplacian_conj {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (x : M) :
    complexNegLaplacian I (fun y ↦ conj (u y)) x = conj (complexNegLaplacian I u x) :=
  complexNegLaplacian_conj_of_contMDiffAt I (hu x)

/-- The nonnegative Laplacian of a compactly supported function is compactly supported. -/
protected theorem _root_.HasCompactSupport.complexNegLaplacian {u : M → ℂ}
    (hu : HasCompactSupport u) : HasCompactSupport (complexNegLaplacian I u) := by
  have hre := (hu.re.laplaceBeltrami I).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  have him := (hu.im.laplaceBeltrami I).comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  convert (hre.add (him.mul_left (f := fun _ ↦ Complex.I))).neg using 1
  funext x
  simp [complexNegLaplacian_def]

variable {I} in
/-- On a $`C^m` manifold with a $`C^k` Riemannian metric, the nonnegative Laplacian of a
$`C^{n + 2}` complex function is $`C^n` when $`n + 2 \le m` and $`n + 1 \le k`. -/
theorem contMDiff_complexNegLaplacian {n m k : ℕ∞ω} [IsManifold I m M]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) (n + 2) u) :
    ContMDiff I 𝓘(ℝ, ℂ) n (complexNegLaplacian I u) := by
  have hre := Complex.ofRealCLM.contDiff.comp_contMDiff (contMDiff_laplaceBeltrami hm hk hu.re)
  have him := ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
    Complex.ofRealCLM).contDiff.comp_contMDiff (contMDiff_laplaceBeltrami hm hk hu.im)
  convert (hre.add him).neg using 1
  funext x
  simp [complexNegLaplacian_def]

variable {I} in
/-- For a $`C^1` Riemannian metric, the nonnegative Laplacian of a $`C^2` complex function is
continuous. -/
theorem continuous_complexNegLaplacian {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) :
    Continuous (complexNegLaplacian I u) :=
  (contMDiff_complexNegLaplacian (n := 0) (m := 2) (k := 1) (by simp) (by simp)
    (by simpa using hu)).continuous

section Green

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Green's first identity for real functions, with compact support on either side, together
with the integrability of both integrands. -/
private theorem real_green {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hfg : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x ↦ f x * laplaceBeltrami I g x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x)) (riemannianVolume I M) ∧
      ∫ x, f x * laplaceBeltrami I g x ∂riemannianVolume I M =
        -∫ x, inner ℝ (mgradient I f x) (mgradient I g x) ∂riemannianVolume I M := by
  have hcont₁ := hf.continuous.mul (continuous_laplaceBeltrami hg)
  have hcont₂ := continuous_inner_mgradient hf (hg.of_le (by norm_num))
  rcases hfg with hfc | hgc
  · exact ⟨hcont₁.integrable_of_hasCompactSupport hfc.mul_right,
      hcont₂.integrable_of_hasCompactSupport (hfc.inner_mgradient _),
      integral_mul_laplaceBeltrami hf hfc hg⟩
  · have hic : HasCompactSupport fun x ↦ inner ℝ (mgradient I f x) (mgradient I g x) := by
      simpa only [real_inner_comm] using hgc.inner_mgradient (mgradient I f)
    exact ⟨hcont₁.integrable_of_hasCompactSupport (hgc.laplaceBeltrami I).mul_left,
      hcont₂.integrable_of_hasCompactSupport hic,
      integral_mul_laplaceBeltrami_of_hasCompactSupport_right hf hg hgc⟩

/-- *Green's formula* for the nonnegative Laplacian on a manifold without boundary: for a $`C^2`
function {lean}`u` and a $`C^1` function {lean}`v`, one of which has compact support,
$`\int \operatorname{conj}(v) \Delta u \, dV = \int \langle dv, du\rangle_g \, dV`. -/
theorem integral_conj_mul_complexNegLaplacian {u v : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) 1 v) (hvu : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, conj (v x) * complexNegLaplacian I u x ∂riemannianVolume I M =
      ∫ x, gradientPairing I v u x ∂riemannianVolume I M := by
  obtain ⟨h₁, h₁', e₁⟩ := real_green I (hv.re) (hu.re) (hvu.imp (·.re) (·.re))
  obtain ⟨h₂, h₂', e₂⟩ := real_green I (hv.im) (hu.im) (hvu.imp (·.im) (·.im))
  obtain ⟨h₃, h₃', e₃⟩ := real_green I (hv.re) (hu.im) (hvu.imp (·.re) (·.im))
  obtain ⟨h₄, h₄', e₄⟩ := real_green I (hv.im) (hu.re) (hvu.imp (·.im) (·.re))
  have hLre (x : M) : (conj (v x) * complexNegLaplacian I u x).re =
      -((v x).re * laplaceBeltrami I (fun y ↦ (u y).re) x +
        (v x).im * laplaceBeltrami I (fun y ↦ (u y).im) x) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_complexNegLaplacian,
      im_complexNegLaplacian]
    ring
  have hLim (x : M) : (conj (v x) * complexNegLaplacian I u x).im =
      -((v x).re * laplaceBeltrami I (fun y ↦ (u y).im) x -
        (v x).im * laplaceBeltrami I (fun y ↦ (u y).re) x) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, re_complexNegLaplacian,
      im_complexNegLaplacian]
    ring
  have hL : Integrable (fun x ↦ conj (v x) * complexNegLaplacian I u x) (riemannianVolume I M) := by
    refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex, hLre]
      exact (h₁.add h₂).neg
    · simp only [RCLike.im_to_complex, hLim]
      exact (h₃.sub h₄).neg
  have hR : Integrable (gradientPairing I v u) (riemannianVolume I M) := by
    refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex, re_gradientPairing]
      exact h₁'.add h₂'
    · simp only [RCLike.im_to_complex, im_gradientPairing]
      exact h₃'.sub h₄'
  apply Complex.ext
  · have hLi := integral_re hL
    have hRi := integral_re hR
    simp only [RCLike.re_to_complex, hLre, re_gradientPairing] at hLi hRi
    rw [← hLi, ← hRi, integral_neg, integral_add h₁ h₂, integral_add h₁' h₂', e₁, e₂]
    ring
  · have hLi := integral_im hL
    have hRi := integral_im hR
    simp only [RCLike.im_to_complex, hLim, im_gradientPairing] at hLi hRi
    rw [← hLi, ← hRi, integral_neg, integral_sub h₃ h₄, integral_sub h₃' h₄', e₃, e₄]
    ring

/-- The nonnegative Laplacian is symmetric on a manifold without boundary: for $`C^2` functions
{lean}`u` and {lean}`v`, one of which has compact support,
$`\int \operatorname{conj}(v) \Delta u \, dV = \int \operatorname{conj}(\Delta v) u \, dV`. -/
theorem integral_conj_mul_complexNegLaplacian_right_eq_left {u v : M → ℂ}
    (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (hv : ContMDiff I 𝓘(ℝ, ℂ) 2 v)
    (hvu : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, conj (v x) * complexNegLaplacian I u x ∂riemannianVolume I M =
      ∫ x, conj (complexNegLaplacian I v x) * u x ∂riemannianVolume I M := by
  have h₁ := integral_conj_mul_complexNegLaplacian I hu (hv.of_le (by norm_num)) hvu
  have h₂ := integral_conj_mul_complexNegLaplacian I hv (hu.of_le (by norm_num)) hvu.symm
  have h₃ : ∫ x, conj (complexNegLaplacian I v x) * u x ∂riemannianVolume I M =
      conj (∫ x, conj (u x) * complexNegLaplacian I v x ∂riemannianVolume I M) := by
    rw [← integral_conj]
    simp only [map_mul, Complex.conj_conj, mul_comm]
  rw [h₁, h₃, h₂, ← integral_conj]
  simp

end Green

end TauCeti.Manifold
