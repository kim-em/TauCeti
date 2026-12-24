/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.FlatTorus

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoPiMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: harmonic representatives, Green operator and primitive selector on the flat torus

On the flat two-torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` ({lean}`TauCeti.FlatTorus 2`), with its
flat metric and standard orientation, consider the Fourier mode
$`\eta = \cos(2\pi x_0) \, dx_0 \land dx_1` ({forward}`TauCeti.FlatTorus.cosVolumeForm`) and the
one-form $`(2\pi)^{-1} \sin(2\pi x_0) \, dx_1` ({forward}`TauCeti.FlatTorus.sinDxOne`). By the
computations of {module}`TauCeti.Geometry.Manifold.Riemannian.FlatTorus.CoordinateForm`,
$`\Delta \eta = 4\pi^2 \eta` ({forward}`TauCeti.FlatTorus.hodgeLaplacian_cosVolumeForm`), and
$`\eta = d((2\pi)^{-1} \sin(2\pi x_0) \, dx_1)` is exact
({forward}`TauCeti.FlatTorus.mextDerivₗ_sinDxOne`), so its harmonic part vanishes
({forward}`TauCeti.FlatTorus.harmonicProjectionTop_cosVolumeForm`). Hence the Green operator of
{module}`TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree` is $`G \eta = (4\pi^2)^{-1} \eta`
({forward}`TauCeti.FlatTorus.greenOperatorTop_cosVolumeForm`), and the primitive selector
$`S = d^* \circ G` gives the coexact primitive

$`S \eta = d^*((4\pi^2)^{-1} \eta) = (2\pi)^{-1} \sin(2\pi x_0) \, dx_1`

({forward}`TauCeti.FlatTorus.primitiveSelectorTop_cosVolumeForm`). Its exterior derivative is
$`\eta` ({forward}`TauCeti.FlatTorus.mextDerivₗ_sinDxOne`), so $`d(S \eta) = \eta`. With the
codifferential's sign convention $`S \eta` is thus a primitive of $`\eta`; with the opposite sign it
would be $`-(2\pi)^{-1} \sin(2\pi x_0) \, dx_1`, whose exterior derivative is $`-\eta`. In the
angles $`\theta = 2\pi x_0`, $`\varphi = 2\pi x_1` the form $`\eta` is
$`(4\pi^2)^{-1} \cos\theta \, d\theta \land d\varphi` and $`S \eta` is
$`(4\pi^2)^{-1} \sin\theta \, d\varphi`, which is the corresponding statement on
$`(\mathbb{R} / 2\pi\mathbb{Z})^2` after rescaling to $`\mathbb{R}^2 / \mathbb{Z}^2`.

Since $`\cos(2\pi x_0) \, dx_0 \land dx_1` is exact and $`dx_0 \land dx_1` is harmonic, the harmonic
projection of $`(1 + s \cos(2\pi x_0)) \, dx_0 \land dx_1`
({forward_lean}`TauCeti.FlatTorus.oneAddMulCosVolumeForm s`) is $`dx_0 \land dx_1` for every $`s`
({forward}`TauCeti.FlatTorus.harmonicProjectionTop_oneAddMulCosVolumeForm`). So along the path of
area forms $`(1 + (t / 2) \cos(2\pi x_0)) \, dx_0 \land dx_1`, $`|t| < 2`, the harmonic part is
constant, the hypothesis of Moser's argument, while along $`(1 + t) dx_0 \land dx_1` it is
$`(1 + t) dx_0 \land dx_1` ({name}`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`).

In degree one, the closed form $`(1 + \cos(2\pi x_0)) \, dx_0`
({forward}`TauCeti.FlatTorus.oneAddCosDxZero`) is $`dx_0 + d((2\pi)^{-1} \sin(2\pi x_0))`
({forward}`TauCeti.FlatTorus.oneAddCosDxZero_eq_add_mextDerivₗ`), so it is cohomologous to the
harmonic form $`dx_0`, which is its harmonic projection
({forward}`TauCeti.FlatTorus.harmonicProjection_oneAddCosDxZero`). The harmonic representative is
unique, but the closed representatives are not, even up to finitely many parameters: in positive
dimension the exact one-forms $`\cos(2\pi j x_0) \, dx_0 = d((2\pi j)^{-1} \sin(2\pi j x_0))`,
$`j \ge 1`, are eigenforms of the Hodge Laplacian for distinct eigenvalues $`4\pi^2j^2`, so the
exact one-forms form an infinite-dimensional space
({forward}`TauCeti.FlatTorus.not_finiteDimensional_exactForms_one`). On the flat circle
$`\mathbb{R} / \mathbb{Z}` every one-form is closed ({name}`TauCeti.mem_closedForms_top`) and
$`d^*(g \, dx) = -g'` ({name}`TauCeti.FlatTorus.codifferential_funDx`); the closed and coclosed
one-forms are the constant forms ({name}`TauCeti.FlatTorus.harmonicForms_eq_range_constForm`), that
is the constant multiples $`c \, dx` ({name}`TauCeti.FlatTorus.funDx_const`), a line, as
$`b_1(S^1) = 1` predicts. Without the coclosed condition every de Rham class of one-forms on the
circle has an infinite-dimensional affine space of representatives.

## Main definitions

* {forward}`TauCeti.FlatTorus.cosVolumeForm`: the two-form $`\cos(2\pi x_0) \, dx_0 \land dx_1`.
* {forward}`TauCeti.FlatTorus.sinDxOne`: the one-form $`(2\pi)^{-1} \sin(2\pi x_0) \, dx_1`.
* {forward_lean}`TauCeti.FlatTorus.oneAddMulCosVolumeForm s`: the two-form
  $`(1 + s \cos(2\pi x_0)) \, dx_0 \land dx_1`.
* {forward}`TauCeti.FlatTorus.oneAddCosDxZero`: the one-form $`(1 + \cos(2\pi x_0)) \, dx_0`.
* {forward}`TauCeti.FlatTorus.sinCoordZero`: the function $`(2\pi)^{-1} \sin(2\pi x_0)`.

## Main results

* {forward}`TauCeti.FlatTorus.greenOperatorTop_cosVolumeForm`: $`G \eta = (4\pi^2)^{-1} \eta`.
* {forward}`TauCeti.FlatTorus.primitiveSelectorTop_cosVolumeForm`:
  $`S \eta = (2\pi)^{-1} \sin(2\pi x_0) \, dx_1`.
* {forward}`TauCeti.FlatTorus.harmonicProjectionTop_oneAddMulCosVolumeForm`: the harmonic part of
  $`(1 + s \cos(2\pi x_0)) \, dx_0 \land dx_1` is $`dx_0 \land dx_1`.
* {forward}`TauCeti.FlatTorus.harmonicProjection_oneAddCosDxZero`: the harmonic part of
  $`(1 + \cos(2\pi x_0)) \, dx_0` is $`dx_0`.
* {forward}`TauCeti.FlatTorus.not_finiteDimensional_exactForms_one`: the exact one-forms of the flat
  torus form an infinite-dimensional space.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem) and §6.10 (the Green operator).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University Press
  (2017), §3.2 (Moser's argument).
-/

public section

noncomputable section

open Real TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-- The Fourier mode $`\eta = \cos(2\pi x_0) \, dx_0 \land dx_1` on the flat torus. -/
def cosVolumeForm : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funVolumeForm (fun t ↦ cos (2 * π * t)) (by fun_prop) cos_two_pi_mul_add_one

/-- The one-form $`(2\pi)^{-1} \sin(2\pi x_0) \, dx_1` on the flat torus, the coexact primitive of
{name}`TauCeti.FlatTorus.cosVolumeForm`. -/
def sinDxOne : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funDxOne (fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop)
    fun t ↦ congrArg (· / (2 * π)) (sin_two_pi_mul_add_one t)

/-- The two-form $`(1 + s \cos(2\pi x_0)) \, dx_0 \land dx_1` on the flat torus. -/
def oneAddMulCosVolumeForm (s : ℝ) : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funVolumeForm (fun t ↦ 1 + s * cos (2 * π * t)) (by fun_prop)
    fun t ↦ congrArg (1 + s * ·) (cos_two_pi_mul_add_one t)

/-- $`-(2\pi) \sin(2\pi x_0) \, dx_1`, the codifferential of $`\cos(2\pi x_0) \, dx_0 \land dx_1` up
to sign, is $`-4\pi^2` times $`(2\pi)^{-1} \sin(2\pi x_0) \, dx_1`. -/
private theorem funDxOne_neg_mul_sin_eq_smul :
    funDxOne (fun t ↦ -(2 * π) * sin (2 * π * t)) (by fun_prop)
        (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) =
      -(4 * π ^ 2) • sinDxOne :=
  funDxOne_eq_smul _ _ _ _ _ fun t ↦ by field_simp; ring

/-- $`\cos(2\pi x_0) \, dx_0 \land dx_1 = d((2\pi)^{-1} \sin(2\pi x_0) \, dx_1)` on the flat torus.
-/
theorem mextDerivₗ_sinDxOne : mextDerivₗ 𝓘(ℝ, ℝ^2) 1 sinDxOne = cosVolumeForm :=
  mextDerivₗ_funDxOne _ _ _ _ (funext (deriv_sin_mul_div (by positivity)))

/-- *The Hodge Laplacian of $`\cos(2\pi x_0) \, dx_0 \land dx_1`* on the flat torus is $`4\pi^2`
times it. -/
theorem hodgeLaplacian_cosVolumeForm :
    SmoothForm.hodgeLaplacian (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      (4 * π ^ 2) • cosVolumeForm := by
  rw [cosVolumeForm, hodgeLaplacian_funVolumeForm (g' := fun t ↦ -(2 * π) * sin (2 * π * t))
      (g'' := fun t ↦ -(4 * π ^ 2) * cos (2 * π * t)) _ _ (by fun_prop)
      (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t)) (by fun_prop)
      (fun t ↦ congrArg (-(4 * π ^ 2) * ·) (cos_two_pi_mul_add_one t))
      (funext fun t ↦ (deriv_cos_mul (2 * π) t).trans (neg_mul _ _).symm)
      (funext fun t ↦ by rw [deriv_const_mul _ (by fun_prop), deriv_sin_mul]; ring),
    neg_eq_iff_eq_neg, funVolumeForm_eq_smul _ _ _ _ (-(4 * π ^ 2)) fun _ ↦ rfl]
  exact neg_smul (M := SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) _ _

/-- $`\cos(2\pi x_0) \, dx_0 \land dx_1` is exact, so its harmonic projection vanishes. -/
theorem harmonicProjectionTop_cosVolumeForm :
    harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm = 0 :=
  (harmonicProjectionTop_eq_zero_iff _ _).2 ((exactForms_succ _ 1).ge ⟨_, mextDerivₗ_sinDxOne⟩)

/-- *The Green operator of $`\cos(2\pi x_0) \, dx_0 \land dx_1`* on the flat torus is
$`(4\pi^2)^{-1}` times it. -/
theorem greenOperatorTop_cosVolumeForm :
    greenOperatorTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      (4 * π ^ 2)⁻¹ • cosVolumeForm := by
  refine (greenOperatorTop_eq_iff _ _).2 ⟨?_, ?_⟩
  · rw [map_smul, harmonicProjectionTop_cosVolumeForm, smul_zero]
  · rw [map_smul, hodgeLaplacian_cosVolumeForm, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul, harmonicProjectionTop_cosVolumeForm,
      Submodule.coe_zero, sub_zero]

/-- *The primitive selector of $`\cos(2\pi x_0) \, dx_0 \land dx_1`* on the flat torus is the
coexact primitive $`(2\pi)^{-1} \sin(2\pi x_0) \, dx_1`:
$`S \eta = d^*(G \eta) = d^*((4\pi^2)^{-1} \eta)`. -/
theorem primitiveSelectorTop_cosVolumeForm :
    primitiveSelectorTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2) cosVolumeForm =
      sinDxOne := by
  rw [primitiveSelectorTop_apply, greenOperatorTop_cosVolumeForm, map_smul, cosVolumeForm,
    codifferential_funVolumeForm _ _ (by fun_prop)
      (fun t ↦ congrArg (-(2 * π) * ·) (sin_two_pi_mul_add_one t))
      (funext fun t ↦ (deriv_cos_mul (2 * π) t).trans (neg_mul _ _).symm),
    funDxOne_neg_mul_sin_eq_smul, smul_neg, smul_smul, ← neg_smul,
    show -((4 * π ^ 2)⁻¹ * -(4 * π ^ 2)) = 1 by field_simp]
  exact one_smul ℝ _

/-- *The harmonic part of $`(1 + s \cos(2\pi x_0)) \, dx_0 \land dx_1`* on the flat torus is
$`dx_0 \land dx_1`, for every {lean}`s`. -/
theorem harmonicProjectionTop_oneAddMulCosVolumeForm (s : ℝ) :
    (harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (oneAddMulCosVolumeForm s) : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) =
      funVolumeForm (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) := by
  rw [oneAddMulCosVolumeForm, funVolumeForm_eq_add _ _ contDiff_const (fun _ ↦ rfl)
      (g₂ := fun t ↦ s * cos (2 * π * t)) (by fun_prop)
      (fun t ↦ congrArg (s * ·) (cos_two_pi_mul_add_one t)) fun _ ↦ rfl,
    funVolumeForm_eq_smul (g := fun t ↦ s * cos (2 * π * t)) _ _ (by fun_prop)
      cos_two_pi_mul_add_one s fun _ ↦ rfl,
    map_add, map_smul, ← cosVolumeForm, harmonicProjectionTop_cosVolumeForm, smul_zero, add_zero,
    harmonicProjectionTop_funVolumeForm_const]

/-! ### A closed one-form on the flat two-torus and its harmonic representative -/

/-- The one-form $`(1 + \cos(2\pi x_0)) \, dx_0` on the flat two-torus. -/
def oneAddCosDxZero : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funDx 0 (fun t ↦ 1 + cos (2 * π * t)) (by fun_prop)
    fun t ↦ congrArg (1 + ·) (cos_two_pi_mul_add_one t)

/-- The function $`(2\pi)^{-1} \sin(2\pi x_0)` on the flat two-torus. -/
def sinCoordZero : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 0 :=
  funCoord 0 (fun t ↦ sin (2 * π * t) / (2 * π)) (by fun_prop)
    fun t ↦ congrArg (· / (2 * π)) (sin_two_pi_mul_add_one t)

/-- $`(1 + \cos(2\pi x_0)) \, dx_0 = dx_0 + d((2\pi)^{-1} \sin(2\pi x_0))` on the flat two-torus, so
the closed form $`(1 + \cos(2\pi x_0)) \, dx_0` is cohomologous to $`dx_0`. -/
theorem oneAddCosDxZero_eq_add_mextDerivₗ :
    oneAddCosDxZero =
      funDx 0 (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) + mextDerivₗ 𝓘(ℝ, ℝ^2) 0 sinCoordZero := by
  rw [sinCoordZero, mextDerivₗ_funCoord 0 _ _ (g' := fun t ↦ cos (2 * π * t)) (by fun_prop)
    cos_two_pi_mul_add_one (funext (deriv_sin_mul_div (by positivity)))]
  exact funDx_eq_add 0 _ _ contDiff_const (fun _ ↦ rfl) _ _ fun _ ↦ rfl

/-- *The harmonic representative of $`(1 + \cos(2\pi x_0)) \, dx_0`* on the flat two-torus is
$`dx_0`: the harmonic projection of $`(1 + \cos(2\pi x_0)) \, dx_0` is $`dx_0`, which differs from
it by the exact form $`d((2\pi)^{-1} \sin(2\pi x_0))`
({name}`TauCeti.FlatTorus.oneAddCosDxZero_eq_add_mextDerivₗ`). -/
theorem harmonicProjection_oneAddCosDxZero :
    (harmonicProjection (orientation 2) (by norm_num : 0 + 1 + 1 + 0 = 2)
        (by norm_num : 0 + 1 + 1 = 2) oneAddCosDxZero : SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1) =
      funDx 0 (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) := by
  rw [oneAddCosDxZero_eq_add_mextDerivₗ, map_add, harmonicProjection_mextDerivₗ, add_zero]
  exact coe_harmonicProjection_of_mem _ _ _ (funDx_const_mem_harmonicForms 0 _ 1)

/-! ### The exact one-forms of the flat torus -/

/-- The one-form $`\cos(2\pi(j + 1)x_i) dx_i` on the flat torus. -/
private def cosDx {n : ℕ} (i : Fin n) (j : ℕ) : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 1 :=
  funDx i (fun t ↦ cos (2 * π * (j + 1) * t)) (by fun_prop)
    fun t ↦ by exact_mod_cast cos_two_pi_mul_intCast_mul_add_one (j + 1) t

/-- $`\cos(2\pi(j + 1)x_i) dx_i = d((2\pi(j + 1))^{-1} \sin(2\pi(j + 1)x_i))` is exact. -/
private theorem cosDx_mem_exactForms {n : ℕ} (i : Fin n) (j : ℕ) :
    cosDx i j ∈ exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1 :=
  (exactForms_succ _ 0).ge ⟨funCoord i (fun t ↦ sin (2 * π * (j + 1) * t) / (2 * π * (j + 1)))
    (by fun_prop) (fun t ↦ congrArg (· / (2 * π * (j + 1)))
      (by exact_mod_cast sin_two_pi_mul_intCast_mul_add_one (j + 1) t)),
    mextDerivₗ_funCoord i _ _ _ _ (funext (deriv_sin_mul_div (by positivity)))⟩

/-- $`\cos(2\pi(j + 1)x_i) dx_i` is an eigenform of the Hodge Laplacian for the eigenvalue
$`(2\pi(j + 1))^2`. -/
private theorem hasEigenvector_hodgeLaplacian_cosDx {n l : ℕ} (i : Fin n) (hl : 1 + l = n)
    (j : ℕ) : Module.End.HasEigenvector (SmoothForm.hodgeLaplacian (orientation n) hl)
      ((2 * π * (j + 1)) ^ 2) (cosDx i j) := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ ?_⟩
  · rw [cosDx, hodgeLaplacian_funDx (g' := fun t ↦ -(2 * π * (j + 1)) * sin (2 * π * (j + 1) * t))
        (g'' := fun t ↦ -(2 * π * (j + 1)) ^ 2 * cos (2 * π * (j + 1) * t)) i _ _ hl (by fun_prop)
        (fun t ↦ congrArg (-(2 * π * (j + 1)) ^ 2 * ·)
          (by exact_mod_cast cos_two_pi_mul_intCast_mul_add_one (j + 1) t))
        (funext fun t ↦ (deriv_cos_mul (2 * π * (j + 1)) t).trans (neg_mul _ _).symm)
        (funext fun t ↦ by rw [deriv_const_mul _ (by fun_prop), deriv_sin_mul]; ring),
      funDx_eq_smul i _ _ (by fun_prop)
        (fun t ↦ by exact_mod_cast cos_two_pi_mul_intCast_mul_add_one (j + 1) t) _ fun _ ↦ rfl]
    exact (neg_smul (M := SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 1) _ _).symm.trans
      (congrArg (· • _) (neg_neg _))
  · -- At `t = 0` the coefficient is `cos 0 = 1`.
    simpa using (funDx_eq_zero_iff i _ _).1 h 0

/-- *The exact one-forms of the flat torus form an infinite-dimensional space.* In positive
dimension the exact forms $`\cos(2\pi j x_0) \, dx_0 = d((2\pi j)^{-1} \sin(2\pi j x_0))`,
$`j \ge 1`, are eigenforms of the Hodge Laplacian for the distinct eigenvalues $`4\pi^2j^2`, so they
are linearly independent.

On the flat circle $`\mathbb{R} / \mathbb{Z}`, where every one-form is closed
({name}`TauCeti.mem_closedForms_top`), a closed one-form is therefore determined by its de Rham
class only up to this infinite-dimensional space, while its harmonic representative, a constant
multiple of $`dx` ({name}`TauCeti.FlatTorus.harmonicForms_eq_range_constForm`), is unique: the
harmonic projection kills exact forms ({name}`TauCeti.harmonicProjection_mextDerivₗ`) and fixes
harmonic ones ({name}`TauCeti.coe_harmonicProjection_of_mem`). -/
theorem not_finiteDimensional_exactForms_one {n : ℕ} [NeZero n] :
    ¬ FiniteDimensional ℝ (exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1) := by
  intro _
  have hl : 1 + (n - 1) = n := by have := NeZero.pos n; omega
  let i : Fin n := ⟨0, NeZero.pos n⟩
  -- The eigenvalues `(2π(j + 1))²` are distinct.
  have hinj : Function.Injective fun j : ℕ ↦ (2 * π * (j + 1)) ^ 2 := fun j k h ↦ by
    have h' := (sq_eq_sq₀ (by positivity) (by positivity)).1 h
    exact Nat.cast_injective (add_right_cancel (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) h'))
  have hli := Module.End.eigenvectors_linearIndependent'
    (SmoothForm.hodgeLaplacian (orientation n) hl) _ hinj _
    (hasEigenvector_hodgeLaplacian_cosDx i hl)
  have hli' : LinearIndependent ℝ fun j ↦
      (⟨cosDx i j, cosDx_mem_exactForms i j⟩ : exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1) :=
    LinearIndependent.of_comp (exactForms 𝓘(ℝ, ℝ^n) (FlatTorus n) 1).subtype hli
  have := hli'.finite
  exact not_finite ℕ

end FlatTorus

end TauCeti
