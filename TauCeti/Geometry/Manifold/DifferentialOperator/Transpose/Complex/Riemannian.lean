/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Complex.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Riemannian
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Geometry.Manifold.ContMDiffMap.Integrable
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorField.Constant
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal adjoints of complex first-order operators for the Riemannian volume

On a Riemannian manifold $`M` without boundary, with Riemannian volume $`dV`, write $`X u` for the
derivative of a complex-valued smooth function $`u` along a smooth vector field $`X`, the
complexification of the real derivation ({name}`Derivation.complexify`). This file computes the
formal adjoint, for the Hermitian pairing
$`\int \langle u, v\rangle_{\mathbb{C}} \, dV = \int \operatorname{conj}(u) \, v \, dV`, of the
general first-order operator $`P = a X + c` with complex-valued smooth coefficients $`a` and $`c`:

$`P^* v = -\operatorname{conj}(a) X v + (\operatorname{conj}(c) - X(\operatorname{conj}(a)) - \operatorname{conj}(a) \operatorname{div}(X)) v`

({forward}`TauCeti.integral_inner_mul_complexify_vectorFieldDerivation_add_mul`). The leading
coefficient is conjugated, and the zeroth-order term picks up
$`-X(\operatorname{conj}(a)) - \operatorname{conj}(a) \operatorname{div}(X)` from moving $`X` across
the coefficient $`\operatorname{conj}(a)` and from the density. The case $`a = 1`, $`c = 0` is the
integration by parts
$`\int \langle X u, v\rangle_{\mathbb{C}} \, dV = -\int \langle u, X v + \operatorname{div}(X) v\rangle_{\mathbb{C}} \, dV`
({forward}`TauCeti.integral_inner_complexify_vectorFieldDerivation`), the complexification of the
real formal transpose $`-X - \operatorname{div}(X)`
({name}`LinearMap.isFormalTranspose_vectorFieldDerivation`).

On the real line with $`dV = dx` and $`X = \partial_x`, which has divergence $`0`, this reads
$`(a \partial_x)^* = -\operatorname{conj}(a) \partial_x - \operatorname{conj}(a')`
({forward}`TauCeti.integral_inner_mul_deriv`). For $`a = x` the zeroth-order term is $`-1`
({forward}`TauCeti.integral_inner_ofReal_mul_deriv`): merely negating the leading derivative, as the
adjoint of $`x \partial_x` would be if the coefficient were constant, is wrong.

## Main results

* {forward}`TauCeti.integral_inner_complexify_vectorFieldDerivation`: the formal adjoint of $`X` on
  complex functions is $`-X - \operatorname{div}(X)`.
* {forward}`TauCeti.integral_inner_mul_complexify_vectorFieldDerivation_add_mul`: the formal adjoint
  of $`a X + c` is
  $`-\operatorname{conj}(a) X + (\operatorname{conj}(c) - X(\operatorname{conj}(a)) - \operatorname{conj}(a) \operatorname{div}(X))`.
* {forward}`TauCeti.integral_inner_mul_deriv`, {forward}`TauCeti.integral_inner_ofReal_mul_deriv`:
  on the real line the formal adjoint of $`a \partial_x` is
  $`-\operatorname{conj}(a) \partial_x - \operatorname{conj}(a')`, and that of $`x \partial_x` is
  $`-x \partial_x - 1`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the divergence and the Riemannian density).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.1 (adjoints of differential operators).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti.Manifold ComplexConjugate
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleTangentSpace_complexTranspose :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- *Integration by parts along a vector field, for complex-valued functions.* For complex-valued
smooth functions {lean}`u` and {lean}`v`, one of which has compact support, and a smooth vector
field {lean}`X`,
$`\int \langle X u, v\rangle_{\mathbb{C}} \, dV = -\int \langle u, X v + \operatorname{div}(X) v\rangle_{\mathbb{C}} \, dV`:
the formal adjoint of {lean}`X` for the Hermitian pairing is $`-X - \operatorname{div}(X)`. -/
theorem integral_inner_complexify_vectorFieldDerivation
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪Derivation.complexify (vectorFieldDerivation X) u x, v x⟫_ℂ ∂riemannianVolume I M =
      -∫ x, ⟪u x, Derivation.complexify (vectorFieldDerivation X) v x +
        divergence I X x * v x⟫_ℂ ∂riemannianVolume I M := by
  have hX := (vectorFieldDerivation X).mem_differentialOperators_one
  have hm := differentialOperators_le_succ 0
    (LinearMap.mulLeft_mem_differentialOperators_zero (R := ℝ) (smoothDivergence I M X))
  have h := (LinearMap.isFormalTranspose_vectorFieldDerivation X).integral_inner_complexifyLinearMap
    (tsupport_differentialOperators_apply_subset hX)
    (tsupport_differentialOperators_apply_subset (sub_mem (neg_mem hX) hm)) huv
  calc _ = ∫ x, ⟪ContMDiffMap.complexifyLinearMap (vectorFieldDerivation X).toLinearMap u x,
          v x⟫_ℂ ∂riemannianVolume I M := by rw [Derivation.coe_complexify]
    _ = _ := h
    _ = _ := by
      rw [← integral_neg]
      congr 1 with x
      rw [← inner_neg_right]
      congr 1
      simp [Complex.ext_iff, smoothDivergence_apply]
      constructor <;> ring

/-- *The formal adjoint of a complex first-order operator.* For complex-valued smooth coefficients
{lean}`a` and {lean}`c` and a smooth vector field {lean}`X`, the formal adjoint of $`P = a X + c`
for the Hermitian pairing and the Riemannian volume is
$`-\operatorname{conj}(a) X + (\operatorname{conj}(c) - X(\operatorname{conj}(a)) - \operatorname{conj}(a) \operatorname{div}(X))`:
$`\int \langle P u, v\rangle_{\mathbb{C}} \, dV = \int \langle u, P^* v\rangle_{\mathbb{C}} \, dV`
whenever {lean}`u` or {lean}`v` has compact support. -/
theorem integral_inner_mul_complexify_vectorFieldDerivation_add_mul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a c : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    {u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪a x * Derivation.complexify (vectorFieldDerivation X) u x + c x * u x, v x⟫_ℂ
        ∂riemannianVolume I M =
      ∫ x, ⟪u x, -(conj (a x) * Derivation.complexify (vectorFieldDerivation X) v x) +
        (conj (c x) - Derivation.complexify (vectorFieldDerivation X) (ContMDiffMap.conj a) x -
          conj (a x) * divergence I X x) * v x⟫_ℂ ∂riemannianVolume I M := by
  set δ := Derivation.complexify (vectorFieldDerivation X)
  set w := ContMDiffMap.conj a * v
  -- Differentiation along `X` does not enlarge supports.
  have hδ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hf : HasCompactSupport f) : HasCompactSupport (δ f) := by
    refine hf.mono' ((subset_tsupport _).trans ?_)
    rw [Derivation.coe_complexify]
    exact ContMDiffMap.tsupport_complexifyLinearMap_apply_subset
      (tsupport_vectorFieldDerivation_apply_subset X) f
  -- Move `a` and `c` to the right as `conj a` and `conj c`.
  have hw : HasCompactSupport v → HasCompactSupport w := fun hv ↦ hv.mul_left
  have huw : HasCompactSupport u ∨ HasCompactSupport w := huv.imp_right hw
  have hcv : HasCompactSupport u ∨ HasCompactSupport (ContMDiffMap.conj c * v) :=
    huv.imp_right fun hv ↦ hv.mul_left
  have h1 : (fun x ↦ ⟪a x * δ u x + c x * u x, v x⟫_ℂ) =
      fun x ↦ ⟪δ u x, w x⟫_ℂ + ⟪u x, (ContMDiffMap.conj c * v) x⟫_ℂ := by
    ext x
    simp only [w, RCLike.inner_apply, map_add, map_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.conj_apply, RCLike.star_def]
    ring
  -- `X (conj a v) = conj a X v + (X conj a) v`, by the Leibniz rule.
  have h2 (x : M) : δ w x + divergence I X x * w x = conj (a x) * δ v x +
      (δ (ContMDiffMap.conj a) x + conj (a x) * divergence I X x) * v x := by
    have := congr($(Derivation.leibniz δ (ContMDiffMap.conj a) v) x)
    simp only [w] at this ⊢
    rw [this]
    simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      ContMDiffMap.conj_apply, RCLike.star_def]
    ring
  have hi1 := ContMDiffMap.integrable_inner (μ := riemannianVolume I M) (huv.imp (hδ u) hw)
  have hi2 := ContMDiffMap.integrable_inner (μ := riemannianVolume I M) hcv
  have hi3 :
      Integrable (fun x ↦ ⟪u x, δ w x + divergence I X x * w x⟫_ℂ) (riemannianVolume I M) := by
    convert ContMDiffMap.integrable_inner (μ := riemannianVolume I M)
      (g := δ w + ContMDiffMap.ofReal (smoothDivergence I M X) * w)
      (huw.imp_right fun hw' ↦ (hδ w hw').add hw'.mul_left) using 3 with x
    simp
  rw [h1, integral_add hi1 hi2, integral_inner_complexify_vectorFieldDerivation X huw,
    ← integral_neg, ← integral_add (by exact hi3.neg) hi2]
  congr 1 with x
  rw [h2 x, ← inner_neg_right, ← inner_add_right]
  congr 1
  simp only [neg_add_rev, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.conj_apply,
    RCLike.star_def]
  ring

/-! ### The real line -/

section Line

/-- *The formal adjoint of $`a \partial_x` on the real line.* For complex-valued smooth functions
{lean}`a`, {lean}`u` and {lean}`v` on $`\mathbb{R}`, with {lean}`u` or {lean}`v` compactly
supported,
$`\int \langle a u', v\rangle_{\mathbb{C}} \, dx = \int \langle u, -\operatorname{conj}(a) v' - \operatorname{conj}(a') v\rangle_{\mathbb{C}} \, dx`:
the formal adjoint of $`a \partial_x` is
$`-\operatorname{conj}(a) \partial_x - \operatorname{conj}(a')`. -/
theorem integral_inner_mul_deriv (a : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯)
    {u v : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯} (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, ⟪a x * deriv u x, v x⟫_ℂ =
      ∫ x, ⟪u x, -(conj (a x) * deriv v x) - conj (deriv a x) * v x⟫_ℂ := by
  have h := integral_inner_mul_complexify_vectorFieldDerivation_add_mul
    (constVectorFieldSection ∞ (1 : ℝ)) a 0 huv
  have hdiv (x : ℝ) : divergence 𝓘(ℝ) (constVectorFieldSection ∞ (1 : ℝ)) x = 0 :=
    divergence_constVectorFieldSection_model_space 1 x
  have ha (x : ℝ) : deriv (ContMDiffMap.conj a) x = conj (deriv a x) := by
    rw [funext (ContMDiffMap.conj_apply a), deriv.star, Complex.star_def]
  -- Drop the vanishing terms from `c = 0` and `div ∂ₓ = 0`.
  simp only [complexify_vectorFieldDerivation_constVectorFieldSection_one_apply, ha, hdiv,
    riemannianVolume_eq_volume] at h
  simpa [sub_eq_add_neg] using h

/-- *The formal adjoint of $`x \partial_x` on the real line* is $`-x \partial_x - 1`: for
complex-valued smooth functions {lean}`u` and {lean}`v` on $`\mathbb{R}`, one of which has compact
support,
$`\int \langle x u', v\rangle_{\mathbb{C}} \, dx = \int \langle u, -x v' - v\rangle_{\mathbb{C}} \, dx`.
The zeroth-order term $`-1` comes from differentiating the coefficient $`x`. -/
theorem integral_inner_ofReal_mul_deriv {u v : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯}
    (huv : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x : ℝ, ⟪x * deriv u x, v x⟫_ℂ = ∫ x : ℝ, ⟪u x, -(x * deriv v x) - v x⟫_ℂ := by
  let a : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun x ↦ (x : ℂ), Complex.ofRealCLM.contDiff.contMDiff⟩
  have h := integral_inner_mul_deriv a huv
  have ha (x : ℝ) : a x = x := rfl
  have ha' (x : ℝ) : deriv a x = 1 := ((hasDerivAt_id x).ofReal_comp).deriv
  simpa [ha, ha'] using h

end Line

end TauCeti
