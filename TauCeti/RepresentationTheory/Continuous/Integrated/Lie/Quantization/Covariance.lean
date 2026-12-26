/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.RepresentationTheory.Continuous.Integrated.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariance of the quantization map

Let $`G` be a Lie group modeled on its Lie algebra $`E`, a finite-dimensional real inner-product
space, and let $`\pi` be a representation of $`G` on a complex normed space. Conjugating the
quantization $`\operatorname{Op}(b, \chi)` of a symbol $`b` by $`\pi g` gives the quantization of
the transported symbol against the transported cutoff:

$`\pi g \circ \operatorname{Op}(b, \chi) \circ \pi g^{-1} = \operatorname{Op}(g \cdot b, g \cdot \chi)`.

Here $`g \cdot \chi = \chi \circ \operatorname{Ad}(g)^{-1}` is the cutoff carried along the adjoint
action, and $`g \cdot b` is the coadjoint action on symbols. A functional
$`\xi = 2\pi i \langle \eta, \cdot \rangle` on $`E` is sent by the coadjoint action of $`g^{-1}` to
$`\xi \circ \operatorname{Ad}(g) = 2\pi i \langle \operatorname{Ad}(g)^{T} \eta, \cdot \rangle`, so
in the coordinate $`\eta` of {name}`ContRepresentation.quantize` the transported symbol is
$`b \circ \operatorname{Ad}(g)^{T}`, with $`\operatorname{Ad}(g)^{T}` the adjoint of
$`\operatorname{Ad}(g)` for the inner product.

The identity is exact, for every cutoff and every $`g`; no unimodularity is needed, because the
Jacobian $`|\det \operatorname{Ad}(g)|` of the substitution $`y = \operatorname{Ad}(g) x` cancels
against the determinant produced by the Fourier transform of $`b \circ \operatorname{Ad}(g)^{T}`. If
$`\chi` is a cutoff in $`U` and $`\operatorname{Ad}(g)` carries its support into $`U'`, then
$`g \cdot \chi` is a cutoff in $`U'`
({name (scope := "TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Quantization.Cutoff")}`TauCeti.IsQuantizationCutoff.comp_continuousLinearEquiv`).
When $`\operatorname{Ad}(g)` is large the transported cutoff can leave a fixed neighbourhood of
$`0`, which is why the cutoff has to be moved together with the symbol.

## Main statements

* {forward}`ContRepresentation.quantize_comp_symm_comp_adjointEquiv`: for a linear automorphism $`A`
  of $`E`,
  $`\operatorname{Op}(b \circ A^{T}, \chi \circ A^{-1})(v) = \int (\chi(x) \cdot \mathcal{F} b(x)) \, \pi(\exp(A x))(v) \, dx`.
* {forward}`ContRepresentation.map_quantize_map_inv`: the covariance
  $`\pi(g)(\operatorname{Op}(b, \chi)(\pi(g^{-1})(v))) = \operatorname{Op}(b \circ \operatorname{Ad}(g)^{T}, \chi \circ \operatorname{Ad}(g)^{-1})(v)`.
* {forward}`ContRepresentation.map_quantize_comp_smul_map_inv`: the same covariance for the rescaled
  operator $`\operatorname{Op}_h(b, \chi)`.

## References

* P. D. Nelson, A. Venkatesh, _The orbit method and analysis of automorphic forms_, Acta Math.
  226 (2021), §2.4.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : ContRepresentation ℂ G V) (χ : E → ℝ)

/-- *Quantization of a linearly transported symbol*: for a linear automorphism {lean}`A` of
{lean}`E`, the quantization of $`b \circ A^T` against the cutoff $`\chi \circ A^{-1}` integrates
$`\pi(\exp(A(x)))` against the original density $`\chi \mathcal{F} b`. Here $`A^T` is the adjoint
{lean}`A.adjointEquiv` of {lean}`A`. -/
theorem quantize_comp_symm_comp_adjointEquiv (A : E ≃L[ℝ] E) (b : E → ℂ) (v : V) :
    π.quantize (χ ∘ A.symm) (b ∘ A.adjointEquiv) v =
      ∫ x : E, ((χ x : ℂ) * 𝓕 b x) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (A x)) v := by
  -- Substitute `y = A x`: the Jacobian `|det A|⁻¹` matches the factor in `𝓕 (b ∘ Aᵀ)`.
  have hcv := Measure.integral_comp_linearMap volume (fun y : E ↦
    ((χ (A.symm y) : ℂ) * 𝓕 b (A.symm y)) • π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) y) v)
    (A : E →ₗ[ℝ] E)
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply] at hcv
  rw [hcv, quantize_def, ← integral_smul]
  congr 1 with y
  rw [ContinuousLinearEquiv.fourier_comp]
  simp [ContinuousLinearEquiv.adjointEquiv_symm, ContinuousLinearEquiv.coe_adjointEquiv,
    ContinuousLinearEquiv.det_adjointEquiv, mul_smul, -Complex.ofReal_inv, Complex.coe_smul,
    smul_comm (χ _)]

/-- *Covariance of the quantization* (Nelson–Venkatesh, §2.4): conjugating
$`\operatorname{Op}(b, \chi)` by {lean}`π g` gives the quantization of the symbol transported by the
coadjoint action against the cutoff transported by the adjoint action,
$`\pi(g)(\operatorname{Op}(b, \chi)(\pi(g^{-1})(v))) = \operatorname{Op}(b \circ \operatorname{Ad}(g)^{T}, \chi \circ \operatorname{Ad}(g)^{-1})(v)`.
The identity holds for every cutoff and every {lean}`g`, with no unimodularity assumption. -/
theorem map_quantize_map_inv (g : G) (b : E → ℂ) (v : V) :
    π g (π.quantize χ b (π g⁻¹ v)) =
      π.quantize (E := E) (χ ∘ (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g).symm)
        (b ∘ ContinuousLinearEquiv.adjointEquiv (E := E) (F := E)
          (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g)) v := by
  -- Name `Ad(g)` as an automorphism of the model space `E`, so that `Ad(g) x` is stated with the
  -- instances of `E` rather than those of the tangent space at the identity.
  let A : E ≃L[ℝ] E := TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g
  have hconj (x : E) : g * mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) x * g⁻¹ =
      mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (A x) :=
    TauCeti.Lie.conj_mulInvariantExp_eq_adjointContinuousLinearEquiv g x
  refine Eq.trans ?_ (π.quantize_comp_symm_comp_adjointEquiv χ A b v).symm
  rw [quantize_def, ← π.integral_comp_comm]
  congr 1 with x
  rw [map_smul, ← hconj x, map_mul, map_mul, ← mul_apply_eq_comp, ← mul_apply_eq_comp]

/-- *Covariance of the rescaled quantization*: for every {lean}`h`, conjugating
$`\operatorname{Op}_h(b, \chi) = \operatorname{Op}(b (h \cdot \cdot), \chi)` by {lean}`π g` gives
the rescaled quantization of the transported symbol against the transported cutoff. -/
theorem map_quantize_comp_smul_map_inv (g : G) (b : E → ℂ) (h : ℝ) (v : V) :
    π g (π.quantize χ (fun η ↦ b (h • η)) (π g⁻¹ v)) =
      π.quantize (E := E) (χ ∘ (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g).symm)
        (fun η ↦ (b ∘ ContinuousLinearEquiv.adjointEquiv (E := E) (F := E)
          (TauCeti.Lie.adjointContinuousLinearEquiv (I := 𝓘(ℝ, E)) g)) (h • η)) v := by
  rw [map_quantize_map_inv]
  congr 1 with η
  simp only [Function.comp_apply, map_smul]

end ContRepresentation
