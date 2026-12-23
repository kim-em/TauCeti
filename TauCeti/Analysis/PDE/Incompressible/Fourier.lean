/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complexification
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The Helmholtz–Weyl decomposition and the Leray projection on the Fourier side

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure. The Fourier
transform {forward_lean}`û` of a real field $`u \in L^2(E; E)` takes values in the Hilbert-space
complexification $`E_{\mathbb{C}} = \operatorname{WithLp}(2, \operatorname{Complexification}(E))`:
it is the $`L^2` Fourier transform of $`u` followed by the isometric inclusion
$`E \to E_{\mathbb{C}}`. On the Fourier side the Helmholtz–Weyl decomposition is pointwise:

* $`u` is solenoidal exactly when $`\hat{u}(\xi)` is orthogonal to $`\xi` for almost every $`\xi`;
* $`u` is a gradient exactly when $`\hat{u}(\xi)` is a complex multiple of $`\xi` for almost every
  $`\xi`;
* the Leray projection $`\mathbb{P}` acts at each frequency as the orthogonal projection onto the
  complement of $`\xi`,
  $`\widehat{\mathbb{P}u}(\xi) = \hat{u}(\xi) - \frac{\langle \xi, \hat{u}(\xi) \rangle}{\|\xi\|^2} \xi`.

So $`\mathbb{P}` is the Fourier multiplier with the matrix symbol
$`1 - \xi \otimes \xi / \|\xi\|^2`, whose entries are products of symbols of Riesz transforms. In
components along an orthonormal basis, with $`R_j` the Riesz transform of symbol
$`-i \xi_j / \|\xi\|`, this is the *Riesz-transform formula*

$`(\mathbb{P}u)_j = u_j + \sum_k R_j R_k u_k`.

Through this formula the $`L^p` bounds for the Riesz transforms, $`1 < p < \infty`, give $`L^p`
bounds for $`\mathbb{P}`. The Riesz transforms act on complex-valued functions, so a component
$`\langle v, u \rangle` is regarded as a complex function, the image of $`u` under
{name}`ContinuousLinearMap.compLp` of the composite of $`\langle v, \cdot \rangle`
({name}`innerSL`) with the inclusion $`\mathbb{R} \to \mathbb{C}` ({name}`Complex.ofRealCLM`).
The Riesz transforms map real functions to real functions
({name}`TauCeti.star_rieszTransform_apply`), so every term of the formula is real.

## The argument

If $`u` is solenoidal, then $`\sum_j \partial_j u_j = 0` as a tempered distribution, and its Fourier
transform is $`2\pi i \langle \xi, \hat{u}(\xi) \rangle`. If $`u` is a gradient, then it is curl
free, $`\partial_i u_j = \partial_j u_i`, so $`\xi_i \hat{u}_j = \xi_j \hat{u}_i` and
$`\hat{u}(\xi)` is a multiple of $`\xi`. Applied to the two terms of
$`u = \mathbb{P}u + (u - \mathbb{P}u)`, these give the formula for $`\mathbb{P}`, and the converses
follow from the formula.

## Main declarations

* {forward}`TauCeti.coeFn_fourier_lerayProjection`: the symbol of the Leray projection, and
  {forward}`TauCeti.coeFn_fourier_compLp_lerayProjection`, its form for a single component.
* {forward}`TauCeti.mem_solenoidalLp_two_iff_ae_inner_fourier_eq_zero`: solenoidal fields on the
  Fourier side.
* {forward}`TauCeti.mem_wassersteinTangentSpace_iff_ae_fourier_mem_span`: gradients on the Fourier
  side.
* {forward}`TauCeti.compLp_lerayProjection_eq_add_sum_rieszTransform`: the Riesz-transform formula
  for the Leray projection.

## References

* T. Tao, _254A, Notes 1: Local well-posedness of the Navier–Stokes equations_, 2018,
  Exercise 17.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of Sur le mouvement d'un liquide visqueux emplissant l'espace*,
  arXiv:1708.09787, §2.1.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace WithLp
open scoped FourierTransform SchwartzMap LineDeriv Distributions InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Solenoidal fields and gradients on the Fourier side -/

/-- The derivative of a component of a real field as a tempered distribution, tested against a
real test function. -/
private theorem lineDerivOp_component_apply (u : Lp E 2 (volume : Measure E)) (v w : E)
    (φ : 𝓢(E, ℝ)) (hφ : HasCompactSupport φ) :
    (∂_{v} (((Complex.ofRealCLM ∘L innerSL ℝ w).compLp u :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
      -((∫ x, (∂_{v} (φ.toTestFunction hφ (by simp) : 𝓓((⊤ : Opens E), ℝ))) x *
        ⟪w, u x⟫_ℝ : ℝ) : ℂ) := by
  rw [← ContinuousLinearMap.compLp_compLp,
    Lp.lineDerivOp_toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ w).coeFn_compLp u] with x hx
  rw [hx, innerSL_apply_apply, TestFunction.lineDerivOp_apply, SchwartzMap.coe_toTestFunction]

/-- The Fourier transform of a solenoidal field is orthogonal to the frequency. -/
private theorem ae_inner_fourier_eq_zero {u : Lp E 2 (volume : Measure E)}
    (hu : u ∈ solenoidalLp E 2 volume) :
    ∀ᵐ ξ, ⟪toLp 2 (Complexification.ofReal ξ),
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  -- `∑ᵢ ∂ᵢuᵢ = 0` as a tempered distribution.
  have hdiv : ∑ i, ∂_{b i} (((Complex.ofRealCLM ∘L innerSL ℝ (b i)).compLp u :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ∑ i, ∂_{b i} ((0 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
    set ψ : 𝓓((⊤ : Opens E), ℝ) := φ.toTestFunction hφ (by simp)
    have hψ : ∑ i, ∫ x, (∂_{b i} ψ) x * ⟪b i, u x⟫_ℝ = 0 := by
      rw [← integral_finsetSum _ fun i _ ↦
        (∂_{b i} ψ).integrable_mul_inner_of_memLp (Lp.memLp u) (b i),
        ← mem_solenoidalLp_iff_integral_inner_eq_zero.1 hu ψ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
        TestFunction.lineDerivCLM_apply_eq_inner _ le_top]
      rw [← b.sum_inner_mul_inner (u x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u x) (b i), mul_comm]
    simp only [sum_apply, lineDerivOp_component_apply u _ _ φ hφ, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum]
    rw [hψ, Lp.toTemperedDistribution_zero]
    simp only [LineDeriv.lineDerivOp_zero, Finset.sum_const_zero, zero_apply, Complex.ofReal_zero,
      neg_zero]
  filter_upwards [Lp.sum_smul_coeFn_fourier_of_sum_lineDerivOp_eq hdiv,
    ae_all_iff.2 fun i ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b i) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h₁ h₂ h₃
  rw [b.inner_toLp_ofReal_eq_sum]
  simpa only [h₂, h₃, FourierTransform.fourier_zero, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero, smul_eq_mul, mul_zero] using h₁

/-- The Fourier transform of a square integrable gradient is a multiple of the frequency. -/
private theorem ae_norm_sq_smul_fourier_eq {u : Lp E 2 (volume : Measure E)}
    (hu : u ∈ wassersteinTangentSpace volume) :
    ∀ᵐ ξ, ((‖ξ‖ : ℂ) ^ 2) • 𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ =
      ⟪toLp 2 (Complexification.ofReal ξ),
        𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ •
          toLp 2 (Complexification.ofReal ξ) := by
  let b := stdOrthonormalBasis ℝ E
  rw [← orthogonal_solenoidalLp_two, orthogonal_solenoidalLp_two_eq_curlFreeLp,
    ClosedSubmodule.mem_toSubmodule_iff, mem_curlFreeLp_iff] at hu
  -- `∂ᵢuⱼ = ∂ⱼuᵢ` as tempered distributions.
  have hcurl (i j) : ∑ _ : Unit, ∂_{b i} (((Complex.ofRealCLM ∘L innerSL ℝ (b j)).compLp u :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ∑ _ : Unit, ∂_{b j} (((Complex.ofRealCLM ∘L innerSL ℝ (b i)).compLp u :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton,
      lineDerivOp_component_apply u _ _ φ hφ, hu]
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      Lp.sum_smul_coeFn_fourier_of_sum_lineDerivOp_eq (hcurl i j),
    ae_all_iff.2 fun i ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b i) u] with ξ h₁ h₂
  rw [← complexification_norm_toLp_ofReal ξ]
  refine b.complexifyL2.norm_sq_smul_eq_inner_smul fun i j ↦ ?_
  simpa only [h₂, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul,
    OrthonormalBasis.complexifyL2_apply, complexification_inner_toLp_ofReal,
    real_inner_comm ξ] using h₁ i j

/-- *The symbol of the Leray projection.* On the Fourier side, $`\mathbb{P}` is the orthogonal
projection onto the complement of the frequency:
$`\widehat{\mathbb{P}u}(\xi) = \hat{u}(\xi) - \frac{\langle \xi, \hat{u}(\xi) \rangle}{\|\xi\|^2} \xi`
for almost every $`\xi`. Here {forward_lean}`û` is the Fourier transform of {lean}`u` regarded as a
field with values in the complexification of {lean}`E`, whose inner product is conjugate-linear in
the first variable. -/
theorem coeFn_fourier_lerayProjection (u : Lp E 2 (volume : Measure E)) :
    (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u)) :
      Lp (WithLp 2 (Complexification E)) 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
        𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ -
          (⟪toLp 2 (Complexification.ofReal ξ),
            𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ / (‖ξ‖ : ℂ) ^ 2) •
              toLp 2 (Complexification.ofReal ξ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton (WithLp 2 (Complexification E)) :=
      ⟨fun _ _ ↦ ofLp_injective 2
        (Complexification.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    exact .of_forall fun _ ↦ Subsingleton.elim _ _
  -- Split `u` into its solenoidal part `ℙu` and its gradient part `u - ℙu`.
  have hsplit : 𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) =
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u)) +
        𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u - lerayProjection volume u)) := by
    rw [← FourierTransform.fourier_add, ← map_add, add_sub_cancel]
  rw [hsplit]
  filter_upwards [ae_inner_fourier_eq_zero (lerayProjection_apply_mem u),
    ae_norm_sq_smul_fourier_eq (sub_lerayProjection_mem_wassersteinTangentSpace u),
    Lp.coeFn_add (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (lerayProjection volume u)))
      (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (u - lerayProjection volume u))),
    Measure.ae_ne volume 0] with ξ h₁ h₂ h₃ hξ
  have hξ' : (‖ξ‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ))
  rw [h₃, Pi.add_apply, inner_add_right, h₁, zero_add, div_eq_inv_mul, mul_smul, ← h₂,
    inv_smul_smul₀ hξ', add_sub_cancel_right]

/-- A real field is determined by the Fourier transform of its complexification. -/
private theorem coeFn_fourier_ae_eq_iff {u v : Lp E 2 (volume : Measure E)} :
    (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) :
      Lp (WithLp 2 (Complexification E)) 2 (volume : Measure E)) =ᵐ[volume]
        (𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume v) :
          Lp (WithLp 2 (Complexification E)) 2 (volume : Measure E)) ↔ u = v := by
  refine ⟨fun h ↦ ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume).injective ?_, fun h ↦ by rw [h]⟩
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ (Lp.ext h)

/-- *Solenoidal fields on the Fourier side.* A square integrable field {lean}`u` is solenoidal
exactly when $`\langle \xi, \hat{u}(\xi) \rangle = 0` for almost every $`\xi`. -/
theorem mem_solenoidalLp_two_iff_ae_inner_fourier_eq_zero {u : Lp E 2 (volume : Measure E)} :
    u ∈ solenoidalLp E 2 volume ↔ ∀ᵐ ξ, ⟪toLp 2 (Complexification.ofReal ξ),
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ⟫_ℂ = 0 := by
  refine ⟨ae_inner_fourier_eq_zero, fun h ↦ ?_⟩
  rw [← lerayProjection_eq_self_iff, ← coeFn_fourier_ae_eq_iff]
  filter_upwards [coeFn_fourier_lerayProjection u, h] with ξ h₁ h₂
  rw [h₁, h₂, zero_div, zero_smul, sub_zero]

/-- *Gradients on the Fourier side.* A square integrable field {lean}`u` is a limit of gradients of
test functions (equivalently a weak gradient, see
{name}`TauCeti.mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn`) exactly when $`\hat{u}(\xi)`
is a complex multiple of $`\xi` for almost every $`\xi`. -/
theorem mem_wassersteinTangentSpace_iff_ae_fourier_mem_span {u : Lp E 2 (volume : Measure E)} :
    u ∈ wassersteinTangentSpace volume ↔ ∀ᵐ ξ,
      𝓕 ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u) ξ ∈
        ℂ ∙ toLp 2 (Complexification.ofReal ξ) := by
  rw [← lerayProjection_eq_zero_iff, ← coeFn_fourier_ae_eq_iff, map_zero,
    FourierTransform.fourier_zero]
  refine Filter.eventually_congr ?_
  filter_upwards [coeFn_fourier_lerayProjection u,
    Lp.coeFn_zero (WithLp 2 (Complexification E)) 2 (volume : Measure E)] with ξ h₁ h₂
  rw [h₁, h₂, Pi.zero_apply, ← Submodule.starProjection_eq_self_iff,
    Submodule.starProjection_singleton, complexification_norm_toLp_ofReal, sub_eq_zero, eq_comm]
  norm_cast

/-! ### The Riesz-transform formula -/

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-- *The symbol of the Leray projection, in components.* In every orthonormal basis $`e_k`, the
Fourier transform of the component of $`\mathbb{P}u` along {lean}`v` is
$`\widehat{(\mathbb{P}u)_v}(\xi) = \hat{u}_v(\xi) - \sum_k \frac{\langle \xi, v \rangle \langle \xi, e_k \rangle}{\|\xi\|^2} \hat{u}_k(\xi)`
for almost every $`\xi`. -/
theorem coeFn_fourier_compLp_lerayProjection (v : E) (u : Lp E 2 (volume : Measure E)) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp (lerayProjection volume u)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
        𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u) ξ - ∑ k, hessianSymbol v (b k) ξ *
          𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) ξ := by
  filter_upwards [Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp v (lerayProjection volume u),
    coeFn_fourier_lerayProjection u, Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp v u,
    ae_all_iff.2 fun k ↦ Lp.coeFn_fourier_ofRealCLM_comp_innerSL_compLp (b k) u]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, inner_sub_right, inner_smul_right, complexification_inner_toLp_ofReal,
    b.inner_toLp_ofReal_eq_sum ξ, Finset.sum_div, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [h₄, hessianSymbol_apply, real_inner_comm ξ v]
  push_cast
  ring

/-- *The Riesz-transform formula for the Leray projection.* In every orthonormal basis $`e_k`, the
component of $`\mathbb{P}u` along {lean}`v` is
$`\langle v, \mathbb{P}u \rangle = \langle v, u \rangle + \sum_k R_v R_k \langle e_k, u \rangle`;
for $`v = e_j` this reads $`(\mathbb{P}u)_j = u_j + \sum_k R_j R_k u_k`. The components are regarded
as complex functions. -/
theorem compLp_lerayProjection_eq_add_sum_rieszTransform (v : E)
    (u : Lp E 2 (volume : Measure E)) :
    (Complex.ofRealCLM ∘L innerSL ℝ v).compLp (lerayProjection volume u) =
      (Complex.ofRealCLM ∘L innerSL ℝ v).compLp u + ∑ k, rieszTransform ℂ v
        (rieszTransform ℂ (b k) ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u)) := by
  simp only [rieszTransform_rieszTransform_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  suffices h : 𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp (lerayProjection volume u)) =
      𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u) - ∑ k,
        (hessianSymbolLp v (b k) • 𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) :
          Lp ℂ 2 (volume : Measure E)) by
    simp only [← Lp.fourier_fourierMultiplierCLM, ← FourierTransform.fourier_sum,
      ← FourierTransform.fourier_sub] at h
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h
  apply Lp.ext
  filter_upwards [coeFn_fourier_compLp_lerayProjection b v u, Lp.coeFn_sub
      (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ v).compLp u)) (∑ k, (hessianSymbolLp v (b k) •
        𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) : Lp ℂ 2 (volume : Measure E))),
    Lp.coeFn_fun_finsetSum Finset.univ fun k ↦ (hessianSymbolLp v (b k) •
      𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u) : Lp ℂ 2 (volume : Measure E)),
    ae_all_iff.2 fun k ↦ Lp.coeFn_lpSMul (r := 2) (hessianSymbolLp v (b k))
      (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp u)),
    ae_all_iff.2 fun k ↦ coeFn_hessianSymbolLp v (b k)] with ξ h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, Pi.sub_apply, h₃, h₄, Pi.smul_apply', h₅, smul_eq_mul]

end TauCeti
