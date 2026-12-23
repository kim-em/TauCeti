/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Frequency
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Adjoint.Basic
public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Analysis.Fredholm.SemiFredholm
public import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The frozen normal model at a base frequency on $`H^1`

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on $`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` by a plane vortex $`x`
in the normal factor. At a base frequency $`\xi \in \mathbb{C}` the linearized equations act on a
pair $`(u, v)` of plane fields through the two rows
({name}`TauCeti.SeibergWitten.frequencyNormalRow`, {name}`TauCeti.SeibergWitten.frequencyPairedRow`)

$`N_{\xi}(u, v) = L_x u - b_N(\xi) v`,  $`P_{\xi}(u, v) = L_x^* v + b_P(\xi) u`,

where $`L_x` is the gauge-fixed vortex operator, $`L_x^*` its formal adjoint, and the base couplings
$`b_N(\xi) v = \operatorname{Re} \xi \cdot v - \operatorname{Im} \xi \cdot J' v` and
$`b_P(\xi) u = \operatorname{Re} \xi \cdot u + \operatorname{Im} \xi \cdot J u` multiply norms by
$`|\xi|` ({name}`TauCeti.SeibergWitten.normalFrequencyCoupling`,
{name}`TauCeti.SeibergWitten.pairedFrequencyCoupling`). On compactly supported $`C^1` fields it
satisfies the energy identity
$`\|(N_{\xi}, P_{\xi})\|^2 = \|L_x u\|^2 + \|L_x^* v\|^2 + |\xi|^2 (\|u\|^2 + \|v\|^2)`
({name}`TauCeti.SeibergWitten.integral_norm_sq_add_norm_sq_frequencyNormalModel`). This file
realizes the family as a bounded operator

$`T_{\xi} =` {forward_lean (ns := TauCeti.SeibergWitten)}`sobolevFrequencyNormalModel a ξ`
$`: H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4) \oplus_2 L^2(\mathbb{C}; \mathbb{R}^4)`,

built from the realizations {name}`TauCeti.Vortex.sobolevGaugeFixedOperator` of $`L_x` and
{name}`TauCeti.Vortex.sobolevGaugeFixedAdjoint` of $`L_x^*` at the $`L^\infty` class $`a` of $`x`,
and inverts it.

* *The energy identity on $`H^1`.* For a continuous field $`x` it holds for every pair in
  $`H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`
  ({forward}`TauCeti.SeibergWitten.norm_sobolevFrequencyNormalModel_sq`), by density of test fields.
  So $`|\xi| \|(u, v)\|_{L^2} \le \|T_{\xi} (u, v)\|`, and $`T_{\xi}` is injective when $`\xi \ne 0`
  ({forward}`TauCeti.SeibergWitten.injective_sobolevFrequencyNormalModel`).
* *Coercivity.* At a $`C^1` vortex $`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at
  infinity, the coercive estimates of $`L_x` and $`L_x^*` on $`H^1` upgrade this, for $`\xi \ne 0`,
  to $`\|(u, v)\|_{H^1} \le C \|T_{\xi} (u, v)\|`
  ({forward}`TauCeti.SeibergWitten.exists_norm_le_mul_norm_sobolevFrequencyNormalModel`), so
  $`T_{\xi}` has closed range.
* *Index zero.* At $`\xi = 0` the operator is the block sum of $`L_x` and $`L_x^*`, of indices
  $`\dim \ker L_x` and $`-\dim \ker L_x`, so it is Fredholm of index $`0`. The family
  $`\xi \mapsto T_{\xi}` is continuous in operator norm, and each member has a finite-dimensional
  kernel and a closed range, so every member is Fredholm of index $`0`
  ({forward}`TauCeti.SeibergWitten.isFredholm_sobolevFrequencyNormalModel`,
  {forward}`TauCeti.SeibergWitten.index_sobolevFrequencyNormalModel`).
* *The inverse.* For $`\xi \ne 0`, $`T_{\xi}` is injective of index zero, hence bijective
  ({forward}`TauCeti.SeibergWitten.bijective_sobolevFrequencyNormalModel`), and its inverse
  {forward}`TauCeti.SeibergWitten.sobolevFrequencyNormalModelEquiv` satisfies
  $`|\xi|^2 \|(u, v)\|^2_{L^2} \le \|f\|^2` for $`(u, v) = T_{\xi}^{-1} f`
  ({forward}`TauCeti.SeibergWitten.mul_norm_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le`).
  So $`T_{\xi}` is invertible as a bounded operator
  ({forward}`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel`), and
  {name}`ContinuousLinearMap.inverse` gives the same inverse
  ({forward}`TauCeti.SeibergWitten.inverse_sobolevFrequencyNormalModel`).
* *Smoothness.* $`T_{\xi}` is affine in the $`L^\infty` class $`a` and real linear in $`\xi`, so it
  is a smooth function of the pair $`(a, \xi)` in operator norm
  ({forward}`TauCeti.SeibergWitten.contDiff_sobolevFrequencyNormalModel`).

A stability inequality alone does not give surjectivity: it is the index count at $`\xi = 0`, where
the kernel of $`L_x` and the cokernel of $`L_x^*` cancel, that makes $`T_{\xi}` onto. Here
$`T_{\xi}` is the full frozen-coefficient model at frequency $`\xi`, with no compression or
projection applied.

## Main definitions

* {forward}`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`: the realization $`T_{\xi}` on
  $`H^1`.
* {forward}`TauCeti.SeibergWitten.sobolevFrequencyNormalModelEquiv`: its inverse for $`\xi \ne 0`.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Complex MeasureTheory Filter TopologicalSpace Module
open scoped ENNReal Topology RealInnerProductSpace Distributions

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-! ### The realization -/

/-- *The frozen normal model at frequency {lean}`ξ` on $`H^1`.* The bounded operator
$`(u, v) \mapsto (L_x u - b_N(\xi) v, L_x^* v + b_P(\xi) u)` from
$`H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4` to the $`L^2` product
$`L^2(\mathbb{C}; \mathbb{R}^4) \oplus_2 L^2(\mathbb{C}; \mathbb{R}^4)`, whose zeroth-order
coefficients are given by the $`L^\infty` class {lean}`a` of the field $`x`. -/
def sobolevFrequencyNormalModel (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (ξ : ℂ) :
    (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ]
      WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((Vortex.sobolevGaugeFixedOperator a).comp (.fst ℝ _ _) -
        ((normalFrequencyCoupling ξ).compLpL 2 μ⊤).comp
          (Vortex.sobolevFieldValues.comp (.snd ℝ _ _))).prod
      ((Vortex.sobolevGaugeFixedAdjoint a).comp (.snd ℝ _ _) +
        ((pairedFrequencyCoupling ξ).compLpL 2 μ⊤).comp
          (Vortex.sobolevFieldValues.comp (.fst ℝ _ _))))

variable (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (ξ : ℂ)

/-- The first row of the realization: $`L_x u - b_N(\xi) v`. -/
theorem fst_sobolevFrequencyNormalModel
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    (sobolevFrequencyNormalModel a ξ y).fst = Vortex.sobolevGaugeFixedOperator a y.1 -
      (normalFrequencyCoupling ξ).compLpL 2 μ⊤ (Vortex.sobolevFieldValues y.2) := by
  simp [sobolevFrequencyNormalModel]

/-- The second row of the realization: $`L_x^* v + b_P(\xi) u`. -/
theorem snd_sobolevFrequencyNormalModel
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    (sobolevFrequencyNormalModel a ξ y).snd = Vortex.sobolevGaugeFixedAdjoint a y.2 +
      (pairedFrequencyCoupling ξ).compLpL 2 μ⊤ (Vortex.sobolevFieldValues y.1) := by
  simp [sobolevFrequencyNormalModel]

/-! ### The energy identity -/

variable {a} {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- On a pair of test fields $`(U, V)`, the first row of the realization is the classical normal row
$`L_x U - b_N(\xi) V` almost everywhere. -/
theorem fst_sobolevFrequencyNormalModel_ofTestFunctionₗ_ae_eq (hax : a =ᵐ[μ⊤] x)
    (φ ψ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    (sobolevFrequencyNormalModel a ξ (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j),
        fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (ψ j))).fst =ᵐ[μ⊤]
      frequencyNormalRow x ξ (Vortex.testField φ) (Vortex.testField ψ) := by
  rw [fst_sobolevFrequencyNormalModel]
  filter_upwards [Lp.coeFn_sub (Vortex.sobolevGaugeFixedOperator a _)
      ((normalFrequencyCoupling ξ).compLpL 2 μ⊤ (Vortex.sobolevFieldValues _)),
    Vortex.sobolevGaugeFixedOperator_ae_eq_gaugeFixedOperator hax
      ((Vortex.contDiff_testField φ).of_le (by simp))
      (Vortex.value_ofTestFunctionₗ_ae_eq_testField φ),
    (normalFrequencyCoupling ξ).coeFn_compLpL (Vortex.sobolevFieldValues
      (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (ψ j))),
    Vortex.sobolevFieldValues_ofTestFunctionₗ_ae ψ] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, frequencyNormalRow_apply, normalFrequencyCoupling_apply]

/-- On a pair of test fields $`(U, V)`, the second row of the realization is the classical paired
row $`L_x^* V + b_P(\xi) U` almost everywhere. -/
theorem snd_sobolevFrequencyNormalModel_ofTestFunctionₗ_ae_eq (hax : a =ᵐ[μ⊤] x)
    (φ ψ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    (sobolevFrequencyNormalModel a ξ (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j),
        fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (ψ j))).snd =ᵐ[μ⊤]
      frequencyPairedRow x ξ (Vortex.testField φ) (Vortex.testField ψ) := by
  rw [snd_sobolevFrequencyNormalModel]
  filter_upwards [Lp.coeFn_add (Vortex.sobolevGaugeFixedAdjoint a _)
      ((pairedFrequencyCoupling ξ).compLpL 2 μ⊤ (Vortex.sobolevFieldValues _)),
    Vortex.sobolevGaugeFixedAdjoint_ae_eq_gaugeFixedAdjoint hax
      ((Vortex.contDiff_testField ψ).of_le (by simp))
      (Vortex.value_ofTestFunctionₗ_ae_eq_testField ψ),
    (pairedFrequencyCoupling ξ).coeFn_compLpL (Vortex.sobolevFieldValues
      (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))),
    Vortex.sobolevFieldValues_ofTestFunctionₗ_ae φ] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, frequencyPairedRow_apply, pairedFrequencyCoupling_apply]

/-- *The energy identity of the frozen normal model on $`H^1`.* For a continuous field {lean}`x`
with $`L^\infty` class {lean}`a` and every pair
$`(u, v) \in H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`,

$`\|T_{\xi} (u, v)\|^2 = \|L_x u\|^2 + \|L_x^* v\|^2 + |\xi|^2 (\|u\|^2_{L^2} + \|v\|^2_{L^2})`. -/
theorem norm_sobolevFrequencyNormalModel_sq (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    ‖sobolevFrequencyNormalModel a ξ y‖ ^ 2 =
      ‖Vortex.sobolevGaugeFixedOperator a y.1‖ ^ 2 + ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖ ^ 2 +
        ‖ξ‖ ^ 2 * (‖Vortex.sobolevFieldValues y.1‖ ^ 2 + ‖Vortex.sobolevFieldValues y.2‖ ^ 2) := by
  -- Both sides are continuous in `y`, and agree on the dense set of pairs of test fields.
  have hd := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℂ)) (p := 2)
    (by norm_num)
  induction y using ((DenseRange.piMap fun _ : Fin 4 ↦ hd).prodMap
    (DenseRange.piMap fun _ : Fin 4 ↦ hd)).induction_on with
  | hp =>
    refine isClosed_eq ((sobolevFrequencyNormalModel a ξ).continuous.norm.pow 2) ?_
    fun_prop
  | ih χ =>
    obtain ⟨φ, ψ⟩ := χ
    have hU : ContDiff ℝ 1 (Vortex.testField φ) := (Vortex.contDiff_testField φ).of_le (by simp)
    have hV : ContDiff ℝ 1 (Vortex.testField ψ) := (Vortex.contDiff_testField ψ).of_le (by simp)
    have hUc := Vortex.hasCompactSupport_testField φ
    have hVc := Vortex.hasCompactSupport_testField ψ
    have iN := (continuous_frequencyNormalRow (ξ := ξ) hx hU
      hV.continuous).integrable_norm_sq_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_frequencyNormalRow hUc hVc)
    have iP := (continuous_frequencyPairedRow (ξ := ξ) hx hU.continuous
      hV).integrable_norm_sq_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_frequencyPairedRow hUc hVc)
    have hmap (χ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
        Pi.map (fun _ ↦ ⇑(W1p.ofTestFunctionₗ (volume : Measure ℂ) ⊤ 2)) χ =
          fun j ↦ W1p.ofTestFunctionₗ (volume : Measure ℂ) ⊤ 2 (χ j) :=
      funext fun j ↦ Pi.map_apply _ _ j
    simp only [Prod.map_apply, hmap]
    -- Every norm is the integral of the squared norm of the corresponding classical field.
    rw [WithLp.prod_norm_sq_eq_of_L2,
      Lp.norm_sq_eq_integral_of_ae_eq
        (fst_sobolevFrequencyNormalModel_ofTestFunctionₗ_ae_eq ξ hax φ ψ),
      Lp.norm_sq_eq_integral_of_ae_eq
        (snd_sobolevFrequencyNormalModel_ofTestFunctionₗ_ae_eq ξ hax φ ψ),
      Lp.norm_sq_eq_integral_of_ae_eq (Vortex.sobolevGaugeFixedOperator_ae_eq_gaugeFixedOperator
        hax hU (Vortex.value_ofTestFunctionₗ_ae_eq_testField φ)),
      Lp.norm_sq_eq_integral_of_ae_eq (Vortex.sobolevGaugeFixedAdjoint_ae_eq_gaugeFixedAdjoint
        hax hV (Vortex.value_ofTestFunctionₗ_ae_eq_testField ψ)),
      Lp.norm_sq_eq_integral_of_ae_eq (Vortex.sobolevFieldValues_ofTestFunctionₗ_ae φ),
      Lp.norm_sq_eq_integral_of_ae_eq (Vortex.sobolevFieldValues_ofTestFunctionₗ_ae ψ)]
    simp only [Opens.coe_top, Measure.restrict_univ]
    rw [← integral_add iN iP, integral_norm_sq_add_norm_sq_frequencyNormalModel hx hU hV hUc hVc]

/-- *Clifford coercivity on $`H^1`.* For a continuous field {lean}`x` with $`L^\infty` class
{lean}`a`, $`|\xi|^2 (\|u\|^2_{L^2} + \|v\|^2_{L^2}) \le \|T_{\xi} (u, v)\|^2`. -/
theorem mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    ‖ξ‖ ^ 2 * (‖Vortex.sobolevFieldValues y.1‖ ^ 2 + ‖Vortex.sobolevFieldValues y.2‖ ^ 2) ≤
      ‖sobolevFrequencyNormalModel a ξ y‖ ^ 2 := by
  rw [norm_sobolevFrequencyNormalModel_sq ξ hx hax]
  nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedOperator a y.1‖,
    sq_nonneg ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖]

/-- *The frozen normal model is injective at every nonzero frequency*, for a continuous field
{lean}`x` with $`L^\infty` class {lean}`a`. -/
theorem injective_sobolevFrequencyNormalModel (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    (hξ : ξ ≠ 0) : Function.Injective (sobolevFrequencyNormalModel a ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h := mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq ξ hx hax y
  rw [hy, norm_zero] at h
  have hξ₂ : 0 < ‖ξ‖ ^ 2 := by positivity
  have h₁ : ‖Vortex.sobolevFieldValues y.1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖Vortex.sobolevFieldValues y.1‖,
      sq_nonneg ‖Vortex.sobolevFieldValues y.2‖]
  have h₂ : ‖Vortex.sobolevFieldValues y.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖Vortex.sobolevFieldValues y.1‖,
      sq_nonneg ‖Vortex.sobolevFieldValues y.2‖]
  refine Prod.ext (Vortex.sobolevFieldValues_injective ?_) (Vortex.sobolevFieldValues_injective ?_)
  · rw [Prod.fst_zero, map_zero]
    simpa using h₁
  · rw [Prod.snd_zero, map_zero]
    simpa using h₂

/-! ### Coercivity at a vortex -/

/-- The integrals over a disc of the squared values of the four coordinates of a variation are
at most its squared $`L^2` norm. -/
private theorem sum_setIntegral_ball_value_sq_le (R : ℝ)
    (u : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∑ j, ∫ z in Metric.ball (0 : ℂ) R, W1p.value (u j) z ^ 2 ≤
      ‖Vortex.sobolevFieldValues u‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_of_ae_eq (Vortex.sobolevFieldValues_ae_eq u)]
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hi (j : Fin 4) : Integrable (fun z ↦ W1p.value (u j) z ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.value (u j))).integrable_sq
  calc ∑ j, ∫ z in Metric.ball (0 : ℂ) R, W1p.value (u j) z ^ 2
      ≤ ∑ j, ∫ z, W1p.value (u j) z ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ setIntegral_le_integral (hi j)
          (.of_forall fun z ↦ sq_nonneg _)
    _ = ∫ z, ∑ j, W1p.value (u j) z ^ 2 := (integral_finsetSum _ fun j _ ↦ hi j).symm
    _ = ∫ z, ‖(WithLp.toLp 2 fun j ↦ W1p.value (u j) z : EuclideanSpace ℝ (Fin 4))‖ ^ 2 :=
        integral_congr_ae (.of_forall fun z ↦ by simp [EuclideanSpace.real_norm_sq_eq])

/-- *The coercive estimate of the frozen normal model at a nonzero frequency.* At a $`C^1` vortex
{lean}`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity and with $`L^\infty` class
{lean}`a`, for $`\xi \ne 0` there is $`C` with $`\|(u, v)\|_{H^1} \le C \|T_{\xi} (u, v)\|` for
every pair in $`H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`. -/
theorem exists_norm_le_mul_norm_sobolevFrequencyNormalModel (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    (hax : a =ᵐ[μ⊤] x) (hξ : ξ ≠ 0) :
    ∃ C ≥ 0, ∀ y, ‖y‖ ≤ C * ‖sobolevFrequencyNormalModel a ξ y‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := Vortex.exists_norm_le_mul_norm_sobolevGaugeFixedAdjoint hx hsol hlim hax
  obtain ⟨R, -, C₂, hC₂, h₂⟩ :=
    Vortex.exists_norm_sq_le_mul_norm_sobolevGaugeFixedOperator_sq_add hx hsol hlim hcov hax
  have hξ₂ : 0 < ‖ξ‖ ^ 2 := by positivity
  set K := C₂ * (1 + (‖ξ‖ ^ 2)⁻¹)
  have hK : 0 ≤ K := by positivity
  refine ⟨max (√K) C₁, le_max_of_le_right hC₁.le, fun y ↦ ?_⟩
  set T := ‖sobolevFrequencyNormalModel a ξ y‖
  set N₁ := ‖Vortex.sobolevFieldValues y.1‖
  set N₂ := ‖Vortex.sobolevFieldValues y.2‖
  have hE := norm_sobolevFrequencyNormalModel_sq ξ hx.continuous hax y
  have hN : 0 ≤ ‖ξ‖ ^ 2 * (N₁ ^ 2 + N₂ ^ 2) := by positivity
  have hL : ‖Vortex.sobolevGaugeFixedOperator a y.1‖ ^ 2 ≤ T ^ 2 := by
    nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖]
  have hA : ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖ ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedOperator a y.1‖])
  have hV : N₁ ^ 2 ≤ (‖ξ‖ ^ 2)⁻¹ * T ^ 2 := by
    rw [le_inv_mul_iff₀ hξ₂]
    nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedOperator a y.1‖,
      sq_nonneg ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖, sq_nonneg N₂, hξ₂]
  -- The first component, by the coercive estimate of `L_x` and the Clifford coercivity.
  have hy₁ : ‖y.1‖ ≤ √K * T := by
    have h := (h₂ y.1).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (sum_setIntegral_ball_value_sq_le R y.1) _) hC₂)
    have hsq : ‖y.1‖ ^ 2 ≤ K * T ^ 2 := by
      refine h.trans ?_
      have : ‖Vortex.sobolevGaugeFixedOperator a y.1‖ ^ 2 + N₁ ^ 2 ≤
          (1 + (‖ξ‖ ^ 2)⁻¹) * T ^ 2 := by nlinarith [hL, hV]
      calc C₂ * (‖Vortex.sobolevGaugeFixedOperator a y.1‖ ^ 2 + N₁ ^ 2)
          ≤ C₂ * ((1 + (‖ξ‖ ^ 2)⁻¹) * T ^ 2) := mul_le_mul_of_nonneg_left this hC₂
        _ = K * T ^ 2 := by ring
    calc ‖y.1‖ = √(‖y.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(K * T ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √K * T := by rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)]
  -- The second component, by the coercive estimate of `L_x*`.
  have hy₂ : ‖y.2‖ ≤ C₁ * T := (h₁ y.2).trans (mul_le_mul_of_nonneg_left hA hC₁.le)
  rw [Prod.norm_def]
  exact max_le (hy₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hy₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-! ### Smoothness in the coefficient and the frequency, and the block sum at frequency zero -/

/-- *The realization is smooth in the coefficient and the frequency.* It is affine in the
$`L^\infty` class $`a` and real linear in the frequency $`\xi`, so it is a smooth function of the
pair, in operator norm. -/
theorem contDiff_sobolevFrequencyNormalModel {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ × ℂ ↦
      sobolevFrequencyNormalModel p.1 p.2 := by
  -- Composition `L ↦ L.compLpL 2 μ⊤` is a bounded linear map of `L`.
  have hc := ((ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))).compLpL₂ 2 μ⊤).contDiff (n := n)
  -- The instance search for the operator space is slow; supply its topological group structure.
  have hG : IsTopologicalAddGroup ((Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) ×
      (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :=
    ContinuousLinearMap.isTopologicalAddGroup
  have := hG.toContinuousAdd
  have := hG.to_continuousSub
  have h₁ : ContDiff ℝ n fun p : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ × ℂ ↦
      (Vortex.sobolevGaugeFixedOperator p.1).comp (.fst ℝ _ _) -
        ((normalFrequencyCoupling p.2).compLpL 2 μ⊤).comp
          (Vortex.sobolevFieldValues.comp (.snd ℝ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) _)) :=
    ((Vortex.contDiff_sobolevGaugeFixedOperator.comp contDiff_fst).clm_comp contDiff_const).sub
      (((hc.comp contDiff_normalFrequencyCoupling).comp contDiff_snd).clm_comp contDiff_const)
  have h₂ : ContDiff ℝ n fun p : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ × ℂ ↦
      (Vortex.sobolevGaugeFixedAdjoint p.1).comp (.snd ℝ _ _) +
        ((pairedFrequencyCoupling p.2).compLpL 2 μ⊤).comp
          (Vortex.sobolevFieldValues.comp (.fst ℝ _ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2))) :=
    ((Vortex.contDiff_sobolevGaugeFixedAdjoint.comp contDiff_fst).clm_comp contDiff_const).add
      (((hc.comp contDiff_pairedFrequencyCoupling).comp contDiff_snd).clm_comp contDiff_const)
  -- The realization is the sum of its two rows, placed in the two factors of the target.
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)).symm.toContinuousLinearMap
  have hT : (fun p : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ × ℂ ↦ sobolevFrequencyNormalModel p.1 p.2) =
      fun p ↦ (e.comp (.inl ℝ _ _)).comp ((Vortex.sobolevGaugeFixedOperator p.1).comp (.fst ℝ _ _) -
          ((normalFrequencyCoupling p.2).compLpL 2 μ⊤).comp
            (Vortex.sobolevFieldValues.comp (.snd ℝ _ _))) +
        (e.comp (.inr ℝ _ _)).comp ((Vortex.sobolevGaugeFixedAdjoint p.1).comp (.snd ℝ _ _) +
          ((pairedFrequencyCoupling p.2).compLpL 2 μ⊤).comp
            (Vortex.sobolevFieldValues.comp (.fst ℝ _ _))) := by
    ext1 p
    refine ContinuousLinearMap.ext fun y ↦ (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)
    · simpa [e] using fst_sobolevFrequencyNormalModel p.1 p.2 y
    · simpa [e] using snd_sobolevFrequencyNormalModel p.1 p.2 y
  rw [hT]
  exact (contDiff_const.clm_comp h₁).add (contDiff_const.clm_comp h₂)

/-- The realization depends continuously on the frequency, in operator norm. -/
theorem continuous_sobolevFrequencyNormalModel : Continuous (sobolevFrequencyNormalModel a) := by
  -- Composition `L ↦ L.compLpL 2 μ⊤` is a bounded linear map of `L`.
  have hc := ((ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))).compLpL₂ 2 μ⊤).continuous
  have hN := hc.comp continuous_normalFrequencyCoupling
  have hP := hc.comp continuous_pairedFrequencyCoupling
  -- The instance search for the operator space is slow; supply its topological group structure.
  have hG : IsTopologicalAddGroup ((Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) ×
      (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :=
    ContinuousLinearMap.isTopologicalAddGroup
  have := hG.toContinuousAdd
  have := hG.to_continuousSub
  have h₁ : Continuous fun ξ ↦ (Vortex.sobolevGaugeFixedOperator a).comp
      (.fst ℝ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) -
        ((normalFrequencyCoupling ξ).compLpL 2 μ⊤).comp (Vortex.sobolevFieldValues.comp
          (.snd ℝ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2))) :=
    continuous_const.sub (hN.clm_comp continuous_const)
  have h₂ : Continuous fun ξ ↦ (Vortex.sobolevGaugeFixedAdjoint a).comp
      (.snd ℝ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) +
        ((pairedFrequencyCoupling ξ).compLpL 2 μ⊤).comp (Vortex.sobolevFieldValues.comp
          (.fst ℝ (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2))) :=
    continuous_const.add (hP.clm_comp continuous_const)
  exact continuous_const.clm_comp ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (h₁.prodMk h₂))

/-- At frequency zero the realization is the block sum of the realizations of $`L_x` and
$`L_x^*`. -/
theorem sobolevFrequencyNormalModel_zero :
    sobolevFrequencyNormalModel a 0 =
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        ((Vortex.sobolevGaugeFixedOperator a).prodMap (Vortex.sobolevGaugeFixedAdjoint a)) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp [sobolevFrequencyNormalModel, Prod.map_def]

/-- At frequency zero the first row of the realization is $`L_x u`. -/
theorem fst_sobolevFrequencyNormalModel_zero
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    (sobolevFrequencyNormalModel a 0 y).fst = Vortex.sobolevGaugeFixedOperator a y.1 := by
  simp [sobolevFrequencyNormalModel_zero]

/-- At frequency zero the second row of the realization is $`L_x^* v`. -/
theorem snd_sobolevFrequencyNormalModel_zero
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    (sobolevFrequencyNormalModel a 0 y).snd = Vortex.sobolevGaugeFixedAdjoint a y.2 := by
  simp [sobolevFrequencyNormalModel_zero]

/-! ### Fredholm property, index and inverse -/

section Vortex

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hcov hax

/-- At frequency zero, at a vortex, the realization is Fredholm of index $`0`: the index
$`\dim \ker L_x` of $`L_x` and the index $`-\dim \ker L_x` of $`L_x^*` cancel. -/
private theorem isFredholm_sobolevFrequencyNormalModel_zero :
    (sobolevFrequencyNormalModel a 0).IsFredholm ∧ (sobolevFrequencyNormalModel a 0).index = 0 := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hL : (Vortex.sobolevGaugeFixedOperator a).IsFredholm :=
    ContinuousLinearMap.IsFredholm.of_surjective hsurj
  have hA := Vortex.isFredholm_sobolevGaugeFixedAdjoint hx hsol hlim hax
  rw [sobolevFrequencyNormalModel_zero]
  refine ⟨(hL.prodMap hA).equiv_comp _, ?_⟩
  rw [ContinuousLinearMap.index_equiv_comp, hL.index_prodMap hA,
    (Vortex.sobolevGaugeFixedOperator a).index_of_surjective hsurj,
    Vortex.index_sobolevGaugeFixedAdjoint_eq_neg_finrank_ker_sobolevGaugeFixedOperator hx hsol
      hlim hax]
  ring

/-- *The frozen normal model is Fredholm at every frequency*, at a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity. -/
theorem isFredholm_sobolevFrequencyNormalModel : (sobolevFrequencyNormalModel a ξ).IsFredholm := by
  have h0 := isFredholm_sobolevFrequencyNormalModel_zero hx hsol hlim hcov hax
  refine ContinuousOn.isFredholm_of_isPreconnected
    (continuous_sobolevFrequencyNormalModel (a := a)).continuousOn (fun ζ _ ↦ ?_) (fun ζ _ ↦ ?_)
    isPreconnected_univ (Set.mem_univ 0) h0.1 (Set.mem_univ ξ)
  · rcases eq_or_ne ζ 0 with rfl | hζ
    · exact h0.1.finite_ker
    · rw [LinearMap.ker_eq_bot.2 (injective_sobolevFrequencyNormalModel ζ hx.continuous hax hζ)]
      infer_instance
  · rcases eq_or_ne ζ 0 with rfl | hζ
    · exact h0.1.isClosed_range
    · obtain ⟨C, hC, h⟩ := exists_norm_le_mul_norm_sobolevFrequencyNormalModel ζ hx hsol hlim hcov
        hax hζ
      exact (((sobolevFrequencyNormalModel a ζ).antilipschitz_of_bound (K := C.toNNReal) fun y ↦ by
        rw [Real.coe_toNNReal _ hC]; exact h y).isClosedEmbedding
          (sobolevFrequencyNormalModel a ζ).uniformContinuous).isClosed_range

/-- *The frozen normal model has index $`0` at every frequency*, at a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity. -/
theorem index_sobolevFrequencyNormalModel : (sobolevFrequencyNormalModel a ξ).index = 0 := by
  rw [← (isFredholm_sobolevFrequencyNormalModel_zero hx hsol hlim hcov hax).2]
  exact ContinuousOn.index_eq_of_isPreconnected
    (continuous_sobolevFrequencyNormalModel (a := a)).continuousOn
    (fun ζ _ ↦ isFredholm_sobolevFrequencyNormalModel ζ hx hsol hlim hcov hax) isPreconnected_univ
    (Set.mem_univ ξ) (Set.mem_univ 0)

/-- *The frozen normal model is invertible at every nonzero frequency*, at a $`C^1` vortex {lean}`x`
with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity: it is injective of index $`0`. -/
theorem bijective_sobolevFrequencyNormalModel (hξ : ξ ≠ 0) :
    Function.Bijective (sobolevFrequencyNormalModel a ξ) := by
  have := (isFredholm_sobolevFrequencyNormalModel ξ hx hsol hlim hcov hax).finite_coker
  exact (sobolevFrequencyNormalModel a ξ).bijective_of_injective_of_index_eq_zero
    (injective_sobolevFrequencyNormalModel ξ hx.continuous hax hξ)
    (index_sobolevFrequencyNormalModel ξ hx hsol hlim hcov hax)

/-- *The inverse of the frozen normal model* at a nonzero frequency {lean}`ξ`, at a $`C^1` vortex
{lean}`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity: the realization as an
isomorphism
$`H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4 \simeq L^2(\mathbb{C}; \mathbb{R}^4) \oplus_2 L^2(\mathbb{C}; \mathbb{R}^4)`.
-/
def sobolevFrequencyNormalModelEquiv (hξ : ξ ≠ 0) :
    ((Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) ≃L[ℝ]
      WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :=
  ContinuousLinearEquiv.ofBijective (sobolevFrequencyNormalModel a ξ)
    (LinearMap.ker_eq_bot.2 (bijective_sobolevFrequencyNormalModel ξ hx hsol hlim hcov hax hξ).1)
    (LinearMap.range_eq_top.2 (bijective_sobolevFrequencyNormalModel ξ hx hsol hlim hcov hax hξ).2)

/-- The isomorphism is the realization. -/
theorem coe_sobolevFrequencyNormalModelEquiv (hξ : ξ ≠ 0) :
    ⇑(sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ) =
      sobolevFrequencyNormalModel a ξ :=
  ContinuousLinearEquiv.coeFn_ofBijective _ _ _

/-- The isomorphism, as a bounded operator, is the realization. -/
theorem toContinuousLinearMap_sobolevFrequencyNormalModelEquiv (hξ : ξ ≠ 0) :
    (sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ :
      (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ]
        WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) =
      sobolevFrequencyNormalModel a ξ :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- *The realization is invertible at every nonzero frequency*, at a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity. -/
theorem isInvertible_sobolevFrequencyNormalModel (hξ : ξ ≠ 0) :
    (sobolevFrequencyNormalModel a ξ).IsInvertible :=
  ⟨_, toContinuousLinearMap_sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ⟩

/-- *The inverse of the realization at a nonzero frequency* is the inverse of the isomorphism
{name}`TauCeti.SeibergWitten.sobolevFrequencyNormalModelEquiv`. -/
theorem inverse_sobolevFrequencyNormalModel (hξ : ξ ≠ 0) :
    (sobolevFrequencyNormalModel a ξ).inverse =
      ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm :
        WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) →L[ℝ]
          (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) := by
  rw [← toContinuousLinearMap_sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ,
    ContinuousLinearMap.inverse_equiv]

/-- The realization undoes its inverse: $`T_{\xi} (T_{\xi}^{-1} f) = f`. -/
theorem sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply (hξ : ξ ≠ 0)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    sobolevFrequencyNormalModel a ξ
      ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f) = f := by
  rw [← coe_sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ,
    ContinuousLinearEquiv.apply_symm_apply]

/-- *The $`L^2` bound of the inverse*: for $`(u, v) = T_{\xi}^{-1} f`,
$`|\xi|^2 (\|u\|^2_{L^2} + \|v\|^2_{L^2}) \le \|f\|^2`. -/
theorem mul_norm_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le (hξ : ξ ≠ 0)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    ‖ξ‖ ^ 2 * (‖Vortex.sobolevFieldValues
        ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).1‖ ^ 2 +
      ‖Vortex.sobolevFieldValues
        ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).2‖ ^ 2) ≤
      ‖f‖ ^ 2 := by
  have h := mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq ξ hx.continuous hax
    ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f)
  rwa [sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply] at h

end Vortex

end TauCeti.SeibergWitten
