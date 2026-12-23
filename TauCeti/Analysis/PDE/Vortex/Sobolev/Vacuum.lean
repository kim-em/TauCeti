/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Sobolev.Adjoint.Basic
import TauCeti.Analysis.PDE.Vortex.Fredholm
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.Vortex.VacuumOperator.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The vacuum operator and its adjoint on $`H^1` are isomorphisms

At the vacuum $`x_0 = (0, 0, 1/2, 0)` ({name}`TauCeti.Vortex.vacuumField`), the gauge-fixed vortex
operator $`L_0` and its formal adjoint $`L_0^*` satisfy
$`\|L_0 y\|_2^2 = \|\nabla y\|_2^2 + \|y\|_2^2 / 4`, and the same for $`L_0^*`, on Schwartz fields
({name}`TauCeti.Vortex.integral_norm_sq_vacuumOperator`,
{name}`TauCeti.Vortex.integral_norm_sq_vacuumAdjoint`). This file transfers the resulting lower
bound $`\|y\|_2 \le 2 \|L_0 y\|_2` to the realizations
$`H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` at any $`L^\infty` class $`a` of the vacuum
({name}`TauCeti.Vortex.sobolevGaugeFixedOperator`, {name}`TauCeti.Vortex.sobolevGaugeFixedAdjoint`),
by density of test fields in $`H^1(\mathbb{C})`:

* {forward}`TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq`;
* {forward}`TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq`.

So the realization of $`L_0` is injective; that of $`L_0^*` is injective at every vortex with
$`|\alpha| \to 1` ({name}`TauCeti.Vortex.isClosedEmbedding_sobolevGaugeFixedAdjoint`). The
realization of $`L_0` is onto, as at every vortex with $`|\alpha| \to 1`
({name}`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective`), and the range of $`L_0^*` is the
orthogonal complement of the values of the kernel of $`L_0`
({name}`TauCeti.Vortex.range_sobolevGaugeFixedAdjoint`), which is now zero. Hence both realizations
are isomorphisms $`H^1(\mathbb{C})^4 \simeq L^2(\mathbb{C}; \mathbb{R}^4)`:

* {forward}`TauCeti.Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField`;
* {forward}`TauCeti.Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField`.

This is the $`H^1` form of the invertibility of the vacuum operator, which on tempered distributions
is {name}`TauCeti.Vortex.temperedVacuumOperatorEquiv`. At a vortex of degree $`m \ge 1` neither
realization is invertible: $`L_x` has a kernel and $`L_x^*` a cokernel of real dimension $`2m`.

## Main results

* {forward}`TauCeti.Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField`: the
  realization of $`L_0` on $`H^1` is invertible.
* {forward}`TauCeti.Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField`: the
  realization of $`L_0^*` on $`H^1` is invertible.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Distributions ContDiff SchwartzMap

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- A bound $`\|y\|_2^2 \le 4 \|T y\|_2^2` for a bounded operator {lean}`T` on $`H^1(\mathbb{C})^4`
holds everywhere once it holds on fields of test functions. -/
private theorem norm_sobolevFieldValues_sq_le_four_mul_of_testFunction
    (T : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    (hT : ∀ φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ),
      ‖sobolevFieldValues (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))‖ ^ 2 ≤
        4 * ‖T (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))‖ ^ 2)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖T y‖ ^ 2 := by
  -- Both sides are continuous in `y`, and test fields are dense in `H¹(ℂ)⁴`.
  refine (DenseRange.piMap fun _ : Fin 4 ↦
    W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) (by norm_num)).induction_on
      (p := fun y ↦ ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖T y‖ ^ 2) y
      (isClosed_le (sobolevFieldValues.continuous.norm.pow 2)
        (continuous_const.mul (T.continuous.norm.pow 2))) fun φ ↦ ?_
  have hmap : Pi.map (fun _ ↦ ⇑(W1p.ofTestFunctionₗ (volume : Measure ℂ) ⊤ 2)) φ =
      fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j) :=
    funext fun j ↦ Pi.map_apply _ _ j
  rw [hmap]
  exact hT φ

/-- A field of test functions, as a Schwartz field. -/
private def testSchwartzField (φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    𝓢(ℂ, EuclideanSpace ℝ (Fin 4)) :=
  (hasCompactSupport_testField φ).toSchwartzMap (contDiff_testField φ)

private theorem coe_testSchwartzField (φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    ⇑(testSchwartzField φ) = testField φ :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- The squared $`L^2` norm of a field of test functions is the integral of its squared norm. -/
private theorem norm_sobolevFieldValues_ofTestFunctionₗ_sq (φ : Fin 4 → 𝓓((⊤ : Opens ℂ), ℝ)) :
    ‖sobolevFieldValues (fun j ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (φ j))‖ ^ 2 =
      ∫ z, ‖testSchwartzField φ z‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_of_ae_eq (sobolevFieldValues_ofTestFunctionₗ_ae φ),
    coe_testSchwartzField]
  simp only [Opens.coe_top, Measure.restrict_univ]

/-- *The vacuum lower bound for $`L_0` on $`H^1`.* At an $`L^\infty` class {lean}`a` of the vacuum,
$`\|y\|^2_{L^2} \le 4 \|L_0 y\|^2_{L^2}` for every $`y \in H^1(\mathbb{C})^4`. -/
theorem norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq
    (ha : a =ᵐ[μ⊤] vacuumField) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ‖sobolevFieldValues y‖ ^ 2 ≤ 4 * ‖sobolevGaugeFixedOperator a y‖ ^ 2 := by
  refine norm_sobolevFieldValues_sq_le_four_mul_of_testFunction _ (fun φ ↦ ?_) y
  rw [norm_sobolevFieldValues_ofTestFunctionₗ_sq,
    Lp.norm_sq_eq_integral_of_ae_eq (sobolevGaugeFixedOperator_ae_eq_gaugeFixedOperator ha
      ((contDiff_testField φ).of_le (by simp)) (value_ofTestFunctionₗ_ae_eq_testField φ)),
    ← coe_testSchwartzField]
  simp only [Opens.coe_top, Measure.restrict_univ, gaugeFixedOperator_vacuumField]
  exact integral_norm_sq_le_four_mul_integral_norm_sq_vacuumOperator (μ := volume) _

/-- *The vacuum lower bound for $`L_0^*` on $`H^1`.* At an $`L^\infty` class {lean}`a` of the
vacuum, $`\|\eta\|^2_{L^2} \le 4 \|L_0^* \eta\|^2_{L^2}` for every $`\eta \in H^1(\mathbb{C})^4`. -/
theorem norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq
    (ha : a =ᵐ[μ⊤] vacuumField) (η : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ‖sobolevFieldValues η‖ ^ 2 ≤ 4 * ‖sobolevGaugeFixedAdjoint a η‖ ^ 2 := by
  refine norm_sobolevFieldValues_sq_le_four_mul_of_testFunction _ (fun φ ↦ ?_) η
  rw [norm_sobolevFieldValues_ofTestFunctionₗ_sq,
    Lp.norm_sq_eq_integral_of_ae_eq (sobolevGaugeFixedAdjoint_ae_eq_gaugeFixedAdjoint ha
      ((contDiff_testField φ).of_le (by simp)) (value_ofTestFunctionₗ_ae_eq_testField φ)),
    ← coe_testSchwartzField]
  simp only [Opens.coe_top, Measure.restrict_univ, gaugeFixedAdjoint_vacuumField]
  exact integral_norm_sq_le_four_mul_integral_norm_sq_vacuumAdjoint (μ := volume) _

/-- *The realization of $`L_0` on $`H^1` is injective* at an $`L^\infty` class of the vacuum. -/
theorem injective_sobolevGaugeFixedOperator_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    Function.Injective (sobolevGaugeFixedOperator a) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ sobolevFieldValues_injective ?_
  have h := norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq ha y
  rw [hy, norm_zero] at h
  rw [map_zero, ← norm_eq_zero]
  nlinarith [norm_nonneg (sobolevFieldValues y)]

/-- *The realization of $`L_0` on $`H^1` is invertible* at an $`L^\infty` class {lean}`a` of the
vacuum: it is an isomorphism $`H^1(\mathbb{C})^4 \simeq L^2(\mathbb{C}; \mathbb{R}^4)`. It is
injective by the vacuum lower bound, and onto as at every vortex with $`|\alpha| \to 1`. -/
theorem isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    (sobolevGaugeFixedOperator a).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨injective_sobolevGaugeFixedOperator_of_ae_eq_vacuumField ha,
      sobolevGaugeFixedOperator_surjective contDiff_vacuumField equation_vacuumField
        tendsto_normSq_vacuumField ha⟩

/-- *The realization of $`L_0^*` on $`H^1` is invertible* at an $`L^\infty` class {lean}`a` of the
vacuum: it is an isomorphism $`H^1(\mathbb{C})^4 \simeq L^2(\mathbb{C}; \mathbb{R}^4)`. It is
injective as at every vortex with $`|\alpha| \to 1`, and its range is the orthogonal complement of
the values of the kernel of $`L_0`, which is zero. -/
theorem isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField (ha : a =ᵐ[μ⊤] vacuumField) :
    (sobolevGaugeFixedAdjoint a).IsInvertible := by
  refine ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨(isClosedEmbedding_sobolevGaugeFixedAdjoint contDiff_vacuumField equation_vacuumField
      tendsto_normSq_vacuumField ha).injective, LinearMap.range_eq_top.1 ?_⟩
  rw [range_sobolevGaugeFixedAdjoint contDiff_vacuumField equation_vacuumField
      tendsto_normSq_vacuumField ha,
    LinearMap.ker_eq_bot.2 (injective_sobolevGaugeFixedOperator_of_ae_eq_vacuumField ha),
    Submodule.map_bot, Submodule.bot_orthogonal_eq_top]

end TauCeti.Vortex
