/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Realization
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Vacuum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The frozen normal model at the vacuum is invertible at every frequency

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on $`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` by a plane vortex $`x`
in the normal factor; away from the curve the model field is the vacuum $`x_0 = (0, 0, 1/2, 0)`
({name}`TauCeti.Vortex.vacuumField`). At a base frequency $`\xi \in \mathbb{C}` the frozen normal
model is the bounded operator ({name}`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

$`T_{\xi} (u, v) = (L_x u - b_N(\xi) v, L_x^* v + b_P(\xi) u) : H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4 \to L^2 \oplus_2 L^2`.

At a vortex of degree $`m \ge 1` it is invertible only for $`\xi \ne 0`: at $`\xi = 0` it is the
block sum of $`L_x` and $`L_x^*`, with a kernel and a cokernel of dimension $`2m`, and the $`L^2`
bound of its inverse at $`\xi \ne 0` is $`1 / |\xi|`
({name}`TauCeti.SeibergWitten.mul_norm_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le`). At
the vacuum the mass $`1 / 4` of $`L_0` and $`L_0^*` removes this degeneration. The energy identity
$`\|T_{\xi} (u, v)\|^2 = \|L_0 u\|^2 + \|L_0^* v\|^2 + |\xi|^2 (\|u\|^2 + \|v\|^2)`
({name}`TauCeti.SeibergWitten.norm_sobolevFrequencyNormalModel_sq`) and the vacuum lower bounds
$`\|u\|^2 \le 4 \|L_0 u\|^2`, $`\|v\|^2 \le 4 \|L_0^* v\|^2` on $`H^1`
({name}`TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq`,
{name}`TauCeti.Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq`) give

$`(1 / 4 + |\xi|^2) (\|u\|^2_{L^2} + \|v\|^2_{L^2}) \le \|T_{\xi} (u, v)\|^2`

for every frequency, zero included (TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField)}`mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField`).
This is the symbol bound $`\|L_0 x\|^2 \ge (|\xi|^2 + 1 / 4) \|x\|^2` of the flat vacuum operator on
$`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` in the base frequency.

Since $`L_0` and $`L_0^*` are isomorphisms $`H^1 \to L^2`
({name}`TauCeti.Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField`,
{name}`TauCeti.Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField`), and the energy
identity bounds $`\|L_0 u\|` and $`\|L_0^* v\|` by $`\|T_{\xi} (u, v)\|`, there is $`C` with
$`\|(u, v)\|_{H^1} \le C \|T_{\xi} (u, v)\|` for every frequency (TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField)}`exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`).
So every $`T_{\xi}` is injective, and together with its index $`0`
({name}`TauCeti.SeibergWitten.index_sobolevFrequencyNormalModel`) it is invertible
({forward}`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`),
with inverses bounded uniformly in the frequency, also in the $`H^1` norm: $`\|T_{\xi}^{-1}\| \le C`
for every $`\xi \in \mathbb{C}` (TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField)}`exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField`).
The inverse is a smooth function of the frequency on all of $`\mathbb{C}`
({forward}`TauCeti.SeibergWitten.contDiff_inverse_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`).

## Main results

* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField)}`mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField`:
  the lower bound $`(1 / 4 + |\xi|^2) \|(u, v)\|^2_{L^2} \le \|T_{\xi} (u, v)\|^2` at the vacuum.
* {forward}`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`: at
  the vacuum, the frozen normal model is invertible at every frequency.
* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField)}`exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField`:
  its inverses are bounded uniformly in the frequency.
* {forward}`TauCeti.SeibergWitten.contDiff_inverse_sobolevFrequencyNormalModel_of_ae_eq_vacuumField`:
  the inverse is smooth in the frequency.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- *The vacuum lower bound of the frozen normal model.* At an $`L^\infty` class {lean}`a` of the
vacuum, for every frequency {lean}`ξ` and every pair
$`(u, v) \in H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`,

$`(1 / 4 + |\xi|^2) (\|u\|^2_{L^2} + \|v\|^2_{L^2}) \le \|T_{\xi} (u, v)\|^2`. -/
theorem mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    (1 / 4 + ‖ξ‖ ^ 2) *
        (‖Vortex.sobolevFieldValues y.1‖ ^ 2 + ‖Vortex.sobolevFieldValues y.2‖ ^ 2) ≤
      ‖sobolevFrequencyNormalModel a ξ y‖ ^ 2 := by
  rw [norm_sobolevFrequencyNormalModel_sq ξ (Vortex.contDiff_vacuumField (n := 0)).continuous ha]
  nlinarith [Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedOperator_sq ha y.1,
    Vortex.norm_sobolevFieldValues_sq_le_four_mul_norm_sobolevGaugeFixedAdjoint_sq ha y.2]

/-- *The uniform coercive estimate of the frozen normal model at the vacuum.* At an $`L^\infty`
class of the vacuum there is $`C` with $`\|(u, v)\|_{H^1} \le C \|T_{\xi} (u, v)\|` for every
frequency $`\xi` and every pair in $`H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`. -/
theorem exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) :
    ∃ C ≥ 0, ∀ ξ y, ‖y‖ ≤ C * ‖sobolevFrequencyNormalModel a ξ y‖ := by
  have h₁ := (Vortex.isInvertible_sobolevGaugeFixedOperator_of_ae_eq_vacuumField ha
    ).norm_le_norm_inverse_mul_norm
  have h₂ := (Vortex.isInvertible_sobolevGaugeFixedAdjoint_of_ae_eq_vacuumField ha
    ).norm_le_norm_inverse_mul_norm
  have hC : 0 ≤ max ‖(Vortex.sobolevGaugeFixedOperator a).inverse‖
      ‖(Vortex.sobolevGaugeFixedAdjoint a).inverse‖ :=
    le_max_of_le_left (ContinuousLinearMap.opNorm_nonneg _)
  set C₁ := ‖(Vortex.sobolevGaugeFixedOperator a).inverse‖
  set C₂ := ‖(Vortex.sobolevGaugeFixedAdjoint a).inverse‖
  refine ⟨max C₁ C₂, hC, fun ξ y ↦ ?_⟩
  set T := ‖sobolevFrequencyNormalModel a ξ y‖
  -- By the energy identity, `‖L₀ u‖ ≤ ‖T_ξ (u, v)‖` and `‖L₀* v‖ ≤ ‖T_ξ (u, v)‖`.
  have hE :=
    norm_sobolevFrequencyNormalModel_sq ξ (Vortex.contDiff_vacuumField (n := 0)).continuous ha y
  have hN : 0 ≤ ‖ξ‖ ^ 2 * (‖Vortex.sobolevFieldValues y.1‖ ^ 2 +
      ‖Vortex.sobolevFieldValues y.2‖ ^ 2) := by positivity
  have hL : ‖Vortex.sobolevGaugeFixedOperator a y.1‖ ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖])
  have hA : ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖ ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedOperator a y.1‖])
  rw [Prod.norm_def]
  exact max_le ((h₁ y.1).trans (mul_le_mul (le_max_left _ _) hL (norm_nonneg _) hC))
    ((h₂ y.2).trans (mul_le_mul (le_max_right _ _) hA (norm_nonneg _) hC))

/-- At an $`L^\infty` class of the vacuum, the frozen normal model is injective at every frequency.
-/
theorem injective_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ) :
    Function.Injective (sobolevFrequencyNormalModel a ξ) := by
  obtain ⟨C, -, h⟩ :=
    exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha
  exact ContinuousLinearMap.injective_of_forall_norm_le (h ξ)

/-- *At the vacuum, the frozen normal model is invertible at every frequency*, zero included: it
is injective by the uniform coercive estimate and has index $`0`. -/
theorem isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ) :
    (sobolevFrequencyNormalModel a ξ).IsInvertible := by
  have hF := isFredholm_sobolevFrequencyNormalModel ξ Vortex.contDiff_vacuumField
    Vortex.equation_vacuumField Vortex.tendsto_normSq_vacuumField
    Vortex.tendsto_covariantDerivative_vacuumField ha
  have := hF.finite_coker
  exact ContinuousLinearMap.isInvertible_iff_bijective.2
    ((sobolevFrequencyNormalModel a ξ).bijective_of_injective_of_index_eq_zero
      (injective_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha ξ)
      (index_sobolevFrequencyNormalModel ξ Vortex.contDiff_vacuumField Vortex.equation_vacuumField
        Vortex.tendsto_normSq_vacuumField Vortex.tendsto_covariantDerivative_vacuumField ha))

/-- *The $`L^2` bound of the inverse at the vacuum*: for $`(u, v) = T_{\xi}^{-1} f`,
$`(1 / 4 + |\xi|^2) (\|u\|^2_{L^2} + \|v\|^2_{L^2}) \le \|f\|^2`, at every frequency {lean}`ξ`. -/
theorem mul_norm_sq_add_norm_sq_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) (ξ : ℂ)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    (1 / 4 + ‖ξ‖ ^ 2) *
        (‖Vortex.sobolevFieldValues ((sobolevFrequencyNormalModel a ξ).inverse f).1‖ ^ 2 +
          ‖Vortex.sobolevFieldValues ((sobolevFrequencyNormalModel a ξ).inverse f).2‖ ^ 2) ≤
      ‖f‖ ^ 2 := by
  have h := mul_norm_sq_add_norm_sq_le_norm_sobolevFrequencyNormalModel_sq_of_ae_eq_vacuumField
    ha ξ ((sobolevFrequencyNormalModel a ξ).inverse f)
  rwa [(isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha ξ).self_apply_inverse f]
    at h

/-- *The inverses of the frozen normal model at the vacuum are bounded uniformly in the frequency*:
at an $`L^\infty` class of the vacuum there is $`C` with $`\|T_{\xi}^{-1}\| \le C` for every
$`\xi \in \mathbb{C}`, in the operator norm from $`L^2 \oplus_2 L^2` to
$`H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`. -/
theorem exists_forall_norm_inverse_sobolevFrequencyNormalModel_le_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) :
    ∃ C ≥ 0, ∀ ξ, ‖(sobolevFrequencyNormalModel a ξ).inverse‖ ≤ C := by
  obtain ⟨C, hC, h⟩ :=
    exists_forall_norm_le_mul_norm_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha
  refine ⟨C, hC, fun ξ ↦ ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_⟩
  have hf := h ξ ((sobolevFrequencyNormalModel a ξ).inverse f)
  rwa [(isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha ξ).self_apply_inverse f]
    at hf

/-- *The inverse of the frozen normal model at the vacuum is smooth in the frequency* on all of
$`\mathbb{C}`, in operator norm. -/
theorem contDiff_inverse_sobolevFrequencyNormalModel_of_ae_eq_vacuumField
    (ha : a =ᵐ[μ⊤] Vortex.vacuumField) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun ξ ↦ (sobolevFrequencyNormalModel a ξ).inverse :=
  (contDiff_sobolevFrequencyNormalModel.comp (contDiff_const.prodMk contDiff_id)).clm_inverse
    (isInvertible_sobolevFrequencyNormalModel_of_ae_eq_vacuumField ha)

end TauCeti.SeibergWitten
