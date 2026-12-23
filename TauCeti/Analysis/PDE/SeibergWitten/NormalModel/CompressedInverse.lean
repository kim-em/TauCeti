/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Realization
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Adjoint.Inverse
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# The slow and fast blocks of the inverse of the frozen normal model

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on $`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` by a plane vortex $`x`
in the normal factor. At a base frequency $`\xi \in \mathbb{C}` the frozen normal model is the
bounded operator ({name}`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

$`T_{\xi}(u, v) = (L_x u - b_N(\xi) v, L_x^* v + b_P(\xi) u) : H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4 \to L^2 \oplus_2 L^2`,

where $`L_x` is the gauge-fixed vortex operator and
$`b_P(\xi) u = \operatorname{Re} \xi \cdot u + \operatorname{Im} \xi \cdot J u` is multiplication by
$`\xi` in the complex structure $`J` of variations
({name}`TauCeti.SeibergWitten.pairedFrequencyCoupling`). At a vortex it is invertible for every
$`\xi \ne 0` ({name}`TauCeti.SeibergWitten.sobolevFrequencyNormalModelEquiv`), with
$`|\xi| \|T_{\xi}^{-1} f\|_{L^2} \le \|f\|`. That bound degenerates as $`\xi \to 0`, because $`L_x`
has a kernel. This file splits the inverse into a _slow_ part, which carries the whole degeneration
and is computed exactly, and a _fast_ part, bounded uniformly in $`\xi`.

Let $`K \subseteq L^2(\mathbb{C}; \mathbb{R}^4)` be the values of the kernel of
$`L_x : H^1(\mathbb{C})^4 \to L^2` and $`\Pi` the orthogonal projection onto $`K`, the slow
variables of the model.

* *Kernel and cokernel at frequency zero.* At $`\xi = 0` the model is the block sum of $`L_x`, which
  is onto, and $`L_x^*`, which is injective with range the $`L^2`-orthogonal complement of $`K`. So
  its kernel is $`\ker L_x \times 0`
  ({forward (full := TauCeti.SeibergWitten.ker_sobolevFrequencyNormalModel_zero)}`ker_sobolevFrequencyNormalModel_zero`),
  and its range consists of the pairs $`f` with $`\Pi f_2 = 0`
  ({forward (full := TauCeti.SeibergWitten.mem_range_sobolevFrequencyNormalModel_zero_iff)}`mem_range_sobolevFrequencyNormalModel_zero_iff`):
  its cokernel is $`0 \times K`. The complementary inverse $`G f = (Q f_1, R f_2)`
  ({forward (full := TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse)}`sobolevNormalModelComplementaryInverse`),
  built from the right inverse $`Q` of $`L_x` with values orthogonal to its kernel and the left
  inverse $`R` of $`L_x^*` vanishing on the orthogonal complement of its range, inverts the model up
  to the two slow projections: $`T_0(G f) = (f_1, f_2 - \Pi f_2)`
  ({forward (full := TauCeti.SeibergWitten.sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse)}`sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse`)
  and $`G(T_0 y) = (y_1 - \pi y_1, y_2)`, with $`\pi` the projection of $`H^1(\mathbb{C})^4` onto
  $`\ker L_x` along its $`L^2`-orthogonal complement
  ({forward (full := TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero)}`sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero`).
* *The slow block is multiplication by $`\xi`.* $`K` is preserved by $`J`
  ({name}`TauCeti.Vortex.sobolevVariationAlmostComplexStructure_mem_ker_sobolevGaugeFixedOperator`),
  so by $`b_P(\xi)`
  ({forward (full := TauCeti.SeibergWitten.pairedFrequencyCoupling_compLpL_mem_map_ker_sobolevGaugeFixedOperator)}`pairedFrequencyCoupling_compLpL_mem_map_ker_sobolevGaugeFixedOperator`),
  and so is its orthogonal complement, since $`b_P(\xi)^\dagger = b_P(\operatorname{conj}(\xi))`.
  Hence $`\Pi` commutes with $`b_P(\xi)`
  ({forward (full := TauCeti.SeibergWitten.starProjection_pairedFrequencyCoupling_compLpL)}`starProjection_pairedFrequencyCoupling_compLpL`).
  The range of $`L_x^*` is orthogonal to $`K`
  ({name}`TauCeti.Vortex.starProjection_sobolevGaugeFixedAdjoint_eq_zero`), so the slow component of
  the paired row only sees the slow component of $`u`:
  $`\Pi (L_x^* v + b_P(\xi) u) = b_P(\xi) (\Pi u)`
  ({forward (full := TauCeti.SeibergWitten.starProjection_snd_sobolevFrequencyNormalModel)}`starProjection_snd_sobolevFrequencyNormalModel`).
* *The band estimate on $`H^1`.* If $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` on test fields, as at
  every vortex by the spectral gap of $`L_x L_x^*`, then $`c \|\eta\|^2 \le \|L_x^* \eta\|^2` on
  $`H^1` and $`c \|u - \Pi u\|^2 \le \|L_x u\|^2`
  ({name}`TauCeti.Vortex.mul_norm_sub_starProjection_sq_le_norm_sobolevGaugeFixedOperator_sq`), so
  the energy identity of the model gives, for all $`(u, v)` and all $`\xi`,
  $`c (\|u - \Pi u\|^2 + \|v\|^2) + |\xi|^2 (\|u\|^2 + \|v\|^2) \le \|T_{\xi}(u, v)\|^2`
  ({forward (full := TauCeti.SeibergWitten.mul_add_add_le_norm_sobolevFrequencyNormalModel_sq)}`mul_add_add_le_norm_sobolevFrequencyNormalModel_sq`),
  the $`H^1` form of
  {name}`TauCeti.SeibergWitten.mul_add_add_le_integral_norm_sq_add_norm_sq_frequencyNormalModel`.
* *The compressed inverse.* For $`\xi \ne 0` and $`(u, v) = T_{\xi}^{-1} f`, the slow component of
  $`u` is $`\Pi u = b_P(\xi^{-1}) (\Pi f_2)`
  ({forward (full := TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm)}`starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`),
  of norm $`|\xi|^{-1} \|\Pi f_2\|`
  ({forward (full := TauCeti.SeibergWitten.norm_starProjection_fst_sobolevFrequencyNormalModelEquiv_symm)}`norm_starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`):
  the inverse of the slow block is multiplication by $`\xi^{-1}`. The fast components satisfy
  $`c (\|u - \Pi u\|^2 + \|v\|^2) \le \|f\|^2`
  ({forward (full := TauCeti.SeibergWitten.mul_norm_sub_starProjection_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le)}`mul_norm_sub_starProjection_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le`).
  In $`H^1`, there is a constant $`C`, independent of $`\xi`, such that $`u = k + w` with $`k` in
  the kernel of $`L_x` and with values $`b_P(\xi^{-1}) (\Pi f_2)`, $`\|w\|_{H^1} \le C \|f\|` and
  $`\|v\|_{H^1} \le C \|f\|`
  ({forward (full := TauCeti.SeibergWitten.exists_forall_exists_mem_ker_norm_sobolevFrequencyNormalModelEquiv_symm_sub_le)}`exists_forall_exists_mem_ker_norm_sobolevFrequencyNormalModelEquiv_symm_sub_le`);
  here $`w = Q(L_x u)` for the right inverse $`Q` of $`L_x` with values orthogonal to its kernel.
  The constant is $`\max \|Q\| \|R\|`, for the left inverse $`R` of $`L_x^*` vanishing on the
  orthogonal complement of its range, since $`\|u - \pi u\|_{H^1} \le \|Q\| \|T_{\xi} (u, v)\|` and
  $`\|v\|_{H^1} \le \|R\| \|T_{\xi} (u, v)\|` for every pair and every frequency
  ({forward (full := TauCeti.SeibergWitten.norm_sub_orthogonalKerProjection_le_and_norm_le)}`norm_sub_orthogonalKerProjection_le_and_norm_le`).

So the inverse of the frozen model is $`\xi^{-1}` on the slow block plus a family of operators
bounded uniformly in the frequency. The model is frozen: along a curve the vortex moves with a
divisor, and the moving projections contribute commutator terms, which are not treated here.

## Main definitions

* {forward (full := TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse)}`sobolevNormalModelComplementaryInverse`:
  the complementary inverse $`G f = (Q f_1, R f_2)` of the model at frequency zero.

## Main results

* {forward (full := TauCeti.SeibergWitten.ker_sobolevFrequencyNormalModel_zero)}`ker_sobolevFrequencyNormalModel_zero`,
  {forward (full := TauCeti.SeibergWitten.mem_range_sobolevFrequencyNormalModel_zero_iff)}`mem_range_sobolevFrequencyNormalModel_zero_iff`:
  the kernel and the range of the model at frequency zero.
* {forward (full := TauCeti.SeibergWitten.sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse)}`sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse`,
  {forward (full := TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero)}`sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero`:
  the complementary inverse inverts the model up to the slow projections.
* {forward (full := TauCeti.SeibergWitten.starProjection_snd_sobolevFrequencyNormalModel)}`starProjection_snd_sobolevFrequencyNormalModel`:
  the slow component of the paired row.
* {forward (full := TauCeti.SeibergWitten.mul_add_add_le_norm_sobolevFrequencyNormalModel_sq)}`mul_add_add_le_norm_sobolevFrequencyNormalModel_sq`:
  the band estimate on $`H^1`.
* {forward (full := TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm)}`starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`,
  {forward (full := TauCeti.SeibergWitten.norm_starProjection_fst_sobolevFrequencyNormalModelEquiv_symm)}`norm_starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`:
  the slow part of the inverse.
* {forward (full := TauCeti.SeibergWitten.norm_sub_orthogonalKerProjection_le_and_norm_le)}`norm_sub_orthogonalKerProjection_le_and_norm_le`:
  the fast estimates of the model, with the constants $`\|Q\|` and $`\|R\|`.
* {forward (full := TauCeti.SeibergWitten.mul_norm_sub_starProjection_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le)}`mul_norm_sub_starProjection_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le`,
  {forward (full := TauCeti.SeibergWitten.exists_forall_exists_mem_ker_norm_sobolevFrequencyNormalModelEquiv_symm_sub_le)}`exists_forall_exists_mem_ker_norm_sobolevFrequencyNormalModelEquiv_symm_sub_le`:
  the fast part of the inverse is bounded uniformly in the frequency.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Complex MeasureTheory Filter TopologicalSpace Module
open scoped ENNReal Topology RealInnerProductSpace ComplexConjugate

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2

local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤

/-! ### The paired coupling on $`L^2` -/

section Coupling

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- On $`L^2`, the paired coupling is
$`g \mapsto \operatorname{Re} \xi \cdot g + \operatorname{Im} \xi \cdot J g`. -/
private theorem pairedFrequencyCoupling_compLpL_apply (ξ : ℂ)
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) :
    (pairedFrequencyCoupling ξ).compLpL 2 μ g = ξ.re • g + ξ.im •
      Vortex.variationComplexStructure.toContinuousLinearEquiv.toContinuousLinearMap.compLp g := by
  set J := Vortex.variationComplexStructure.toContinuousLinearEquiv.toContinuousLinearMap
  have h : pairedFrequencyCoupling ξ = ξ.re • ContinuousLinearMap.id ℝ _ + ξ.im • J := by
    ext1 u
    simp [pairedFrequencyCoupling_apply, J]
  rw [h, ContinuousLinearMap.add_compLpL, ContinuousLinearMap.smul_compLpL,
    ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.id_compLpL,
    add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.compLpL_apply]

/-- On $`L^2`, the paired coupling at $`\xi^{-1}` inverts the paired coupling at $`\xi \ne 0`. -/
private theorem pairedFrequencyCoupling_inv_compLpL_apply {ξ : ℂ} (hξ : ξ ≠ 0)
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) :
    (pairedFrequencyCoupling ξ⁻¹).compLpL 2 μ ((pairedFrequencyCoupling ξ).compLpL 2 μ g) = g := by
  rw [ContinuousLinearMap.compLpL_compLpL, pairedFrequencyCoupling_inv_comp hξ,
    ContinuousLinearMap.id_compLpL, ContinuousLinearMap.id_apply]

/-- On $`L^2`, the paired coupling multiplies norms by $`|\xi|`. -/
theorem norm_pairedFrequencyCoupling_compLpL_apply (ξ : ℂ)
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) :
    ‖(pairedFrequencyCoupling ξ).compLpL 2 μ g‖ = ‖ξ‖ * ‖g‖ := by
  have h : ‖(pairedFrequencyCoupling ξ).compLpL 2 μ g‖ ^ 2 = (‖ξ‖ * ‖g‖) ^ 2 := by
    rw [Lp.norm_sq_eq_integral_of_ae_eq ((pairedFrequencyCoupling ξ).coeFn_compLpL g),
      mul_pow, Lp.norm_sq_eq_integral_of_ae_eq (EventuallyEq.refl _ _), ← integral_const_mul]
    simp only [norm_pairedFrequencyCoupling_apply, mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

end Coupling

variable {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- *The paired coupling preserves the values of the kernel of $`L_x`.* For every $`L^\infty`
coefficient {lean}`a` and frequency {lean}`ξ`, postcomposition by $`b_P(\xi)` maps the values of the
kernel of the realization of $`L_x` on $`H^1` to themselves, since that kernel is preserved by $`J`.
-/
theorem pairedFrequencyCoupling_compLpL_mem_map_ker_sobolevGaugeFixedOperator (ξ : ℂ)
    {g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hg : g ∈ (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap) :
    (pairedFrequencyCoupling ξ).compLpL 2 μ⊤ g ∈
      (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap := by
  obtain ⟨y, hy, rfl⟩ := hg
  refine ⟨ξ.re • y + ξ.im • Vortex.sobolevVariationAlmostComplexStructure y,
    Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _
      (Vortex.sobolevVariationAlmostComplexStructure_mem_ker_sobolevGaugeFixedOperator hy)), ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_add, map_smul,
    Vortex.sobolevFieldValues_sobolevVariationAlmostComplexStructure]
  rw [pairedFrequencyCoupling_compLpL_apply]

/-- *The projection onto the slow variables commutes with the paired coupling.* For every
$`L^\infty` coefficient {lean}`a` and frequency {lean}`ξ`, the orthogonal projection $`\Pi` onto the
values of the kernel of the realization of $`L_x` commutes with postcomposition by $`b_P(\xi)`: the
kernel is preserved by $`b_P(\xi)` and by its adjoint $`b_P(\operatorname{conj}(\xi))`, so it
reduces $`b_P(\xi)`. -/
theorem starProjection_pairedFrequencyCoupling_compLpL (ξ : ℂ)
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection
        ((pairedFrequencyCoupling ξ).compLpL 2 μ⊤ g) =
      (pairedFrequencyCoupling ξ).compLpL 2 μ⊤
        (((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection g) := by
  set K := (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap
  have hred : K.IsReducing ((pairedFrequencyCoupling ξ).compLpL 2 μ⊤ :
      Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) := by
    refine ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.2
      ⟨fun g hg ↦ pairedFrequencyCoupling_compLpL_mem_map_ker_sobolevGaugeFixedOperator ξ hg,
        fun g hg ↦ ?_⟩
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_compLpL,
      adjoint_pairedFrequencyCoupling]
    exact pairedFrequencyCoupling_compLpL_mem_map_ker_sobolevGaugeFixedOperator (conj ξ) hg
  exact congr($((Submodule.isReducing_coe_iff_commute_starProjection.1 hred).eq) g)

/-! ### The slow component of the model -/

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- *The slow component of the paired row.* For a continuous field {lean}`x` with $`L^\infty` class
{lean}`a`, let $`\Pi` be the orthogonal projection onto the values of the kernel of $`L_x` on
$`H^1`. Then the slow component of the paired row of the frozen normal model only sees the slow
component of the normal slot: $`\Pi (L_x^* v + b_P(\xi) u) = b_P(\xi) (\Pi u)`. -/
theorem starProjection_snd_sobolevFrequencyNormalModel (ξ : ℂ) (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x)
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection
        (sobolevFrequencyNormalModel a ξ y).snd =
      (pairedFrequencyCoupling ξ).compLpL 2 μ⊤
        (((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection
          (Vortex.sobolevFieldValues y.1)) := by
  rw [snd_sobolevFrequencyNormalModel, map_add,
    Vortex.starProjection_sobolevGaugeFixedAdjoint_eq_zero hx hax, zero_add,
    starProjection_pairedFrequencyCoupling_compLpL]

/-! ### The band estimate on $`H^1` -/

section Band

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hax : a =ᵐ[μ⊤] x)
  [((Vortex.sobolevGaugeFixedOperator a).ker.map
    Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
  {c : ℝ} (hgap : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
    c * ∫ z, ‖η z‖ ^ 2 ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint x η z‖ ^ 2)
include hx hsol hlim hax hgap

/-- *The band estimate of the frozen normal model on $`H^1`.* Let {lean}`x` be a $`C^1` vortex with
$`|\alpha| \to 1` at infinity and with $`L^\infty` class {lean}`a`, and suppose that $`L_x^*` is
bounded below, $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly supported $`C^2` field
$`\eta`. Let $`\Pi` be the orthogonal projection onto the values of the kernel of $`L_x` on $`H^1`.
Then for every frequency {lean}`ξ` and every pair
$`(u, v) \in H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4`, with $`L^2` norms on the left,

$`c (\|u - \Pi u\|^2 + \|v\|^2) + |\xi|^2 (\|u\|^2 + \|v\|^2) \le \|T_{\xi}(u, v)\|^2`.

The fast components $`u - \Pi u` and $`v` are controlled uniformly in {lean}`ξ`, and the slow
component at the rate $`|\xi|`. -/
theorem mul_add_add_le_norm_sobolevFrequencyNormalModel_sq (ξ : ℂ)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    c * (‖Vortex.sobolevFieldValues y.1 - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection
          (Vortex.sobolevFieldValues y.1)‖ ^ 2 +
        ‖Vortex.sobolevFieldValues y.2‖ ^ 2) +
      ‖ξ‖ ^ 2 * (‖Vortex.sobolevFieldValues y.1‖ ^ 2 + ‖Vortex.sobolevFieldValues y.2‖ ^ 2) ≤
      ‖sobolevFrequencyNormalModel a ξ y‖ ^ 2 := by
  rw [norm_sobolevFrequencyNormalModel_sq ξ hx.continuous hax]
  have h₁ := Vortex.mul_norm_sub_starProjection_sq_le_norm_sobolevGaugeFixedOperator_sq hx hsol
    hlim hax hgap y.1
  have h₂ := Vortex.mul_norm_sobolevFieldValues_sq_le_norm_sobolevGaugeFixedAdjoint_sq hax hgap y.2
  linarith

end Band

/-! ### Kernel and range at frequency zero -/

section Vortex

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hax

/-- *The kernel of the frozen normal model at frequency zero* is $`\ker L_x \times 0`, at a $`C^1`
vortex {lean}`x` with $`|\alpha| \to 1` at infinity: the adjoint block $`L_x^*` is injective. -/
theorem ker_sobolevFrequencyNormalModel_zero :
    (sobolevFrequencyNormalModel a 0).ker = (Vortex.sobolevGaugeFixedOperator a).ker.prod ⊥ := by
  have hR := Vortex.hasLeftInverse_sobolevGaugeFixedAdjoint hx hsol hlim hax
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
    Submodule.mem_bot]
  constructor
  · intro h
    have h₁ := fst_sobolevFrequencyNormalModel_zero (a := a) y
    have h₂ := snd_sobolevFrequencyNormalModel_zero (a := a) y
    rw [h] at h₁ h₂
    refine ⟨h₁.symm.trans (by simp), ?_⟩
    rw [← ContinuousLinearMap.orthogonalLeftInverse_apply_self hR y.2, ← h₂]
    simp
  · rintro ⟨hy₁, hy₂⟩
    simp [sobolevFrequencyNormalModel_zero, Prod.map_def, hy₁, hy₂]

variable [((Vortex.sobolevGaugeFixedOperator a).ker.map
  Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]

/-- *The range of the frozen normal model at frequency zero.* At a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` at infinity, let $`\Pi` be the orthogonal projection onto the values $`K` of the
kernel of $`L_x`. A pair {lean}`f` is a value of the model at frequency zero exactly when its paired
component is orthogonal to $`K`: the cokernel of the model is $`0 \times K`. -/
theorem mem_range_sobolevFrequencyNormalModel_zero_iff (f : WithLp 2 (L² × L²)) :
    f ∈ (sobolevFrequencyNormalModel a 0).range ↔
      ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff,
    ← Vortex.range_sobolevGaugeFixedAdjoint hx hsol hlim hax]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.2, (snd_sobolevFrequencyNormalModel_zero y).symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax f.fst
    refine ⟨(u, v), (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)⟩
    · rw [WithLp.ofLp_fst, WithLp.ofLp_fst, ContinuousLinearMap.coe_coe,
        fst_sobolevFrequencyNormalModel_zero, hu]
    · rw [WithLp.ofLp_snd, WithLp.ofLp_snd, ContinuousLinearMap.coe_coe,
        snd_sobolevFrequencyNormalModel_zero, ← hv, ContinuousLinearMap.coe_coe]

end Vortex

/-! ### The complementary inverse at frequency zero -/

variable (a) in
/-- *The complementary inverse of the frozen normal model at frequency zero*,
$`G f = (Q f_1, R f_2)`, where $`Q` is the right inverse of $`L_x : H^1(\mathbb{C})^4 \to L^2` with
values $`L^2`-orthogonal to its kernel and $`R` is the left inverse of $`L_x^*` vanishing on the
$`L^2`-orthogonal complement of its range. -/
def sobolevNormalModelComplementaryInverse : WithLp 2 (L² × L²) →L[ℝ] H¹ × H¹ :=
  ((ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a)).prodMap
    (Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).toContinuousLinearMap

variable (a) in
/-- The complementary inverse is $`f \mapsto (Q f_1, R f_2)`. -/
theorem sobolevNormalModelComplementaryInverse_apply (f : WithLp 2 (L² × L²)) :
    sobolevNormalModelComplementaryInverse a f =
      (ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator a) f.fst,
        (Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse f.snd) := by
  simp [sobolevNormalModelComplementaryInverse, Prod.map_def]

section Vortex

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hcov hax

/-- *The model undoes the complementary inverse up to the cokernel projection.* At a $`C^1` vortex
{lean}`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity,
$`T_0(G f) = (f_1, f_2 - \Pi f_2)`, where $`\Pi` is the orthogonal projection onto the values of the
kernel of $`L_x`, the cokernel of the model. -/
theorem sobolevFrequencyNormalModel_zero_sobolevNormalModelComplementaryInverse
    [((Vortex.sobolevGaugeFixedOperator a).ker.map
      Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
    (f : WithLp 2 (L² × L²)) :
    (sobolevFrequencyNormalModel a 0 (sobolevNormalModelComplementaryInverse a f)).fst = f.fst ∧
      (sobolevFrequencyNormalModel a 0 (sobolevNormalModelComplementaryInverse a f)).snd =
        f.snd - ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hQ := (ContinuousLinearMap.IsFredholm.of_surjective
    hsurj).isOrthogonalRightInverse_orthogonalRightInverse Vortex.sobolevFieldValues_injective hsurj
  have hproj := Vortex.id_sub_sobolevGaugeFixedAdjoint_comp_orthogonalLeftInverse hx hsol hlim hax
  rw [fst_sobolevFrequencyNormalModel_zero, snd_sobolevFrequencyNormalModel_zero,
    sobolevNormalModelComplementaryInverse_apply, ← hproj]
  exact ⟨hQ.rightInverse f.fst, by simp⟩

/-- *The complementary inverse undoes the model up to the kernel projection.* At a $`C^1` vortex
{lean}`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity,
$`G(T_0 y) = (y_1 - \pi y_1, y_2)`, where $`\pi` is the projection of $`H^1(\mathbb{C})^4` onto the
kernel of $`L_x` along its $`L^2`-orthogonal complement, the kernel of the model. -/
theorem sobolevNormalModelComplementaryInverse_sobolevFrequencyNormalModel_zero (y : H¹ × H¹) :
    sobolevNormalModelComplementaryInverse a (sobolevFrequencyNormalModel a 0 y) =
      (y.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1, y.2) := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hR := Vortex.hasLeftInverse_sobolevGaugeFixedAdjoint hx hsol hlim hax
  rw [sobolevNormalModelComplementaryInverse_apply, fst_sobolevFrequencyNormalModel_zero,
    snd_sobolevFrequencyNormalModel_zero,
    ContinuousLinearMap.orthogonalLeftInverse_apply_self hR,
    (ContinuousLinearMap.IsFredholm.of_surjective hsurj).sub_orthogonalKerProjection_apply
      Vortex.sobolevFieldValues_injective hsurj]

end Vortex

/-! ### The slow and fast parts of the inverse -/

/-- Each row of the frozen normal model is bounded by the whole:
$`\|L_x u\| \le \|T_{\xi} (u, v)\|` and $`\|L_x^* v\| \le \|T_{\xi} (u, v)\|`. -/
private theorem norm_sobolevGaugeFixedOperator_le_and_norm_sobolevGaugeFixedAdjoint_le (ξ : ℂ)
    (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    ‖Vortex.sobolevGaugeFixedOperator a y.1‖ ≤ ‖sobolevFrequencyNormalModel a ξ y‖ ∧
      ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖ ≤ ‖sobolevFrequencyNormalModel a ξ y‖ := by
  have h := norm_sobolevFrequencyNormalModel_sq ξ hx hax y
  have h₀ : 0 ≤ ‖ξ‖ ^ 2 *
      (‖Vortex.sobolevFieldValues y.1‖ ^ 2 + ‖Vortex.sobolevFieldValues y.2‖ ^ 2) := by
    positivity
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_ <;>
    nlinarith [sq_nonneg ‖Vortex.sobolevGaugeFixedOperator a y.1‖,
      sq_nonneg ‖Vortex.sobolevGaugeFixedAdjoint a y.2‖]

section FastEstimate

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)
include hx hsol hlim hcov hax

/-- *The fast estimates of the frozen normal model.* At a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity, for every frequency {lean}`ξ` and every
pair $`y = (u, v)`, $`\|u - \pi u\|_{H^1} \le \|Q\| \|T_{\xi} y\|` and
$`\|v\|_{H^1} \le \|R\| \|T_{\xi} y\|`, where $`\pi` is the projection onto the kernel of $`L_x`
along its $`L^2`-orthogonal complement, $`Q` the right inverse of $`L_x` with values orthogonal to
its kernel and $`R` the left inverse of $`L_x^*` vanishing on the orthogonal complement of its
range. -/
theorem norm_sub_orthogonalKerProjection_le_and_norm_le (ξ : ℂ)
    (y : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) × (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
    ‖y.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a) y.1‖ ≤
      ‖ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
        (Vortex.sobolevGaugeFixedOperator a)‖ * ‖sobolevFrequencyNormalModel a ξ y‖ ∧
    ‖y.2‖ ≤ ‖(Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse‖ *
      ‖sobolevFrequencyNormalModel a ξ y‖ := by
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hsurj := Vortex.sobolevGaugeFixedOperator_surjective hx hsol hlim hax
  have hR := Vortex.hasLeftInverse_sobolevGaugeFixedAdjoint hx hsol hlim hax
  obtain ⟨hL, hA⟩ := norm_sobolevGaugeFixedOperator_le_and_norm_sobolevGaugeFixedAdjoint_le ξ
    hx.continuous hax y
  constructor
  · rw [(ContinuousLinearMap.IsFredholm.of_surjective hsurj).sub_orthogonalKerProjection_apply
      Vortex.sobolevFieldValues_injective hsurj]
    exact ContinuousLinearMap.le_opNorm_of_le _ hL
  · conv_lhs => rw [← ContinuousLinearMap.orthogonalLeftInverse_apply_self hR y.2]
    exact ContinuousLinearMap.le_opNorm_of_le _ hA

end FastEstimate

section Inverse

variable (hx : ContDiff ℝ 1 x) (hsol : ∀ z, Vortex.equation x z = 0)
  (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
  (hcov : Tendsto (fun z ↦ Vortex.covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
  (hax : a =ᵐ[μ⊤] x)
  [((Vortex.sobolevGaugeFixedOperator a).ker.map
    Vortex.sobolevFieldValues.toLinearMap).HasOrthogonalProjection]
include hx hsol hlim hcov hax

/-- *The slow part of the inverse of the frozen normal model is multiplication by $`\xi^{-1}`.* At a
$`C^1` vortex {lean}`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity and with
$`L^\infty` class {lean}`a`, let $`\Pi` be the orthogonal projection onto the values of the kernel
of $`L_x` on $`H^1`. For $`\xi \ne 0` and $`(u, v) = T_{\xi}^{-1} f`, the slow component of $`u` is
$`\Pi u = b_P(\xi^{-1}) (\Pi f_2)`, where $`f_2` is the paired component of {lean}`f`. -/
theorem starProjection_fst_sobolevFrequencyNormalModelEquiv_symm {ξ : ℂ} (hξ : ξ ≠ 0)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    ((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection
        (Vortex.sobolevFieldValues
          ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).1) =
      (pairedFrequencyCoupling ξ⁻¹).compLpL 2 μ⊤
        (((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) := by
  set y := (sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f
  rw [← sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply ξ hx hsol hlim hcov
    hax hξ f, starProjection_snd_sobolevFrequencyNormalModel ξ hx.continuous hax,
    pairedFrequencyCoupling_inv_compLpL_apply hξ]

/-- *The size of the slow part of the inverse.* In the setting of
{name}`starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`, for $`\xi \ne 0` and
$`(u, v) = T_{\xi}^{-1} f`, $`\|\Pi u\| = |\xi|^{-1} \|\Pi f_2\|`. -/
theorem norm_starProjection_fst_sobolevFrequencyNormalModelEquiv_symm {ξ : ℂ} (hξ : ξ ≠ 0)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    ‖((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection
        (Vortex.sobolevFieldValues
          ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).1)‖ =
      ‖ξ‖⁻¹ * ‖((Vortex.sobolevGaugeFixedOperator a).ker.map
        Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd‖ := by
  rw [starProjection_fst_sobolevFrequencyNormalModelEquiv_symm hx hsol hlim hcov hax hξ,
    norm_pairedFrequencyCoupling_compLpL_apply, norm_inv]

/-- *The fast part of the inverse is bounded uniformly in the frequency.* At a $`C^1` vortex
{lean}`x` with $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity and with $`L^\infty` class
{lean}`a`, suppose that $`c \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly supported
$`C^2` field $`\eta`, and let $`\Pi` be the orthogonal projection onto the values of the kernel of
$`L_x` on $`H^1`. For every $`\xi \ne 0` and $`(u, v) = T_{\xi}^{-1} f`, with $`L^2` norms on the
left, $`c (\|u - \Pi u\|^2 + \|v\|^2) \le \|f\|^2`. -/
theorem mul_norm_sub_starProjection_sq_add_norm_sq_sobolevFrequencyNormalModelEquiv_symm_le
    {ξ : ℂ} (hξ : ξ ≠ 0) {c : ℝ}
    (hgap : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint x η z‖ ^ 2)
    (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) :
    c * (‖Vortex.sobolevFieldValues
          ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).1 -
        ((Vortex.sobolevGaugeFixedOperator a).ker.map
          Vortex.sobolevFieldValues.toLinearMap).starProjection
          (Vortex.sobolevFieldValues
            ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).1)‖ ^ 2 +
        ‖Vortex.sobolevFieldValues
          ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).2‖ ^ 2) ≤
      ‖f‖ ^ 2 := by
  set y := (sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f
  have h := mul_add_add_le_norm_sobolevFrequencyNormalModel_sq hx hsol hlim hax hgap ξ y
  rw [sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply] at h
  nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖Vortex.sobolevFieldValues y.1‖,
    sq_nonneg ‖Vortex.sobolevFieldValues y.2‖]

/-- *The compressed inverse of the frozen normal model.* At a $`C^1` vortex {lean}`x` with
$`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity and with $`L^\infty` class {lean}`a`, let
$`\Pi` be the orthogonal projection onto the values of the kernel of $`L_x` on $`H^1`. There is a
constant $`C`, independent of the frequency, such that for every $`\xi \ne 0` and
$`(u, v) = T_{\xi}^{-1} f` the normal component splits as $`u = k + w`, where $`k` lies in the
kernel of $`L_x` with values $`b_P(\xi^{-1}) (\Pi f_2)`, and $`\|w\|_{H^1} \le C \|f\|`,
$`\|v\|_{H^1} \le C \|f\|`. So $`T_{\xi}^{-1}` is $`\xi^{-1}` on the slow block plus an operator
bounded uniformly in $`\xi`. -/
theorem exists_forall_exists_mem_ker_norm_sobolevFrequencyNormalModelEquiv_symm_sub_le :
    ∃ C ≥ 0, ∀ (ξ : ℂ) (hξ : ξ ≠ 0)
      (f : WithLp 2 (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ × Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)),
      ∃ k ∈ (Vortex.sobolevGaugeFixedOperator a).ker,
        Vortex.sobolevFieldValues k = (pairedFrequencyCoupling ξ⁻¹).compLpL 2 μ⊤
          (((Vortex.sobolevGaugeFixedOperator a).ker.map
            Vortex.sobolevFieldValues.toLinearMap).starProjection f.snd) ∧
        ‖((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).1 - k‖ ≤
          C * ‖f‖ ∧
        ‖((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f).2‖ ≤
          C * ‖f‖ := by
  set K := (Vortex.sobolevGaugeFixedOperator a).ker.map Vortex.sobolevFieldValues.toLinearMap
  -- `P` is the projection onto the kernel of `L_x` with `L²`-orthogonal fibres, `Q` the right
  -- inverse of `L_x` with values `L²`-orthogonal to its kernel and `R` the left inverse of `L_x*`
  -- vanishing on the orthogonal complement of its range.
  have := Vortex.finiteDimensional_ker_sobolevGaugeFixedOperator hx hsol hlim hcov hax
  have hP := ContinuousLinearMap.isOrthogonalKerProjection_orthogonalKerProjection
    Vortex.sobolevFieldValues_injective (Vortex.sobolevGaugeFixedOperator a)
  set P := ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
    (Vortex.sobolevGaugeFixedOperator a)
  set C := max
    ‖ContinuousLinearMap.orthogonalRightInverse Vortex.sobolevFieldValues
      (Vortex.sobolevGaugeFixedOperator a)‖
    ‖(Vortex.sobolevGaugeFixedAdjoint a).orthogonalLeftInverse‖
  refine ⟨C, le_max_of_le_left (ContinuousLinearMap.opNorm_nonneg _), fun ξ hξ f ↦ ?_⟩
  set y := (sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov hax hξ).symm f
  obtain ⟨h₁, h₂⟩ := norm_sub_orthogonalKerProjection_le_and_norm_le hx hsol hlim hcov hax ξ y
  rw [sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply] at h₁ h₂
  -- The values of `P u` are the slow component `Π u`.
  have hPv :
      Vortex.sobolevFieldValues (P y.1) = K.starProjection (Vortex.sobolevFieldValues y.1) := by
    refine (K.eq_starProjection_of_mem_orthogonal ⟨P y.1, hP.mem_ker y.1, rfl⟩ ?_).symm
    refine (K.mem_orthogonal _).2 ?_
    rintro _ ⟨k', hk', rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [← map_sub, real_inner_comm]
    exact hP.inner_sub_eq_zero _ k' hk'
  exact ⟨P y.1, hP.mem_ker y.1, hPv.trans (starProjection_fst_sobolevFrequencyNormalModelEquiv_symm
    hx hsol hlim hcov hax hξ f), h₁.trans (by gcongr; exact le_max_left _ _),
    h₂.trans (by gcongr; exact le_max_right _ _)⟩

end Inverse

end TauCeti.SeibergWitten
