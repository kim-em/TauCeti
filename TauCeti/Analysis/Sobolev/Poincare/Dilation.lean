/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Dilation
import TauCeti.Algebra.GroupWithZero.Action.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilation scaling of the Poincaré constants

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, let
$`c \ne 0`, and let $`U, V \subseteq E` be open with $`V = c U`, that is
$`U = (c \cdot \cdot)^{-1}(V)`. This file proves that the constants of the first-order Poincaré
inequalities scale linearly with the size of the domain: an inequality holds on $`U` with constant
$`C` exactly when it holds on $`V` with constant $`|c| C`. Since this is an equivalence for every
$`C`, the optimal constant on $`V` is $`|c|` times the optimal constant on $`U`.

* *Poincaré–Friedrichs.* For a set $`\Gamma` and $`1 \le p \le \infty`, the inequality
  $`\|u\|_{L^p} \le C \|\nabla u\|_{L^p}` holds on the space
  $`W^{1,p}_{(c \cdot \cdot)^{-1}(\Gamma)}(U)` of Sobolev functions vanishing on
  $`(c \cdot \cdot)^{-1}(\Gamma)` exactly when $`\|u\|_{L^p} \le |c| C \|\nabla u\|_{L^p}` holds on
  $`W^{1,p}_{\Gamma}(V)`
  ({forward}`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_preimage_smul`). At $`\Gamma`
  the frontier this is the zero-boundary Poincaré inequality on $`W^{1,p}_0`
  ({name}`TauCeti.w1pVanishingOnSubmodule_frontier`).
* *Poincaré–Wirtinger.* For $`S \subseteq V`, the inequality
  $`\|u - ⨍_{(c \cdot \cdot)^{-1}(S)} u\|_{L^p} \le C \|\nabla u\|_{L^p}` holds on $`W^{1,p}(U)`
  exactly when $`\|u - ⨍_S u\|_{L^p} \le |c| C \|\nabla u\|_{L^p}` holds on $`W^{1,p}(V)`
  ({forward}`TauCeti.W1p.forall_eLpNorm_value_sub_setAverage_le_iff_of_preimage_smul`).

Both follow from the exact scaling of the two halves of the Sobolev norm under the dilation
$`u \mapsto u (c \cdot \cdot)` ({name}`TauCeti.W1p.norm_value_compSMulL`,
{name}`TauCeti.W1p.norm_gradient_compSMulL`): the $`L^p` norm of the function is multiplied by
$`|c|^{-n / p}` and that of its gradient by $`|c|^{1 - n / p}`, so their ratio by $`|c|^{-1}`. Means
over a set are unchanged by the dilation, and so is vanishing on a boundary part, which is dilated
along.

## Main declarations

* {forward}`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_preimage_smul`: the
  Poincaré–Friedrichs constant scales linearly under dilation.
* {forward}`TauCeti.W1p.forall_eLpNorm_value_sub_setAverage_le_iff_of_preimage_smul`: the
  Poincaré–Wirtinger constant scales linearly under dilation.

Each equivalence is assembled from a one-directional transfer from $`U` to $`V`
({forward}`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_of_preimage_smul`,
{forward}`TauCeti.W1p.forall_eLpNorm_value_sub_setAverage_le_of_preimage_smul`), applied to $`c`
and, for the converse, to $`c^{-1}` with the roles of $`U` and $`V` swapped.
-/

public section

noncomputable section

open Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ℝ}

/-- *A Poincaré–Friedrichs inequality transfers along a dilation.* Let $`c \ne 0`,
$`1 \le p \le \infty` and $`U = (c \cdot \cdot)^{-1}(V)`, and let {lean}`Γ` be a set. If
$`\|u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}` holds for every
$`u \in W^{1,p}_{(c \cdot \cdot)^{-1}(\Gamma)}(U)`, then
$`\|u\|_{L^p(V)} \le |c| C \|\nabla u\|_{L^p(V)}` holds for every $`u \in W^{1,p}_{\Gamma}(V)`. -/
theorem W1p.forall_norm_value_le_mul_norm_gradient_of_preimage_smul (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) {Γ : Set E} {C : ℝ}
    (h : ∀ u ∈ w1pVanishingOnSubmodule mu U p ((c • ·) ⁻¹' Γ),
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖) :
    ∀ u ∈ w1pVanishingOnSubmodule mu V p Γ, ‖W1p.value u‖ ≤ |c| * C * ‖W1p.gradient u‖ := by
  -- Test the inequality on `U` with the dilate `u (c • ·)`.
  intro u hu
  have h' := h _ ((W1p.compSMulL_mem_w1pVanishingOnSubmodule_iff hc hUV).2 hu)
  rw [W1p.norm_value_compSMulL, W1p.norm_gradient_compSMulL] at h'
  refine le_of_mul_le_mul_left ?_
    (by positivity : 0 < (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹)
  linarith

/-- *The Poincaré–Friedrichs constant scales linearly under dilation.* Let $`c \ne 0`,
$`1 \le p \le \infty` and $`U = (c \cdot \cdot)^{-1}(V)`, so that {lean}`V` is the dilate of
{lean}`U` by {lean}`c`, and let {lean}`Γ` be a set. The inequality
$`\|u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}` holds for every
$`u \in W^{1,p}_{(c \cdot \cdot)^{-1}(\Gamma)}(U)` exactly when
$`\|u\|_{L^p(V)} \le |c| C \|\nabla u\|_{L^p(V)}` holds for every $`u \in W^{1,p}_{\Gamma}(V)`. -/
theorem W1p.forall_norm_value_le_mul_norm_gradient_iff_of_preimage_smul (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) (Γ : Set E) (C : ℝ) :
    (∀ u ∈ w1pVanishingOnSubmodule mu U p ((c • ·) ⁻¹' Γ),
        ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖) ↔
      ∀ u ∈ w1pVanishingOnSubmodule mu V p Γ, ‖W1p.value u‖ ≤ |c| * C * ‖W1p.gradient u‖ := by
  refine ⟨W1p.forall_norm_value_le_mul_norm_gradient_of_preimage_smul hc hUV, fun h => ?_⟩
  -- Transfer back along the inverse dilation `c⁻¹ • ·`, which maps `V` onto `U`.
  have h' := W1p.forall_norm_value_le_mul_norm_gradient_of_preimage_smul (inv_ne_zero hc)
    (eq_preimage_inv_smul_of_eq_preimage_smul₀ hc hUV) (Γ := (c • ·) ⁻¹' Γ) (C := |c| * C)
    (by rwa [LeftInverse.preimage_preimage (fun x => smul_inv_smul₀ hc x)])
  simpa only [abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.2 hc)] using h'

/-- *A Poincaré–Wirtinger inequality transfers along a dilation.* Let $`c \ne 0`,
$`1 \le p \le \infty` and $`U = (c \cdot \cdot)^{-1}(V)`, and let $`S \subseteq V`. If
$`\|u - ⨍_{(c \cdot \cdot)^{-1}(S)} u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}` holds for every
$`u \in W^{1,p}(U)`, then $`\|u - ⨍_S u\|_{L^p(V)} \le |c| C \|\nabla u\|_{L^p(V)}` holds for every
$`u \in W^{1,p}(V)`. -/
theorem W1p.forall_eLpNorm_value_sub_setAverage_le_of_preimage_smul (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) {S : Set E} (hS : S ⊆ V) {C : ℝ}
    (h : ∀ u : W1p mu U p,
      eLpNorm (fun x => W1p.value u x - ⨍ y in (c • ·) ⁻¹' S, W1p.value u y ∂mu) p
        (mu.restrict U) ≤ ENNReal.ofReal C * ‖W1p.gradient u‖ₑ) :
    ∀ u : W1p mu V p,
      eLpNorm (fun x => W1p.value u x - ⨍ y in S, W1p.value u y ∂mu) p (mu.restrict V) ≤
        ENNReal.ofReal (|c| * C) * ‖W1p.gradient u‖ₑ := by
  -- Test the inequality on `U` with the dilate `u (c • ·)`.
  intro u
  have h' := h (W1p.compSMulL mu hc hUV u)
  rw [W1p.setAverage_value_compSMulL hc hUV hS, W1p.eLpNorm_value_compSMulL_sub hc hUV,
    W1p.enorm_gradient_compSMulL hc hUV] at h'
  have hk : ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine (ENNReal.mul_le_mul_iff_right hk ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.ofReal_mul (abs_nonneg c)]
  calc _ ≤ _ := h'
    _ = _ := by ring

/-- *The Poincaré–Wirtinger constant scales linearly under dilation.* Let $`c \ne 0`,
$`1 \le p \le \infty` and $`U = (c \cdot \cdot)^{-1}(V)`, so that {lean}`V` is the dilate of
{lean}`U` by {lean}`c`, and let $`S \subseteq V`. The inequality
$`\|u - ⨍_{(c \cdot \cdot)^{-1}(S)} u\|_{L^p(U)} \le C \|\nabla u\|_{L^p(U)}` holds for every
$`u \in W^{1,p}(U)` exactly when $`\|u - ⨍_S u\|_{L^p(V)} \le |c| C \|\nabla u\|_{L^p(V)}` holds for
every $`u \in W^{1,p}(V)`. -/
theorem W1p.forall_eLpNorm_value_sub_setAverage_le_iff_of_preimage_smul (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) {S : Set E} (hS : S ⊆ V) (C : ℝ) :
    (∀ u : W1p mu U p,
        eLpNorm (fun x => W1p.value u x - ⨍ y in (c • ·) ⁻¹' S, W1p.value u y ∂mu) p
          (mu.restrict U) ≤ ENNReal.ofReal C * ‖W1p.gradient u‖ₑ) ↔
      ∀ u : W1p mu V p,
        eLpNorm (fun x => W1p.value u x - ⨍ y in S, W1p.value u y ∂mu) p (mu.restrict V) ≤
          ENNReal.ofReal (|c| * C) * ‖W1p.gradient u‖ₑ := by
  refine ⟨W1p.forall_eLpNorm_value_sub_setAverage_le_of_preimage_smul hc hUV hS, fun h => ?_⟩
  -- Transfer back along the inverse dilation `c⁻¹ • ·`, which maps `V` onto `U`.
  have h' := W1p.forall_eLpNorm_value_sub_setAverage_le_of_preimage_smul (inv_ne_zero hc)
    (eq_preimage_inv_smul_of_eq_preimage_smul₀ hc hUV) ((preimage_mono hS).trans hUV.symm.subset)
    (C := |c| * C) (by rwa [LeftInverse.preimage_preimage (fun x => smul_inv_smul₀ hc x)])
  simpa only [abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.2 hc)] using h'

end TauCeti
