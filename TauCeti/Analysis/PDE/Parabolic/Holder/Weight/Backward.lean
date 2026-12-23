/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating the backward parabolic operator by a spatial weight

Let $`w = \exp \circ \mathcal{l}` be a positive time-independent weight on
$`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)`. The backward operator
$`P_{\mathrm{back}} u = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u`
({name}`TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL`) conjugates by $`w` in
the same way as the forward operator
({name}`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq`):
$`P_{\mathrm{back}}(w v) = w \, P_{\mathrm{back},w} v`, with the same conjugated coefficients
$`b_w`, $`c_w`, because $`w` does not depend on time.

## Main declarations

* {forward}`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanBackwardParabolicOperatorL_eq`: the
  conjugation identity for the backward operator.
* {forward}`TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_weightedCoeff_eq_iff`:
  $`P_{\mathrm{back},w} v = g` exactly when $`w v` is a classical solution of
  $`P_{\mathrm{back}} u = w g`.
* {forward (full := TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_prod_spatialTraceL_weightedCoeff_eq_iff)}`euclideanBackwardParabolicOperatorL_prod_spatialTraceL_weightedCoeff_eq_iff`
  (in the same namespace): the same with the terminal datum, so that the terminal-data map of the
  conjugated operator solves the weighted terminal-value problem.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2 (the substitution
  $`u = w v` by a positive weight).
-/

public section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime Real
open scoped NNReal

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
  {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ}
  {d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ} {ℓ : EuclideanSpace ℝ ι → ℝ}

include hα

/-- *Conjugation of the backward operator by a spatial weight.* Under the hypotheses of the forward
conjugation identity {name}`exp_mul_euclideanParabolicOperatorL_eq`, the backward operator
$`P_{\mathrm{back}} u = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u`
applied to $`u = \exp \mathcal{l} \cdot v` is $`\exp \mathcal{l}` times the backward operator with
the conjugated coefficients $`a^{ij}`, $`b_w^i`, $`c_w` applied to {lean}`v`. -/
theorem exp_mul_euclideanBackwardParabolicOperatorL_eq (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc t₀ t₁), u y s = exp (ℓ y) * v (slabMk y s))
    (x : EuclideanSpace ℝ ι) (t : Icc t₀ t₁) :
    exp (ℓ x) * euclideanBackwardParabolicOperatorL hα a
        (euclideanWeightedFirstOrderCoeff a b dℓ) (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ)
        v (slabMk x t) =
      derivWithin (u x) (Icc t₀ t₁) t +
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) := by
  -- Since the weight does not depend on time, `P_back,w v = 2 ∂ₜv - P_w v`, and likewise for `u`.
  have hfwd :=
    exp_mul_euclideanParabolicOperatorL_eq hα (a := a) (b := b) (c := c) hℓ hdℓ hd2ℓ v hu x t
  have htime := derivWithin_eq_exp_smul_timeDerivL v
    (fun y s ↦ (hu y s).trans (smul_eq_mul _ _).symm) x t
  rw [smul_eq_mul] at htime
  rw [euclideanParabolicOperatorL_apply] at hfwd
  rw [euclideanBackwardParabolicOperatorL_apply]
  linear_combination (-2) * htime - hfwd

/-- *Weighted solutions of the backward equation.* For $`u = \exp \mathcal{l} \cdot v` with
$`v \in C_b^{2+\alpha,1+\alpha/2}`, {lean}`v` solves the conjugated backward equation
$`P_{\mathrm{back},w} v = g` if and only if {lean}`u` is a classical solution of
$`P_{\mathrm{back}} u = \exp \ell \cdot g`, with the time derivative of {lean}`u` taken within the
closed time interval: forcing terms transform by division by the weight. -/
theorem euclideanBackwardParabolicOperatorL_weightedCoeff_eq_iff (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc t₀ t₁), u y s = exp (ℓ y) * v (slabMk y s))
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanBackwardParabolicOperatorL hα a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) v = g ↔
      ∀ (x : EuclideanSpace ℝ ι) (t : Icc t₀ t₁), derivWithin (u x) (Icc t₀ t₁) t +
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) = exp (ℓ x) * g (slabMk x t) := by
  constructor
  · intro h x t
    rw [← exp_mul_euclideanBackwardParabolicOperatorL_eq hα hℓ hdℓ hd2ℓ v hu x t, h]
  · intro h
    refine HolderSpace.ext fun p ↦ ?_
    rw [← slabMk_space_slabTime p]
    have hp := h (p : ParabolicSpaceTime _).space (slabTime p)
    rw [← exp_mul_euclideanBackwardParabolicOperatorL_eq hα hℓ hdℓ hd2ℓ v hu] at hp
    exact mul_left_cancel₀ (exp_pos _).ne' hp

/-- *The weighted terminal-value problem.* For $`u = \exp \mathcal{l} \cdot v` with
$`v \in C_b^{2+\alpha,1+\alpha/2}` on $`\mathbb{R}^n \times [t_0, t_1]`,
$`f \in C_b^{\alpha,\alpha/2}` and $`g \in C_b^{2,\alpha}`, the terminal-data map
$`v \mapsto (P_{\mathrm{back},w} v, v(\cdot, t_1))` of the conjugated backward operator sends
{lean}`v` to $`(f, g)` if and only if {lean}`u` is a classical solution of the terminal-value
problem $`P_{\mathrm{back}} u = \exp \ell \cdot f`, $`u(\cdot, t_1) = \exp \mathcal{l} \cdot g`:
forcing terms and terminal data transform by division by the weight. -/
theorem euclideanBackwardParabolicOperatorL_prod_spatialTraceL_weightedCoeff_eq_iff
    (hℓ : ContDiff ℝ 2 ℓ) (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc t₀ t₁), u y s = exp (ℓ y) * v (slabMk y s))
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanBackwardParabolicOperatorL hα a (euclideanWeightedFirstOrderCoeff a b dℓ)
        (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ)).prod
        (spatialTraceL (F := ℝ) (hab := ht) ⟨t₁, right_mem_Icc.2 ht.le⟩) v = (f, g) ↔
      (∀ (x : EuclideanSpace ℝ ι) (t : Icc t₀ t₁), derivWithin (u x) (Icc t₀ t₁) t +
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) = exp (ℓ x) * f (slabMk x t)) ∧
        ∀ x, u x t₁ = exp (ℓ x) * g x := by
  have hu₁ (x : EuclideanSpace ℝ ι) :
      u x t₁ = exp (ℓ x) * spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ v x := by
    rw [spatialTraceL_apply]
    exact hu x ⟨t₁, right_mem_Icc.2 ht.le⟩
  rw [ContinuousLinearMap.prod_apply, Prod.mk.injEq,
    euclideanBackwardParabolicOperatorL_weightedCoeff_eq_iff hα hℓ hdℓ hd2ℓ v hu f]
  refine and_congr_right' ⟨fun h x ↦ by rw [hu₁, h], fun h ↦ CkHolderSpace.ext fun x ↦ ?_⟩
  exact mul_left_cancel₀ (exp_pos (ℓ x)).ne' ((hu₁ x).symm.trans (h x))

end TauCeti.ParabolicC2HolderSpace
