/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.CDFToKernel

import Mathlib.Probability.Kernel.Disintegration.CondCDF
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Markov kernels and disintegration from rational conditional CDFs

This file complements Mathlib's {module}`Mathlib.Probability.Kernel.Disintegration.CDFToKernel`,
{module}`Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes`, and Mathlib's conditional
CDF file with tools for building a single Markov kernel directly from a measurable rational family
$`f : \alpha \to \mathbb{Q} \to \mathbb{R}`
and verifying that it disintegrates a given kernel or finite measure.

In Mathlib, {name}`ProbabilityTheory.IsCondKernelCDF.toKernel` constructs a kernel from an
{forward_lean (ns := ProbabilityTheory)}`IsCondKernelCDF` witness tied to a specific joint kernel
$`\kappa`. Here {forward}`ProbabilityTheory.kernelOfMeasurableRat` builds the Markov kernel from
{name}`ProbabilityTheory.stieltjesOfMeasurableRat` alone, so the same kernel can be verified to
disintegrate a whole family of measures simultaneously.

## Main definitions

* {forward}`ProbabilityTheory.kernelOfMeasurableRat`: Markov kernel
  $`\operatorname{Kernel}(\alpha, \mathbb{R})` sending $`a` to the Stieltjes measure of
  {name}`ProbabilityTheory.stieltjesOfMeasurableRat` applied to $`f`, $`hf` and $`a`.

## Main statements

* {forward}`ProbabilityTheory.isRatCondKernelCDF_of_forall_setIntegral_eq`: a measurable rational
  family matching the set integrals
  $`\operatorname{real}(\kappa(a))(s \times \operatorname{Iic}(q))` for a slicewise-finite kernel
  $`\kappa` agrees $`\operatorname{fst}(\kappa)(a)`-almost everywhere with
  $`\operatorname{preCDF}(\kappa(a))` and is therefore an
  {forward_lean (ns := ProbabilityTheory)}`IsRatCondKernelCDF`.
* {forward}`ProbabilityTheory.compProd_kernelOfMeasurableRat`: if
  $`hf : \operatorname{IsRatCondKernelCDF}(f, \kappa, \nu)`, then
  $`\nu \otimes_k \operatorname{kernelOfMeasurableRat}(f, hf_{\operatorname{measurable}}) = \kappa`,
  using the measurability of $`f` given by $`hf`.
* {forward}`ProbabilityTheory.compProd_fst_kernelOfMeasurableRat_of_forall_setIntegral_eq`:
  measure-level disintegration
  $`\operatorname{fst}(\rho) \otimes_m \operatorname{kernelOfMeasurableRat}(f, hf) = \rho` from the
  rational set-integral identity.
-/

public section

noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Markov kernel into $`\mathbb{R}` built from a measurable rational family
$`f : \alpha \to \mathbb{Q} \to \mathbb{R}` via {name}`stieltjesOfMeasurableRat`, without requiring
an {name}`IsCondKernelCDF` witness for a specific joint kernel or measure. -/
def kernelOfMeasurableRat (f : α → ℚ → ℝ) (hf : Measurable f) : Kernel α ℝ where
  toFun a := (stieltjesOfMeasurableRat f hf a).measure
  measurable' := measurable_measure_stieltjesOfMeasurableRat hf

/-- Evaluating {lean}`kernelOfMeasurableRat f hf` at a point {lean}`a` gives the Stieltjes measure
of {lean}`stieltjesOfMeasurableRat f hf a`. -/
@[simp]
theorem kernelOfMeasurableRat_apply (f : α → ℚ → ℝ) (hf : Measurable f) (a : α) :
    kernelOfMeasurableRat f hf a = (stieltjesOfMeasurableRat f hf a).measure :=
  (rfl)

/-- {lean}`kernelOfMeasurableRat f hf` is a Markov kernel. -/
instance instIsMarkovKernel_kernelOfMeasurableRat (f : α → ℚ → ℝ) (hf : Measurable f) :
    IsMarkovKernel (kernelOfMeasurableRat f hf) :=
  ⟨instIsProbabilityMeasure_stieltjesOfMeasurableRat hf⟩

/-- A measurable rational family $`f : \alpha \times \beta \to \mathbb{Q} \to \mathbb{R}` matching
the set integrals of $`\operatorname{real}(\kappa(a))(s \times \operatorname{Iic}(q))` for a
slicewise-finite kernel {lean}`κ : Kernel α (β × ℝ)` agrees $`\operatorname{fst}(\kappa)(a)`-almost
everywhere with $`\operatorname{preCDF}(\kappa(a))` and therefore defines an
{name}`IsRatCondKernelCDF` of {lean}`κ` with respect to {lean}`κ.fst`. -/
theorem isRatCondKernelCDF_of_forall_setIntegral_eq {κ : Kernel α (β × ℝ)}
    [∀ a, IsFiniteMeasure (κ a)] {f : α × β → ℚ → ℝ} (hf : Measurable f)
    (hint : ∀ a q, Integrable (fun b ↦ f (a, b) q) (κ.fst a))
    (hsetInt : ∀ a {s : Set β}, MeasurableSet s → ∀ q : ℚ,
      ∫ b in s, f (a, b) q ∂(κ.fst a) = (κ a).real (s ×ˢ Iic (q : ℝ))) :
    IsRatCondKernelCDF f κ κ.fst := by
  refine
    { measurable := hf
      isRatStieltjesPoint_ae := fun a ↦ ?_
      integrable := hint
      setIntegral := hsetInt }
  have hpre : IsRatCondKernelCDF (fun p r ↦ (preCDF (κ a) r p.2).toReal)
      (Kernel.const Unit (κ a)) (Kernel.const Unit (κ a).fst) :=
    isRatCondKernelCDF_preCDF (κ a)
  have hpre_int (q : ℚ) : Integrable (fun b ↦ (preCDF (κ a) q b).toReal) (κ a).fst := by
    have h := hpre.integrable () q
    rwa [Kernel.const_apply] at h
  have hpre_ae := hpre.isRatStieltjesPoint_ae ()
  rw [Kernel.const_apply] at hpre_ae
  have hfst : κ.fst a = (κ a).fst := by rw [Kernel.fst_apply, Measure.fst]
  rw [hfst]
  have hae_eq_pre : ∀ᵐ b ∂(κ a).fst, ∀ q : ℚ, f (a, b) q = (preCDF (κ a) q b).toReal := by
    rw [ae_all_iff]
    intro q
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := (κ a).fst)
      (fun _ _ _ ↦ (hfst ▸ hint a q).integrableOn)
      (fun _ _ _ ↦ (hpre_int q).integrableOn) (fun s hs _ ↦ ?_)
    have hset : ∫ b in s, f (a, b) q ∂(κ a).fst = (κ a).real (s ×ˢ Iic (q : ℝ)) := by
      rw [← hfst]
      exact hsetInt a hs q
    have hpre_set : ∫ b in s, (preCDF (κ a) q b).toReal ∂(κ a).fst =
        (κ a).real (s ×ˢ Iic (q : ℝ)) := by
      have h := hpre.setIntegral () hs q
      rwa [Kernel.const_apply, Kernel.const_apply] at h
    rw [hset, hpre_set]
  filter_upwards [hae_eq_pre, hpre_ae] with b hbeq hsp
  have hf_eq : f (a, b) = fun q ↦ (preCDF (κ a) q b).toReal := funext hbeq
  refine ⟨hf_eq ▸ hsp.mono, hf_eq ▸ hsp.tendsto_atTop_one,
    hf_eq ▸ hsp.tendsto_atBot_zero, fun t ↦ ?_⟩
  simpa only [hbeq] using hsp.iInf_rat_gt_eq t

/-- If $`f : \alpha \times \beta \to \mathbb{Q} \to \mathbb{R}` is a rational conditional kernel CDF
of a finite kernel {lean}`κ` with respect to an s-finite kernel {lean}`ν`, then
{lean}`kernelOfMeasurableRat f hf.measurable` disintegrates {lean}`κ` over {lean}`ν`. -/
theorem compProd_kernelOfMeasurableRat {κ : Kernel α (β × ℝ)} [IsFiniteKernel κ]
    {ν : Kernel α β} [IsSFiniteKernel ν] {f : α × β → ℚ → ℝ}
    (hf : IsRatCondKernelCDF f κ ν) :
    ν ⊗ₖ kernelOfMeasurableRat f hf.measurable = κ := by
  have hCond := isCondKernelCDF_stieltjesOfMeasurableRat hf
  have htoK : hCond.toKernel (stieltjesOfMeasurableRat f hf.measurable) =
      kernelOfMeasurableRat f hf.measurable := by
    ext p : 1
    rw [IsCondKernelCDF.toKernel_apply, kernelOfMeasurableRat_apply]
  rw [← htoK]
  exact compProd_toKernel hCond

/-- For a finite measure {lean}`ρ : Measure (β × ℝ)`, if a measurable rational family
$`f : \beta \to \mathbb{Q} \to \mathbb{R}` is {lean}`ρ.fst`-integrable and satisfies
{lean}`∀ (s : Set β) (q : ℚ), ∫ b in s, f b q ∂ρ.fst = ρ.real (s ×ˢ Iic (q : ℝ))` for every
measurable $`s` and rational $`q`, then {lean}`kernelOfMeasurableRat f hf` disintegrates {lean}`ρ`
over {lean}`ρ.fst`. -/
theorem compProd_fst_kernelOfMeasurableRat_of_forall_setIntegral_eq {ρ : Measure (β × ℝ)}
    [IsFiniteMeasure ρ] {f : β → ℚ → ℝ} (hf : Measurable f)
    (hint : ∀ q, Integrable (fun b ↦ f b q) ρ.fst)
    (hsetInt : ∀ {s : Set β}, MeasurableSet s → ∀ q : ℚ,
      ∫ b in s, f b q ∂ρ.fst = ρ.real (s ×ˢ Iic (q : ℝ))) :
    ρ.fst ⊗ₘ kernelOfMeasurableRat f hf = ρ := by
  have hRat : IsRatCondKernelCDF (fun (p : Unit × β) ↦ f p.2)
      (Kernel.const Unit ρ) (Kernel.const Unit ρ).fst := by
    rw [Kernel.fst_const]
    exact isRatCondKernelCDF_of_forall_setIntegral_eq (hf.comp measurable_snd)
      (fun _ q ↦ by simpa using hint q)
      (fun _ _ hs q ↦ by simpa using hsetInt hs q)
  have hcp := compProd_kernelOfMeasurableRat hRat
  have hprod : kernelOfMeasurableRat (fun (p : Unit × β) ↦ f p.2) (hf.comp measurable_snd) =
      (kernelOfMeasurableRat f hf).prodMkLeft Unit := by
    ext ⟨⟨⟩, b⟩ : 1
    rw [kernelOfMeasurableRat_apply, Kernel.prodMkLeft_apply, kernelOfMeasurableRat_apply,
      stieltjesOfMeasurableRat_unit_prod]
  simp only [Kernel.fst_const, hprod, Kernel.const_compProd_prodMkLeft] at hcp
  simpa using congrArg (fun k ↦ k ()) hcp

end ProbabilityTheory
