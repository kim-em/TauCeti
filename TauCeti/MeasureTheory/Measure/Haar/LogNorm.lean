/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushforward of Haar measure on $`(\iota \to \mathbb{k})^x` under coordinatewise $`\log \|\cdot\|`

For a proper normed division ring $`\mathbb{k}` over $`\mathbb{R}` (such as $`\mathbb{R}` or
$`\mathbb{C}`) and an index type $`\iota`, the coordinatewise log-norm map
$`a \mapsto (x \mapsto \log \|a(x)\|)` from $`(\iota \to \mathbb{k})^x` to $`\iota \to \mathbb{R}`
is measurable ({forward}`Units.measurable_pi_log_norm`), pushes any left-invariant measure $`\mu` on
$`(\iota \to \mathbb{k})^x` forward to a left-translation-invariant measure on
$`\iota \to \mathbb{R}` ({forward}`MeasureTheory.Measure.isAddLeftInvariant_map_units_pi_log_norm`),
and preserves finiteness on compact sets when $`\iota` is countable
({forward}`MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_units_pi_log_norm`).

When $`\iota` is finite, uniqueness of additive Haar measure
({name}`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`) identifies this pushforward with a scalar
multiple of Lebesgue measure on $`\iota \to \mathbb{R}`. Consequently, pulling back any
Lebesgue-integrable function $`f : (\iota \to \mathbb{R}) \to E` along coordinatewise
$`\log \|\cdot\|` yields a $`\mu`-integrable function
({forward}`MeasureTheory.Measure.integrable_comp_units_pi_log_norm`), and in particular the radial
majorant $`a \mapsto \prod_x (1 + \log(\|a(x)\|)^2)^{-1}` is $`\mu`-integrable on
$`(\iota \to \mathbb{k})^x`
({forward}`MeasureTheory.Measure.integrable_prod_inv_one_add_log_norm_sq`), including for
{name (full := MeasureTheory.Measure.haar)}`Measure.haar` on $`(\iota \to \mathbb{C})^x`. For the
exact integral $`(4\pi^2)^{\#\Phi}` on $`\mathbb{C}^{\Phi}` and $`(\mathbb{C}^x)^{\Phi}` against the
normalized product measures the product over $`\Phi` of copies of $`\operatorname{complexMultHaar}`
and the product over $`\Phi` of copies of $`\operatorname{complexUnitsMultHaar}`, see
{module -checked}`TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Radial`.

## Main results

* {forward}`Units.measurable_pi_log_norm`: coordinatewise $`a \mapsto (x \mapsto \log \|a(x)\|)` is
  measurable from $`(\iota \to \mathbb{k})^x` to $`\iota \to \mathbb{R}`.
* {forward}`MeasureTheory.Measure.isAddLeftInvariant_map_units_pi_log_norm`:
  {name (full := MeasureTheory.Measure.IsAddLeftInvariant)}`IsAddLeftInvariant` instance for the
  coordinatewise log-norm pushforward of a left-invariant measure on $`(\iota \to \mathbb{k})^x`.
* {forward}`MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_units_pi_log_norm`:
  {name (full := MeasureTheory.IsFiniteMeasureOnCompacts)}`IsFiniteMeasureOnCompacts` instance for
  the coordinatewise log-norm pushforward of a measure finite on compacts on
  $`(\iota \to \mathbb{k})^x`.
* {forward}`MeasureTheory.Measure.integrable_comp_units_pi_log_norm`: pullback of a
  Lebesgue-integrable function on $`\iota \to \mathbb{R}` along coordinatewise $`\log \|\cdot\|` is
  integrable on $`(\iota \to \mathbb{k})^x`.
* {forward}`MeasureTheory.Measure.integrable_prod_inv_one_add_log_norm_sq`: the radial majorant
  $`a \mapsto \prod_x (1 + \log(\|a(x)\|)^2)^{-1}` is integrable on $`(\iota \to \mathbb{k})^x` for
  any left-invariant measure finite on compacts (in particular,
  {name (full := MeasureTheory.Measure.haar)}`Measure.haar` on $`(\iota \to \mathbb{C})^x`).

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC), its file grh/src/Lib/SiegelWeil/Tower/PrincipalIdeles.lean (the source's lemma on
integrability of the product of inverses of one plus the squared log), extracting and generalizing
the coordinatewise log-norm pushforward mechanism from $`(\iota \to \mathbb{C})^x` with
{name (full := MeasureTheory.Measure.haar)}`Measure.haar` to any proper normed division ring
$`\mathbb{k}` over $`\mathbb{R}`, any left-invariant measure $`\mu` finite on compacts, and
arbitrary Lebesgue-integrable functions $`f : (\iota \to \mathbb{R}) \to E`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

open MeasureTheory

/-- The coordinatewise log-norm map {lean}`fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖` from
$`(\iota \to \mathbb{k})^x` to $`\iota \to \mathbb{R}` is measurable. -/
theorem Units.measurable_pi_log_norm {ι 𝕜 : Type*} [NormedDivisionRing 𝕜]
    [MeasurableSpace (ι → 𝕜)ˣ] [OpensMeasurableSpace (ι → 𝕜)ˣ] :
    Measurable fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖ :=
  measurable_pi_iff.2 fun x ↦
    (((continuous_apply x).comp Units.continuous_val).norm).measurable.log

namespace MeasureTheory.Measure

section General

variable {ι 𝕜 : Type*} [NormedDivisionRing 𝕜]

private lemma units_pi_apply_ne_zero (a : (ι → 𝕜)ˣ) (x : ι) : a.val x ≠ 0 :=
  (Pi.isUnit_iff.1 a.isUnit x).ne_zero

variable [NormedAlgebra ℝ 𝕜]

private noncomputable def polarUnits (p : (ι → ℝ) × (ι → Metric.sphere (0 : 𝕜) 1)) : (ι → 𝕜)ˣ :=
  { val := fun x ↦ Real.exp (p.1 x) • (p.2 x : 𝕜)
    inv := fun x ↦ Real.exp (-p.1 x) • (p.2 x : 𝕜)⁻¹
    val_inv := by
      ext x
      simp [smul_smul, ← Real.exp_add,
        mul_inv_cancel₀ (ne_zero_of_mem_sphere one_ne_zero (p.2 x))]
    inv_val := by
      ext x
      simp [smul_smul, ← Real.exp_add,
        inv_mul_cancel₀ (ne_zero_of_mem_sphere one_ne_zero (p.2 x))] }

private lemma continuous_polarUnits :
    Continuous (polarUnits (ι := ι) (𝕜 := 𝕜)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun x ↦ ?_, continuous_pi fun x ↦ ?_⟩
  · exact (Real.continuous_exp.comp ((continuous_apply x).comp continuous_fst)).smul
      (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd))
  · exact (Real.continuous_exp.comp ((continuous_apply x).comp continuous_fst).neg).smul
      ((continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)).inv₀ fun p ↦
        ne_zero_of_mem_sphere one_ne_zero (p.2 x))

private lemma log_norm_preimage_subset_image_polarUnits (K : Set (ι → ℝ)) :
    (fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖) ⁻¹' K ⊆ polarUnits '' (K ×ˢ Set.univ) := by
  intro a ha
  have hθ (x : ι) : ‖a.val x‖⁻¹ • a.val x ∈ Metric.sphere (0 : 𝕜) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (units_pi_apply_ne_zero a x))]
  refine ⟨(fun x ↦ Real.log ‖a.val x‖, fun x ↦ ⟨‖a.val x‖⁻¹ • a.val x, hθ x⟩), ⟨ha, trivial⟩, ?_⟩
  ext x
  have ha_pos : 0 < ‖a.val x‖ := norm_pos_iff.2 (units_pi_apply_ne_zero a x)
  simp only [polarUnits, Real.exp_log ha_pos, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]

variable [MeasurableSpace (ι → 𝕜)ˣ] [OpensMeasurableSpace (ι → 𝕜)ˣ]

/-- Pushing a left-invariant measure on $`(\iota \to \mathbb{k})^x` forward along coordinatewise
$`\log \|\cdot\|` yields a left-translation-invariant measure on $`\iota \to \mathbb{R}`. -/
instance isAddLeftInvariant_map_units_pi_log_norm {μ : Measure (ι → 𝕜)ˣ}
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] :
    (μ.map fun a x ↦ Real.log ‖a.val x‖).IsAddLeftInvariant := by
  refine ⟨fun t ↦ ?_⟩
  have h_unit : IsUnit fun x : ι ↦ Real.exp (t x) • (1 : 𝕜) :=
    Pi.isUnit_iff.2 fun x ↦
      isUnit_iff_ne_zero.2 (smul_ne_zero (Real.exp_ne_zero _) one_ne_zero)
  have h_conj : Function.Semiconj (fun (a : (ι → 𝕜)ˣ) (x : ι) ↦ Real.log ‖a.val x‖)
      (h_unit.unit * ·) (t + ·) := by
    intro a
    ext x
    have ha : ‖a.val x‖ ≠ 0 := norm_ne_zero_iff.2 (units_pi_apply_ne_zero a x)
    simp only [Pi.add_apply, Units.val_mul, Pi.mul_apply, IsUnit.unit_spec, smul_mul_assoc,
      one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.log_mul (Real.exp_ne_zero _) ha, Real.log_exp]
  have h_mul : MeasurePreserving (h_unit.unit * ·) μ μ := measurePreserving_mul_left μ _
  exact ((Units.measurable_pi_log_norm.measurePreserving μ).of_semiconj h_mul h_conj
    (measurable_const_add t)).map_eq

/-- Pushing a measure finite on compacts on $`(\iota \to \mathbb{k})^x` forward along coordinatewise
$`\log \|\cdot\|` yields a measure finite on compacts on $`\iota \to \mathbb{R}`, whenever {lean}`𝕜`
is proper and {lean}`ι` is countable. -/
instance isFiniteMeasureOnCompacts_map_units_pi_log_norm [ProperSpace 𝕜] [Countable ι]
    {μ : Measure (ι → 𝕜)ˣ} [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.map fun a x ↦ Real.log ‖a.val x‖) := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [Measure.map_apply Units.measurable_pi_log_norm hK.isClosed.measurableSet]
  have : CompactSpace (Metric.sphere (0 : 𝕜) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact (measure_mono (log_norm_preimage_subset_image_polarUnits K)).trans_lt
    ((hK.prod isCompact_univ).image continuous_polarUnits).measure_lt_top

end General

section Fintype

variable {ι 𝕜 : Type*} [Fintype ι] [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜] [ProperSpace 𝕜]
  [MeasurableSpace (ι → 𝕜)ˣ] [OpensMeasurableSpace (ι → 𝕜)ˣ]

/-- Pulling back a Lebesgue-integrable function $`f : (\iota \to \mathbb{R}) \to E` along
coordinatewise $`\log \|\cdot\|` yields an integrable function on $`(\iota \to \mathbb{k})^x` for
any left-invariant measure {lean}`μ` finite on compacts. -/
theorem integrable_comp_units_pi_log_norm (μ : Measure (ι → 𝕜)ˣ)
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] {f : (ι → ℝ) → E} (hf : Integrable f volume) :
    Integrable (fun a : (ι → 𝕜)ˣ ↦ f (fun x ↦ Real.log ‖a.val x‖)) μ := by
  have h_int : Integrable f (μ.map fun a x ↦ Real.log ‖a.val x‖) := by
    rw [(μ.map fun a x ↦ Real.log ‖a.val x‖).isAddLeftInvariant_eq_smul volume]
    exact hf.smul_measure_nnreal
  exact h_int.comp_measurable Units.measurable_pi_log_norm

/-- The radial majorant {lean}`fun a : (ι → 𝕜)ˣ ↦ ∏ x : ι, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹` on
$`(\iota \to \mathbb{k})^x` is integrable for any left-invariant measure {lean}`μ` finite on
compacts (in particular, {name}`Measure.haar` on $`(\iota \to \mathbb{C})^x`). -/
theorem integrable_prod_inv_one_add_log_norm_sq (μ : Measure (ι → 𝕜)ˣ)
    [MeasurableMul (ι → 𝕜)ˣ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun a : (ι → 𝕜)ˣ ↦ ∏ x : ι, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹) μ :=
  μ.integrable_comp_units_pi_log_norm (Integrable.fintype_prod fun _ ↦ integrable_inv_one_add_sq)

end Fintype

end MeasureTheory.Measure
