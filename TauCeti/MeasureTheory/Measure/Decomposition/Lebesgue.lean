/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import scripts.DocRoles

set_option doc.verso true

/-!
# The Radon–Nikodym derivative on null sets and at atoms

On a $`\mu`-null set $`s`, the Radon–Nikodym derivative $`\frac{d\mu}{d\nu}` vanishes $`\nu`-almost
everywhere ({forward}`MeasureTheory.Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero`): its integral
over $`s` is at most $`\mu s = 0`. Likewise, when $`\mu \ll \nu` and $`\nu` admits a Lebesgue
decomposition with respect to $`\kappa`, vanishing of $`\frac{d\nu}{d\kappa}` forces vanishing of
$`\frac{d\mu}{d\kappa}` $`\kappa`-almost everywhere
({forward}`MeasureTheory.Measure.ae_rnDeriv_eq_zero_imp`), and when $`\nu` is σ-finite the same
holds for {name}`ENNReal.toReal` ({forward}`MeasureTheory.Measure.ae_toReal_rnDeriv_eq_zero_imp`).
When $`\mu` and $`\nu` are both dominated by $`\xi`, this vanishing condition characterizes
$`\mu \ll \nu` ({forward}`MeasureTheory.Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp`),
and $`\mu \perp \nu` holds exactly when one of $`d\mu/d\xi` and $`d\nu/d\xi` vanishes $`\xi`-almost
everywhere ({forward}`MeasureTheory.Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or`). For
σ-finite $`\mu \ll \nu`, a measurable set $`Z` and reals $`\varepsilon`, $`L`, it follows that
$`(\varepsilon L)^+ \cdot \mu(Z)` is the integral over $`Z` of the positive part of
$`\varepsilon \cdot L \cdot \frac{d\mu}{d\nu}`
({forward}`MeasureTheory.Measure.toENNReal_mul_measure_eq_setLIntegral_ofReal_mul_rnDeriv`).

For a vector field $`\eta` of norm one $`\mu`-almost everywhere and σ-finite $`\mu`, the first fact
gives $`\|\operatorname{toReal}(d\mu/d\nu) \cdot \eta\|_e = d\mu/d\nu` $`\nu`-almost everywhere
({forward}`MeasureTheory.Measure.ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv`), so the Lebesgue
decomposition reads
$`\mu = \|\operatorname{toReal}(d\mu/d\nu) \cdot \eta\|_e \, \nu + \operatorname{singularPart}(\mu, \nu)`
({forward}`MeasureTheory.Measure.withDensity_enorm_toReal_rnDeriv_smul_add_singularPart`).

The Radon–Nikodym derivative $`\frac{d\mu}{d\nu}` is a fixed representative of an almost-everywhere
defined density, so in general its value at a single point carries no information. At a point $`x`
with $`\nu(\{x\}) \ne 0`, it does: a measure with measurable density $`f` gives $`\{x\}` the mass
$`f(x) \cdot \nu(\{x\})` ({forward}`MeasureTheory.withDensity_apply_singleton`), the singular part
of $`\mu` with respect to $`\nu` cannot charge $`\{x\}`, and so
$`\frac{d\mu}{d\nu}(x) \cdot \nu(\{x\}) = \mu(\{x\})`. None of this needs the singleton $`\{x\}`
to be measurable.
On a countable space with measurable singletons every point of positive $`\nu`-mass is such an atom,
and the derivative is the ratio of the masses there.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {x : α}

/-- A measure with a measurable density {lean}`f` with respect to {lean}`ν` gives a point {lean}`x`
the mass {lean}`f x * ν {x}`, whether or not the singleton $`\{x\}` is measurable. -/
theorem withDensity_apply_singleton {f : α → ℝ≥0∞} (hf : Measurable f) (x : α) :
    ν.withDensity f {x} = f x * ν {x} := by
  refine le_antisymm ?_ ((lintegral_singleton' hf x).symm.trans_le (withDensity_apply_le _ _))
  set t := toMeasurable ν {x} ∩ f ⁻¹' {f x}
  have hxt : x ∈ t := ⟨subset_toMeasurable ν {x} rfl, rfl⟩
  have htm : MeasurableSet t :=
    (measurableSet_toMeasurable ν {x}).inter (hf (measurableSet_singleton _))
  calc ν.withDensity f {x} ≤ ν.withDensity f t := measure_mono (Set.singleton_subset_iff.2 hxt)
    _ = f x * ν t := by
        rw [withDensity_apply _ htm, setLIntegral_congr_fun htm fun y (hy : y ∈ t) ↦ hy.2,
          setLIntegral_const]
    _ ≤ f x * ν {x} := by
        have htx : ν t ≤ ν {x} := (measure_mono Set.inter_subset_left).trans_eq
          (measure_toMeasurable {x})
        gcongr

namespace Measure

/-- The Radon–Nikodym derivative of {lean}`μ` with respect to {lean}`ν` vanishes {lean}`ν`-almost
everywhere on a {lean}`μ`-null set. -/
theorem ae_rnDeriv_eq_zero_of_measure_eq_zero {s : Set α} (hs : μ s = 0) :
    ∀ᵐ x ∂ν, x ∈ s → μ.rnDeriv ν x = 0 :=
  (ae_restrict_iff (measurable_rnDeriv μ ν (measurableSet_singleton 0))).1 <|
    (lintegral_eq_zero_iff (measurable_rnDeriv μ ν)).1 <|
      le_antisymm ((setLIntegral_rnDeriv_le s).trans hs.le) zero_le

/-- If $`\mu \ll \nu`, then {lean}`κ`-almost everywhere the vanishing of $`d\nu/d\kappa` forces the
vanishing of $`d\mu/d\kappa`. -/
theorem ae_rnDeriv_eq_zero_imp {κ : Measure α} [ν.HaveLebesgueDecomposition κ] (h : μ ≪ ν) :
    ∀ᵐ x ∂κ, ν.rnDeriv κ x = 0 → μ.rnDeriv κ x = 0 := by
  obtain ⟨t, htm, hsing, hκt⟩ := mutuallySingular_singularPart ν κ
  set s := {x | ν.rnDeriv κ x = 0} ∩ t
  have hsm : MeasurableSet s := (measurable_rnDeriv ν κ (measurableSet_singleton 0)).inter htm
  have hνs : ν s = 0 := by
    rw [haveLebesgueDecomposition_add ν κ, add_apply,
      measure_mono_null Set.inter_subset_right hsing, zero_add,
      withDensity_apply _ hsm, setLIntegral_congr_fun hsm fun x hx ↦ hx.1, lintegral_zero]
  filter_upwards [ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := κ) (h hνs),
    ae_iff.2 hκt] with x hxs hxt hν₀
  exact hxs ⟨hν₀, hxt⟩

/-- If $`\mu \ll \nu` with {lean}`ν` σ-finite, then {lean}`κ`-almost everywhere the vanishing of
$`\operatorname{toReal}(d\nu/d\kappa)` forces the vanishing of
$`\operatorname{toReal}(d\mu/d\kappa)`. -/
theorem ae_toReal_rnDeriv_eq_zero_imp {κ : Measure α} [SigmaFinite ν]
    [ν.HaveLebesgueDecomposition κ] (h : μ ≪ ν) :
    ∀ᵐ x ∂κ, (ν.rnDeriv κ x).toReal = 0 → (μ.rnDeriv κ x).toReal = 0 := by
  filter_upwards [ae_rnDeriv_eq_zero_imp (κ := κ) h, rnDeriv_lt_top ν κ] with x himp hfin hv
  have hν₀ : ν.rnDeriv κ x = 0 := (ENNReal.toReal_eq_zero_iff _).1 hv |>.resolve_right hfin.ne
  rw [himp hν₀, ENNReal.toReal_zero]

/-- If a vector field {lean}`η` has norm one {lean}`μ`-almost everywhere and {lean}`μ` is σ-finite,
then $`\|\operatorname{toReal}(d\mu/d\nu) \cdot \eta\|_e = d\mu/d\nu` holds {lean}`ν`-almost
everywhere: off the {lean}`μ`-null set where $`|\eta| \ne 1` the norm of {lean}`η` is one, and on it
$`d\mu/d\nu` vanishes {lean}`ν`-almost everywhere. -/
theorem ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SigmaFinite μ] {η : α → F} (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) :
    (fun x ↦ ‖(μ.rnDeriv ν x).toReal • η x‖ₑ) =ᵐ[ν] μ.rnDeriv ν := by
  filter_upwards [ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ν) (ae_iff.1 hη),
    rnDeriv_lt_top μ ν] with x hx hlt
  rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  by_cases h1 : ‖η x‖ = 1
  · simp [← ofReal_norm, h1]
  · simp [hx h1]

/-- *Lebesgue decomposition along a unit field.* If a vector field {lean}`η` has norm one
{lean}`μ`-almost everywhere, then
$`\mu = \|\operatorname{toReal}(d\mu/d\nu) \cdot \eta\|_e \, \nu + \operatorname{singularPart}(\mu, \nu)`.
-/
theorem withDensity_enorm_toReal_rnDeriv_smul_add_singularPart {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν] {η : α → F}
    (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1) :
    ν.withDensity (fun x ↦ ‖(μ.rnDeriv ν x).toReal • η x‖ₑ) + μ.singularPart ν = μ := by
  rw [withDensity_congr_ae (ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv hη)]
  exact rnDeriv_add_singularPart μ ν

section Dominated

variable {ξ : Measure α}

/-- For {lean}`μ` and {lean}`ν` absolutely continuous with respect to {lean}`ξ`, $`\mu \ll \nu`
exactly when the density $`d\nu/d\xi` is nonzero {lean}`μ`-almost everywhere. -/
theorem absolutelyContinuous_iff_ae_rnDeriv_ne_zero [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ)
    (hν : ν ≪ ξ) : μ ≪ ν ↔ ∀ᵐ x ∂μ, ν.rnDeriv ξ x ≠ 0 := by
  refine ⟨fun h ↦ h.ae_le ((rnDeriv_pos hν).mono fun _ hx ↦ hx.ne'), fun h s hs ↦ ?_⟩
  rw [← withDensity_rnDeriv_eq ν ξ hν, withDensity_apply_eq_zero (ν.measurable_rnDeriv ξ)] at hs
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hμ hs) (ae_iff.mp h))
  by_cases hx0 : ν.rnDeriv ξ x = 0
  · exact Or.inr (by simpa using hx0)
  · exact Or.inl ⟨hx0, hx⟩

/-- For {lean}`μ` and {lean}`ν` absolutely continuous with respect to {lean}`ξ`, $`\mu \ll \nu`
exactly when, {lean}`ξ`-almost everywhere, the density $`d\mu/d\xi` vanishes wherever $`d\nu/d\xi`
does. -/
theorem absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp [μ.HaveLebesgueDecomposition ξ]
    [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    μ ≪ ν ↔ ∀ᵐ x ∂ξ, ν.rnDeriv ξ x = 0 → μ.rnDeriv ξ x = 0 := by
  refine ⟨ae_rnDeriv_eq_zero_imp, fun h ↦ ?_⟩
  rw [absolutelyContinuous_iff_ae_rnDeriv_ne_zero hμ hν]
  have h' := ae_withDensity_iff (μ := ξ) (p := fun x ↦ ν.rnDeriv ξ x ≠ 0)
    (μ.measurable_rnDeriv ξ)
  rw [withDensity_rnDeriv_eq μ ξ hμ] at h'
  exact h'.mpr (h.mono fun _ ↦ not_imp_not.mpr)

/-- For {lean}`μ` and {lean}`ν` absolutely continuous with respect to {lean}`ξ`, {lean}`μ ⟂ₘ ν`
exactly when, {lean}`ξ`-almost everywhere, one of the densities $`d\mu/d\xi` and $`d\nu/d\xi`
vanishes. -/
theorem mutuallySingular_iff_ae_rnDeriv_eq_zero_or [μ.HaveLebesgueDecomposition ξ]
    [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    μ ⟂ₘ ν ↔ ∀ᵐ x ∂ξ, μ.rnDeriv ξ x = 0 ∨ ν.rnDeriv ξ x = 0 := by
  -- A measure `ρ ≪ ξ` vanishes on `s` iff `ξ` does on the part of `s` where `dρ/dξ ≠ 0`.
  have hzero (ρ : Measure α) [ρ.HaveLebesgueDecomposition ξ] (hρ : ρ ≪ ξ) (s : Set α) :
      ρ s = 0 ↔ ξ ({x | ρ.rnDeriv ξ x ≠ 0} ∩ s) = 0 := by
    rw [← withDensity_apply_eq_zero (ρ.measurable_rnDeriv _), withDensity_rnDeriv_eq ρ ξ hρ]
  constructor
  · rintro ⟨s, -, hμs, hνs⟩
    rw [hzero μ hμ] at hμs
    rw [hzero ν hν] at hνs
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_union_null hμs hνs))
    simp only [Set.mem_ofPred_eq, not_or] at hx
    by_cases hxs : x ∈ s
    · exact Or.inl ⟨hx.1, hxs⟩
    · exact Or.inr ⟨hx.2, hxs⟩
  · intro h
    refine ⟨{x | μ.rnDeriv ξ x = 0},
      measurableSet_eq_fun (μ.measurable_rnDeriv _) measurable_const, ?_, ?_⟩
    · rw [hzero μ hμ]
      convert measure_empty (μ := ξ)
      ext x
      simp
    · rw [hzero ν hν]
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp h)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff] at hx ⊢
      tauto

end Dominated

/-- For $`\mu \ll \nu` with {lean}`μ` σ-finite, a measurable set {lean}`Z` and a real {lean}`L`
which is the extended real {lean}`c` unless {lean}`μ Z = 0`, the term $`(\varepsilon c)^+ \mu(Z)` is
the integral over {lean}`Z` of the positive part of $`\varepsilon L \, d\mu/d\nu`. -/
theorem toENNReal_mul_measure_eq_setLIntegral_ofReal_mul_rnDeriv [SigmaFinite μ]
    [μ.HaveLebesgueDecomposition ν] (hμ : μ ≪ ν) {Z : Set α} (hZ : MeasurableSet Z) {c : EReal}
    {L : ℝ} (hL : c = L ∨ μ Z = 0) (ε : ℝ) :
    (ε * c).toENNReal * μ Z =
      ∫⁻ x in Z, ENNReal.ofReal (ε * (L * (μ.rnDeriv ν x).toReal)) ∂ν := by
  rcases hL with hL | hL
  · rw [hL, ← EReal.coe_mul, EReal.real_coe_toENNReal, ← setLIntegral_rnDeriv' hμ hZ,
      ← lintegral_const_mul _ (measurable_rnDeriv _ _)]
    refine setLIntegral_congr_fun_ae hZ ((rnDeriv_ne_top μ ν).mono fun x hx _ => ?_)
    rw [← mul_assoc, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  · rw [hL, mul_zero, setLIntegral_congr_fun_ae hZ <|
      (ae_rnDeriv_eq_zero_of_measure_eq_zero hL).mono fun x hx hxZ ↦ by rw [hx hxZ]]
    simp

/-- At an atom {lean}`x` of {lean}`ν`, the Radon–Nikodym derivative of {lean}`μ` with respect to
{lean}`ν`, weighted by the mass of the atom, is the {lean}`μ`-mass of {lean}`x`: the singular part
of {lean}`μ` does not charge $`\{x\}`. -/
theorem rnDeriv_mul_measure_singleton [μ.HaveLebesgueDecomposition ν] (hx : ν {x} ≠ 0) :
    μ.rnDeriv ν x * ν {x} = μ {x} := by
  have hsing : μ.singularPart ν {x} = 0 := by
    have hs := mutuallySingular_singularPart μ ν
    by_cases hxs : x ∈ hs.nullSet
    · exact measure_mono_null (Set.singleton_subset_iff.2 hxs) hs.measure_nullSet
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.2 hxs) hs.measure_compl_nullSet)
        hx
  conv_rhs => rw [haveLebesgueDecomposition_add μ ν]
  rw [add_apply, hsing, zero_add, withDensity_apply_singleton (measurable_rnDeriv μ ν)]

/-- At an atom {lean}`x` of finite positive {lean}`ν`-mass, the Radon–Nikodym derivative of
{lean}`μ` with respect to {lean}`ν` is the ratio {lean}`μ {x} / ν {x}` of the masses. -/
theorem rnDeriv_eq_measure_singleton_div [μ.HaveLebesgueDecomposition ν] (hx : ν {x} ≠ 0)
    (hx' : ν {x} ≠ ∞) : μ.rnDeriv ν x = μ {x} / ν {x} := by
  rw [ENNReal.eq_div_iff hx hx', mul_comm, rnDeriv_mul_measure_singleton hx]

end Measure

end MeasureTheory
