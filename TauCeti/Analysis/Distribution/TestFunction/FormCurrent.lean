/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.MeasureTheory.Integral.Bochner.Alternating
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The current of a locally integrable form

Let $`E` be a real vector space of finite dimension $`j + l` with an orientation $`o`, and let
$`\Omega` be an open subset of $`E`. A $`j`-form $`\omega` on $`E` that is locally integrable on
$`\Omega` defines the $`l`-current

$`[\omega] \zeta = \int_{\Omega} \omega \land \zeta`

on test $`l`-forms $`\zeta` on $`\Omega` ({forward}`Orientation.formCurrent` applied to $`o`,
$`\Omega` and $`\omega`). In coordinates, for any basis $`b` of $`E` with orientation $`o`,
$`[\omega](\zeta) = \int (\omega(x) \land \zeta(x))(b) \, d\operatorname{addHaar}_b(x)`, the
integral of the coefficient of the top form $`\omega \land \zeta` against the Haar measure
normalized by $`b` ({forward}`Orientation.formCurrent_apply`). As for the integration current
$`[[\Omega]]`, this does not depend on the basis. Local integrability may be checked against any
additive Haar measure; if it fails, the current is defined to be zero. Continuity comes from
Mathlib's {name}`TestFunction.integralAgainstBilinCLM`, applied to the bilinear pairing
{name}`ContinuousAlternatingMap.wedgeApplyCLM`.

These are the currents represented by locally integrable forms, which are absolutely continuous with
respect to Haar measure; the coefficients of $`\omega` need not be smooth. The current depends
linearly on $`\omega` and only on the almost-everywhere class of $`\omega` on $`\Omega`. A typical
example is the curvature current $`(2\pi)^{-1} \int i F_A \land \zeta` of a unitary connection on a
Hermitian line bundle, whose weak limits are studied through its mass. If $`\omega` is $`C^1` on
$`\Omega`, Stokes' theorem $`\int \omega \land d\eta = (-1)^{j + 1} \int d\omega \land \eta` for
$`\eta` compactly supported in $`\Omega` says that the boundary of $`[\omega]` is $`\pm [d\omega]`
({forward}`Orientation.formCurrent_comp_extDerivCLM`). In particular, if $`\omega` is also closed on
$`\Omega`, its current has zero boundary
({forward}`Orientation.formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero`).

## Main declarations

* {forward}`Orientation.formCurrent` (arguments $`o`, $`\Omega`, $`\omega`): the current
  $`\zeta \mapsto \int_{\Omega} \omega \land \zeta` of a locally integrable form $`\omega`.
* {forward}`Orientation.formCurrent_apply_eq_signBasis_mul`,
  {forward}`Orientation.formCurrent_apply`: its coordinate formula in an arbitrary basis and in a
  basis of orientation $`o`.
* {forward}`Orientation.formCurrent_of_not_locallyIntegrableOn`,
  {forward}`Orientation.formCurrent_eq_zero_of_finrank_ne`: the current is zero when $`\omega` is
  not locally integrable on $`\Omega`, or when $`j + l` is not the dimension of $`E`.
* {forward}`Orientation.formCurrent_zero`, {forward}`Orientation.formCurrent_add`,
  {forward}`Orientation.formCurrent_smul`, {forward}`Orientation.formCurrent_neg`: linearity in the
  form.
* {forward}`Orientation.formCurrent_congr_ae`: forms that agree almost everywhere on $`\Omega` have
  the same current.
* {forward}`Orientation.formCurrent_comp_extDerivCLM`: Stokes' theorem
  $`[\omega] \circ d = (-1)^{j + 1} [d\omega]` for forms that are $`C^1` on $`\Omega`.
* {forward}`Orientation.formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero`: forms closed on $`\Omega`
  give currents with zero boundary.

## References

* H. Federer, _Geometric Measure Theory_, §4.1.7 (currents represented by integration).
-/

public section

namespace Orientation

open MeasureTheory TopologicalSpace TestFunction Module ContinuousAlternatingMap Filter
open scoped Distributions Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {j l : ℕ} {n : ℕ∞}
  {ω ω' : E → E [⋀^Fin j]→L[ℝ] ℝ}

/-- The *current of a form* $`[\omega]`: for a {lean}`j`-form {lean}`ω` on an oriented real vector
space {lean}`E` of dimension $`j + l`, the continuous linear functional
$`\zeta \mapsto \int_{\Omega} \omega \land \zeta` on test {lean}`l`-forms on {lean}`Ω`. For any
basis $`b` of orientation {lean}`o` it is
$`\zeta \mapsto \int (\omega(x) \land \zeta(x))(b) \, d\operatorname{addHaar}_b(x)`
({forward}`Orientation.formCurrent_apply`) when {lean}`ω` is locally integrable on {lean}`Ω`;
otherwise it is zero. If $`j + l` is not the dimension of {lean}`E`, it is zero. -/
noncomputable def formCurrent (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E)
    (ω : E → E [⋀^Fin j]→L[ℝ] ℝ) : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  if h : finrank ℝ E = j + l then
    letI b := finBasisOfFinrankEq ℝ E h
    (o.signBasis b : ℝ) • integralAgainstBilinCLM (wedgeApplyCLM ⇑b) b.addHaar ω
  else 0

/-- The current of a form {lean}`ω` that is locally integrable on {lean}`Ω`, evaluated on a test
form {lean}`ζ` and computed in an arbitrary basis {lean}`b`: the integral of the coefficient
$`(\omega x \land \zeta x) b` against the Haar measure normalized by {lean}`b`, multiplied by the
sign of {lean}`b` relative to {lean}`o`. Local integrability may be checked against any additive
Haar measure {lean}`μ`. -/
theorem formCurrent_apply_eq_signBasis_mul (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E)
    (b : Basis (Fin (j + l)) ℝ E) {μ : Measure E} [μ.IsAddHaarMeasure]
    (hω : LocallyIntegrableOn ω Ω μ) (ζ : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ)) :
    o.formCurrent Ω ω ζ = (o.signBasis b : ℝ) * ∫ x, wedge (ω x) (ζ x) b ∂b.addHaar := by
  have h : finrank ℝ E = j + l := by simpa using finrank_eq_card_basis b
  let b₀ := finBasisOfFinrankEq ℝ E h
  rw [← b₀.integral_signed_apply_eq o b fun x ↦ wedge (ω x) (ζ x)]
  simp [formCurrent, h, b₀, integralAgainstBilinCLM_eq_integral
    (hω.of_isAddHaarMeasure b₀.addHaar), wedgeApplyCLM_apply]

/-- The current of a form {lean}`ω` that is locally integrable on {lean}`Ω`, evaluated on a test
form {lean}`ζ`, is the integral of the coefficient $`(\omega x \land \zeta x) b` against the Haar
measure normalized by {lean}`b`, for every basis {lean}`b` of the given orientation. -/
theorem formCurrent_apply (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E)
    (b : Basis (Fin (j + l)) ℝ E) (hb : b.orientation = o) {μ : Measure E}
    [μ.IsAddHaarMeasure] (hω : LocallyIntegrableOn ω Ω μ) (ζ : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ)) :
    o.formCurrent Ω ω ζ = ∫ x, wedge (ω x) (ζ x) b ∂b.addHaar := by
  subst hb
  simp [formCurrent_apply_eq_signBasis_mul _ Ω b hω]

/-- The current of a form vanishes when $`j + l` is not the dimension of the space. -/
theorem formCurrent_eq_zero_of_finrank_ne (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E)
    (ω : E → E [⋀^Fin j]→L[ℝ] ℝ) (h : finrank ℝ E ≠ j + l) :
    (o.formCurrent Ω ω : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) = 0 := by
  simp [formCurrent, h]

/-- The current of a form that is not locally integrable on {lean}`Ω` is zero. -/
theorem formCurrent_of_not_locallyIntegrableOn (o : Orientation ℝ E (Fin (j + l)))
    (Ω : Opens E) {μ : Measure E} [μ.IsAddHaarMeasure] (hω : ¬LocallyIntegrableOn ω Ω μ) :
    (o.formCurrent Ω ω : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) = 0 := by
  unfold formCurrent
  split_ifs with h
  · ext ζ
    have hω₀ : ¬LocallyIntegrableOn ω Ω (finBasisOfFinrankEq ℝ E h).addHaar :=
      fun h' ↦ hω (h'.of_isAddHaarMeasure μ)
    simp [integralAgainstBilinCLM_apply, hω₀]
  · rfl

/-- The current of the zero form is zero. -/
@[simp]
theorem formCurrent_zero (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E) :
    (o.formCurrent Ω (0 : E → E [⋀^Fin j]→L[ℝ] ℝ) : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      0 := by
  by_cases h : finrank ℝ E = j + l
  · let b := finBasisOfFinrankEq ℝ E h
    ext ζ
    rw [formCurrent_apply_eq_signBasis_mul o Ω b
      ((continuous_zero.locallyIntegrable (μ := b.addHaar)).locallyIntegrableOn _)]
    simp [wedge_def]
  · exact formCurrent_eq_zero_of_finrank_ne o Ω 0 h

/-- The current of a sum of forms that are locally integrable on {lean}`Ω` is the sum of their
currents. -/
theorem formCurrent_add (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E) {μ : Measure E}
    [μ.IsAddHaarMeasure] (hω : LocallyIntegrableOn ω Ω μ) (hω' : LocallyIntegrableOn ω' Ω μ) :
    (o.formCurrent Ω (ω + ω') : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      o.formCurrent Ω ω + o.formCurrent Ω ω' := by
  by_cases h : finrank ℝ E = j + l
  · let b := finBasisOfFinrankEq ℝ E h
    have hb := hω.of_isAddHaarMeasure b.addHaar
    have hb' := hω'.of_isAddHaarMeasure b.addHaar
    ext ζ
    have hi := ζ.integrable_bilin (wedgeApplyCLM ⇑b) hb
    have hi' := ζ.integrable_bilin (wedgeApplyCLM ⇑b) hb'
    simp only [wedgeApplyCLM_apply] at hi hi'
    rw [_root_.add_apply, formCurrent_apply_eq_signBasis_mul o Ω b (hb.add hb'),
      formCurrent_apply_eq_signBasis_mul o Ω b hb, formCurrent_apply_eq_signBasis_mul o Ω b hb',
      ← mul_add, ← integral_add hi hi']
    simp
  · simp [formCurrent_eq_zero_of_finrank_ne o Ω _ h]

/-- The current of a scalar multiple of a form is the scalar multiple of its current. -/
@[simp]
theorem formCurrent_smul (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E) (c : ℝ)
    (ω : E → E [⋀^Fin j]→L[ℝ] ℝ) :
    (o.formCurrent Ω (c • ω) : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      c • o.formCurrent Ω ω := by
  by_cases h : finrank ℝ E = j + l
  · let b := finBasisOfFinrankEq ℝ E h
    by_cases hω : LocallyIntegrableOn ω Ω b.addHaar
    · ext ζ
      simp only [_root_.smul_apply, smul_eq_mul,
        formCurrent_apply_eq_signBasis_mul o Ω b hω,
        formCurrent_apply_eq_signBasis_mul o Ω b (hω.smul c), Pi.smul_apply, wedge_smul_left,
        smul_apply, integral_const_mul]
      ring
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hcω : ¬LocallyIntegrableOn (c • ω) Ω b.addHaar := fun h' ↦
          hω (((locallyIntegrableOn_smul_iff c).1 h').resolve_left hc)
        simp [formCurrent_of_not_locallyIntegrableOn o Ω hω,
          formCurrent_of_not_locallyIntegrableOn o Ω hcω]
  · simp [formCurrent_eq_zero_of_finrank_ne o Ω _ h]

/-- The current of the negative of a form is the negative of its current. -/
@[simp]
theorem formCurrent_neg (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E)
    (ω : E → E [⋀^Fin j]→L[ℝ] ℝ) :
    (o.formCurrent Ω (-ω) : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) = -o.formCurrent Ω ω := by
  rw [← neg_one_smul ℝ ω, formCurrent_smul]
  ext
  simp

/-- Forms that agree almost everywhere on {lean}`Ω`, for some additive Haar measure, have the same
current. -/
theorem formCurrent_congr_ae (o : Orientation ℝ E (Fin (j + l))) (Ω : Opens E) {μ : Measure E}
    [μ.IsAddHaarMeasure] (hωω' : ω =ᵐ[μ.restrict Ω] ω') :
    (o.formCurrent Ω ω : 𝓓^{n}(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ) = o.formCurrent Ω ω' := by
  by_cases h : finrank ℝ E = j + l
  · let b := finBasisOfFinrankEq ℝ E h
    have hb : ω =ᵐ[b.addHaar.restrict Ω] ω' := by
      rw [Measure.isAddLeftInvariant_eq_smul b.addHaar μ, Measure.restrict_smul]
      exact Measure.ae_smul_measure hωω' _
    by_cases hω : LocallyIntegrableOn ω Ω b.addHaar
    · ext ζ
      rw [formCurrent_apply_eq_signBasis_mul o Ω b hω,
        formCurrent_apply_eq_signBasis_mul o Ω b (hω.congr hb)]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hb] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [hx hxΩ]
      · have hζ : ζ x = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (ζ.tsupport_subset h')
        simp [hζ, wedge_def]
    · rw [formCurrent_of_not_locallyIntegrableOn o Ω hω,
        formCurrent_of_not_locallyIntegrableOn o Ω fun h' ↦ hω (h'.congr hb.symm)]
  · simp [formCurrent_eq_zero_of_finrank_ne o Ω _ h]

/-- *Stokes' theorem for the current of a form.* The boundary of the current of a form {lean}`ω`
that is $`C^1` on {lean}`Ω` is, up to the sign $`(-1)^{j + 1}`, the current of its exterior
derivative: $`[\omega](d\eta) = \int \omega \land d\eta = (-1)^{j + 1} \int d\omega \land \eta` for
every test form $`\eta`. The current of the $`(j + 1)`-form $`d\omega` uses the orientation
{lean}`o` with its index reassociated. -/
theorem formCurrent_comp_extDerivCLM {k : ℕ} (o : Orientation ℝ E (Fin (j + (k + 1))))
    (Ω : Opens E) (hω : ContDiffOn ℝ 1 ω Ω) :
    o.formCurrent Ω ω ∘L (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) =
      (-1 : ℝ) ^ (j + 1) •
        (Orientation.reindex ℝ E (finCongr (by omega)) o).formCurrent Ω (extDeriv ω) := by
  by_cases h : finrank ℝ E = j + (k + 1)
  · let b := finBasisOfFinrankEq ℝ E h
    let e : Fin (j + (k + 1)) ≃ Fin (j + 1 + k) := finCongr (by omega)
    ext η
    have hloc : LocallyIntegrableOn ω Ω b.addHaar :=
      hω.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
    have hdloc : LocallyIntegrableOn (extDeriv ω) Ω b.addHaar :=
      (TauCeti.contDiffOn_extDeriv hω Ω.isOpen (r := 0) (by simp)).continuousOn.locallyIntegrableOn
        Ω.isOpen.measurableSet
    have hη : ContDiff ℝ 1 η := η.contDiff.of_le (by exact_mod_cast le_top)
    -- Off `Ω` the test form `η`, and with it `ω ∧ η`, vanishes near every point.
    have hη₀ (x : E) (hx : x ∉ Ω) : (η : E → E [⋀^Fin k]→L[ℝ] ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hx (η.tsupport_subset h')
    have hψ₀ (x : E) (hx : x ∉ Ω) : (fun y ↦ wedge (ω y) (η y)) =ᶠ[𝓝 x] 0 :=
      (hη₀ x hx).mono fun y hy ↦ by simp [show η y = 0 from hy, wedge_def]
    -- So `ω ∧ η` is a compactly supported `C¹` form on all of `E`.
    have hψ : ContDiff ℝ 1 fun x ↦ wedge (ω x) (η x) := by
      refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · simpa only [wedge_def] using contDiffAt_const.pairedWedge
          (hω.contDiffAt (Ω.isOpen.mem_nhds hx)) hη.contDiffAt
      · exact contDiffAt_const.congr_of_eventuallyEq (hψ₀ x hx)
    obtain ⟨-, hzero⟩ := b.integral_extDeriv_eq_zero (n := j + k) hψ η.hasCompactSupport.wedge_left
    -- By the Leibniz rule, `d (ω ∧ η) = dω ∧ η + (-1) ^ j ω ∧ dη`.
    have hL (x : E) : extDeriv (fun y ↦ wedge (ω y) (η y)) x b =
        wedge (extDeriv ω x) (η x) (b.reindex e) +
          (-1 : ℝ) ^ j * wedge (ω x) (extDeriv η x) b := by
      by_cases hx : x ∈ Ω
      · have := TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          ((hω.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
          (hη.differentiable one_ne_zero x) b
        have hb : ⇑(b.reindex e) = ⇑b ∘ Fin.cast (by omega) := by
          ext i
          simp [e]
        simpa [wedge_def, hb] using this
      · have hd₀ (m : ℕ) : extDeriv (0 : E → E [⋀^Fin m]→L[ℝ] ℝ) x = 0 :=
          congrFun (extDeriv_const 0) x
        rw [(hψ₀ x hx).extDeriv_eq, (hη₀ x hx).extDeriv_eq, hd₀, hd₀,
          show η x = 0 from (hη₀ x hx).eq_of_nhds]
        simp [wedge_def]
    have hi : Integrable (fun x ↦ wedge (ω x) (extDeriv η x) b) b.addHaar := by
      simpa using (extDerivCLM η).integrable_bilin (wedgeApplyCLM ⇑b) hloc
    have hi' : Integrable (fun x ↦ wedge (extDeriv ω x) (η x) (b.reindex e)) b.addHaar := by
      simpa using η.integrable_bilin (wedgeApplyCLM ⇑(b.reindex e)) hdloc
    rw [integral_congr_ae (Eventually.of_forall hL), integral_add hi' (hi.const_mul _),
      integral_const_mul] at hzero
    rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul,
      formCurrent_apply_eq_signBasis_mul o Ω b hloc,
      formCurrent_apply_eq_signBasis_mul _ Ω (b.reindex e) hdloc, signBasis_reindex,
      Module.Basis.addHaar_reindex]
    simp only [extDerivCLM_apply]
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination ((-1 : ℝ) ^ j * (o.signBasis b : ℝ)) * hzero -
      (o.signBasis b : ℝ) * (∫ x, wedge (ω x) (extDeriv η x) b ∂b.addHaar) * hsq
  · have h' : finrank ℝ E ≠ j + 1 + k := by omega
    simp [formCurrent_eq_zero_of_finrank_ne o Ω ω h, formCurrent_eq_zero_of_finrank_ne _ Ω _ h']

/-- *Stokes' theorem for the current of a closed form.* The current of a form {lean}`ω` that is
$`C^1` and closed on {lean}`Ω` has zero boundary: $`[\omega](d\eta) = \int \omega \land d\eta = 0`
for every test form $`\eta`. -/
theorem formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero {k : ℕ}
    (o : Orientation ℝ E (Fin (j + (k + 1)))) (Ω : Opens E) (hω : ContDiffOn ℝ 1 ω Ω)
    (hdω : Set.EqOn (extDeriv ω) 0 Ω) :
    o.formCurrent Ω ω ∘L (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) = 0 := by
  rw [formCurrent_comp_extDerivCLM o Ω hω, formCurrent_congr_ae _ Ω (μ := Measure.addHaar)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 (Eventually.of_forall hdω)), formCurrent_zero,
    smul_zero]

end Orientation
