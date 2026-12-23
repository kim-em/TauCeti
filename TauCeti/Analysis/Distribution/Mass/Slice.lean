/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Extension
public import TauCeti.Analysis.Distribution.Mass.Normal
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import scripts.DocRoles

set_option doc.verso true

/-!
# Slicing currents by a function

Let $`\Omega` be an open set of a real normed space $`E`, let $`T` be a $`(k + 1)`-current on
$`\Omega` (a continuous linear functional on the test $`(k + 1)`-forms), and let
$`u : E \to \mathbb{R}` be measurable. The *slice* of $`T` by $`u` at $`t` is the $`k`-current

$`\langle T, u, t\rangle = \partial(T \llcorner \{u < t\}) - (\partial T) \llcorner \{u < t\}`,

where $`\llcorner` is the Borel restriction of a current of locally finite mass
({name}`Distribution.massRestrict`) and $`\partial S = S \circ d`. It measures the failure of
restriction to the sublevel set $`\{u < t\}` to commute with the boundary. For a locally normal $`T`
and continuous $`u` the slice is supported in $`\operatorname{spt} T \cap u^{-1}\{t\}`, and
$`\partial\langle T, u, t\rangle = -\langle\partial T, u, t\rangle`.

For a smooth $`u`, the slice is the weak limit of $`-T \llcorner df_m` for smooth functions $`f_m`
of $`u` increasing to the indicator of $`\{u < t\}`; this follows from the Leibniz rule
$`\partial(fT) = f\,\partial T - T \llcorner df` and dominated convergence for the Borel
restriction. Bounding the mass of $`T \llcorner df_m` against the mass measure $`\|T\|` and
integrating over $`t` gives the *slicing inequality*

$`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) \int \|du\|\,d\|T\|`,

so for a normal current $`T` and a smooth $`u` with bounded derivative almost every slice is a
normal current. The mass here is taken with respect to the operator norm on alternating forms
({name}`Distribution.mass`); the factor $`k + 1` comes from the unnormalized alternatization
defining the wedge $`du \land \varphi`. If $`E` is infinite-dimensional, every test form is zero, so
every current and every slice is zero.

The slice depends on $`u` only through its sublevel sets, so when functions $`v_i` converge
pointwise on $`\Omega` to $`u`, the slices $`\langle T, v_i, t\rangle` converge to
$`\langle T, u, t\rangle` at every level $`t` that is charged neither by $`\|T\|` nor by
$`\|\partial T\|`, which excludes only countably many levels. Approximating a function $`u` that is
$`L`-Lipschitz on $`\Omega` by smooth functions with $`\|dv_j\| \le L`, lower semicontinuity of mass
and Fatou's lemma carry the slicing inequality over to $`u`, also localized to a strip:

$`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, M(T)`,
$`\int_a^b M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, \|T\|\{a < u < b\}`.

For the strip, $`u` is truncated to $`[a', b']` with $`a < a' < b' < b` before smoothing, so that
the smooth approximations have vanishing differential off the strip. In particular almost every
slice of a normal current by a Lipschitz function is normal.

## Main declarations

* {forward}`Distribution.slice`: the slice $`\langle T, u, t\rangle`, zero by convention when $`u`
  is not measurable.
* {forward}`Distribution.slice_eq_zero_of_not_finiteDimensional`: if $`E` is infinite-dimensional,
  every slice is zero.
* {forward}`Distribution.slice_comp_extDerivCLM`: the boundary law
  $`\partial\langle T, u, t\rangle = -\langle\partial T, u, t\rangle`.
* {forward}`Distribution.dsupport_slice_subset`:
  $`\operatorname{spt} \langle T, u, t\rangle \subseteq \operatorname{spt} T \cap u^{-1}\{t\}`.
* {forward}`Distribution.lintegral_mass_slice_le`: the slicing inequality
  $`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) \int \|du\|\,d\|T\|` for smooth $`u`.
* {forward}`Distribution.lintegral_mass_slice_le_mul_mass`: if $`\|du\| \le L` on $`\Omega`, then
  $`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, M(T)`.
* {forward}`Distribution.ae_mass_slice_lt_top`, {forward}`Distribution.ae_isNormal_slice`: almost
  every slice has finite mass, and almost every slice of a normal current is normal.
* {forward}`Distribution.slice_congr`: the slice depends only on the sublevel set
  $`\{x \in \Omega \mid u(x) < t\}`.
* {forward}`Distribution.tendsto_slice_apply`: slices converge when the slicing functions converge
  pointwise on $`\Omega`, at levels charged neither by $`\|T\|` nor by $`\|\partial T\|`.
* {forward}`Distribution.lintegral_mass_slice_le_mul_mass_of_lipschitzOnWith`: the slicing
  inequality $`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, M(T)` for $`u` that is
  $`L`-Lipschitz on $`\Omega`.
* {forward}`Distribution.setLIntegral_mass_slice_le_of_lipschitzOnWith`: its localization
  $`\int_a^b M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, \|T\|\{a < u < b\}` to a strip.
* {forward}`Distribution.ae_mass_slice_lt_top_of_lipschitzOnWith`,
  {forward}`Distribution.ae_isNormal_slice_of_lipschitzOnWith`: almost every Lipschitz slice of a
  locally normal current of finite mass has finite mass, and almost every Lipschitz slice of a
  normal current is normal.

## References

* H. Federer, _Geometric Measure Theory_, §4.2.1 (slicing normal currents by a Lipschitz
  function, and the slicing inequality on strips $`\{a < u < b\}`).
* L. Simon, _Introduction to Geometric Measure Theory_, Chapter 6, §5 (slicing).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter TestFunction
open scoped ENNReal NNReal Distributions Topology ContDiff

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {k : ℕ} {u : E → ℝ} {t : ℝ}

/-! ### Definition and the boundary law -/

open scoped Classical in
/-- The *slice*
$`\langle T, u, t\rangle = \partial(T \llcorner \{u < t\}) - (\partial T) \llcorner \{u < t\}` of a
$`(k + 1)`-current {lean}`T` on {lean}`Ω` by a measurable function $`u : E \to \mathbb{R}` at the
level {lean}`t`, a {lean}`k`-current on {lean}`Ω`. Here $`\llcorner` is the Borel restriction
{name}`Distribution.massRestrict` to the sublevel set {lean}`{x ∈ Ω | u x < t}`, which is meaningful
when {lean}`T` and $`\partial T` have locally finite mass. If {lean}`u` is not measurable, the slice
is zero by convention. -/
def slice (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) (u : E → ℝ) (t : ℝ) :
    𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ :=
  if hu : Measurable u then
    let hA := measurableSet_lt (hu.comp measurable_subtypeVal) (measurable_const (a := t))
    massRestrict T hA ∘L extDerivCLM - massRestrict (T ∘L extDerivCLM) hA
  else 0

section Defs

variable (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)

/-- For measurable {lean}`u`, the slice evaluates as
$`(T \llcorner \{u < t\})(d\varphi) - ((\partial T) \llcorner \{u < t\})(\varphi)`. -/
theorem slice_apply (hu : Measurable u) (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    slice T u t φ =
      massRestrict T (measurableSet_lt (hu.comp measurable_subtypeVal) (measurable_const (a := t)))
          (extDerivCLM φ) -
        massRestrict (T ∘L extDerivCLM)
          (measurableSet_lt (hu.comp measurable_subtypeVal) (measurable_const (a := t))) φ := by
  simp [slice, hu]

/-- The slice by a non-measurable function is zero by convention. -/
@[simp]
theorem slice_of_not_measurable (hu : ¬Measurable u) : slice T u t = 0 := by
  simp [slice, hu]

/-- The slice of the zero current is zero. -/
@[simp]
theorem slice_zero : slice (0 : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) u t = 0 := by
  by_cases hu : Measurable u
  · ext φ
    simp [slice_apply _ hu]
  · simp [hu]

/-- If {lean}`E` is infinite-dimensional, every test form is zero, so every slice is zero. -/
theorem slice_eq_zero_of_not_finiteDimensional (hE : ¬FiniteDimensional ℝ E) :
    slice T u t = 0 := by
  ext φ
  simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]

end Defs

/-- *The boundary of a slice.* $`\partial\langle T, u, t\rangle = -\langle\partial T, u, t\rangle`.
-/
theorem slice_comp_extDerivCLM (T : 𝓓(Ω, E [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ) (u : E → ℝ)
    (t : ℝ) : slice T u t ∘L extDerivCLM = -slice (T ∘L extDerivCLM) u t := by
  by_cases hu : Measurable u
  · ext φ
    have hdd : (T ∘L extDerivCLM) ∘L extDerivCLM = 0 := by
      rw [ContinuousLinearMap.comp_assoc, extDerivCLM_comp_extDerivCLM,
        ContinuousLinearMap.comp_zero]
    simp [slice_apply _ hu, hdd]
  · simp [hu]

/-! ### Support -/

/-- *Support of a slice.* For a locally normal current {lean}`T` and a continuous function
{lean}`u`, the slice $`\langle T, u, t\rangle` is supported in
$`\operatorname{spt} T \cap u^{-1}\{t\}`. -/
theorem dsupport_slice_subset {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hu : Continuous u) (t : ℝ) :
    dsupport (slice T u t) ⊆ dsupport T ∩ u ⁻¹' {t} := by
  obtain ⟨hT₁, hT₂⟩ := isLocallyNormal_succ_iff.1 hT
  have hum : Measurable u := hu.measurable
  have hA : MeasurableSet {x : Ω | u x < t} :=
    measurableSet_lt (hum.comp measurable_subtypeVal) measurable_const
  -- Off `spt T`, both Borel restrictions vanish.
  have hv₁ : IsVanishingOn (slice T u t) (dsupport T)ᶜ := fun φ hφ => by
    have h₁ : massRestrict T hA (extDerivCLM φ) = 0 :=
      isVanishingOn_compl_dsupport (massRestrict T hA) _ ((tsupport_extDerivCLM_subset φ).trans
        (hφ.trans (compl_subset_compl.2 (dsupport_massRestrict_subset hA))))
    have h₂ : massRestrict (T ∘L extDerivCLM) hA φ = 0 :=
      isVanishingOn_compl_dsupport (massRestrict (T ∘L extDerivCLM) hA) _
        (hφ.trans (compl_subset_compl.2 ((dsupport_massRestrict_subset hA).trans
          (dsupport_comp_extDerivCLM_subset T))))
    simp [slice_apply _ hum, h₁, h₂]
  -- On `{u < t}`, both restrictions are the unrestricted currents, so their difference vanishes.
  have hv₂ : IsVanishingOn (slice T u t) {x | u x < t} := fun φ hφ => by
    have h₁ : ∀ x : Ω, x ∉ {x : Ω | u x < t} → extDerivCLM φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ (tsupport_extDerivCLM_subset φ h))
    have h₂ : ∀ x : Ω, x ∉ {x : Ω | u x < t} → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ h)
    rw [slice_apply _ hum, massRestrict_apply_eq_apply_of_ae hT₁ hA (ae_of_all _ h₁),
      massRestrict_apply_eq_apply_of_ae hT₂ hA (ae_of_all _ h₂)]
    simp
  -- On `{u > t}`, both restrictions vanish.
  have hv₃ : IsVanishingOn (slice T u t) {x | t < u x} := fun φ hφ => by
    have h₁ : ∀ x : Ω, x ∈ {x : Ω | u x < t} → extDerivCLM φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h =>
        lt_asymm (a := u x) (b := t) hx (hφ (tsupport_extDerivCLM_subset φ h))
    have h₂ : ∀ x : Ω, x ∈ {x : Ω | u x < t} → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => lt_asymm (a := u x) (b := t) hx (hφ h)
    rw [slice_apply _ hum, massRestrict_apply_eq_zero_of_ae hA (ae_of_all _ h₁),
      massRestrict_apply_eq_zero_of_ae hA (ae_of_all _ h₂), sub_zero]
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra h
    exact (notMem_dsupport_iff x).2 ⟨_, hv₁, isClosed_dsupport.isOpen_compl, h⟩ hx
  rcases lt_trichotomy (u x) t with h | h | h
  · exact ((notMem_dsupport_iff x).2 ⟨_, hv₂, isOpen_lt hu continuous_const, h⟩ hx).elim
  · exact h
  · exact ((notMem_dsupport_iff x).2 ⟨_, hv₃, isOpen_lt continuous_const hu, h⟩ hx).elim

/-! ### The slicing inequality for smooth functions

The slice $`\langle T, u, t\rangle` is approximated by $`-T \llcorner df_m` for the smooth
multipliers $`f_m(x) = \psi(c_m (t - u(x)))`, where {forward_lean}`ψ = Real.smoothTransition` and
$`c_m = m + 1`. They increase to the indicator of $`\{u < t\}`, and
$`\|df_m\| = c_m \psi'(c_m (t - u)) \|du\|`, whose integral in $`t` is $`\|du\|`. -/

/-- *Mass of a slice as a limit.* The slice is the weak limit of $`-T \llcorner df_m` for
$`f_m x = \psi((m + 1) (t - u x))`, so its mass is at most the {name}`liminf` of the weighted
integrals $`(k + 1) \int (m + 1) \psi'((m + 1)(t - u)) \|du\|\,d\|T\|`. -/
private theorem mass_slice_le_liminf {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    mass (slice T u t) ≤ liminf (fun m : ℕ => (k + 1 : ℝ≥0∞) *
      ∫⁻ x, ENNReal.ofReal (((m : ℝ) + 1) *
        deriv Real.smoothTransition (((m : ℝ) + 1) * (t - u x))) * ‖fderiv ℝ u x‖ₑ
        ∂massMeasure T) atTop := by
  obtain ⟨hT₁, hT₂⟩ := isLocallyNormal_succ_iff.1 hT
  have hum : Measurable u := hu.continuous.measurable
  have hA : MeasurableSet {x : Ω | u x < t} :=
    measurableSet_lt (hum.comp measurable_subtypeVal) measurable_const
  have hf (m : ℕ) : ContDiff ℝ ∞ fun x => Real.smoothTransition (((m : ℝ) + 1) * (t - u x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hu))
  have hfC (m : ℕ) : ∀ x ∈ Ω, |Real.smoothTransition (((m : ℝ) + 1) * (t - u x))| ≤ 1 :=
    fun x _ => Real.smoothTransition.abs_le_one _
  have hlim (x : Ω) : Tendsto (fun m : ℕ => Real.smoothTransition (((m : ℝ) + 1) * (t - u x)))
      atTop (𝓝 ({y : Ω | u y < t}.indicator 1 x)) := by
    simpa [sub_pos] using Real.smoothTransition.tendsto_indicator (fun y : Ω => t - u y) 0 x
  -- By the Leibniz rule `∂(fT) = f ∂T - T ⌞ df`, the slice is the weak limit of `-T ⌞ dfₘ`.
  refine (mass_le_liminf (fs := fun m =>
      -(T ∘ oneFormWedgeCLM (k := k) (contDiff_infty_iff_fderiv.1 (hf m)).2)) fun φ => ?_).trans
    (liminf_le_liminf (.of_forall fun m => ?_))
  · have h := (tendsto_apply_smulLeftCLM_massRestrict hT₁ hA hf hfC hlim (extDerivCLM φ)).sub
      (tendsto_apply_smulLeftCLM_massRestrict hT₂ hA hf hfC hlim φ)
    rw [← slice_apply _ hum] at h
    refine h.congr fun m => ?_
    have hL := DFunLike.congr_fun (ContinuousLinearMap.comp_smulLeftCLM_comp_extDerivCLM T (hf m)) φ
    simp only [ContinuousLinearMap.comp_apply, sub_apply] at hL
    simp [hL]
  · rw [mass_neg]
    refine (mass_comp_oneFormWedgeCLM_le_lintegral hT₁ _).trans_eq ?_
    simp_rw [(hu.differentiable (by simp) _).enorm_fderiv_smoothTransition_mul_sub
      (c := (m : ℝ) + 1) (by positivity)]

/-- A measurable majorant of $`t \mapsto M(\langle T, u, t\rangle)` whose integral is at most
$`(k + 1) \int \|du\|\,d\|T\|`. -/
private theorem exists_measurable_mass_slice_le {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hu : ContDiff ℝ ∞ u) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ t, mass (slice T u t) ≤ G t) ∧
      ∫⁻ t, G t ≤ (k + 1) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ∂massMeasure T := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- In infinite dimension every test form is zero, so every slice has mass zero.
    exact ⟨0, measurable_const, fun t => by simp [slice_eq_zero_of_not_finiteDimensional _ hE],
      by simp⟩
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have hum : Measurable fun x : Ω => u x := hu.continuous.measurable.comp measurable_subtypeVal
  have hdu : Measurable fun x : Ω => ‖fderiv ℝ u x‖ₑ := (continuous_eNorm.comp
    ((hu.continuous_fderiv (by simp)).comp continuous_subtypeVal)).measurable
  have hg' (m : ℕ) :=
    Real.smoothTransition.measurable_ofReal_mul_deriv_mul_sub_mul hum hdu ((m : ℝ) + 1)
  have hg (m : ℕ) : Measurable fun t => (k + 1 : ℝ≥0∞) *
      ∫⁻ x, ENNReal.ofReal (((m : ℝ) + 1) *
        deriv Real.smoothTransition (((m : ℝ) + 1) * (t - u x))) * ‖fderiv ℝ u x‖ₑ
        ∂massMeasure T :=
    (hg' m).lintegral_prod_right'.const_mul _
  refine ⟨_, .liminf hg, mass_slice_le_liminf hT hu, (lintegral_liminf_le hg).trans_eq ?_⟩
  simp_rw [lintegral_const_mul _ (hg' _).lintegral_prod_right',
    Real.smoothTransition.lintegral_lintegral_ofReal_mul_deriv_mul_sub_mul _ hum hdu
      (Nat.cast_add_one_pos _)]
  exact liminf_const _

/-- *The slicing inequality.* For a locally normal $`(k + 1)`-current {lean}`T` and a smooth
$`u : E \to \mathbb{R}`, $`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) \int \|du\|\,d\|T\|`. -/
theorem lintegral_mass_slice_le {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hu : ContDiff ℝ ∞ u) :
    ∫⁻ t, mass (slice T u t) ≤ (k + 1) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ∂massMeasure T := by
  obtain ⟨G, -, hG, hGint⟩ := exists_measurable_mass_slice_le hT hu
  exact (lintegral_mono hG).trans hGint

/-- *The slicing inequality with a Lipschitz bound.* If $`\|du\| \le L` on {lean}`Ω`, then
$`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, M(T)`. -/
theorem lintegral_mass_slice_le_mul_mass {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hu : ContDiff ℝ ∞ u) {L : ℝ≥0∞}
    (hdu : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ₑ ≤ L) :
    ∫⁻ t, mass (slice T u t) ≤ (k + 1) * L * mass T := by
  rw [mul_assoc]
  exact (lintegral_mass_slice_le hT hu).trans
    (by gcongr
        exact lintegral_massMeasure_le_mul_mass hT.hasLocallyFiniteMass fun x => hdu x x.property)

/-- If $`\int \|du\|\,d\|T\|` is finite, then almost every slice $`\langle T, u, t\rangle` has
finite mass.
-/
theorem ae_mass_slice_lt_top {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hu : ContDiff ℝ ∞ u)
    (hfin : ∫⁻ x, ‖fderiv ℝ u x‖ₑ ∂massMeasure T ≠ ⊤) :
    ∀ᵐ t, mass (slice T u t) < ⊤ := by
  obtain ⟨G, hGm, hG, hGint⟩ := exists_measurable_mass_slice_le hT hu
  filter_upwards [ae_lt_top hGm (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) hfin) hGint)] with t ht
  exact (hG t).trans_lt ht

/-- If almost every slice by {lean}`u` of every normal current has finite mass, then almost every
slice of a normal current {lean}`T` is normal: the boundary of a slice of {lean}`T` is minus a slice
of $`\partial T`. -/
private theorem ae_isNormal_slice_of_ae_mass_lt_top {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsNormal T)
    (h : ∀ {j : ℕ} (S : 𝓓(Ω, E [⋀^Fin (j + 1)]→L[ℝ] F) →L[ℝ] ℝ), IsNormal S →
      ∀ᵐ t, mass (slice S u t) < ⊤) :
    ∀ᵐ t, IsNormal (slice T u t) := by
  cases k with
  | zero =>
    filter_upwards [h T hT] with t ht
    exact isNormal_finZero_iff.2 ht.ne
  | succ j =>
    filter_upwards [h T hT, h _ hT.comp_extDerivCLM] with t ht ht'
    refine isNormal_succ_iff.2 ⟨ht.ne, ?_⟩
    simpa [slice_comp_extDerivCLM, mass_neg] using ht'.ne

/-- *Slices of normal currents are normal.* If {lean}`T` is a normal $`(k + 1)`-current and
{lean}`u` is smooth with $`\|du\| \le L < \top` on {lean}`Ω`, then almost every slice
$`\langle T, u, t\rangle` is a normal current. -/
theorem ae_isNormal_slice {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hu : ContDiff ℝ ∞ u) {L : ℝ≥0∞} (hL : L ≠ ⊤) (hdu : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ₑ ≤ L) :
    ∀ᵐ t, IsNormal (slice T u t) := by
  refine ae_isNormal_slice_of_ae_mass_lt_top hT fun S hS => ae_mass_slice_lt_top hS.isLocallyNormal
    hu (ne_top_of_le_ne_top (ENNReal.mul_ne_top hL hS.mass_ne_top)
      (lintegral_massMeasure_le_mul_mass hS.isLocallyNormal.hasLocallyFiniteMass fun x => hdu x
          x.property))

/-! ### Convergence of slices

The slice $`\langle T, u, t\rangle` depends on $`u` only through the sublevel set
$`\{x \in \Omega \mid u(x) < t\}`. If $`v_i \to u` pointwise on $`\Omega`, these sublevel sets
converge to that of $`u` off the level set $`u^{-1}\{t\}`, so the slices converge at every level
$`t` charged neither by $`\|T\|` nor by $`\|\partial T\|`. Since these measures are σ-finite,
Mathlib's {name}`MeasureTheory.Measure.countable_meas_level_set_pos` shows that this excludes only
countably many levels. -/

/-- A slice depends on the slicing function only through its sublevel set in {lean}`Ω`. -/
theorem slice_congr (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) {v : E → ℝ}
    (hu : Measurable u) (hv : Measurable v) (h : {x : Ω | u x < t} = {x : Ω | v x < t}) :
    slice T u t = slice T v t := by
  ext φ
  have key {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A = B) :
      massRestrict T hA = massRestrict T hB ∧
        massRestrict (T ∘L extDerivCLM) hA = massRestrict (T ∘L extDerivCLM) hB := by
    subst hAB
    exact ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := key _ _ h
  rw [slice_apply _ hu, slice_apply _ hv, h₁, h₂]

/-- *Convergence of slices.* If measurable functions $`v_i` converge pointwise on {lean}`Ω` to a
measurable {lean}`u`, and neither $`\|T\|` nor $`\|\partial T\|` charges the level set
$`u^{-1}\{t\}`, then $`\langle T, v_i, t\rangle \to \langle T, u, t\rangle` on every test form. -/
theorem tendsto_slice_apply {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) {v : ι → E → ℝ} (hv : ∀ i, Measurable (v i))
    (hu : Measurable u) (hlim : ∀ x ∈ Ω, Tendsto (fun i => v i x) l (𝓝 (u x)))
    (hT : massMeasure T {x | u x = t} = 0)
    (hdT : massMeasure (T ∘L extDerivCLM) {x | u x = t} = 0) (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    Tendsto (fun i => slice T (v i) t φ) l (𝓝 (slice T u t φ)) := by
  -- Off the level set, membership in the sublevel sets of `vᵢ` eventually matches that of `u`.
  have hev (x : Ω) (hx : x ∉ {x : Ω | u x = t}) : ∀ᶠ i in l, (v i x < t ↔ u x < t) := by
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [(hlim x x.property).eventually_lt_const h] with i hi
      simp [hi, h]
    · filter_upwards [(hlim x x.property).eventually_const_lt h] with i hi
      simp [hi.not_gt, h.not_gt]
  simp_rw [slice_apply _ (hv _), slice_apply _ hu]
  exact (tendsto_massRestrict_apply _ _ (measure_eq_zero_iff_ae_notMem.1 hT |>.mono hev) _).sub
    (tendsto_massRestrict_apply _ _ (measure_eq_zero_iff_ae_notMem.1 hdT |>.mono hev) _)

/-- If smooth functions $`v_j` converge pointwise on {lean}`Ω` to a measurable {lean}`u`, and
$`\int \|dv_j\|\,d\|T\| \le C` for all $`j`, then $`t \mapsto M(\langle T, u, t\rangle)` has, off a
null set, a measurable majorant of integral at most $`(k + 1) C`: the {name}`liminf` of the
majorants from the smooth slicing inequality, by convergence of slices, lower semicontinuity of mass
and Fatou's lemma.
-/
private theorem exists_measurable_ae_mass_slice_le_of_tendsto
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {v : ℕ → E → ℝ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hu : Measurable u)
    (hlim : ∀ x ∈ Ω, Tendsto (fun j => v j x) atTop (𝓝 (u x))) {C : ℝ≥0∞}
    (hC : ∀ j, ∫⁻ x, ‖fderiv ℝ (v j) x‖ₑ ∂massMeasure T ≤ C) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ᵐ t, mass (slice T u t) ≤ G t) ∧
      ∫⁻ t, G t ≤ (k + 1) * C := by
  choose G hGm hG hGint using fun j => exists_measurable_mass_slice_le hT (hv j)
  have hum : Measurable fun x : Ω => u x := hu.comp measurable_subtypeVal
  have hcount := (Measure.countable_meas_level_set_pos (μ := massMeasure T) hum).union
    (Measure.countable_meas_level_set_pos (μ := massMeasure (T ∘L extDerivCLM)) hum)
  refine ⟨fun t => liminf (fun j => G j t) atTop, .liminf hGm, ?_, ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)] with t ht
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, nonpos_iff_eq_zero] at ht
    exact (mass_le_liminf (tendsto_slice_apply T (fun j => (hv j).continuous.measurable) hu hlim
      ht.1 ht.2)).trans (liminf_le_liminf (.of_forall fun j => hG j t))
  · refine (lintegral_liminf_le hGm).trans (liminf_le_of_frequently_le' (.of_forall fun j => ?_))
    exact (hGint j).trans (by gcongr; exact hC j)

/-! ### The slicing inequality for Lipschitz functions

A Lipschitz function $`u` is the pointwise limit of smooth functions $`v_j` with
$`\|dv_j\| \le \operatorname{Lip}(u)`, so the slicing inequality passes to $`u` through the
convergence of slices. To localize it to a strip $`\{a < u < b\}`, $`u` is first truncated to
$`\max(a', \min(u, b'))` for $`a < a' < b' < b`: mollifying the truncation on a scale finer than
$`a' - a` and $`b - b'` gives smooth functions whose differential vanishes off the strip. -/

/-- The Lipschitz slicing inequality with a measurable majorant, for a Lipschitz function on all
of {lean}`E`. -/
private theorem exists_measurable_ae_mass_slice_le_of_lipschitzWith [FiniteDimensional ℝ E]
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {L : ℝ≥0}
    (hu : LipschitzWith L u) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ᵐ t, mass (slice T u t) ≤ G t) ∧
      ∫⁻ t, G t ≤ (k + 1) * (L * mass T) := by
  obtain ⟨v, hv, -, hvL, -, hlim⟩ := hu.exists_seq_contDiff_lipschitzWith_tendsto
  refine exists_measurable_ae_mass_slice_le_of_tendsto hT hv hu.continuous.measurable
    (fun x _ => hlim x) fun j => lintegral_massMeasure_le_mul_mass hT.hasLocallyFiniteMass
      fun _ => (hvL j).eNorm_fderiv_le ℝ

/-- The Lipschitz slicing inequality on a strip, with a measurable majorant, for the truncation
$`\max(a, \min(u, b))` of a Lipschitz function on all of {lean}`E`. -/
private theorem exists_measurable_ae_mass_slice_truncation_le [FiniteDimensional ℝ E]
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {L : ℝ≥0}
    (hu : LipschitzWith L u) {a b : ℝ} (hab : a < b) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ᵐ t, mass (slice T (fun x => max a (min (u x) b)) t) ≤ G t) ∧
      ∫⁻ t, G t ≤ (k + 1) * (L * massMeasure T {x | u x ∈ Ioo a b}) := by
  have hε (j : ℕ) : 0 < (b - a) * (1 / ((j : ℝ) + 1)) := by
    have := sub_pos.2 hab
    positivity
  choose v hv hvL hvd hv0 using fun j : ℕ =>
    hu.exists_contDiff_lipschitzWith_dist_max_min_lt_fderiv_eq_zero a b (hε j)
  refine exists_measurable_ae_mass_slice_le_of_tendsto hT hv
    (continuous_const.max (hu.continuous.min continuous_const)).measurable (fun x _ => ?_)
    fun j => ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => (hvd j x).le) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b - a)
  · refine (lintegral_mono fun x => ?_).trans (lintegral_indicator_const_le _ _)
    by_cases hx : (x : Ω) ∈ {x : Ω | u x ∈ Ioo a b}
    · rw [indicator_of_mem hx]
      exact (hvL j).eNorm_fderiv_le ℝ
    · rw [indicator_of_notMem hx, hv0 j x hx, ← ofReal_norm]
      simp

/-- A function that is Lipschitz on {lean}`Ω` agrees on {lean}`Ω` with a Lipschitz function $`w` on
{lean}`E`, by McShane extension. Its slices are those of $`w` if it is measurable, and zero
otherwise. -/
private theorem exists_lipschitzWith_eqOn_slice {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    {L : ℝ≥0} (hu : LipschitzOnWith L u Ω) :
    ∃ w : E → ℝ, LipschitzWith L w ∧ EqOn u w Ω ∧ ∀ t,
      slice T u t = 0 ∨ slice T u t = slice T w t := by
  obtain ⟨w, hw, huw⟩ := hu.extend_real
  refine ⟨w, hw, huw, fun t => ?_⟩
  by_cases hum : Measurable u
  · exact .inr (slice_congr T hum hw.continuous.measurable (by ext x; simp [huw x.property]))
  · exact .inl (slice_of_not_measurable T hum)

/-- The Lipschitz slicing inequality with a measurable majorant. -/
private theorem exists_measurable_ae_mass_slice_le_of_lipschitzOnWith
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {L : ℝ≥0}
    (hu : LipschitzOnWith L u Ω) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ᵐ t, mass (slice T u t) ≤ G t) ∧
      ∫⁻ t, G t ≤ (k + 1) * L * mass T := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨0, measurable_const, .of_forall fun t => by
      simp [slice_eq_zero_of_not_finiteDimensional _ hE], by simp⟩
  obtain ⟨w, hw, -, hslice⟩ := exists_lipschitzWith_eqOn_slice (T := T) hu
  obtain ⟨G, hGm, hG, hGint⟩ := exists_measurable_ae_mass_slice_le_of_lipschitzWith hT hw
  refine ⟨G, hGm, hG.mono fun t ht => ?_, hGint.trans_eq (mul_assoc _ _ _).symm⟩
  rcases hslice t with h | h <;> simp [h, ht]

/-- *The slicing inequality for Lipschitz functions.* For a locally normal $`(k + 1)`-current
{lean}`T` and a function {lean}`u` that is {lean}`L`-Lipschitz on {lean}`Ω`,
$`\int M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, M(T)`. -/
theorem lintegral_mass_slice_le_mul_mass_of_lipschitzOnWith
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {L : ℝ≥0}
    (hu : LipschitzOnWith L u Ω) :
    ∫⁻ t, mass (slice T u t) ≤ (k + 1) * L * mass T := by
  obtain ⟨G, -, hG, hGint⟩ := exists_measurable_ae_mass_slice_le_of_lipschitzOnWith hT hu
  exact (lintegral_mono_ae hG).trans hGint

/-- *The slicing inequality on a strip.* For a locally normal $`(k + 1)`-current {lean}`T` and a
function {lean}`u` that is {lean}`L`-Lipschitz on {lean}`Ω`, the slices at levels in $`(a, b)`
satisfy $`\int_a^b M(\langle T, u, t\rangle)\,dt \le (k + 1) L\, \|T\|\{a < u < b\}`. -/
theorem setLIntegral_mass_slice_le_of_lipschitzOnWith
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsLocallyNormal T) {L : ℝ≥0}
    (hu : LipschitzOnWith L u Ω) (a b : ℝ) :
    ∫⁻ t in Ioo a b, mass (slice T u t) ≤ (k + 1) * L * massMeasure T {x | u x ∈ Ioo a b} := by
  by_cases hab : a < b
  swap
  · simp [Ioo_eq_empty hab]
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [slice_eq_zero_of_not_finiteDimensional _ hE]
  obtain ⟨w, hw, huw, hslice⟩ := exists_lipschitzWith_eqOn_slice (T := T) hu
  obtain ⟨G, hGm, hG, hGint⟩ := exists_measurable_ae_mass_slice_truncation_le hT hw hab
  have hset : {x : Ω | w x ∈ Ioo a b} = {x : Ω | u x ∈ Ioo a b} := by
    ext x
    simp [huw x.property]
  rw [hset, ← mul_assoc] at hGint
  refine (setLIntegral_mono_ae hGm.aemeasurable (hG.mono fun t ht hts => ?_)).trans
    ((setLIntegral_le_lintegral _ _).trans hGint)
  -- At levels in `(a, b)`, slicing by `w` or by its truncation to `[a, b]` is the same.
  have htrunc : slice T w t = slice T (fun x => max a (min (w x) b)) t := by
    refine slice_congr T hw.continuous.measurable
      (continuous_const.max (hw.continuous.min continuous_const)).measurable (ext fun x => ?_)
    simp only [mem_ofPred_eq, max_lt_iff, min_lt_iff, hts.1, true_and]
    exact ⟨Or.inl, fun h => h.resolve_right hts.2.not_gt⟩
  rcases hslice t with h | h <;> simp [h, htrunc, ht]

/-- If {lean}`T` is a locally normal $`(k + 1)`-current of finite mass and {lean}`u` is Lipschitz on
{lean}`Ω`, then almost every slice $`\langle T, u, t\rangle` has finite mass. -/
theorem ae_mass_slice_lt_top_of_lipschitzOnWith {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsLocallyNormal T) (hfin : mass T ≠ ⊤) {L : ℝ≥0} (hu : LipschitzOnWith L u Ω) :
    ∀ᵐ t, mass (slice T u t) < ⊤ := by
  obtain ⟨G, hGm, hG, hGint⟩ := exists_measurable_ae_mass_slice_le_of_lipschitzOnWith hT hu
  filter_upwards [hG, ae_lt_top hGm (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hfin) hGint)] with t ht ht'
  exact ht.trans_lt ht'

/-- *Lipschitz slices of normal currents are normal.* If {lean}`T` is a normal $`(k + 1)`-current
and {lean}`u` is Lipschitz on {lean}`Ω`, then almost every slice $`\langle T, u, t\rangle` is a
normal current. -/
theorem ae_isNormal_slice_of_lipschitzOnWith {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsNormal T) {L : ℝ≥0} (hu : LipschitzOnWith L u Ω) :
    ∀ᵐ t, IsNormal (slice T u t) := by
  exact ae_isNormal_slice_of_ae_mass_lt_top hT fun S hS =>
    ae_mass_slice_lt_top_of_lipschitzOnWith hS.isLocallyNormal hS.mass_ne_top hu

end Distribution
