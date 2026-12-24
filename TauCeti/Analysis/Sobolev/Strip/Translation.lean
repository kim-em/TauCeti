/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.W1p
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.MeasureTheory.Function.Lp.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiating the translation action on $`W^{1,p}` of the strip

Translation in the $`s` direction, $`\xi \mapsto \xi (\cdot + a, \cdot)`, acts on the Sobolev spaces
$`W^{1,p}` of the strip $`\mathbb{R} \times [0, 1]` and of the cylinder by linear isometries
({name}`TauCeti.StripSobolev.translate`). This file differentiates the orbit maps of this action.
Reparametrization loses a derivative: the orbit map $`a \mapsto \xi (\cdot + a, \cdot)` of a
$`W^{1,p}` section is differentiable as a map into $`L^p`, with derivative the $`s`-derivative
$`\xi_s (\cdot + a, \cdot)`, which is in general only an $`L^p` section, not a $`W^{1,p}` one.

The results are stated for the closure {name}`TauCeti.StripSobolev.jetClosure` $`(p, S)` of the
$`L^p` jets $`(\xi, \xi_s, \xi_t)` of a space $`S` of sections which are $`C^1` and vanish for
$`|s|` large, as are the test sections of the strip with boundary conditions and those of the
cylinder. For an $`L^p` jet $`x` write $`x_1` for its value and $`x_{2,1}` for its $`s`-derivative,
the components picked out by {name}`ContinuousLinearMap.compLpL`.

* *The translation estimate* ({forward}`TauCeti.StripSobolev.norm_fst_translateLp_sub_le`): for
  every $`x` in $`\operatorname{jetClosure}(p, S)` and every $`1 \le p \le \infty`,
  $`\|x_1(\cdot + a, \cdot) - x_1\|_p \le |a| \, \|x_{2,1}\|_p`.
* *The derivative of the orbit map* ({forward}`TauCeti.StripSobolev.hasDerivAt_fst_translateLp`):
  for every $`1 \le p \le \infty`, when $`S` is translation invariant, the map
  $`b \mapsto x_1(\cdot + b, \cdot)` into $`L^p` has derivative $`x_{2,1}(\cdot + a, \cdot)` at
  every $`a`.
* *The orbit map is $`C^1`* ({forward}`TauCeti.StripSobolev.contDiff_fst_translateLp`) when
  $`p < \infty`, since translation is then strongly continuous
  ({name}`TauCeti.StripSobolev.continuous_translateLp`).

The results specialize to the Sobolev spaces $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` of the strip
with boundary values in subspaces $`F_0`, $`F_1`
({forward}`TauCeti.StripSobolev.hasDerivAt_valueL_translate`,
{forward}`TauCeti.StripSobolev.contDiff_valueL_translate`), and in
{module -checked}`TauCeti.Analysis.Sobolev.Cylinder.Translation` to the cylinder. For $`p = \infty`
these spaces are only the closures of the test sections, not $`W^{1,\infty}`.

The $`s`-derivative of a section $`u` of the strip is the derivative of the $`\mathbb{R}`-action at
$`u`; along a solution of a translation-invariant equation, such as a Floer strip, it is the tangent
vector to the orbit of reparametrizations.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.3, on the translation estimate.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Difference quotients of $`C^1` sections vanishing for $`|s|` large -/

section DifferenceQuotient

/-- *Difference quotients in the $`s` direction converge in $`L^p` of the strip* for a $`C^1`
section vanishing for $`|s|` large, for every exponent {lean}`p`. -/
private theorem tendsto_eLpNorm_slope_sub_fderiv {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) (p : ℝ≥0∞) :
    Tendsto (fun h : ℝ ↦ eLpNorm (fun z ↦ h⁻¹ • (ξ (z + (h, 0)) - ξ z) - fderiv ℝ ξ z (1, 0)) p
      stripMeasure) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨u, hu, hsupp, hloc⟩ := exists_contDiff_hasCompactSupport_eventuallyEq (n := 1) hξ hR
  -- On the strip the difference quotients of `u` and `ξ` agree, since translation in `s` stays in
  -- the strip.
  have heq : ∀ h : ℝ, (fun z ↦ h⁻¹ • (u (z + h • ((1 : ℝ), (0 : ℝ))) - u z) -
      fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure]
      fun z ↦ h⁻¹ • (ξ (z + (h, 0)) - ξ z) - fderiv ℝ ξ z (1, 0) := fun h ↦ by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    have hsm : h • ((1 : ℝ), (0 : ℝ)) = (h, 0) := by simp
    rw [hsm, (hloc z hz).fderiv_eq, (hloc z hz).eq_of_nhds,
      (hloc (z + (h, 0)) (by simpa using hz)).eq_of_nhds]
  exact (hsupp.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv (mu := stripMeasure) hu (1, 0)
    (p := p)).congr fun h ↦ eLpNorm_congr_ae (heq h)

end DifferenceQuotient

/-! ### Translation on the closure of the $`L^p` jets -/

section JetClosure

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S]

/-- The value `(ξ, ξ_s, ξ_t) ↦ ξ` of `Lᵖ` jets of the strip. -/
local notation "valLp" =>
  ContinuousLinearMap.compLpL (p := p) (μ := stripMeasure) (ContinuousLinearMap.fst ℝ V (V × V))

/-- The `s`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_s` of `Lᵖ` jets of the strip. -/
local notation "sDerLp" =>
  ContinuousLinearMap.compLpL (p := p) (μ := stripMeasure)
    (ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ V V) (ContinuousLinearMap.snd ℝ V (V × V)))

/-- The value of the translate of the $`L^p` jet of an element of {lean}`S` is represented by the
translate of the element. -/
private theorem fst_translateLp_jetLp_ae_eq (ξ : S) (a : ℝ) :
    valLp (translateLp a (jetLp p S ξ)) =ᵐ[stripMeasure] fun z ↦ (ξ : ℝ × ℝ → V) (z + (a, 0)) := by
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL (p := p)
      (translateLp a (jetLp p S ξ)), coeFn_translateLp a (jetLp p S ξ),
    (measurePreserving_add_strip a).quasiMeasurePreserving.ae_eq_comp (coeFn_jetLp p ξ)]
    with z h₁ h₂ h₃
  rw [h₁, h₂]
  simp only [Function.comp_apply] at h₃
  simp [h₃, jet_apply]

/-- The value of the $`L^p` jet of an element of {lean}`S` is represented by the element. -/
private theorem fst_jetLp_ae_eq (ξ : S) :
    valLp (jetLp p S ξ) =ᵐ[stripMeasure] (ξ : ℝ × ℝ → V) := by
  have h := fst_translateLp_jetLp_ae_eq (p := p) ξ 0
  simp only [translateLp_zero, Prod.mk_zero_zero, add_zero] at h
  exact h

/-- The change of the value of the $`L^p` jet of an element of {lean}`S` under translation is
represented by the change of the element. -/
private theorem fst_translateLp_sub_jetLp_ae_eq (ξ : S) (a : ℝ) :
    ⇑(valLp (translateLp a (jetLp p S ξ)) - valLp (jetLp p S ξ)) =ᵐ[stripMeasure]
      fun z ↦ (ξ : ℝ × ℝ → V) (z + (a, 0)) - (ξ : ℝ × ℝ → V) z := by
  filter_upwards [Lp.coeFn_sub (valLp (translateLp a (jetLp p S ξ))) (valLp (jetLp p S ξ)),
    fst_translateLp_jetLp_ae_eq (p := p) ξ a, fst_jetLp_ae_eq (p := p) ξ] with z h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]

/-- The $`s`-derivative of the $`L^p` jet of an element of {lean}`S` is represented by its classical
$`s`-derivative. -/
private theorem sDeriv_jetLp_ae_eq (ξ : S) :
    sDerLp (jetLp p S ξ) =ᵐ[stripMeasure] fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0) := by
  filter_upwards [((ContinuousLinearMap.fst ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL (p := p) (jetLp p S ξ),
    coeFn_jetLp p ξ] with z h₁ h₂
  rw [h₁, h₂]
  simp [jet_apply]

/-- *The translation estimate on $`W^{1,p}` of the strip.* If the elements of {lean}`S` are $`C^1`,
then for every {lean}`x` in {lean}`jetClosure p S` and every translation {lean}`a` in the $`s`
direction, the value {lean}`x.1` of {lean}`x` moves in $`L^p` by at most $`|a|` times the $`L^p`
norm of its $`s`-derivative $`x_{2,1}`:

$`\|x_1(\cdot + a, \cdot) - x_1\|_p \le |a| \, \|x_{2,1}\|_p`. -/
theorem norm_fst_translateLp_sub_le (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) (a : ℝ) :
    ‖valLp (translateLp a x) - valLp x‖ ≤ |a| * ‖sDerLp x‖ := by
  -- The inequality is closed in `x`, so it suffices to prove it on the jets of `S`.
  refine jetClosure_subset_of_isClosed
    (s := {y | ‖valLp (translateLp a y) - valLp y‖ ≤ |a| * ‖sDerLp y‖})
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ hx
  rintro _ ⟨ξ, rfl⟩
  rw [mem_ofPred_eq]
  -- The segment from `z` to `z + (a, 0)` stays in the strip, where only `ξ_s` enters.
  -- `stripMeasure` is the restriction of `volume.prod volume`, which is translation invariant.
  have hseg : eLpNorm (fun z ↦ (ξ : ℝ × ℝ → V) (z + (a, 0)) - (ξ : ℝ × ℝ → V) z) p stripMeasure ≤
      eLpNorm (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (a, 0)) p stripMeasure :=
    (hS ξ ξ.property).eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply
      (mu := (volume : Measure ℝ).prod volume) (Fact.out : 1 ≤ p) ((a, 0) : ℝ × ℝ)
      (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
      (K := univ ×ˢ Icc 0 1) fun z hz t _ ↦ by simpa using hz
  have hfd : (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (a, 0)) =ᵐ[stripMeasure]
      a • ⇑(sDerLp (jetLp p S ξ)) := by
    filter_upwards [sDeriv_jetLp_ae_eq (p := p) ξ] with z hz
    have hsm : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [Pi.smul_apply, hz, hsm, map_smul]
  rw [eLpNorm_congr_ae hfd, eLpNorm_const_smul] at hseg
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (fst_translateLp_sub_jetLp_ae_eq ξ a),
    ← Real.norm_eq_abs, ← toReal_eNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top _)) hseg

/-- The error of the difference quotient of the translation orbit of {lean}`x` at $`0`. -/
private def slopeError (h : ℝ) (x : Lp (V × V × V) p stripMeasure) : Lp V p stripMeasure :=
  h⁻¹ • (valLp (translateLp h x) - valLp x) - sDerLp x

private theorem slopeError_sub (h : ℝ) (x y : Lp (V × V × V) p stripMeasure) :
    slopeError h (x - y) = slopeError h x - slopeError h y := by
  simp only [slopeError, map_sub]
  module

/-- On {lean}`jetClosure p S` the difference quotients are bounded by twice the $`s`-derivative. -/
private theorem norm_slopeError_le (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ) {h : ℝ} (hh : h ≠ 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    ‖slopeError h x‖ ≤ 2 * ‖sDerLp x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_inv, Real.norm_eq_abs, two_mul]
  gcongr
  calc |h|⁻¹ * ‖valLp (translateLp h x) - valLp x‖
      ≤ |h|⁻¹ * (|h| * ‖sDerLp x‖) := by
        gcongr
        exact norm_fst_translateLp_sub_le hS hx h
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hh), one_mul]

/-- The error of the difference quotient on the $`L^p` jet of an element of {lean}`S` is represented
by the error of the classical difference quotient. -/
private theorem coeFn_slopeError_jetLp (h : ℝ) (ξ : S) :
    slopeError h (jetLp p S ξ) =ᵐ[stripMeasure] fun z ↦
      h⁻¹ • ((ξ : ℝ × ℝ → V) (z + (h, 0)) - (ξ : ℝ × ℝ → V) z) -
        fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0) := by
  filter_upwards [Lp.coeFn_sub (h⁻¹ • (valLp (translateLp h (jetLp p S ξ)) -
      valLp (jetLp p S ξ))) (sDerLp (jetLp p S ξ)),
    Lp.coeFn_smul h⁻¹ (valLp (translateLp h (jetLp p S ξ)) - valLp (jetLp p S ξ)),
    fst_translateLp_sub_jetLp_ae_eq (p := p) ξ h, sDeriv_jetLp_ae_eq (p := p) ξ]
    with z h₁ h₂ h₃ h₄
  rw [slopeError, h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄]

/-- On the jets of the elements of {lean}`S` the difference quotients converge. -/
private theorem tendsto_norm_slopeError_jetLp
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0) (ξ : S) :
    Tendsto (fun h : ℝ ↦ ‖slopeError h (jetLp p S ξ)‖) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hξ, R, hR⟩ := hS ξ ξ.property
  have h₀ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_slope_sub_fderiv hξ hR p)
  rw [ENNReal.toReal_zero] at h₀
  exact h₀.congr fun h ↦ by
    rw [Function.comp_apply, Lp.norm_def, eLpNorm_congr_ae (coeFn_slopeError_jetLp h ξ)]

/-- The derivative of the translation orbit at $`0`. -/
private theorem hasDerivAt_fst_translateLp_zero
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    HasDerivAt (fun b : ℝ ↦ valLp (translateLp b x)) (sDerLp x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  simp only [zero_add, translateLp_zero]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Approximate `x` by the jet of an element of `S` whose `s`-derivative is `ε / 4`-close.
  obtain ⟨_, hy, ξ, rfl⟩ : ∃ y ∈ {y | ‖sDerLp (x - y)‖ < ε / 4}, y ∈ range (jetLp p S) := by
    have hcl : x ∈ closure (range (jetLp p S)) := by
      rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, ← jetClosure_def]
      exact hx
    exact mem_closure_iff.1 hcl _ (isOpen_lt (by fun_prop) continuous_const)
      (by simpa using div_pos hε four_pos)
  have hxξ : x - jetLp p S ξ ∈ jetClosure p S :=
    (jetClosure p S).sub_mem hx (jetLp_mem_jetClosure (p := p) ξ)
  filter_upwards [(tendsto_norm_slopeError_jetLp (p := p) hS ξ).eventually
    (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin] with h hh hne
  rw [dist_zero_right]
  calc ‖slopeError h x‖
      = ‖slopeError h (x - jetLp p S ξ) + slopeError h (jetLp p S ξ)‖ := by
        rw [slopeError_sub, sub_add_cancel]
    _ ≤ 2 * ‖sDerLp (x - jetLp p S ξ)‖ + ‖slopeError h (jetLp p S ξ)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_slopeError_le (fun ξ hξ ↦ (hS ξ hξ).1)
          hne hxξ) _)
    _ < 2 * (ε / 4) + ε / 2 := by gcongr; exact hy
    _ = ε := by ring

/-- *The derivative of the translation orbit.* Let the elements of {lean}`S` be $`C^1` and vanish
for $`|s|` large, and let {lean}`S` be invariant under translation in $`s`. Then for every {lean}`x`
in {lean}`jetClosure p S` and every $`1 \le p \le \infty`, the orbit map
$`b \mapsto x_1(\cdot + b, \cdot)` of the value of {lean}`x`, a map into $`L^p` of the strip, has
derivative the translate $`x_{2,1}(\cdot + a, \cdot)` of the $`s`-derivative of {lean}`x` at every
{lean}`a`. -/
theorem hasDerivAt_fst_translateLp [IsTranslationInvariant S]
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ valLp (translateLp b x)) (sDerLp (translateLp a x)) a := by
  have h₀ := hasDerivAt_fst_translateLp_zero hS (translateLp_mem_jetClosure a hx)
  rw [← sub_self a] at h₀
  have h := h₀.comp_sub_const a a
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
  simp

/-- *The translation orbit is $`C^1`.* Under the hypotheses of
{name}`TauCeti.StripSobolev.hasDerivAt_fst_translateLp`, for $`p < \infty` the orbit map
$`b \mapsto x_1(\cdot + b, \cdot)` into $`L^p` of the strip is continuously differentiable: its
derivative $`b \mapsto x_{2,1}(\cdot + b, \cdot)` is continuous since translation is strongly
continuous. -/
theorem contDiff_fst_translateLp [IsTranslationInvariant S] (hp : p ≠ ∞)
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    ContDiff ℝ 1 fun b : ℝ ↦ valLp (translateLp b x) := by
  refine contDiff_one_iff_deriv.2 ⟨fun a ↦ (hasDerivAt_fst_translateLp hS hx a).differentiableAt,
    ?_⟩
  rw [funext fun a ↦ (hasDerivAt_fst_translateLp hS hx a).deriv]
  exact (ContinuousLinearMap.continuous _).comp (continuous_translateLp hp x)

end JetClosure

/-! ### The Sobolev spaces $`W^{1,p}` of the strip with boundary conditions -/

section W1p

variable {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The test sections of the strip are $`C^1` and vanish for $`|s|` large. -/
private theorem contDiff_and_exists_of_mem_testSection {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection F₀ F₁) :
    ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  ⟨contDiff_one_of_mem_testSection hξ, (mem_testSection_iff.1 hξ).2.2.2⟩

/-- *The derivative of the translation orbit in $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)`.* For
every $`1 \le p \le \infty`, the value $`b \mapsto \xi (\cdot + b, \cdot)` of the translates of an
element $`\xi` of {lean}`TauCeti.StripSobolev.W1p F₀ F₁ p` has derivative
$`\xi_s (\cdot + a, \cdot)` in $`L^p(\mathbb{R} \times [0, 1], V)` at every {lean}`a`. For
$`p < \infty` this is the Sobolev space of the strip with boundary values in {lean}`F₀`, {lean}`F₁`;
for $`p = \infty` it is only the closure of the test sections, not $`W^{1,\infty}`. -/
theorem hasDerivAt_valueL_translate (x : W1p F₀ F₁ p) (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ valueL F₀ F₁ p (translate p (testSection F₀ F₁) b x))
      (derivSL F₀ F₁ p (translate p (testSection F₀ F₁) a x)) a := by
  simp only [valueL_eq_compLpL, derivSL_eq_compLpL, coe_translate]
  exact hasDerivAt_fst_translateLp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property a

/-- *The translation orbit in $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` is $`C^1` into $`L^p`* for
$`p < \infty`. -/
theorem contDiff_valueL_translate (hp : p ≠ ∞) (x : W1p F₀ F₁ p) :
    ContDiff ℝ 1 fun b : ℝ ↦ valueL F₀ F₁ p (translate p (testSection F₀ F₁) b x) := by
  simp only [valueL_eq_compLpL, coe_translate]
  exact contDiff_fst_translateLp hp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property

end W1p

end TauCeti.StripSobolev
