/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Stability
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Potential energy and its displacement convexity

The _potential energy_ of a measure $`\mu` in a potential $`V : X \to \mathbb{R}` is
$`\int V \, d\mu`. It is one of the three basic energies on the Wasserstein space (with the
interaction and internal energies), and the drift term of the Fokker–Planck equation as a
Wasserstein gradient flow.

Since $`V` need not be integrable, the energy takes values in {name}`EReal`, with the convention
{forward}`TauCeti.potentialEnergy`: it is $`\top` when the positive part of $`V` has infinite
integral, and otherwise the integral of the positive part minus that of the negative part, which may
be $`\bot`. It agrees with the Bochner integral for integrable $`V`
({forward}`TauCeti.potentialEnergy_of_integrable`), and a lower bound by an integrable function
rules out the value $`\bot` ({forward}`TauCeti.potentialEnergy_ne_bot_of_le`). For a lower
semicontinuous potential bounded below, the potential energy is a lower semicontinuous function of a
probability measure for narrow convergence ({forward}`TauCeti.lowerSemicontinuous_potentialEnergy`),
the property consumed by the direct method for the Jordan–Kinderlehrer–Otto step.

On a real normed space $`E`, convexity of $`V` passes to the potential energy along every
interpolation of measures by a plan. If $`V` is $`m`-strongly convex in Mathlib's sense
({name}`StrongConvexOn` on {name}`Set.univ` with modulus $`m` for $`V`, where $`m` may be negative)
and $`\pi` is a measure on $`E \times E`, then for $`t \in [0, 1]`, with $`\mu_t` the law of
$`(1 - t) \cdot x + t \cdot y` under $`\pi`,

$`\int V \, d\mu_t \le (1 - t) \int V \, d(\operatorname{fst}_* \pi) + t \int V \, d(\operatorname{snd}_* \pi) - (m / 2) t (1 - t) \int \|x - y\|^2 \, d\pi`

({forward}`StrongConvexOn.potentialEnergy_map_le`). This is the pointwise convexity inequality
integrated against $`\pi`. For an optimal plan for the quadratic cost, the last integral is the
squared $`2`-Wasserstein distance of the two marginals and $`\mu_t` is a Wasserstein geodesic, so
the potential energy is $`m`-geodesically convex on the space $`P_2(E)` of laws with finite second
moment, as soon as $`V` grows at most quadratically from below
({forward}`StrongConvexOn.geodesicallyConvex_potentialEnergy`). The geodesic used is the
interpolation of an optimal plan
({name}`TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul`), so this is the weak
form of displacement convexity: two laws are joined by some geodesic along which the inequality
holds. The plan-level inequality does not need the plan to be optimal, so it also applies to
interpolations along non-optimal plans: applied to generalized geodesics, it makes the potential
energy $`m`-convex along every generalized-geodesic plan based at every law of $`P_2(E)`
({forward}`StrongConvexOn.convexAlongGeneralizedGeodesics_potentialEnergy`). Thus it can be added to
an energy convex along some generalized-geodesic plan while retaining the convexity under which the
Jordan–Kinderlehrer–Otto step is unique.

## Main definitions

* {forward_lean}`TauCeti.potentialEnergy V μ`: the potential energy $`\int V \, d\mu`, as an
  extended real.

## Main results

* {forward}`TauCeti.potentialEnergy_of_integrable`: for integrable $`V`, the potential energy is the
  Bochner integral of $`V`.
* {forward}`TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot`: an almost everywhere strongly
  measurable potential is integrable exactly when its potential energy is finite.
* {forward}`TauCeti.potentialEnergy_mono`: the potential energy is monotone in the potential.
* {forward}`TauCeti.potentialEnergy_add_of_integrable`: adding an integrable function adds its
  integral.
* {forward}`TauCeti.potentialEnergy_le_mul_add_mul`: a potential bounded by a convex combination of
  two potentials has at most the same convex combination of their potential energies.
* {forward}`TauCeti.potentialEnergy_dirac`: the potential energy of a Dirac mass at $`x` is $`V(x)`.
* {forward}`TauCeti.potentialEnergy_ne_bot_of_hasFiniteMoment`: a potential with at most quadratic
  negative part has potential energy $`\ne \bot` against every finite measure with finite second
  moment.
* {forward}`TauCeti.integrable_comp_of_norm_gradient_le`: a differentiable potential whose gradient
  grows at most linearly is integrable against the law of every square-integrable random vector.
* {forward}`TauCeti.hasDerivAt_integral_comp_add_smul`: the first variation
  $`\int \langle \nabla V, \xi \rangle \, d\rho` of the potential energy of such a potential along
  the perturbation $`x \mapsto x + h \cdot \xi x` of a law of finite second moment.
* {forward}`TauCeti.potentialEnergy_eq_lintegral_add_sub`: for an almost everywhere measurable
  potential almost everywhere bounded below by $`-c`, the potential energy of a probability measure
  is $`\int^{-} (V + c) - c`.
* {forward}`TauCeti.lowerSemicontinuous_potentialEnergy`: the potential energy of a lower
  semicontinuous potential bounded below is narrowly lower semicontinuous on probability measures.
* {forward}`StrongConvexOn.potentialEnergy_map_le`: the convexity inequality of the potential energy
  of an $`m`-strongly convex potential along the interpolation of a plan.
* {forward}`StrongConvexOn.geodesicallyConvex_potentialEnergy`: the potential energy of an
  $`m`-strongly convex potential with at most quadratic negative part is $`m`-geodesically convex on
  the $`2`-Wasserstein space of a separable Banach space.
* {forward}`StrongConvexOn.convexAlongGeneralizedGeodesics_potentialEnergy`: the same potential
  energy is $`m`-convex along every generalized-geodesic plan based at every law of finite second
  moment.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, §9.3, Proposition 9.3.2.
* F. Santambrogio, _Optimal Transport for Applied Mathematicians_, Birkhäuser 2015, §7.3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal unitInterval RealInnerProductSpace

namespace TauCeti

section Definition

variable {X : Type*} [MeasurableSpace X] {V W : X → ℝ} {μ : Measure X}

/-- The _potential energy_ $`\int V \, d\mu` of a measure {lean}`μ` in a potential
$`V : X \to \mathbb{R}`, as an extended real. It is $`\top` when the positive part of {lean}`V` has
infinite integral against {lean}`μ`; otherwise it is the integral of the positive part minus the
integral of the negative part, which is $`\bot` when only the latter is infinite. -/
def potentialEnergy (V : X → ℝ) (μ : Measure X) : EReal :=
  if ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞ then ⊤
  else (∫⁻ x, ENNReal.ofReal (V x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-V x) ∂μ : EReal)

/-- When the positive part of the potential has finite integral, the potential energy is the
integral of the positive part minus that of the negative part. -/
theorem potentialEnergy_of_lintegral_ne_top (h : ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≠ ∞) :
    potentialEnergy V μ =
      (∫⁻ x, ENNReal.ofReal (V x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-V x) ∂μ : EReal) := by
  simp only [potentialEnergy, h, ite_false]

/-- The potential energy is $`\top` exactly when the positive part of the potential has infinite
integral. -/
theorem potentialEnergy_eq_top_iff :
    potentialEnergy V μ = ⊤ ↔ ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [potentialEnergy, h, ite_true]⟩
  by_contra hV
  rw [potentialEnergy_of_lintegral_ne_top hV, ← EReal.coe_ennreal_toReal hV] at h
  exact (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).not_gt
    (h ▸ EReal.coe_lt_top _)

/-- The potential energy is $`\bot` exactly when the positive part of the potential has finite
integral and its negative part has infinite integral. -/
theorem potentialEnergy_eq_bot_iff :
    potentialEnergy V μ = ⊥ ↔
      ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≠ ∞ ∧ ∫⁻ x, ENNReal.ofReal (-V x) ∂μ = ∞ := by
  by_cases hV : ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞
  · simp [potentialEnergy, hV]
  rw [potentialEnergy_of_lintegral_ne_top hV, ← EReal.coe_ennreal_toReal hV]
  refine ⟨fun h ↦ ⟨hV, by_contra fun hV' ↦ ?_⟩, fun h ↦ by simp [h.2]⟩
  rw [← EReal.coe_ennreal_toReal hV', ← EReal.coe_sub] at h
  exact EReal.coe_ne_bot _ h

/-- For an integrable potential, the potential energy is the Bochner integral of the potential. -/
theorem potentialEnergy_of_integrable (h : Integrable V μ) :
    potentialEnergy V μ = ((∫ x, V x ∂μ : ℝ) : EReal) := by
  have h₁ := h.lintegral_lt_top.ne
  have h₂ := h.neg.lintegral_lt_top.ne
  simp only [Pi.neg_apply] at h₂
  rw [potentialEnergy_of_lintegral_ne_top h₁,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h, EReal.coe_sub,
    EReal.coe_ennreal_toReal h₁, EReal.coe_ennreal_toReal h₂]

/-- For an almost everywhere nonnegative potential, the potential energy is the lower Lebesgue
integral of the potential. -/
theorem potentialEnergy_of_nonneg_ae (h : 0 ≤ᵐ[μ] V) :
    potentialEnergy V μ = (∫⁻ x, ENNReal.ofReal (V x) ∂μ : EReal) := by
  have h₀ : ∫⁻ x, ENNReal.ofReal (-V x) ∂μ = 0 :=
    (lintegral_congr_ae (h.mono fun x hx ↦ ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 hx))).trans
      lintegral_zero
  by_cases hV : ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞
  · simp [potentialEnergy, hV]
  · rw [potentialEnergy_of_lintegral_ne_top hV, h₀, EReal.coe_ennreal_zero, sub_zero]

/-- An almost everywhere strongly measurable potential is integrable exactly when its potential
energy is finite. -/
theorem integrable_iff_potentialEnergy_ne_top_and_ne_bot (hV : AEStronglyMeasurable V μ) :
    Integrable V μ ↔ potentialEnergy V μ ≠ ⊤ ∧ potentialEnergy V μ ≠ ⊥ := by
  refine ⟨fun h ↦ by simp [potentialEnergy_of_integrable h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [Ne, potentialEnergy_eq_top_iff] at h₁
  rw [Ne, potentialEnergy_eq_bot_iff, not_and] at h₂
  refine ⟨hV, (hasFiniteIntegral_iff_norm V).2 ?_⟩
  calc ∫⁻ x, ENNReal.ofReal ‖V x‖ ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (V x) + ENNReal.ofReal (-V x)) ∂μ := lintegral_mono fun x ↦ by
        rw [Real.norm_eq_abs, abs_eq_max_neg, ENNReal.ofReal_max]
        exact max_le le_self_add le_add_self
    _ = ∫⁻ x, ENNReal.ofReal (V x) ∂μ + ∫⁻ x, ENNReal.ofReal (-V x) ∂μ :=
      lintegral_add_left' hV.aemeasurable.ennreal_ofReal _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h₁, lt_top_iff_ne_top.2 (h₂ h₁)⟩

/-- The potential energy is monotone in the potential. -/
theorem potentialEnergy_mono (h : V ≤ᵐ[μ] W) : potentialEnergy V μ ≤ potentialEnergy W μ := by
  by_cases hW : ∫⁻ x, ENNReal.ofReal (W x) ∂μ = ∞
  · rw [potentialEnergy_eq_top_iff.2 hW]
    exact le_top
  have hle : ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (W x) ∂μ :=
    lintegral_mono_ae (h.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
  rw [potentialEnergy_of_lintegral_ne_top (ne_top_of_le_ne_top hW hle),
    potentialEnergy_of_lintegral_ne_top hW]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle)
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (h.mono fun x hx ↦ ENNReal.ofReal_le_ofReal (neg_le_neg hx))))

/-- The potential energy depends on the potential only up to {lean}`μ`-almost everywhere equality.
-/
theorem potentialEnergy_congr_ae (h : V =ᵐ[μ] W) : potentialEnergy V μ = potentialEnergy W μ :=
  le_antisymm (potentialEnergy_mono h.le) (potentialEnergy_mono h.symm.le)

/-- A potential bounded below by an integrable function has potential energy $`\ne \bot`. -/
theorem potentialEnergy_ne_bot_of_le (hW : Integrable W μ) (h : W ≤ᵐ[μ] V) :
    potentialEnergy V μ ≠ ⊥ := fun hV ↦ by
  have := potentialEnergy_mono h
  rw [hV, potentialEnergy_of_integrable hW, le_bot_iff] at this
  exact EReal.coe_ne_bot _ this

/-- Adding an integrable function to a potential adds its integral to the potential energy. The
potential itself need not be integrable: if its energy is $`\top` or $`\bot`, then so is the energy
of the sum. -/
theorem potentialEnergy_add_of_integrable (hV : AEStronglyMeasurable V μ) (hW : Integrable W μ) :
    potentialEnergy (fun x ↦ V x + W x) μ = potentialEnergy V μ + ((∫ x, W x ∂μ : ℝ) : EReal) := by
  by_cases hVi : Integrable V μ
  · rw [potentialEnergy_of_integrable (V := fun x ↦ V x + W x) (hVi.add hW),
      potentialEnergy_of_integrable hVi, integral_add hVi hW, EReal.coe_add]
  have hVWi : ¬ Integrable (fun x ↦ V x + W x) μ := fun h ↦
    hVi ((h.sub hW).congr (ae_of_all _ fun x ↦ by simp))
  -- Adding an integrable function changes the integral of the positive part by a finite amount.
  have hpos : ∀ {F G : X → ℝ}, Integrable G μ → ∫⁻ x, ENNReal.ofReal (F x + G x) ∂μ = ∞ →
      ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ∞ := fun {F G} hG h ↦ by
    by_contra hF
    refine (lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_add_le) ?_).ne h
    rw [lintegral_add_right' _ hG.aemeasurable.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hF, hG.lintegral_lt_top⟩
  have htop : potentialEnergy (fun x ↦ V x + W x) μ = ⊤ ↔ potentialEnergy V μ = ⊤ := by
    rw [potentialEnergy_eq_top_iff, potentialEnergy_eq_top_iff]
    refine ⟨hpos hW, fun h ↦ hpos (F := fun x ↦ V x + W x) hW.neg ?_⟩
    simpa using h
  by_cases hT : potentialEnergy V μ = ⊤
  · rw [hT, htop.2 hT, EReal.top_add_coe]
  have hB : potentialEnergy V μ = ⊥ := by
    by_contra hB
    exact hVi ((integrable_iff_potentialEnergy_ne_top_and_ne_bot hV).2 ⟨hT, hB⟩)
  have hB' : potentialEnergy (fun x ↦ V x + W x) μ = ⊥ := by
    by_contra hB'
    exact hVWi ((integrable_iff_potentialEnergy_ne_top_and_ne_bot
      (hV.add hW.aestronglyMeasurable)).2 ⟨mt htop.1 hT, hB'⟩)
  rw [hB, hB', EReal.bot_add]

/-- Two potentials whose positive parts, and whose negative parts, have the same integrals have the
same potential energy. -/
theorem potentialEnergy_eq_of_lintegral_eq
    (hpos : ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∫⁻ x, ENNReal.ofReal (W x) ∂μ)
    (hneg : ∫⁻ x, ENNReal.ofReal (-V x) ∂μ = ∫⁻ x, ENNReal.ofReal (-W x) ∂μ) :
    potentialEnergy V μ = potentialEnergy W μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞
  · rw [potentialEnergy_eq_top_iff.2 h, potentialEnergy_eq_top_iff.2 (hpos ▸ h)]
  · rw [potentialEnergy_of_lintegral_ne_top h, potentialEnergy_of_lintegral_ne_top (hpos ▸ h),
      hpos, hneg]

/-- *The potential energy of a pointwise convex combination.* If $`V \le (1 - t) V_0 + t V_1` almost
everywhere for some $`t \in [0, 1]`, then the potential energy of {lean}`V` is at most the same
convex combination of the potential energies of {lean}`V₀` and {lean}`V₁`, provided neither of them
is $`\bot`. -/
theorem potentialEnergy_le_mul_add_mul {V₀ V₁ : X → ℝ} (hV₀ : AEStronglyMeasurable V₀ μ)
    (hV₁ : AEStronglyMeasurable V₁ μ) (h₀ : potentialEnergy V₀ μ ≠ ⊥)
    (h₁ : potentialEnergy V₁ μ ≠ ⊥) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ᵐ x ∂μ, V x ≤ (1 - t) * V₀ x + t * V₁ x) :
    potentialEnergy V μ ≤
      ((1 - t : ℝ) : EReal) * potentialEnergy V₀ μ + (t : EReal) * potentialEnergy V₁ μ := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa using potentialEnergy_mono (h.mono fun x hx ↦ by simpa using hx)
  rcases ht.2.eq_or_lt with rfl | ht₁
  · simpa using potentialEnergy_mono (h.mono fun x hx ↦ by simpa using hx)
  by_cases hfin : potentialEnergy V₀ μ ≠ ⊤ ∧ potentialEnergy V₁ μ ≠ ⊤
  · obtain ⟨hfin₀, hfin₁⟩ := hfin
    have hi₀ := (integrable_iff_potentialEnergy_ne_top_and_ne_bot hV₀).2 ⟨hfin₀, h₀⟩
    have hi₁ := (integrable_iff_potentialEnergy_ne_top_and_ne_bot hV₁).2 ⟨hfin₁, h₁⟩
    refine (potentialEnergy_mono h).trans_eq ?_
    rw [potentialEnergy_of_integrable (V := fun x ↦ (1 - t) * V₀ x + t * V₁ x)
      ((hi₀.const_mul _).add (hi₁.const_mul _)), potentialEnergy_of_integrable hi₀,
      potentialEnergy_of_integrable hi₁,
      integral_add (hi₀.const_mul _) (hi₁.const_mul _), integral_const_mul, integral_const_mul]
    norm_cast
  -- One of the two energies is `⊤`, and neither is `⊥`, so the right side is `⊤`.
  rw [EReal.coe_mul_add_coe_mul_eq_top (sub_pos.2 ht₁) ht₀ h₀ h₁
    (by simpa only [not_and_or, not_not] using hfin)]
  exact le_top

/-- The potential energy of the zero measure is $`0`. -/
@[simp]
theorem potentialEnergy_zero_measure (V : X → ℝ) : potentialEnergy V 0 = 0 := by
  simp [potentialEnergy]

/-- The potential energy of a Dirac mass at {lean}`x` is {lean}`V x`. -/
@[simp]
theorem potentialEnergy_dirac [MeasurableSingletonClass X] (V : X → ℝ) (x : X) :
    potentialEnergy V (Measure.dirac x) = V x := by
  rw [potentialEnergy_of_lintegral_ne_top (by simp), lintegral_dirac, lintegral_dirac,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub,
    max_zero_sub_max_neg_zero_eq_self]

/-- The potential energy of a pushforward measure is the potential energy of the composed
potential. -/
theorem potentialEnergy_map {Y : Type*} [MeasurableSpace Y] {f : Y → X} {ν : Measure Y}
    (hV : Measurable V) (hf : AEMeasurable f ν) :
    potentialEnergy V (ν.map f) = potentialEnergy (fun y ↦ V (f y)) ν := by
  simp only [potentialEnergy, lintegral_map' hV.ennreal_ofReal.aemeasurable hf,
    lintegral_map' (f := fun x ↦ ENNReal.ofReal (-V x)) hV.neg.ennreal_ofReal.aemeasurable hf]

end Definition

section Growth

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A potential whose negative part grows at most quadratically has potential energy $`\ne \bot`
against every finite measure with finite second moment. -/
theorem potentialEnergy_ne_bot_of_hasFiniteMoment {V : E → ℝ} {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : HasFiniteMoment 2 μ) {A B : ℝ} (hVAB : ∀ x, -(A + B * ‖x‖ ^ 2) ≤ V x) :
    potentialEnergy V μ ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hasFiniteMoment_def.1 hμ
  have hmem : MemLp (fun y ↦ dist y x₀) 2 μ := memLp_dist_iff_memLp_edist.2 hx₀
  have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  -- Bound `‖y‖ ^ 2 ≤ 2 d(y, x₀) ^ 2 + 2 ‖x₀‖ ^ 2` and use the integrable lower bound.
  refine potentialEnergy_ne_bot_of_le
    (W := fun y ↦ -(A + |B| * (2 * dist y x₀ ^ 2 + 2 * ‖x₀‖ ^ 2)))
    ((integrable_const A).add ((hsq.const_mul 2).add (integrable_const _) |>.const_mul _)).neg
    (.of_forall fun y ↦ ?_)
  refine le_trans ?_ (hVAB y)
  have hy : ‖y‖ ^ 2 ≤ 2 * dist y x₀ ^ 2 + 2 * ‖x₀‖ ^ 2 := by
    rw [dist_eq_norm]
    nlinarith [sq_nonneg (‖y - x₀‖ - ‖x₀‖), norm_le_norm_add_norm_sub' y x₀,
      norm_nonneg y, norm_nonneg (y - x₀), norm_nonneg x₀]
  have := mul_le_mul_of_nonneg_left hy (abs_nonneg B)
  have := neg_abs_le B
  nlinarith [sq_nonneg ‖y‖, abs_nonneg B, le_abs_self B]

end Growth

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ξ : E → E} {V : E → ℝ} {C : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A differentiable potential whose gradient grows at most linearly,
$`\|\nabla V x\| \le C (1 + \|x\|)`, is integrable against the law of every square-integrable random
vector: for a finite measure {lean}`ρ` and $`T \in L^2(\rho; E)`, the function $`V \circ T` is
integrable.
-/
theorem integrable_comp_of_norm_gradient_le {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {T : α → E} (hV : Differentiable ℝ V)
    (hV' : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) (hT : MemLp T 2 ρ) :
    Integrable (fun a ↦ V (T a)) ρ := by
  -- By the mean value inequality, `V` grows at most quadratically.
  have hgrowth (x : E) : |V x - V 0| ≤ C * (1 + ‖x‖) * ‖x‖ := by
    have hb : ∀ y ∈ Metric.closedBall (0 : E) ‖x‖, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖x‖) := by
      intro y hy
      rw [← norm_gradient_eq_norm_fderiv]
      exact (hV' y).trans (mul_le_mul_of_nonneg_left (by simpa using hy)
        (by simpa using (norm_nonneg _).trans (hV' 0)))
    have := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ hV y) hb (Metric.mem_closedBall_self (norm_nonneg x) : (0 : E) ∈ _)
      (by simp : x ∈ Metric.closedBall (0 : E) ‖x‖)
    simpa [← Real.norm_eq_abs] using this
  have hT₂ : Integrable (fun a ↦ ‖T a‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).1 hT
  have hT₁ : Integrable (fun a ↦ ‖T a‖) ρ := (hT.integrable one_le_two).norm
  refine ((integrable_const |V 0|).add ((hT₁.add hT₂).const_mul C)).mono'
    (hV.continuous.comp_aestronglyMeasurable hT.aestronglyMeasurable) (.of_forall fun a ↦ ?_)
  have := hgrowth (T a)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le] at this ⊢
  constructor <;> nlinarith [neg_abs_le (V 0), le_abs_self (V 0)]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The potential energy of a differentiable potential whose gradient grows at most linearly,
$`\|\nabla V x\| \le C (1 + \|x\|)`, is the Bochner integral $`\int V \, d\rho` at every finite
measure {lean}`ρ` with finite second moment. -/
theorem potentialEnergy_eq_integral_of_norm_gradient_le {ρ : Measure E} [IsFiniteMeasure ρ]
    (hV : Differentiable ℝ V) (hV' : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) (hρ : MemLp id 2 ρ) :
    potentialEnergy V ρ = ((∫ x, V x ∂ρ : ℝ) : EReal) :=
  potentialEnergy_of_integrable (integrable_comp_of_norm_gradient_le hV hV' hρ)

/-- *The first variation of the potential energy.* Let {lean}`V` be a differentiable potential whose
gradient grows at most linearly, $`\|\nabla V x\| \le C (1 + \|x\|)`, and let {lean}`ρ` be a finite
measure with finite second moment. For every vector field $`\xi \in L^2(\rho; E)`, the potential
energy $`h \mapsto \int V(x + h \cdot \xi(x)) \, d\rho` of the perturbation of {lean}`ρ` along
{lean}`ξ` has derivative $`\int \langle \nabla V(x), \xi(x) \rangle \, d\rho` at $`h = 0`. -/
theorem hasDerivAt_integral_comp_add_smul {ρ : Measure E} [IsFiniteMeasure ρ]
    (hV : Differentiable ℝ V) (hV' : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) (hρ : MemLp id 2 ρ)
    (hξ : MemLp ξ 2 ρ) :
    HasDerivAt (fun h : ℝ ↦ ∫ x, V (x + h • ξ x) ∂ρ) (∫ x, ⟪gradient V x, ξ x⟫ ∂ρ) 0 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hV' 0)
  have hξm := hξ.aestronglyMeasurable
  have hVint (h : ℝ) : Integrable (fun x ↦ V (x + h • ξ x)) ρ :=
    integrable_comp_of_norm_gradient_le hV hV' (hρ.add (hξ.const_smul h))
  have hpt (x : E) (h : ℝ) : HasDerivAt (fun h ↦ V (x + h • ξ x))
      ⟪gradient V (x + h • ξ x), ξ x⟫ h := by
    have hl : HasDerivAt (fun h : ℝ ↦ x + h • ξ x) (ξ x) h := by
      simpa using ((hasDerivAt_id h).smul_const (ξ x)).const_add x
    have := (hV (x + h • ξ x)).hasFDerivAt.comp_hasDerivAt h hl
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at this
  have hgm : AEStronglyMeasurable (fun x ↦ ⟪gradient V x, ξ x⟫) ρ := by
    have : Measurable (gradient V) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ V)
    exact this.aestronglyMeasurable.inner hξm
  -- For `|h| < 1` the derivative is dominated by `C (1 + ‖x‖ + ‖ξ x‖) ‖ξ x‖`, which is
  -- integrable because `x` and `ξ x` are square integrable.
  have hx₂ : Integrable (fun x : E ↦ ‖x‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hρ
  have hξ₂ : Integrable (fun x ↦ ‖ξ x‖ ^ 2) ρ := (memLp_two_iff_integrable_sq_norm hξm).1 hξ
  have hbd : Integrable (fun x ↦ C * (‖ξ x‖ + (‖x‖ ^ 2 + ‖ξ x‖ ^ 2) / 2 + ‖ξ x‖ ^ 2)) ρ :=
    (((hξ.integrable one_le_two).norm.add ((hx₂.add hξ₂).div_const 2)).add hξ₂).const_mul C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun h x ↦ ⟪gradient V (x + h • ξ x), ξ x⟫) (Metric.ball_mem_nhds 0 one_pos)
    (.of_forall fun h ↦ (hVint h).aestronglyMeasurable)
    (by simpa only [zero_smul, add_zero] using hVint 0)
    (by simpa only [zero_smul, add_zero] using hgm) ?_ hbd
    (.of_forall fun x h _ ↦ hpt x h)).2.congr_deriv (by simp only [zero_smul, add_zero])
  refine .of_forall fun x h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hs : ‖x + h • ξ x‖ ≤ ‖x‖ + ‖ξ x‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hh.le
  calc ‖⟪gradient V (x + h • ξ x), ξ x⟫‖
      ≤ ‖gradient V (x + h • ξ x)‖ * ‖ξ x‖ := norm_inner_le_norm _ _
    _ ≤ C * (1 + (‖x‖ + ‖ξ x‖)) * ‖ξ x‖ :=
      mul_le_mul_of_nonneg_right ((hV' _).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)) (norm_nonneg _)
    _ ≤ C * (‖ξ x‖ + (‖x‖ ^ 2 + ‖ξ x‖ ^ 2) / 2 + ‖ξ x‖ ^ 2) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      nlinarith [sq_nonneg (‖x‖ - ‖ξ x‖)]

end FirstVariation

section LowerSemicontinuous

variable {X : Type*} [MeasurableSpace X] {V : X → ℝ}

/-- For a potential almost everywhere measurable and bounded below by $`-c`, the potential energy
of a probability measure is the integral of the almost everywhere nonnegative potential $`V + c`,
minus {lean}`c`. -/
theorem potentialEnergy_eq_lintegral_add_sub {μ : Measure X} [IsProbabilityMeasure μ]
    (hV : AEMeasurable V μ) {c : ℝ} (hc : ∀ᵐ x ∂μ, -c ≤ V x) :
    potentialEnergy V μ = (∫⁻ x, ENNReal.ofReal (V x + c) ∂μ : EReal) - c := by
  have h0 : ∀ᵐ x ∂μ, 0 ≤ V x + c := hc.mono fun x hx ↦ by linarith
  by_cases hs : ∫⁻ x, ENNReal.ofReal (V x + c) ∂μ = ∞
  · -- The positive part of `V` has infinite integral as well.
    rw [hs, EReal.coe_ennreal_top, EReal.top_sub_coe, potentialEnergy_eq_top_iff]
    have hle : ∫⁻ x, ENNReal.ofReal (V x + c) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (V x) ∂μ + ENNReal.ofReal c := by
      calc ∫⁻ x, ENNReal.ofReal (V x + c) ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal (V x) + ENNReal.ofReal c) ∂μ :=
            lintegral_mono fun x ↦ ENNReal.ofReal_add_le
        _ = ∫⁻ x, ENNReal.ofReal (V x) ∂μ + ENNReal.ofReal c := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    rw [hs, top_le_iff, ENNReal.add_eq_top] at hle
    exact hle.resolve_right ENNReal.ofReal_ne_top
  -- Otherwise `V + c`, hence `V`, is integrable.
  have hint : Integrable (fun x ↦ V x + c) μ :=
    ⟨(hV.add_const c).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h0).2 (lt_top_iff_ne_top.2 hs)⟩
  have hVint : Integrable V μ :=
    (hint.sub (integrable_const c)).congr (.of_forall fun x ↦ by simp)
  rw [potentialEnergy_of_integrable hVint,
    ← ofReal_integral_eq_lintegral_ofReal hint h0, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae h0), integral_add hVint (integrable_const c), integral_const,
    probReal_univ, one_smul, ← EReal.coe_sub, add_sub_cancel_right]

/-- *The potential energy is narrowly lower semicontinuous.* For a lower semicontinuous potential
{lean}`V` bounded below on a pseudometric space, $`\mu \mapsto \int V \, d\mu` is lower
semicontinuous on probability measures for the topology of narrow convergence. -/
theorem lowerSemicontinuous_potentialEnergy [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (hV : LowerSemicontinuous V) (hb : BddBelow (range V)) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X ↦ potentialEnergy V μ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, -c ≤ V x :=
    let ⟨b, hb⟩ := hb
    ⟨-b, fun x ↦ by simpa using hb (mem_range_self x)⟩
  simp_rw [potentialEnergy_eq_lintegral_add_sub hV.measurable.aemeasurable
    (.of_forall hc), sub_eq_add_neg, ← EReal.coe_neg]
  have hf : LowerSemicontinuous fun x ↦ ENNReal.ofReal (V x + c) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      (hV.add continuous_const.lowerSemicontinuous) fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  -- Adding a real constant is a continuous monotone map `ℝ≥0∞ → EReal`.
  have hg : Continuous fun t : ℝ≥0∞ ↦ (t : EReal) + ((-c : ℝ) : EReal) :=
    continuous_iff_continuousAt.2 fun t ↦
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).comp
        (continuous_coe_ennreal_ereal.prodMk continuous_const).continuousAt
  exact hg.comp_lowerSemicontinuous (lowerSemicontinuous_lintegral_probabilityMeasure hf)
    fun _ _ h ↦ add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 h) _

end LowerSemicontinuous

section Convexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {V : E → ℝ} {m : ℝ}

/-- *Convexity of the potential energy along a plan.* If {lean}`V` is {lean}`m`-strongly convex,
then along the interpolation $`t \mapsto \mu_t`, with $`\mu_t` the law of
$`(1 - t) \cdot x + t \cdot y` under a measure {lean}`π` on $`E \times E`, the potential energy
satisfies, for $`t \in [0, 1]`,
$`\int V \, d\mu_t \le (1 - t) \int V \, d(\operatorname{fst}_* \pi) + t \int V \, d(\operatorname{snd}_* \pi) - (m / 2) t (1 - t) \int \|x - y\|^2 \, d\pi`.
The potential energies of the two marginals must not be $`\bot`, and $`\|x - y\|^2` must be
integrable. -/
theorem _root_.StrongConvexOn.potentialEnergy_map_le (hV : StrongConvexOn univ m V)
    (hVm : Measurable V) {π : Measure (E × E)} (h₀ : potentialEnergy V π.fst ≠ ⊥)
    (h₁ : potentialEnergy V π.snd ≠ ⊥) (hπ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    potentialEnergy V (π.map fun z ↦ (1 - t) • z.1 + t • z.2) ≤
      ((1 - t : ℝ) : EReal) * potentialEnergy V π.fst + (t : EReal) * potentialEnergy V π.snd -
        ((m / 2 * t * (1 - t) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π : ℝ) : EReal) := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp [Measure.fst]
  rcases ht.2.eq_or_lt with rfl | ht₁
  · simp [Measure.snd]
  have hmeas : Measurable fun z : E × E ↦ (1 - t) • z.1 + t • z.2 := by fun_prop
  by_cases hfin : potentialEnergy V π.fst ≠ ⊤ ∧ potentialEnergy V π.snd ≠ ⊤
  swap
  · -- One endpoint has energy `⊤`, so the right-hand side is `⊤`.
    rw [EReal.coe_mul_add_coe_mul_eq_top (sub_pos.2 ht₁) ht₀ h₀ h₁
      (by simpa only [not_and_or, not_not] using hfin), EReal.top_sub_coe]
    exact le_top
  obtain ⟨hfin₀, hfin₁⟩ := hfin
  have hi₀ : Integrable V π.fst :=
    (integrable_iff_potentialEnergy_ne_top_and_ne_bot hVm.aestronglyMeasurable).2 ⟨hfin₀, h₀⟩
  have hi₁ : Integrable V π.snd :=
    (integrable_iff_potentialEnergy_ne_top_and_ne_bot hVm.aestronglyMeasurable).2 ⟨hfin₁, h₁⟩
  have hi₀' : Integrable (fun z : E × E ↦ V z.1) π :=
    (integrable_map_measure hVm.aestronglyMeasurable measurable_fst.aemeasurable).1 hi₀
  have hi₁' : Integrable (fun z : E × E ↦ V z.2) π :=
    (integrable_map_measure hVm.aestronglyMeasurable measurable_snd.aemeasurable).1 hi₁
  -- The pointwise convexity inequality, integrated against `π`.
  have hle (z : E × E) : V ((1 - t) • z.1 + t • z.2) ≤
      (1 - t) * V z.1 + t * V z.2 - m / 2 * t * (1 - t) * ‖z.1 - z.2‖ ^ 2 := by
    have := hV.2 (mem_univ z.1) (mem_univ z.2) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at this
    linarith
  have hint₀ : Integrable (fun z : E × E ↦ (1 - t) * V z.1 + t * V z.2) π :=
    (hi₀'.const_mul _).add (hi₁'.const_mul _)
  have hint : Integrable (fun z : E × E ↦
      (1 - t) * V z.1 + t * V z.2 - m / 2 * t * (1 - t) * ‖z.1 - z.2‖ ^ 2) π :=
    hint₀.sub (hπ.const_mul _)
  rw [potentialEnergy_map hVm hmeas.aemeasurable]
  refine (potentialEnergy_mono (.of_forall hle)).trans_eq ?_
  rw [potentialEnergy_of_integrable hint, potentialEnergy_of_integrable hi₀,
    potentialEnergy_of_integrable hi₁, integral_sub hint₀ (hπ.const_mul _),
    integral_add (hi₀'.const_mul _) (hi₁'.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, Measure.fst, Measure.snd,
    integral_map measurable_fst.aemeasurable hVm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hVm.aestronglyMeasurable]
  norm_cast

variable [CompleteSpace E]

/-- *Displacement convexity of the potential energy.* On a separable Banach space {lean}`E`, the
potential energy of an {lean}`m`-strongly convex measurable potential {lean}`V` whose negative part
grows at most quadratically is {lean}`m`-geodesically convex on the $`2`-Wasserstein space
$`P_2(E)`: two laws of finite potential energy are joined by a Wasserstein geodesic, the
interpolation of an optimal plan, along which
$`\int V \, d\mu_t \le (1 - t) \int V \, d\mu_0 + t \int V \, d\mu_1 - (m / 2) t (1 - t) W_2(\mu_0, \mu_1)^2`.
-/
theorem _root_.StrongConvexOn.geodesicallyConvex_potentialEnergy (hV : StrongConvexOn univ m V)
    (hVm : Measurable V) {A B : ℝ} (hVAB : ∀ x, -(A + B * ‖x‖ ^ 2) ≤ V x) :
    GeodesicallyConvex m fun μ : WassersteinSpace 2 E ↦
      potentialEnergy V ((μ : ProbabilityMeasure E) : Measure E) := by
  rw [geodesicallyConvex_def]
  intro μ₀ μ₁ _ _
  -- The interpolation of an optimal plan for the quadratic cost is a geodesic.
  obtain ⟨π, hπ, hmem, hdist, γ, hγ, hγt⟩ :=
    WassersteinSpace.exists_dist_sq_eq_integral_isGeodesicSegment_map_smul_add_smul μ₀ μ₁
  refine ⟨γ, hγ, hγ.convexAlong_iff.2 fun t ht ↦ ?_⟩
  rw [hγt t ht, hdist, ← hπ.fst_eq, ← hπ.snd_eq]
  exact hV.potentialEnergy_map_le hVm
    (hπ.fst_eq ▸ potentialEnergy_ne_bot_of_hasFiniteMoment (WassersteinSpace.hasFiniteMoment μ₀)
      hVAB)
    (hπ.snd_eq ▸ potentialEnergy_ne_bot_of_hasFiniteMoment (WassersteinSpace.hasFiniteMoment μ₁)
      hVAB)
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hmem) ht

omit [CompleteSpace E] in
/-- *Convexity of the potential energy along every generalized-geodesic plan.* On a separable normed
space {lean}`E`, the potential energy of an {lean}`m`-strongly convex measurable potential {lean}`V`
whose negative part grows at most quadratically is {lean}`m`-convex along every quadratic
generalized-geodesic plan based at every $`\mu \in P_2(E)`. For its interpolation $`\nu_t`,
$`\int V \, d\nu_t \le (1 - t) \int V \, d\nu_0 + t \int V \, d\nu_1 - (m / 2) t (1 - t) \int \|y_0 - y_1\|^2 \, d\gamma`.
-/
theorem _root_.StrongConvexOn.convexAlongGeneralizedGeodesics_potentialEnergy
    (hV : StrongConvexOn univ m V) (hVm : Measurable V) {A B : ℝ}
    (hVAB : ∀ x, -(A + B * ‖x‖ ^ 2) ≤ V x) (μ : WassersteinSpace 2 E) :
    ConvexAlongGeneralizedGeodesics m
      (fun ν : WassersteinSpace 2 E ↦ potentialEnergy V ((ν : ProbabilityMeasure E) : Measure E))
      μ := by
  rw [convexAlongGeneralizedGeodesics_def]
  intro ν₀ ν₁ _ _ γ hγ
  rw [convexAlongGeneralizedGeodesicPlan_def]
  intro t ht ν hν
  -- The generalized geodesic is the interpolation of the coupling `γ.snd` of `ν₀` and `ν₁`.
  have hπ := hγ.isCoupling_snd
  have : IsProbabilityMeasure γ.snd := hπ.isProbabilityMeasure
  have h₀ := hπ.fst_eq ▸ WassersteinSpace.hasFiniteMoment ν₀
  have h₁ := hπ.snd_eq ▸ WassersteinSpace.hasFiniteMoment ν₁
  rw [hν, generalizedGeodesic_eq_map_snd, ← hπ.fst_eq, ← hπ.snd_eq]
  exact hV.potentialEnergy_map_le hVm (potentialEnergy_ne_bot_of_hasFiniteMoment h₀ hVAB)
    (potentialEnergy_ne_bot_of_hasFiniteMoment h₁ hVAB)
    (integrable_norm_sub_sq_of_hasFiniteMoment h₀ h₁) ht

end Convexity

end TauCeti
