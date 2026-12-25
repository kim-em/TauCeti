/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.Integral.Exp.Decay
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower semicontinuity and coercivity of the Boltzmann entropy on Wasserstein spaces

The Boltzmann entropy $`\operatorname{Ent}_m(\mu) = \int \rho \log \rho \, dm` against an infinite
reference measure $`m`, such as Lebesgue measure on $`\mathbb{R}^n`, is neither bounded below nor
lower semicontinuous for the weak topology of probability measures: mass escaping to infinity can
drive it to $`-\infty`. Moments address the two defects separately. Under the integrability
condition below, a finite $`p`-moment only prevents each individual value from being
{lean}`(⊥ : EReal)`: the entropy may still be {lean}`(⊤ : EReal)`, for instance for a law that is
not absolutely continuous with respect to $`m`, and for Lebesgue measure it remains unbounded below
on $`P_p(X)`. Lower semicontinuity comes from the stronger $`p`-Wasserstein topology, in which the
$`p`-moment is continuous; a uniform bound on the moment is what yields coercivity (below).

Suppose the confining weight $`\exp (-a d(x, x_0)^p)` is integrable against $`m`, for some real $`a`
and basepoint $`x_0`. If moreover $`m \ne 0`, then the tilted reference
$`m_a = Z^{-1} \exp (-a d(x, x_0)^p) m` is a probability measure, and for every law $`\mu` with
finite $`p`-moment the change of reference {name}`TauCeti.boltzmannEntropy_tilted` gives

$`\operatorname{Ent}_m(\mu) = \operatorname{klDiv}(\mu, m_a) - a \int d(x, x_0)^p \, d\mu - \log Z`.

The relative entropy $`\operatorname{klDiv}(\mu, m_a)` is weakly lower semicontinuous
({name}`TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`), and on the $`p`-Wasserstein space
the $`p`-moment is continuous ({name}`TauCeti.WassersteinSpace.continuous_lintegral_edist_rpow`).
Hence the Boltzmann entropy is lower semicontinuous on $`P_p(X)` for the $`p`-Wasserstein distance.
The lower-semicontinuity theorem also covers $`m = 0`, where every law has entropy
{lean}`(⊤ : EReal)`.

The same identity gives coercivity once the moment enters with a coefficient $`b \ge a`. Along a set
of laws on which $`\operatorname{Ent}_m(\mu) + b \int d(x, x_0)^p \, d\mu \le C`, the relative
entropy against the fixed probability measure $`m_a` stays bounded, so the set is tight on a
complete separable metric space ({name}`TauCeti.isTightMeasureSet_setOf_klDiv_le`), and for $`b > a`
the $`p`-moments are uniformly bounded. For $`p = 2` and Lebesgue measure on $`\mathbb{R}^n` (any
$`a > 0`) these are the lower semicontinuity and compactness properties of the entropy on which the
Wasserstein gradient-flow theory of the heat and Fokker–Planck equations rests.

## Main results

* {forward}`TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add`: the change-of-reference
  identity on $`P_p(X)`.
* {forward}`TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot`: the entropy of a law with finite
  $`p`-moment is not {lean}`(⊥ : EReal)`. For an additive Haar measure on a finite-dimensional real
  normed space and $`1 \le p < \infty` the integrability condition always holds
  ({forward}`TauCeti.WassersteinSpace.boltzmannEntropy_volume_ne_bot`).
* {forward}`TauCeti.WassersteinSpace.lowerSemicontinuous_boltzmannEntropy`: the Boltzmann entropy is
  lower semicontinuous on the $`p`-Wasserstein space.
* {forward}`TauCeti.WassersteinSpace.isTightMeasureSet_of_boltzmannEntropy_add_le` and
  {forward}`TauCeti.WassersteinSpace.integral_dist_rpow_le_of_boltzmannEntropy_add_le`: sublevel
  sets of $`\operatorname{Ent}_m + b \int d(\cdot, x_0)^p` are tight for $`a \le b`, with bounded
  $`p`-moments for $`a < b`.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, §9.4.
* R. Jordan, D. Kinderlehrer, F. Otto, *The variational formulation of the Fokker–Planck
  equation*, SIAM J. Math. Anal. 29 (1998), 1–17.
-/

public section

noncomputable section

open MeasureTheory Set InformationTheory
open scoped ENNReal NNReal

namespace TauCeti.WassersteinSpace

variable {X : Type*} {p : ℝ≥0∞} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fact (1 ≤ p)]

variable {m : Measure X} {a : ℝ} {x₀ : X}

omit [Fact (1 ≤ p)] in
/-- *Change of reference on $`P_p(X)`.* If $`m \ne 0` and $`\exp (-a d(x, x_0)^p)` is integrable
against {lean}`m`, then for every law {lean}`μ` with finite {lean}`p`-moment,
$`\operatorname{Ent}_m(\mu) = \operatorname{klDiv}(\mu, m_a) - a \int d(x, x_0)^p \, d\mu - \log Z`,
where $`m_a = Z^{-1} \exp (-a d(x, x_0)^p) m` is the tilted reference and
$`Z = \int \exp(-a d(x, x_0)^p) \, dm`. -/
theorem boltzmannEntropy_eq_klDiv_tilted_add
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ p.toReal))) m) [NeZero m]
    (μ : WassersteinSpace p X) :
    boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) =
      (klDiv ((μ : ProbabilityMeasure X) : Measure X)
        (m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal)) : EReal) +
      ((-(a * ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X)) -
        Real.log (∫ x, Real.exp (-(a * dist x x₀ ^ p.toReal)) ∂m) : ℝ) : EReal) := by
  have := isProbabilityMeasure_tilted hm
  have hfμ : Integrable (fun x ↦ -(a * dist x x₀ ^ p.toReal))
      ((μ : ProbabilityMeasure X) : Measure X) :=
    ((integrable_dist_rpow μ x₀).const_mul a).neg
  rw [klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp), boltzmannEntropy_tilted hm hfμ,
    integral_neg, integral_const_mul, probReal_univ, one_mul, sub_eq_add_neg, ← EReal.coe_neg,
    add_assoc, ← EReal.coe_add, add_assoc, ← EReal.coe_add]
  -- The remaining real constant is `a I + (log Z + (-(a I) - log Z)) = 0`.
  ring_nf
  rw [EReal.coe_zero, add_zero]

omit [Fact (1 ≤ p)] in
/-- If $`\exp (-a d(x, x_0)^p)` is integrable against the reference {lean}`m`, the Boltzmann entropy
of a law with finite {lean}`p`-moment is not {lean}`(⊥ : EReal)`, even when {lean}`m` is infinite.
-/
theorem boltzmannEntropy_ne_bot
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ p.toReal))) m)
    (μ : WassersteinSpace p X) :
    boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
  boltzmannEntropy_ne_bot_of_integrable_exp hm ((integrable_dist_rpow μ x₀).const_mul a).neg

omit [Fact (1 ≤ p)] in
/-- A bound $`\operatorname{Ent}_m(\mu) + b \int d(x, x_0)^p \, d\mu \le C` bounds the relative
entropy against the tilted reference and the moment together:
$`\operatorname{klDiv}(\mu, m_a) + (b - a) \int d(x, x_0)^p \, d\mu \le C + \log Z`. -/
private theorem klDiv_ne_top_and_toReal_klDiv_add_le
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ p.toReal))) m) [NeZero m] {b C : ℝ}
    {μ : WassersteinSpace p X}
    (hμ : boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) +
      ((b * ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) : ℝ) : EReal) ≤
        C) :
    klDiv ((μ : ProbabilityMeasure X) : Measure X)
        (m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal)) ≠ ∞ ∧
      (klDiv ((μ : ProbabilityMeasure X) : Measure X)
        (m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal))).toReal +
        (b - a) * ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) ≤
          C + Real.log (∫ x, Real.exp (-(a * dist x x₀ ^ p.toReal)) ∂m) := by
  rw [boltzmannEntropy_eq_klDiv_tilted_add hm] at hμ
  have hne : klDiv ((μ : ProbabilityMeasure X) : Measure X)
      (m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal)) ≠ ∞ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe, EReal.top_add_coe] at hμ
    exact EReal.coe_ne_top C (top_le_iff.1 hμ)
  refine ⟨hne, ?_⟩
  rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hμ
  linarith

omit [Fact (1 ≤ p)] in
/-- *Moment bound on entropy sublevels.* If $`m \ne 0`, $`\exp (-a d(x, x_0)^p)` is integrable
against {lean}`m` and $`b > a`, then $`\operatorname{Ent}_m(\mu) + b \int d(x, x_0)^p \, d\mu \le C`
bounds the {lean}`p`-moment: $`\int d(x, x_0)^p \, d\mu \le (C + \log Z) / (b - a)`, where
$`Z = \int \exp(-a d(x, x_0)^p) \, dm`. -/
theorem integral_dist_rpow_le_of_boltzmannEntropy_add_le
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ p.toReal))) m) [NeZero m] {b C : ℝ}
    (hab : a < b) {μ : WassersteinSpace p X}
    (hμ : boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) +
      ((b * ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) : ℝ) : EReal) ≤
        C) :
    ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) ≤
      (C + Real.log (∫ x, Real.exp (-(a * dist x x₀ ^ p.toReal)) ∂m)) / (b - a) := by
  have h := (klDiv_ne_top_and_toReal_klDiv_add_le hm hμ).2
  rw [le_div_iff₀ (sub_pos.2 hab)]
  linarith [ENNReal.toReal_nonneg (a := klDiv ((μ : ProbabilityMeasure X) : Measure X)
    (m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal)))]

omit [Fact (1 ≤ p)] in
/-- *Tightness of entropy sublevels.* On a complete separable metric space, if $`m \ne 0`,
$`\exp (-a d(x, x_0)^p)` is integrable against {lean}`m` and $`a \le b`, then every set of laws with
finite {lean}`p`-moment along which $`\operatorname{Ent}_m(\mu) + b \int d(x, x_0)^p \, d\mu` is
bounded above is tight. For an infinite reference such as Lebesgue measure, an entropy bound alone
does not give tightness; the moment term is what confines the mass. -/
theorem isTightMeasureSet_of_boltzmannEntropy_add_le [SecondCountableTopology X]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X]
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ p.toReal))) m) [NeZero m] {b C : ℝ}
    (hab : a ≤ b) {S : Set (WassersteinSpace p X)}
    (hS : ∀ μ ∈ S, boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) +
      ((b * ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) : ℝ) : EReal) ≤
        C) :
    IsTightMeasureSet
      ((fun μ : WassersteinSpace p X ↦ ((μ : ProbabilityMeasure X) : Measure X)) '' S) := by
  have := isProbabilityMeasure_tilted hm
  refine (isTightMeasureSet_setOf_klDiv_le
    (ν := m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal)) isTightMeasureSet_singleton
    (ENNReal.ofReal_ne_top (r := C + Real.log (∫ x, Real.exp (-(a * dist x x₀ ^ p.toReal)) ∂m))))
    |>.subset ?_
  rintro _ ⟨μ, hμS, rfl⟩
  obtain ⟨hne, hle⟩ := klDiv_ne_top_and_toReal_klDiv_add_le hm (hS μ hμS)
  have hM : 0 ≤ ∫ x, dist x x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X) :=
    integral_nonneg fun _ ↦ by positivity
  refine ⟨inferInstance, ?_⟩
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg (sub_nonneg.2 hab) hM])

variable [SecondCountableTopology X] [StandardBorelSpace X]

/-- *Lower semicontinuity of the Boltzmann entropy.* If $`\exp (-a d(x, x_0)^p)` is integrable
against the reference {lean}`m` for some real {lean}`a` and basepoint {lean}`x₀`, then for every
exponent $`1 \le p` the Boltzmann entropy $`\mu \mapsto \operatorname{Ent}_m(\mu)` is lower
semicontinuous on the {lean}`p`-Wasserstein space. -/
theorem lowerSemicontinuous_boltzmannEntropy
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ p.toReal))) m) :
    LowerSemicontinuous fun μ : WassersteinSpace p X ↦
      boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) := by
  rcases eq_zero_or_neZero m with rfl | hm0
  · -- Against the zero reference every probability measure has entropy `⊤`.
    have h : ∀ μ : WassersteinSpace p X,
        boltzmannEntropy 0 ((μ : ProbabilityMeasure X) : Measure X) = ⊤ := fun μ ↦
      boltzmannEntropy_of_not_absolutelyContinuous fun h ↦
        IsProbabilityMeasure.ne_zero _ (Measure.absolutelyContinuous_zero_iff.1 h)
    simp_rw [h]
    exact lowerSemicontinuous_const
  have := isProbabilityMeasure_tilted hm
  let R : ProbabilityMeasure X := ⟨m.tilted fun x ↦ -(a * dist x x₀ ^ p.toReal), this⟩
  simp_rw [boltzmannEntropy_eq_klDiv_tilted_add hm]
  refine LowerSemicontinuous.add' ?_ ?_ fun μ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  · have hR : Continuous fun μ : WassersteinSpace p X ↦ ((μ : ProbabilityMeasure X), R) :=
      continuous_toProbabilityMeasure.prodMk continuous_const
    have hkl : LowerSemicontinuous fun μ : WassersteinSpace p X ↦
        klDiv ((μ : ProbabilityMeasure X) : Measure X) (R : Measure X) :=
      lowerSemicontinuous_klDiv_probabilityMeasure.comp hR
    exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hkl
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  · exact (continuous_coe_real_ereal.comp
      (((continuous_integral_dist_rpow x₀).const_mul a).neg.sub
        continuous_const)).lowerSemicontinuous

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [Fact (1 ≤ p)] in
/-- On a finite-dimensional real normed space with an additive Haar measure {name}`volume`, such as
Lebesgue measure on $`\mathbb{R}^n`, every law of finite {lean}`p`-moment with $`1 \le p < \infty`
has Boltzmann entropy relative to {name}`volume` different from {lean}`(⊥ : EReal)`: the weight
$`\exp(-\|x\|^p) \le e \exp(-\|x\|)` is integrable. -/
theorem boltzmannEntropy_volume_ne_bot (hp : 1 ≤ p.toReal) (μ : WassersteinSpace p E) :
    boltzmannEntropy volume ((μ : ProbabilityMeasure E) : Measure E) ≠ ⊥ := by
  refine boltzmannEntropy_ne_bot (a := 1) (x₀ := 0) ?_ μ
  refine ((integrable_exp_neg_mul_norm volume one_pos).const_mul (Real.exp 1)).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp,
    dist_zero_right, one_mul, one_mul]
  -- `‖x‖ - 1 ≤ ‖x‖ ^ p`, trivially for `‖x‖ ≤ 1` and since `‖x‖ ≤ ‖x‖ ^ p` otherwise.
  rcases le_total ‖x‖ 1 with hx | hx
  · linarith [Real.rpow_nonneg (norm_nonneg x) p.toReal]
  · linarith [Real.rpow_one ‖x‖ ▸ Real.rpow_le_rpow_of_exponent_le hx hp]

end Volume

end TauCeti.WassersteinSpace
