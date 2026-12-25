/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Projection
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SchroedingerSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The dynamic Schrödinger problem

Let $`R` be a finite reference measure on a measurable space $`\Omega` and let
$`e : \Omega \to X \times Y` be a measurable map. The _dynamic Schrödinger problem_ minimises the
relative entropy $`\operatorname{klDiv}(P, R)` over the measures $`P` on $`\Omega` under which $`e`
has a law coupling two prescribed measures $`\mu` and $`\nu`. Its value is
$`\operatorname{dynamicSchroedingerValue}(R, e, \mu, \nu)`.

The motivating instance is path space: $`\Omega = C(I, X)`, $`R` the law of a reference process,
such as Brownian motion, and $`e \gamma = (\gamma 0, \gamma 1)` the pair of endpoints, so that
{name}`MeasureTheory.Measure.map` of $`P` along $`e` is $`\operatorname{endpointLaw}(P)`. The
problem then asks for the law of a process with prescribed initial and final laws that is closest to
the reference process in relative entropy. Nothing here uses this structure of $`\Omega`: only the
endpoint map enters.

The dynamic problem reduces to the static Schrödinger problem {name}`TauCeti.schroedingerValue` for
the endpoint law $`\operatorname{map}(e, R)` of the reference measure. For every $`P`, the data
processing inequality gives
$`\operatorname{klDiv}(\operatorname{map}(e, P), \operatorname{map}(e, R)) \le \operatorname{klDiv}(P, R)`.
Conversely, for every coupling $`\pi` with $`\pi \ll \operatorname{map}(e, R)`, reweighting $`R`
along $`e` by the density $`d\pi/d(e_+R)` gives the measure $`\operatorname{fitLaw}(R, e, \pi)`,
which has endpoint law $`\pi` and relative entropy
$`\operatorname{klDiv}(\pi, \operatorname{map}(e, R))`; a coupling that is not absolutely continuous
with respect to {name}`MeasureTheory.Measure.map` of $`R` along $`e` has infinite relative entropy
and so only contributes the trivial bound $`\infty`. So the two values agree, and the dynamic
minimiser is the reweighting of $`R` by the static minimiser $`\pi`: its density against $`R` is
$`d\pi/d(e_+R)(e(\omega))`, a function of the endpoints alone. Informally, on a path space where the
reference process admits regular conditional laws given its endpoints, this says that the optimal
process is the mixture, under the optimal endpoint coupling, of the bridges of the reference
process; no such disintegration is formalised here. When $`\pi` has the product density
$`\exp (\varphi(x) + \psi(y))` against {name}`MeasureTheory.Measure.map` of $`R` along $`e`, the
dynamic minimiser factorises as $`\exp (\varphi(X_0)) \exp (\psi(X_1)) R`, a product of functions of
the initial and of the final point.

## Main definitions

* $`\operatorname{dynamicSchroedingerValue}(R, e, \mu, \nu)`: the infimum of
  $`\operatorname{klDiv}(P, R)` over the measures $`P` on $`\Omega` such that
  {name}`MeasureTheory.Measure.map` of $`P` along $`e` couples $`\mu` and $`\nu`.

## Main statements

* {forward}`TauCeti.dynamicSchroedingerValue_eq_schroedingerValue`: the dynamic value equals the
  static value of the endpoint law {name}`MeasureTheory.Measure.map` of $`R` along $`e`.
* {forward}`TauCeti.IsCoupling.klDiv_fitLaw_eq_dynamicSchroedingerValue`: reweighting $`R` by a
  static minimiser attains the dynamic value.
* {forward}`TauCeti.klDiv_eq_dynamicSchroedingerValue_iff`: a feasible $`P` is a dynamic minimiser
  exactly when its endpoint law is a static minimiser and $`P` is the reweighting of $`R` by that
  law.
* {forward}`TauCeti.existsUnique_isCoupling_map_klDiv_eq_dynamicSchroedingerValue`: a finite dynamic
  value is attained by exactly one measure.
* {forward}`TauCeti.rnDeriv_ae_eq_rnDeriv_map_comp_of_klDiv_eq_dynamicSchroedingerValue`: the
  density of the dynamic minimiser $`P` against $`R` is $`d(e_+P)/d(e_+R) \circ e`.
* {forward}`TauCeti.klDiv_withDensity_exp_add_comp_eq_dynamicSchroedingerValue`: if the static
  problem has a solution with density $`\exp (\varphi(x) + \psi(y))`, for integrable potentials,
  then the measure with density $`\exp(\varphi(e(\omega)_1) + \psi(e(\omega)_2))` against $`R` is
  the dynamic minimiser.
* {forward}`TauCeti.exists_klDiv_withDensity_exp_add_comp_eq_dynamicSchroedingerValue`: when the
  endpoint law of $`R` has a bounded log-density against $`\mu \times \nu`, such bounded potentials
  exist.

## References

* C. Léonard, *A survey of the Schrödinger problem and some of its connections with optimal
  transport*, Discrete Contin. Dyn. Syst. 34 (2014), 1533–1574, Section 2, for the
  reduction of the dynamic problem to the static one and the form of the dynamic minimiser.
* H. Föllmer, _Random fields and diffusion processes_, École d'Été de Probabilités de Saint-Flour
  XV–XVII, Lecture Notes in Math. 1362, Springer, 1988, for the dynamic problem on path space.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {R P : Measure Ω} {e : Ω → X × Y} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
  {a : ℝ≥0∞}

/-- The value of the dynamic Schrödinger problem with reference measure {lean}`R` on {lean}`Ω` and
endpoint map $`e : \Omega \to X \times Y`: the infimum of the relative entropy
{forward_lean}`klDiv P R` over the measures $`P` on {lean}`Ω` such that the law
$`\operatorname{map}(e, P)` of {lean}`e` couples {lean}`μ` and {lean}`ν`. It is $`\infty` when no
such $`P` has finite relative entropy. -/
def dynamicSchroedingerValue (R : Measure Ω) (e : Ω → X × Y) (μ : Measure X) (ν : Measure Y) :
    ℝ≥0∞ :=
  ⨅ (P : Measure Ω) (_ : IsCoupling (P.map e) μ ν), klDiv P R

/-- The dynamic Schrödinger value as the infimum of the relative entropies of all feasible
measures. -/
theorem dynamicSchroedingerValue_def :
    dynamicSchroedingerValue R e μ ν =
      ⨅ (P : Measure Ω) (_ : IsCoupling (P.map e) μ ν), klDiv P R :=
  (rfl)

/-- Every feasible measure bounds the dynamic Schrödinger value from above. -/
theorem dynamicSchroedingerValue_le_klDiv (hP : IsCoupling (P.map e) μ ν) (R : Measure Ω) :
    dynamicSchroedingerValue R e μ ν ≤ klDiv P R :=
  iInf₂_le P hP

/-- A bound valid on every feasible measure bounds the dynamic Schrödinger value from below. -/
theorem le_dynamicSchroedingerValue
    (h : ∀ P : Measure Ω, IsCoupling (P.map e) μ ν → a ≤ klDiv P R) :
    a ≤ dynamicSchroedingerValue R e μ ν :=
  le_iInf₂ h

/-- The dynamic Schrödinger value is below a threshold exactly when some feasible measure is. -/
theorem dynamicSchroedingerValue_lt_iff :
    dynamicSchroedingerValue R e μ ν < a ↔ ∃ P, IsCoupling (P.map e) μ ν ∧ klDiv P R < a := by
  simp only [dynamicSchroedingerValue, iInf_lt_iff, exists_prop]

/-- A measure whose endpoint law couples a finite measure is finite. -/
private theorem isFiniteMeasure_of_isCoupling_map [IsFiniteMeasure μ] (he : Measurable e)
    (hP : IsCoupling (P.map e) μ ν) : IsFiniteMeasure P :=
  have := hP.isFiniteMeasure
  Measure.isFiniteMeasure_of_map he.aemeasurable

/-- *Data processing bound.* The static Schrödinger value of the endpoint law of {lean}`R` is at
most the dynamic value: the endpoint law of a feasible measure is a coupling, and its relative
entropy is at most that of the measure. -/
theorem schroedingerValue_map_le_dynamicSchroedingerValue [IsFiniteMeasure μ] [IsFiniteMeasure R]
    (he : Measurable e) : schroedingerValue (R.map e) μ ν ≤ dynamicSchroedingerValue R e μ ν :=
  le_dynamicSchroedingerValue fun P hP ↦
    have := isFiniteMeasure_of_isCoupling_map he hP
    (schroedingerValue_le_klDiv hP _).trans (klDiv_map_le P R he)

/-- Every coupling {lean}`π` bounds the dynamic Schrödinger value by {lean}`klDiv π (R.map e)`: when
this is finite, {lean}`π` is the endpoint law of the reweighted measure {lean}`R.fitLaw e π`, which
lies at exactly this relative entropy from {lean}`R`. -/
theorem IsCoupling.dynamicSchroedingerValue_le_klDiv_map [IsFiniteMeasure μ] [IsFiniteMeasure R]
    (hπ : IsCoupling π μ ν) (he : Measurable e) :
    dynamicSchroedingerValue R e μ ν ≤ klDiv π (R.map e) := by
  have := hπ.isFiniteMeasure
  by_cases hac : π ≪ R.map e
  · rw [← klDiv_fitLaw he hac]
    refine dynamicSchroedingerValue_le_klDiv ?_ R
    rwa [Measure.map_fitLaw_of_absolutelyContinuous he hac]
  · rw [klDiv_of_not_ac hac]
    exact le_top

/-- *The dynamic Schrödinger problem reduces to the static one.* For a finite source measure and
a finite reference measure, the dynamic value equals the static Schrödinger value of the endpoint
law {lean}`R.map e`. -/
theorem dynamicSchroedingerValue_eq_schroedingerValue [IsFiniteMeasure μ] [IsFiniteMeasure R]
    (he : Measurable e) :
    dynamicSchroedingerValue R e μ ν = schroedingerValue (R.map e) μ ν :=
  le_antisymm (le_schroedingerValue fun _ hπ ↦ hπ.dynamicSchroedingerValue_le_klDiv_map he)
    (schroedingerValue_map_le_dynamicSchroedingerValue he)

/-- *The reweighted reference measure is a dynamic minimiser.* If a coupling {lean}`π` attains a
finite static Schrödinger value for the endpoint law of {lean}`R`, then {lean}`R.fitLaw e π`, the
measure {lean}`R` reweighted by $`d\pi/d(e_+R) \circ e`, attains the dynamic value. It is feasible,
since its endpoint law is {lean}`π` by
{name}`MeasureTheory.Measure.map_fitLaw_of_absolutelyContinuous`.
-/
theorem IsCoupling.klDiv_fitLaw_eq_dynamicSchroedingerValue [IsFiniteMeasure μ]
    [IsFiniteMeasure R] (hπ : IsCoupling π μ ν) (he : Measurable e)
    (hπval : klDiv π (R.map e) = schroedingerValue (R.map e) μ ν)
    (h : schroedingerValue (R.map e) μ ν ≠ ∞) :
    klDiv (R.fitLaw e π) R = dynamicSchroedingerValue R e μ ν := by
  have := hπ.isFiniteMeasure
  rw [klDiv_fitLaw he (klDiv_ne_top_iff.1 (hπval ▸ h)).1, hπval,
    dynamicSchroedingerValue_eq_schroedingerValue he]

/-- *Characterisation of the dynamic minimiser.* Let the dynamic value be finite. A measure
{lean}`P` whose endpoint law couples {lean}`μ` and {lean}`ν` attains it exactly when its endpoint
law attains the static Schrödinger value of {lean}`R.map e` and {lean}`P` is the reweighting
{lean}`R.fitLaw e (P.map e)` of {lean}`R` by $`d(e_+P)/d(e_+R) \circ e`, so that the density of
{lean}`P` against {lean}`R` depends only on the endpoints. -/
theorem klDiv_eq_dynamicSchroedingerValue_iff [IsFiniteMeasure μ] [IsFiniteMeasure R]
    (he : Measurable e) (hP : IsCoupling (P.map e) μ ν) (h : dynamicSchroedingerValue R e μ ν ≠ ∞) :
    klDiv P R = dynamicSchroedingerValue R e μ ν ↔
      klDiv (P.map e) (R.map e) = schroedingerValue (R.map e) μ ν ∧ P = R.fitLaw e (P.map e) := by
  have := isFiniteMeasure_of_isCoupling_map he hP
  have hS := dynamicSchroedingerValue_eq_schroedingerValue (R := R) (μ := μ) (ν := ν) he
  constructor
  · intro hPval
    -- By data processing the endpoint law is a static minimiser, and so its reweighting of `R`
    -- has the same relative entropy as `P`; uniqueness of the projection identifies them.
    have hstatic : klDiv (P.map e) (R.map e) = schroedingerValue (R.map e) μ ν :=
      le_antisymm ((klDiv_map_le P R he).trans (hPval.trans hS).le)
        (schroedingerValue_le_klDiv hP _)
    have hac : P.map e ≪ R.map e := (klDiv_ne_top_iff.1 (hstatic ▸ hS ▸ h)).1
    refine ⟨hstatic, eq_fitLaw_of_klDiv_le he rfl ?_ (hPval ▸ h)⟩
    rw [klDiv_fitLaw he hac, hstatic, hPval, hS]
  · rintro ⟨hstatic, hfit⟩
    have hac : P.map e ≪ R.map e := (klDiv_ne_top_iff.1 (hstatic ▸ hS ▸ h)).1
    calc klDiv P R = klDiv (R.fitLaw e (P.map e)) R := congrArg (klDiv · R) hfit
      _ = dynamicSchroedingerValue R e μ ν := by rw [klDiv_fitLaw he hac, hstatic, hS]

/-- *Existence and uniqueness of the dynamic Schrödinger minimiser.* For a finite source measure
and a finite reference measure, a finite dynamic value is attained by exactly one measure. It is
the reweighting of {lean}`R` by the static Schrödinger minimiser
({name}`TauCeti.IsCoupling.klDiv_fitLaw_eq_dynamicSchroedingerValue`). -/
theorem existsUnique_isCoupling_map_klDiv_eq_dynamicSchroedingerValue [IsFiniteMeasure μ]
    [IsFiniteMeasure R] (he : Measurable e) (h : dynamicSchroedingerValue R e μ ν ≠ ∞) :
    ∃! P, IsCoupling (P.map e) μ ν ∧ klDiv P R = dynamicSchroedingerValue R e μ ν := by
  have hS := dynamicSchroedingerValue_eq_schroedingerValue (R := R) (μ := μ) (ν := ν) he
  obtain ⟨π, hπ, hπval⟩ := exists_isCoupling_klDiv_eq_schroedingerValue (hS ▸ h)
  have := hπ.isFiniteMeasure
  have hmap : (R.fitLaw e π).map e = π :=
    Measure.map_fitLaw_of_absolutelyContinuous he (klDiv_ne_top_iff.1 (hπval ▸ hS ▸ h)).1
  refine ⟨R.fitLaw e π, ⟨by rwa [hmap], hπ.klDiv_fitLaw_eq_dynamicSchroedingerValue he hπval
    (hS ▸ h)⟩, fun P ⟨hP, hPval⟩ ↦ ?_⟩
  obtain ⟨hstatic, hfit⟩ := (klDiv_eq_dynamicSchroedingerValue_iff he hP h).1 hPval
  rwa [hP.eq_of_klDiv_eq_schroedingerValue hπ hstatic hπval (hS ▸ h)] at hfit

/-- *The density of the dynamic minimiser.* If {lean}`P` attains a finite dynamic value, its density
against {lean}`R` is the density of its endpoint law against that of {lean}`R`, evaluated at the
endpoints: $`dP/dR = d(e_+P)/d(e_+R) \circ e`, {lean}`R`-almost everywhere. -/
theorem rnDeriv_ae_eq_rnDeriv_map_comp_of_klDiv_eq_dynamicSchroedingerValue [IsFiniteMeasure μ]
    [IsFiniteMeasure R] (he : Measurable e) (hP : IsCoupling (P.map e) μ ν)
    (hPval : klDiv P R = dynamicSchroedingerValue R e μ ν)
    (h : dynamicSchroedingerValue R e μ ν ≠ ∞) :
    P.rnDeriv R =ᵐ[R] fun ω ↦ (P.map e).rnDeriv (R.map e) (e ω) := by
  have hfit := ((klDiv_eq_dynamicSchroedingerValue_iff he hP h).1 hPval).2
  have hdens := Measure.rnDeriv_fitLaw (π := R) (μ := P.map e) he
  rwa [← hfit] at hdens

/-! ### Factorisation through Schrödinger potentials -/

section Potentials

variable {φ : X → ℝ} {ψ : Y → ℝ}

/-- *Factorisation of the dynamic minimiser.* If the coupling of {lean}`μ` and {lean}`ν` with
density $`\exp (\varphi(x) + \psi(y))` against the endpoint law of {lean}`R` exists, for measurable
potentials $`\varphi \in L^1(\mu)` and $`\psi \in L^1(\nu)`, then the measure with density
$`\exp(\varphi(e(\omega)_1) + \psi(e(\omega)_2))` against {lean}`R`, whose endpoint law is this
coupling, attains the dynamic value. On path space its density is the product
$`\exp(\varphi(\gamma(0))) \cdot \exp(\psi(\gamma(1)))` of a function of the initial point and a
function of the final point. -/
theorem klDiv_withDensity_exp_add_comp_eq_dynamicSchroedingerValue [IsFiniteMeasure μ]
    [IsFiniteMeasure R] (he : Measurable e)
    (hπ : IsCoupling ((R.map e).withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)))
      μ ν)
    (hφ : Measurable φ) (hψ : Measurable ψ) (hφi : Integrable φ μ) (hψi : Integrable ψ ν) :
    klDiv (R.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (φ (e ω).1 + ψ (e ω).2))) R =
      dynamicSchroedingerValue R e μ ν := by
  have hfit : R.fitLaw e ((R.map e).withDensity fun z ↦
      ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) =
      R.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (φ (e ω).1 + ψ (e ω).2)) :=
    Measure.fitLaw_withDensity he (by fun_prop)
  have hval := hπ.klDiv_eq_schroedingerValue_of_eq_withDensity rfl hφ hψ hφi hψi
  have hfin : schroedingerValue (R.map e) μ ν ≠ ∞ := by
    rw [schroedingerValue_eq_ofReal_of_eq_withDensity hπ rfl hφ hψ hφi hψi]
    exact ENNReal.ofReal_ne_top
  rw [← hfit, hπ.klDiv_fitLaw_eq_dynamicSchroedingerValue he hval hfin]

/-- *The dynamic minimiser for a bounded endpoint kernel.* Let {lean}`μ` and {lean}`ν` be finite
measures of equal mass, and let the endpoint law of the reference measure {lean}`R` have density
$`\exp g` against {lean}`μ.prod ν`, for a bounded measurable {lean}`g`. Then there are bounded
measurable potentials $`\varphi` and $`\psi` such that the measure with density
$`\exp(\varphi(e(\omega)_1) + \psi(e(\omega)_2))` against {lean}`R` is feasible for the dynamic
problem and attains its value, so that it is the dynamic minimiser. -/
theorem exists_klDiv_withDensity_exp_add_comp_eq_dynamicSchroedingerValue [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ univ = ν univ) (he : Measurable e)
    {g : X × Y → ℝ} {M : ℝ} (hg : Measurable g) (hgM : ∀ z, |g z| ≤ M)
    (hR : R.map e = (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (Real.exp (g z))) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ) (C : ℝ), Measurable φ ∧ Measurable ψ ∧ (∀ x, |φ x| ≤ C) ∧
      (∀ y, |ψ y| ≤ C) ∧
      IsCoupling ((R.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (φ (e ω).1 + ψ (e ω).2))).map e)
        μ ν ∧
      klDiv (R.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (φ (e ω).1 + ψ (e ω).2))) R =
        dynamicSchroedingerValue R e μ ν := by
  obtain ⟨φ, ψ, C, hφ, hψ, hφC, hψC, hσ⟩ :=
    exists_isCoupling_withDensity_exp_add_of_eq_withDensity hμν hg hgM hR
  -- The reference measure is finite, since its endpoint law has a bounded density.
  have : IsFiniteMeasure (R.map e) := hR ▸ isFiniteMeasure_withDensity_ofReal_exp
    (ae_of_all _ fun z ↦ (abs_le.1 (hgM z)).2)
  have : IsFiniteMeasure R := Measure.isFiniteMeasure_of_map he.aemeasurable
  have hφi : Integrable φ μ :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun x ↦ hφC x)
  have hψi : Integrable ψ ν :=
    Integrable.of_bound hψ.aestronglyMeasurable C (ae_of_all _ fun y ↦ hψC y)
  have hmap : (R.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (φ (e ω).1 + ψ (e ω).2))).map e =
      (R.map e).withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) :=
    Measure.map_withDensity_eq_withDensity (jac := 1) he.aemeasurable aemeasurable_const
      (by fun_prop) (by simp) (by simp)
  exact ⟨φ, ψ, C, hφ, hψ, hφC, hψC, by rwa [hmap],
    klDiv_withDensity_exp_add_comp_eq_dynamicSchroedingerValue he hσ hφ hψ hφi hψi⟩

end Potentials

end TauCeti
