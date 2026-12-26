/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Temporal.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacod's likelihood

For a marked temporal point process with marks in $`E`, observed on $`(0, T]`, Jacod's likelihood of
an intensity $`\lambda(t, \omega, z)` against the unit-rate marked Poisson law with mark
distribution $`Q` is

$`L(T) = \exp\left(\int_{(0,T] \times E} \log \lambda \, d\omega\right) \cdot \exp(-\Lambda_T) \cdot \exp(V_T)`

in $`\mathbb{R}\ge0\infty` ({forward}`TauCeti.jacodLikelihood`). Here and below $`ds\, Q(dz)` stands
for the product measure {name}`MeasureTheory.Measure.prod` of nnvolume and $`Q`,
$`\Lambda_T = \int^{-}_{(0,T] \times E} \lambda \, ds\, Q(dz)` is the integrated intensity, with
$`\exp (-\infty) = 0`, and $`V_T` is the mass of $`(0, T] \times E` under $`ds\, Q(dz)`, taken as a
real number (so as $`0` if it is infinite). If $`Q` is s-finite, this mass is $`T Q(E)`
({name}`MeasureTheory.Measure.nnvolume_prod_Ioc`). The definition allows every measure $`Q`, but
Mathlib's product measure is $`0` by convention when $`Q` is not s-finite, and then
$`\Lambda_T = V_T = 0`. Where $`\Lambda_T = \infty` the likelihood is $`0`. Suppose now that
$`\Lambda_T < \infty`.

* If the events of the path in $`(0, T] \times E` form a finite multiset
  $`(T_1, Z_1), \ldots, (T_n, Z_n)`, with multiplicity, the singletons of $`E` are measurable, and
  $`\lambda` is _positive_ at each of these events, then $`L(T)` is the product of the intensities
  at the events times $`\exp (-(\Lambda_T - V_T))` ({forward}`TauCeti.jacodLikelihood_eq_prod_mul`).
  Positivity cannot be dropped: in Lean $`\log 0 = 0`, so an event at which $`\lambda` vanishes
  contributes the factor $`1` to $`L(T)`, not the factor $`0`.
* If the mass of $`(0, T] \times E` under $`ds\, Q(dz)` is finite and $`\lambda` is a.e. measurable
  for $`ds\, Q(dz)` on $`(0, T] \times E`, then $`\Lambda_T - V_T` is the integral
  $`\iint (\lambda - 1) \, ds\, Q(dz)` of the literature. The theorems below are stated with the
  difference $`\Lambda_T - V_T` and do not need these two conditions.

For a constant intensity $`c > 0` and a probability measure $`Q`, the likelihood of a path with
$`N_T < \infty` events in $`(0, T]` is $`c^{N_T} e^{-(c-1)T}`
({forward}`TauCeti.jacodLikelihood_const`).

{forward}`TauCeti.stoppedIntensity` applied to λ and $`T` is the function equal to $`\lambda` up to
time $`T` and to $`1` afterwards. In Girsanov's theorem for point processes it is the intensity of
the law with density $`L(T)` against the unit-rate marked Poisson law with a probability $`Q` as
mark distribution. That theorem, which is not proved here, assumes that $`\lambda` is positive and
predictable for the internal history, that its integral over $`(0, t] \times E` is finite for every
path and every $`t`, and that $`L(T)` has mean one, so that the tilted law is a probability law.

## Main definitions

* {forward}`TauCeti.jacodLikelihood` applied to $`Q`, λ, $`T` and $`\omega` (written ω): Jacod's
  likelihood on $`(0, T]`.
* {forward}`TauCeti.stoppedIntensity` applied to λ and $`T`: the function equal to $`\lambda` up to
  time $`T` and to $`1` afterwards.

## Main results

* {forward}`TauCeti.jacodLikelihood_eq_zero_of_lintegral_eq_top`: the likelihood vanishes where the
  integral of the intensity is infinite.
* {forward}`TauCeti.jacodLikelihood_eq_ofReal_exp`: where it is finite, the likelihood is the
  exponential of $`\int \log \lambda \, d\omega - (\Lambda_T - V_T)`.
* {forward}`TauCeti.jacodLikelihood_eq_prod_mul`: the product form over finitely many events at
  which the intensity is positive.
* {forward}`TauCeti.jacodLikelihood_const`: the likelihood of a positive constant intensity.

## References

* P. Brémaud, _Point Process Calculus in Time and Space_, Springer, 2020, (5.33), p. 198.
* D. J. Daley and D. Vere-Jones, _An Introduction to the Theory of Point Processes_, Vol. I,
  2nd ed., Springer, 2003, Proposition 7.3.III, (7.3.5)–(7.3.6), p. 251.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

/-- *Jacod's likelihood* on $`(0, T]` against the unit-rate marked Poisson law with mark
distribution {lean}`Q`, in $`\mathbb{R}\ge0\infty`:
$`\exp\left(\int \log \lambda \, d\omega\right) \cdot \exp\left(-\int^{-} \lambda \, ds\, Q(dz)\right) \cdot \exp(V)`,
the integrals over $`(0, T] \times E`, where $`ds\, Q(dz)` is the product measure
{lean}`nnvolume.prod Q` and $`V` is the mass of $`(0, T] \times E` under it as a real number ($`0`
if the mass is infinite). For s-finite {lean}`Q` that mass is $`T Q(E)`
({name}`MeasureTheory.Measure.nnvolume_prod_Ioc`). For {lean}`Q` not s-finite Mathlib's product
measure is $`0` by convention, and the last two factors are $`1`.

The likelihood is $`0` on paths where $`\int^{-} \lambda \, ds\, Q(dz) = \infty`. Where that
integral is finite, the events in $`(0, T] \times E` form a finite multiset, and $`\lambda` is
positive at each of them, it is the product of $`\lambda` over these events times
$`\exp\left(-\left(\operatorname{toReal}\left(\int^{-} \lambda \, ds\, Q(dz)\right) - V\right)\right)`
if the singletons of {lean}`E` are measurable, see {forward}`TauCeti.jacodLikelihood_eq_prod_mul`.
The positivity is needed: since {lean}`Real.log 0 = 0`, an event at which $`\lambda` vanishes
contributes the factor $`1`. -/
def jacodLikelihood (Q : Measure E) (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0)
    (T : ℝ≥0) (ω : TemporalPointMeasure E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∫ q in Set.Ioc 0 T ×ˢ Set.univ, Real.log (lam (q.1, ω, q.2))
      ∂(ω : Measure (ℝ≥0 × E)))) *
    ENNReal.expNeg (∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)) *
    ENNReal.ofReal (Real.exp ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal)

/-- Unfolds {name}`TauCeti.jacodLikelihood`. -/
theorem jacodLikelihood_def (Q : Measure E) (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0)
    (T : ℝ≥0) (ω : TemporalPointMeasure E) :
    jacodLikelihood Q lam T ω =
      ENNReal.ofReal (Real.exp (∫ q in Set.Ioc 0 T ×ˢ Set.univ, Real.log (lam (q.1, ω, q.2))
          ∂(ω : Measure (ℝ≥0 × E)))) *
        ENNReal.expNeg (∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2)
          ∂(nnvolume.prod Q)) *
        ENNReal.ofReal (Real.exp ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal) :=
  (rfl)

/-- The intensity $`\lambda` stopped at {lean}`T`: the function equal to $`\lambda` up to time
{lean}`T` and to $`1` afterwards. -/
def stoppedIntensity (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0) (T : ℝ≥0)
    (q : ℝ≥0 × TemporalPointMeasure E × E) : ℝ≥0∞ :=
  if q.1 ≤ T then lam q else 1

/-- Unfolds {name}`TauCeti.stoppedIntensity`. -/
theorem stoppedIntensity_def (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0) (T : ℝ≥0)
    (q : ℝ≥0 × TemporalPointMeasure E × E) :
    stoppedIntensity lam T q = if q.1 ≤ T then (lam q : ℝ≥0∞) else 1 :=
  (rfl)

/-- Up to time {lean}`T` the stopped intensity is $`\lambda`. -/
@[simp] theorem stoppedIntensity_of_le {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
    {q : ℝ≥0 × TemporalPointMeasure E × E} (h : q.1 ≤ T) : stoppedIntensity lam T q = lam q := by
  simp [stoppedIntensity, h]

/-- After time {lean}`T` the stopped intensity is $`1`. -/
@[simp] theorem stoppedIntensity_of_lt {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
    {q : ℝ≥0 × TemporalPointMeasure E × E} (h : T < q.1) : stoppedIntensity lam T q = 1 := by
  simp [stoppedIntensity, h.not_ge]

variable {Q : Measure E} {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
  {ω : TemporalPointMeasure E}

/-- Jacod's likelihood is finite even when the integrated intensity is infinite. -/
@[simp] theorem jacodLikelihood_ne_top : jacodLikelihood Q lam T ω ≠ ∞ := by
  rw [jacodLikelihood_def]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    ENNReal.ofReal_ne_top

/-- Where the integral of the intensity over $`(0, T] \times E` is infinite, the likelihood is $`0`.
-/
theorem jacodLikelihood_eq_zero_of_lintegral_eq_top
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) = ∞) :
    jacodLikelihood Q lam T ω = 0 := by
  simp [jacodLikelihood, h]

/-- Where the integral of the intensity over $`(0, T] \times E` is finite, the likelihood is the
exponential of
$`\int \log \lambda \, d\omega - \left(\operatorname{toReal}\left(\int^{-} \lambda \, ds\, Q(dz)\right) - V\right)`,
where $`V` is the mass of $`(0, T] \times E` under $`ds\, Q(dz)` as a real number ($`0` if the mass
is infinite). So the exponent is the real logarithm of
$`\operatorname{toReal}(\operatorname{jacodLikelihood}(Q, \lambda, T, \omega))`. If that mass is
finite and $`\lambda` is a.e. measurable for $`ds\, Q(dz)` on $`(0, T] \times E`, the difference in
brackets is the real integral of $`\lambda - 1`.

The exponent is the log-likelihood of statistics only under the conditions that make
{name}`jacodLikelihood` a density at the observed path, in particular that there are finitely many
events in $`(0, T] \times E` and that $`\lambda` is positive at each of them: since
{lean}`Real.log 0 = 0`, an event at which $`\lambda` vanishes contributes $`0` to the exponent, not
$`-\infty`. -/
theorem jacodLikelihood_eq_ofReal_exp
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) ≠ ∞) :
    jacodLikelihood Q lam T ω = ENNReal.ofReal (Real.exp
      ((∫ q in Set.Ioc 0 T ×ˢ Set.univ, Real.log (lam (q.1, ω, q.2)) ∂(ω : Measure (ℝ≥0 × E))) -
        ((∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)).toReal -
          ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal))) := by
  rw [jacodLikelihood, ENNReal.ofReal_exp_mul_expNeg _ h,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- *The product form of Jacod's likelihood.* If the events of {lean}`ω` in $`(0, T] \times E` are
the elements of a multiset {lean}`s`, the intensity is positive at them and its integral over
$`(0, T] \times E` is finite, then the likelihood is the product of the intensities at the events
times
$`\exp\left(-\left(\operatorname{toReal}\left(\int^{-} \lambda \, ds\, Q(dz)\right) - V\right)\right)`,
where $`V` is the mass of $`(0, T] \times E` under $`ds\, Q(dz)` as a real number ($`0` if the mass
is infinite). If that mass is finite and $`\lambda` is a.e. measurable for $`ds\, Q(dz)` on
$`(0, T] \times E`, the second factor is $`\exp\left(-\iint (\lambda - 1) \, ds\, Q(dz)\right)`.
-/
theorem jacodLikelihood_eq_prod_mul [MeasurableSingletonClass E] {s : Multiset (ℝ≥0 × E)}
    (hω : (ω : Measure (ℝ≥0 × E)).restrict (Set.Ioc 0 T ×ˢ Set.univ) =
      (s.map Measure.dirac).sum)
    (hpos : ∀ x ∈ s, 0 < lam (x.1, ω, x.2))
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) ≠ ∞) :
    jacodLikelihood Q lam T ω = (s.map fun x ↦ (lam (x.1, ω, x.2) : ℝ≥0∞)).prod *
      ENNReal.ofReal (Real.exp
        (-((∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)).toReal -
          ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal))) := by
  have hprod : Real.exp (s.map fun x ↦ Real.log (lam (x.1, ω, x.2))).sum =
      ((s.map fun x ↦ lam (x.1, ω, x.2)).prod : ℝ≥0) := by
    rw [Real.exp_multiset_sum, NNReal.coe_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x hx ↦
      Real.exp_log (NNReal.coe_pos.2 (hpos x hx)))
  rw [jacodLikelihood_eq_ofReal_exp h, hω, Multiset.integral_sum_map_dirac]
  rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hprod,
    ENNReal.ofReal_coe_nnreal]
  congr 1
  -- `ENNReal.ofNNRealHom` is the coercion `ℝ≥0 → ℝ≥0∞` bundled as a ring homomorphism: both are
  -- `WithTop.some` (`ENNReal.coe_ofNNRealHom`).
  have hcoe : ⇑ENNReal.ofNNRealHom = ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.coe_ofNNRealHom
  simpa only [Multiset.map_map, hcoe, Function.comp_def] using
    map_multiset_prod ENNReal.ofNNRealHom (s.map fun x ↦ lam (x.1, ω, x.2))

/-- *The likelihood of a constant intensity.* For a constant intensity $`c > 0` and a finite mark
measure {lean}`Q`, the likelihood on $`(0, T]` of a path with {lean}`n` events there is
$`c^n e^{-(c - 1) T Q(E)}`; for a probability measure {lean}`Q` this is $`c^{N_T} e^{-(c - 1) T}`.
-/
theorem jacodLikelihood_const [IsFiniteMeasure Q] {c : ℝ≥0} (hc : 0 < c) {n : ℕ}
    (hn : (ω : Measure (ℝ≥0 × E)) (Set.Ioc 0 T ×ˢ Set.univ) = n) :
    jacodLikelihood Q (fun _ ↦ c) T ω =
      (c : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp (-(((c : ℝ) - 1) * T * Q.real univ))) := by
  have hfin : ∫⁻ _ in Set.Ioc 0 T ×ˢ Set.univ, (c : ℝ≥0∞) ∂(nnvolume.prod Q) ≠ ∞ := by
    rw [setLIntegral_const, Measure.nnvolume_prod_Ioc, tsub_zero]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (measure_ne_top Q univ))
  rw [jacodLikelihood_eq_ofReal_exp (lam := fun _ ↦ c) (ω := ω) hfin]
  simp only [setLIntegral_const, Measure.nnvolume_prod_Ioc, tsub_zero, setIntegral_const,
    measureReal_def, hn]
  have hpow : (c : ℝ≥0∞) ^ n = ENNReal.ofReal (Real.exp (n * Real.log c)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (NNReal.coe_pos.2 hc),
      ENNReal.ofReal_pow c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast, smul_eq_mul]
  ring

end TauCeti
