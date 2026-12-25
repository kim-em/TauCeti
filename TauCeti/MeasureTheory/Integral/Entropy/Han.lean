/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pi
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Han's inequality for relative entropies

Let $`P = \bigotimes_i P_i` be a product of $`n` probability measures and $`Q` a probability measure
on the product. For each coordinate $`i` let $`Q^{(i)}` and $`P^{(i)}` be the marginals on all
coordinates but $`i`. *Han's inequality* states
$`\sum_i D(Q^{(i)} \| P^{(i)}) \le (n - 1) D(Q \| P)`. It is stated in $`\mathbb{R}\ge0\infty`,
which avoids dividing by $`n - 1`; for $`n = 1` both sides are $`0`, since the marginals live on a
point, and when $`D(Q \| P) = \infty` and $`n \ge 2` the right side is $`\infty`.

For $`D(Q \| P) < \infty` let $`g = dQ/dP`. Its partial integral $`g_i` over coordinate $`i` is the
conditional expectation of $`g` given the other coordinates
({name}`TauCeti.condExp_comap_restrict_ae_eq`), so
$`D(Q^{(i)} \| P^{(i)}) = \int g_i \log g_i \, dP`
({forward}`MeasureTheory.Measure.toReal_klDiv_map_restrict`), while
$`D(Q \| P) = \int g \log g \, dP` is the entropy of $`g`. The subadditivity of entropy
({name}`TauCeti.entropy_pi_le_sum_integral`) bounds it by
$`\sum_i \left(\int g \log g \, dP - \int g_i \log g_i \, dP\right)`, which rearranges to Han's
inequality. No disintegration is needed, so the coordinate spaces are arbitrary measurable spaces.

## Main results

* {forward}`MeasureTheory.Measure.toReal_klDiv_map_restrict`: the relative entropy of the marginals
  on all coordinates but $`i` is $`\int \operatorname{klFun}(g_i) \, dP`.
* {forward}`MeasureTheory.Measure.klDiv_map_restrict_le`: it is at most $`D(Q \| P)`.
* {forward}`MeasureTheory.Measure.sum_toReal_klDiv_map_restrict_le`: Han's inequality in real form,
  for $`D(Q \| P) < \infty`.
* {forward}`MeasureTheory.Measure.sum_klDiv_map_restrict_le`: *Han's inequality for relative
  entropies*.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), Theorem 4.9, p. 92 (for countable spaces), and
  p. 105.
-/

public section

open MeasureTheory InformationTheory Real Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

/-- *The relative entropy of marginals.* For a finite measure $`Q \ll P = \bigotimes_j P_j` on a
product of probability spaces, the relative entropy of the marginals of {lean}`Q` and {lean}`P` on
the coordinates other than {lean}`i` is $`\int \operatorname{klFun}(g_i) \, dP`, where
$`g_i(x) = \int (dQ/dP)(\operatorname{update}(x, i, y)) \, dP_i(y)` integrates the density over
coordinate {lean}`i`. -/
theorem toReal_klDiv_map_restrict [DecidableEq ι] (Q : Measure (∀ i, α i)) [IsFiniteMeasure Q]
    (hQ : Q ≪ Measure.pi P) (i : ι) :
    (klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val)).toReal =
      ∫ x, klFun (∫ y, (Q.rnDeriv (Measure.pi P) (update x i y)).toReal ∂P i)
        ∂Measure.pi P := by
  have hr : Measurable (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  -- `Embedding.subtype` composes to the restriction map by definition.
  have hmp : MeasurePreserving (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) (Measure.pi P)
      (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) :=
    TauCeti.measurePreserving_pi_comp_embedding P (Embedding.subtype (· ≠ i))
  rw [← hmp.map_eq, toReal_klDiv_map_of_ac hQ hr]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.condExp_comap_restrict_ae_eq P i (integrable_toReal_rnDeriv (μ := Q))]
    with x hx using by rw [hx]

/-- *Data processing for marginals.* The relative entropy of the marginals of {lean}`Q` and
$`P = \bigotimes_j P_j` on the coordinates other than {lean}`i` is at most $`D(Q \| P)`. -/
theorem klDiv_map_restrict_le [DecidableEq ι] (Q : Measure (∀ i, α i)) [IsFiniteMeasure Q]
    (i : ι) :
    klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) ≤ klDiv Q (Measure.pi P) := by
  -- `Embedding.subtype` composes to the restriction map by definition.
  have hmp : MeasurePreserving (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) (Measure.pi P)
      (Measure.pi fun j : {j // j ≠ i} ↦ P j.val) :=
    TauCeti.measurePreserving_pi_comp_embedding P (Embedding.subtype (· ≠ i))
  exact hmp.map_eq ▸ klDiv_map_le Q (Measure.pi P) hmp.measurable

/-- *Han's inequality, real form.* For a probability measure {lean}`Q` on a product
$`P = \bigotimes_i P_i` of $`n` probability measures with $`D(Q \| P) < \infty`, the relative
entropies of the marginals on all coordinates but one satisfy
$`\sum_i D(Q^{(i)} \| P^{(i)}) \le (n - 1) D(Q \| P)` as real numbers. -/
theorem sum_toReal_klDiv_map_restrict_le [DecidableEq ι] (Q : Measure (∀ i, α i))
    [IsProbabilityMeasure Q] (hD : klDiv Q (Measure.pi P) ≠ ∞) :
    ∑ i, (klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi fun j : {j // j ≠ i} ↦ P j.val)).toReal ≤
      ((Fintype.card ι : ℝ) - 1) * (klDiv Q (Measure.pi P)).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hD
  -- The density `g = dQ/dP` and its partial integrals `G i` over one coordinate.
  set g : (∀ i, α i) → ℝ := fun x ↦ (Q.rnDeriv (Measure.pi P) x).toReal
  have hgi : Integrable g (Measure.pi P) := integrable_toReal_rnDeriv
  have hg1 : ∫ x, g x ∂Measure.pi P = 1 := by rw [integral_toReal_rnDeriv hac, probReal_univ]
  have hglog : Integrable (fun x ↦ g x * log (g x)) (Measure.pi P) :=
    (integrable_rnDeriv_mul_log_iff hac).2 hint
  set G : ι → (∀ i, α i) → ℝ := fun i x ↦ ∫ y, g (update x i y) ∂P i
  have hG1 (i : ι) : ∫ x, G i x ∂Measure.pi P = 1 :=
    (TauCeti.integral_integral_update_pi P i hgi).trans hg1
  have hGi (i : ι) : Integrable (G i) (Measure.pi P) :=
    (TauCeti.integrable_comp_update_prod P i hgi).integral_prod_left
  have hDi (i : ι) : (klDiv (Q.map fun x (j : {j // j ≠ i}) ↦ x j)
      (Measure.pi fun j : {j // j ≠ i} ↦ P j.val)).toReal =
        ∫ x, G i x * log (G i x) ∂Measure.pi P := by
    rw [toReal_klDiv_map_restrict Q hac i, TauCeti.integral_klFun_comp (hGi i).1
      (TauCeti.integrable_marginal_mul_log_pi P hgi.1 hglog i), hG1 i, probReal_univ]
    ring
  have hD' : (klDiv Q (Measure.pi P)).toReal = ∫ x, g x * log (g x) ∂Measure.pi P := by
    rw [toReal_klDiv_eq_integral_klFun hac, TauCeti.integral_klFun_comp hgi.1 hglog, hg1,
      probReal_univ]
    ring
  -- Subadditivity of entropy: `A ≤ n A - ∑ Bᵢ`.
  have hsub := TauCeti.entropy_pi_le_sum_integral P
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hgi.1 hglog
  rw [entropy_def, hg1, log_one, mul_zero, sub_zero] at hsub
  rw [Finset.sum_congr rfl fun i _ ↦ TauCeti.integral_entropyAlong P i hgi.1 hglog] at hsub
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsub
  simp only [hDi, hD']
  linarith

/-- *Han's inequality for relative entropies.* For a probability measure {lean}`Q` on a product
$`P = \bigotimes_i P_i` of $`n` probability measures, with $`Q^{(i)}` and $`P^{(i)}` the marginals
on all coordinates but $`i`, $`\sum_i D(Q^{(i)} \| P^{(i)}) \le (n - 1) D(Q \| P)` in
$`\mathbb{R}\ge0\infty` (Boucheron–Lugosi–Massart, Theorem 4.9, there for countable spaces). For
$`n \le 1` both sides are $`0`. -/
theorem sum_klDiv_map_restrict_le [DecidableEq ι] (Q : Measure (∀ i, α i))
    [IsProbabilityMeasure Q] :
    ∑ i, klDiv (Q.map (fun x j ↦ x j : (∀ i, α i) → ∀ j : {j // j ≠ i}, α j))
        (Measure.pi (fun j : {j // j ≠ i} ↦ P j.val) : Measure (∀ j : {j // j ≠ i}, α j.val)) ≤
      ((Fintype.card ι : ℝ≥0∞) - 1) * klDiv Q (Measure.pi P) := by
  -- With at most one coordinate, each marginal lives on a point.
  by_cases hι : Fintype.card ι ≤ 1
  · refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans_le zero_le
    have : IsEmpty {j // j ≠ i} := ⟨fun j ↦ j.property (Fintype.card_le_one_iff.1 hι j i)⟩
    have hr : Measurable (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    have : IsProbabilityMeasure (Q.map fun x (j : {j // j ≠ i}) ↦ x j) :=
      (isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    have heq : Q.map (fun x (j : {j // j ≠ i}) ↦ x j) = Measure.pi fun j : {j // j ≠ i} ↦ P j.val :=
      ext fun s _ ↦ by
        rcases s.eq_empty_or_nonempty with rfl | h
        · simp
        · simp [h.eq_univ]
    rw [heq, klDiv_self]
  push Not at hι
  have hn : ((Fintype.card ι : ℝ≥0∞) - 1) = ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) := by
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  by_cases hD : klDiv Q (Measure.pi P) = ∞
  · rw [hD, ENNReal.mul_top (by rw [hn]; simpa using hι)]
    exact le_top
  have hfin (i : ι) := ne_top_of_le_ne_top hD (klDiv_map_restrict_le (P := P) Q i)
  rw [hn, ← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by simpa using hι.le),
    ← Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (hfin i),
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (sum_toReal_klDiv_map_restrict_le Q hD)

end MeasureTheory.Measure
