/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Process.Filtration.Natural
import scripts.DocRoles

set_option doc.verso true

/-!
# Superposition of Poisson processes relative to filtrations

The sum of two Poisson processes of rates $`\alpha` and $`\beta`, relative to independent
filtrations $`\mathcal{F}` and $`\mathcal{G}`, is a Poisson process of rate $`\alpha + \beta`
relative to the join $`\mathcal{F} \sqcup \mathcal{G}`
({forward (full := TauCeti.Probability.IsFilteredPoissonProcess.add)}`IsFilteredPoissonProcess.add`).
The join records the histories of both summands, so this is stronger than the Poisson property of
the sum for its own natural filtration, which follows by
{name (full := TauCeti.Probability.IsFilteredPoissonProcess.natural)}`IsFilteredPoissonProcess.natural`.
For processes given without filtrations, independence of the two whole paths suffices, and the join
is that of the two natural filtrations
({forward (full := TauCeti.Probability.IsFilteredPoissonProcess.add_of_indepFun)}`IsFilteredPoissonProcess.add_of_indepFun`).
Finite sums of Poisson processes relative to independent filtrations are treated in
{forward (full := TauCeti.Probability.IsFilteredPoissonProcess.finsetSum)}`IsFilteredPoissonProcess.finsetSum`.

No path regularity is assumed, and zero rates are allowed.

## Main declarations

* {forward (full := TauCeti.Probability.IsFilteredPoissonProcess.add)}`IsFilteredPoissonProcess.add`,
  {forward (full := TauCeti.Probability.IsFilteredPoissonProcess.add_of_indepFun)}`add_of_indepFun`,
  {forward (full := TauCeti.Probability.IsFilteredPoissonProcess.finsetSum)}`finsetSum`:
  superposition.

## References

* G. Last and M. Penrose, _Lectures on the Poisson Process_, Cambridge University Press, 2018,
  Theorem 3.3.
* P. E. Protter, _Stochastic Integration and Differential Equations_, second edition, Springer,
  2005, Chapter I, §3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPoissonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {α β : ℝ≥0}
  {M N : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- *Superposition of Poisson processes.* If {lean}`M` and {lean}`N` are Poisson processes of rates
{lean}`α` and {lean}`β` relative to independent filtrations {lean}`ℱ` and {lean}`𝒢`, then $`M + N`
is a Poisson process of rate $`\alpha + \beta` relative to $`\mathcal{F} \sqcup \mathcal{G}`. -/
theorem add (hM : IsFilteredPoissonProcess ℱ α M P) (hN : IsFilteredPoissonProcess 𝒢 β N P)
    (hind : Indep (⨆ t, ℱ t) (⨆ t, 𝒢 t) P) :
    IsFilteredPoissonProcess (ℱ ⊔ 𝒢) (α + β) (M + N) P where
  stronglyAdapted t := ((hM.stronglyAdapted t).mono ((le_sup_left : ℱ ≤ ℱ ⊔ 𝒢) t)).add
    ((hN.stronglyAdapted t).mono ((le_sup_right : 𝒢 ≤ ℱ ⊔ 𝒢) t))
  eval_zero_ae_eq_zero := by
    filter_upwards [hM.eval_zero_ae_eq_zero, hN.eval_zero_ae_eq_zero] with ω h₁ h₂
    simp [h₁, h₂]
  hasLaw_sub s t hst := by
    have hi : IndepFun (M t - M s) (N t - N s) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind (hM.adapted.comap_sub_le_iSup s t)
        (hN.adapted.comap_sub_le_iSup s t)
    rw [add_mul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact hi.hasLaw_add_map_cast_poissonMeasure (hM.hasLaw_sub hst) (hN.hasLaw_sub hst)
  indep_sub _ _ hst :=
    have := hM.isProbabilityMeasure
    hM.adapted.indep_comap_add_sub_add_sup hN.adapted hind (hM.indep_sub hst) (hN.indep_sub hst)

/-- *Superposition of independent Poisson processes.* If {lean}`M` and {lean}`N` are Poisson
processes of rates {lean}`α` and {lean}`β`, relative to any filtrations, and their whole paths are
independent, then $`M + N` is a Poisson process of rate $`\alpha + \beta` relative to the joint
history of {lean}`M` and {lean}`N`. -/
theorem add_of_indepFun (hM : IsFilteredPoissonProcess ℱ α M P)
    (hN : IsFilteredPoissonProcess 𝒢 β N P)
    (hMN : IndepFun (fun ω t ↦ M t ω) (fun ω t ↦ N t ω) P)
    (hMm : ∀ t, StronglyMeasurable (M t)) (hNm : ∀ t, StronglyMeasurable (N t)) :
    IsFilteredPoissonProcess (Filtration.natural M hMm ⊔ Filtration.natural N hNm) (α + β)
      (M + N) P :=
  (hM.natural hMm).add (hN.natural hNm) <| by
    rwa [Filtration.iSup_natural_eq_comap, Filtration.iSup_natural_eq_comap, ← IndepFun_iff_Indep]

/-- *Superposition of finitely many Poisson processes.* If the processes $`N_i` are Poisson of rates
$`\alpha i` relative to independent filtrations $`\mathcal{F} i`, then {lean}`∑ i ∈ s, N i` is a
Poisson process of rate {lean}`∑ i ∈ s, α i` relative to the join of the filtrations
$`\mathcal{F} i` over $`i \in s`. -/
theorem finsetSum {ι : Type*} {ℱ : ι → Filtration ℝ≥0 mΩ} {α : ι → ℝ≥0} {N : ι → ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure P] (s : Finset ι)
    (hN : ∀ i ∈ s, IsFilteredPoissonProcess (ℱ i) (α i) (N i) P)
    (hind : iIndep (fun i ↦ ⨆ t, ℱ i t) P) :
    IsFilteredPoissonProcess (s.sup ℱ) (∑ i ∈ s, α i) (∑ i ∈ s, N i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsFilteredPoissonProcess.zero
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, Finset.sum_insert ha]
    refine (hN a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hN i (Finset.mem_insert_of_mem hi)) ?_
    have hle (t : ℝ≥0) : (s.sup ℱ) t ≤ ⨆ i ∈ s, ⨆ t, ℱ i t := by
      rw [Finset.apply_sup_eq_sup_comp (fun 𝒢 : Filtration ℝ≥0 mΩ ↦ 𝒢 t) (fun _ _ ↦ rfl) rfl,
        Finset.sup_eq_iSup]
      exact iSup₂_mono fun i _ ↦ le_iSup (ℱ i) t
    refine indep_of_indep_of_le (indep_iSup_of_disjoint (fun i ↦ iSup_le (ℱ i).le) hind
      (S := {a}) (T := s) (by simpa using ha)) (by simp) (iSup_le fun t ↦ by simpa using hle t)

end TauCeti.Probability.IsFilteredPoissonProcess
