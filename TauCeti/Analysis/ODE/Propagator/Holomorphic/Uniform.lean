/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator.Holomorphic.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.Analysis.ODE.Propagator.ParameterContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphy of the propagator uniformly in time

Let $`E` be a complex Banach space, $`U \subseteq \mathbb{C}` open, and
$`P : \mathbb{C} \to \mathbb{R} \to (E \to_{L[\mathbb{C}]} E)` a family of coefficients
satisfying the hypotheses of {name}`TauCeti.differentiableOn_propagator`:
$`P(z)` is integrable on $`[a, b]` for $`z \in U`, $`z \mapsto P z r` is holomorphic on $`U` for
almost every $`r \in [a, b]`, and on every compact $`K \subseteq U` the coefficients are dominated
by one integrable function. Then for $`s \in [a, b]` and every compact $`J \subseteq [a, b]`, the
map $`z \mapsto N_{P z}(\cdot, s)` is holomorphic on $`U` as a map into the Banach space
$`C(J, \cdot)` with values in the continuous $`\mathbb{C}`-linear maps from $`E` to $`E` of
continuous functions on $`J` with the supremum norm
({forward}`TauCeti.differentiableOn_continuousMap_propagator`).

The proof combines two results. Each evaluation $`z \mapsto N_{P z}(t, s)` is holomorphic
({name}`TauCeti.differentiableOn_propagator`), and the evaluations at the points of $`J` are
continuous linear maps on $`C(J, \cdot)` with values in the continuous $`\mathbb{C}`-linear maps
from $`E` to $`E` whose kernels meet only in $`0`. The map is continuous into $`C(J, \cdot)` with
values in the continuous $`\mathbb{C}`-linear maps from $`E` to $`E` because
$`(t, z) \mapsto N_{P z}(t, s)` is jointly continuous
({name}`TauCeti.continuousOn_propagator_parameter`) and $`J` is compact. A continuous function whose
composites with such a family are holomorphic is holomorphic
({name}`TauCeti.differentiableOn_of_continuousOn_of_forall_comp`).

## Main results

* {forward}`TauCeti.differentiableOn_continuousMap_propagator`: a map $`F` from $`\mathbb{C}` to the
  continuous maps from $`J` to the continuous $`\mathbb{C}`-linear maps from $`E` to $`E` that is
  $`t \mapsto N_{P z}(t, s)` for every $`z \in U` is holomorphic on $`U`.
* {forward}`TauCeti.exists_differentiableOn_continuousMap_propagator`: such a map exists.

## References

* E. A. Coddington, N. Levinson, _Theory of Ordinary Differential Equations_, Chapter 1, §7.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {P : ℂ → ℝ → E →L[ℂ] E} {U : Set ℂ} {a b s : ℝ} {J : Set ℝ}

/-- *Holomorphy of the propagator uniformly in time.* Under the hypotheses of
{name}`TauCeti.differentiableOn_propagator`, let $`s \in [a, b]` and let $`J \subseteq [a, b]` be
compact. A map {lean}`F : ℂ → C(J, E →L[ℂ] E)` with $`F z t = N_{P z}(t, s)` for $`z \in U` and
$`t \in J` is holomorphic on {lean}`U` for the supremum norm on {lean}`C(J, E →L[ℂ] E)`. -/
theorem differentiableOn_continuousMap_propagator [CompactSpace J] (hU : IsOpen U)
    (hP : ∀ z ∈ U, IntegrableOn (P z) (Icc a b))
    (hPd : ∀ᵐ r, r ∈ Icc a b → DifferentiableOn ℂ (P · r) U)
    (hm : ∀ K ⊆ U, IsCompact K → ∃ m : ℝ → ℝ, IntegrableOn m (Icc a b) ∧
      ∀ᵐ r, r ∈ Icc a b → ∀ z ∈ K, ‖P z r‖ ≤ m r)
    (hs : s ∈ Icc a b) (hJ : J ⊆ Icc a b) {F : ℂ → C(J, E →L[ℂ] E)}
    (hF : ∀ z ∈ U, ∀ t : J, F z t = propagator (P z) t s) :
    DifferentiableOn ℂ F U := by
  refine differentiableOn_of_continuousOn_of_forall_comp (f := F)
    (fun t : J ↦ (ContinuousMap.evalCLM ℂ t : C(J, E →L[ℂ] E) →L[ℂ] E →L[ℂ] E))
    (fun x hx ↦ by ext1 t; simpa using hx t) ?_
    (fun t ↦ (differentiableOn_propagator hU hP hPd hm hs (hJ t.property)).congr fun z hz ↦
      hF z hz t) hU
  -- Continuity: `(z, t) ↦ N_{P z}(t, s)` is jointly continuous and `J` is compact.
  have hjoint := continuousOn_propagator_parameter (P := fun r z ↦ P z r) (U := U) (a := a)
    (b := b) (fun z hz ↦ (hP z hz).aestronglyMeasurable)
    (hPd.mono fun r h hr ↦ (h hr).continuousOn) fun K hKU hK ↦ by
      obtain ⟨m, hmi, hPm⟩ := hm K hKU hK
      exact ⟨m, hmi, fun z hz ↦ hPm.mono fun r h hr ↦ h hr z hz⟩
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  have hmaps : MapsTo (fun p : ℂ × J ↦ (((p.2 : ℝ), s), p.1)) (U ×ˢ univ)
      ((Icc a b ×ˢ Icc a b) ×ˢ U) := fun p hp ↦ ⟨⟨hJ p.2.property, hs⟩, hp.1⟩
  exact (hjoint.comp (by fun_prop) hmaps).congr fun p hp ↦ hF p.1 hp.1 p.2

/-- Under the hypotheses of {name}`TauCeti.differentiableOn_continuousMap_propagator`, there is a
map {lean}`fun (F : ℂ → C(J, E →L[ℂ] E)) => F`, holomorphic on {lean}`U`, with
$`F z t = N_{P z}(t, s)` for $`z \in U` and $`t \in J`. -/
theorem exists_differentiableOn_continuousMap_propagator [CompactSpace J] (hU : IsOpen U)
    (hP : ∀ z ∈ U, IntegrableOn (P z) (Icc a b))
    (hPd : ∀ᵐ r, r ∈ Icc a b → DifferentiableOn ℂ (P · r) U)
    (hm : ∀ K ⊆ U, IsCompact K → ∃ m : ℝ → ℝ, IntegrableOn m (Icc a b) ∧
      ∀ᵐ r, r ∈ Icc a b → ∀ z ∈ K, ‖P z r‖ ≤ m r)
    (hs : s ∈ Icc a b) (hJ : J ⊆ Icc a b) :
    ∃ F : ℂ → C(J, E →L[ℂ] E), (∀ z ∈ U, ∀ t : J, F z t = propagator (P z) t s) ∧
      DifferentiableOn ℂ F U := by
  classical
  let F : ℂ → C(J, E →L[ℂ] E) := fun z ↦ if hz : z ∈ U then
    ⟨fun t ↦ propagator (P z) t s,
      ((continuousOn_propagator_left (hP z hz) hs).mono hJ).domRestrict⟩
    else 0
  have hF : ∀ z ∈ U, ∀ t : J, F z t = propagator (P z) t s := fun z hz t ↦ by
    simp only [F, dite_eq_left hz]
    exact congrFun (ContinuousMap.coe_mk _ _) t
  exact ⟨F, hF, differentiableOn_continuousMap_propagator hU hP hPd hm hs hJ hF⟩

end TauCeti
