/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic
-- Non-public: the Giry-measurability of a pushforward is used only inside the proofs below.
import TauCeti.MeasureTheory.Measure.Measurability
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps of conditionally i.i.d. families

Two ways of moving {name (full := TauCeti.Probability.ConditionallyIID)}`ConditionallyIID` along a
map. Applying a measurable map to the _values_ of every coordinate gives another conditionally
i.i.d. family, whose directing measure is the pushforward of the original one; and a family that is
conditionally i.i.d. under a pushforward $`\operatorname{map}(\varphi, \mu)` pulls back along
$`\varphi`, in particular from the canonical process on path space to the original process.

## Main results

* {forward (full := TauCeti.Probability.ConditionallyIIDWith.map_values)}`ConditionallyIIDWith.map_values`
  — the coordinatewise value pushforward, at a named directing measure, together with its
  existential corollary
  {forward (full := TauCeti.Probability.ConditionallyIID.map_values)}`ConditionallyIID.map_values`.
* {forward (full := TauCeti.Probability.ConditionallyIIDWith.of_map)}`ConditionallyIIDWith.of_map` —
  pulling the predicate back along a map $`\varphi` from a pushforward
  $`\operatorname{map}(\varphi, \mu)`, with directing measure $`\nu \circ \varphi`.
* {forward (full := TauCeti.Probability.ConditionallyIIDWith.of_pathLaw)}`ConditionallyIIDWith.of_pathLaw`
  — the transfer at a named directing measure, identifying the transferred witness as
  $`\nu \circ (\omega \mapsto (i \mapsto X(i, \omega)))`.
* {forward (full := TauCeti.Probability.conditionallyIID_of_conditionallyIID_pathLaw)}`conditionallyIID_of_conditionallyIID_pathLaw`
  — its existential corollary.

## Implementation

These are the conditional counterparts of
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Map")}`TauCeti.Probability.MixedIIDWith.map_values`
and
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Map")}`TauCeti.Probability.mixedIID_of_mixedIID_pathLaw`;
the first is the closure of the class under a coordinatewise pushforward. Where the mixture
predicate needs only the block identity to move, the conditional predicate carries the directing
measure along as a coordinate of a joint law, so
{forward (full := TauCeti.Probability.ConditionallyIIDWith.map_values)}`map_values` transports the
_whole_ disintegration identity along $`(Q, x) \mapsto (\operatorname{map}(f, Q), f \circ x)`. That
map splits as a product, which is what lets
{name (full := MeasureTheory.Measure.map_prod_map)}`Measure.map_prod_map` reduce the mixture side to
{name (full := MeasureTheory.Measure.map_dirac')}`Measure.map_dirac'` on the tag and
{name (full := MeasureTheory.Measure.pi_map_pi)}`Measure.pi_map_pi` on the sampled block.

The path-law transfer is the pullback along the path map
$`\varphi(\omega) = (i \mapsto X(i, \omega))`, under which the directing measure transfers as
$`\nu \circ \varphi`. Its purpose is to remove the instance hypothesis {name}`StandardBorelSpace` on
$`\Omega` from statements proved on path space, which is standard Borel whenever the state space is.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- *Conditional i.i.d.-ness is preserved by a coordinatewise measurable map of the value space*, at
a named directing measure: if {lean}`X` is conditionally i.i.d. with directing measure {lean}`ν`,
then {lean}`fun i ω => f (X i ω)` is conditionally i.i.d. with directing measure the pushforward
{lean}`fun ω => (ν ω).map f`.

Unlike its mixture counterpart
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Map")}`TauCeti.Probability.MixedIIDWith.map_values`,
this moves the joint law of the directing measure and a block, so the transported map acts on the
tag as well: it is $`(Q, x) \mapsto (\operatorname{map}(f, Q), f \circ x)`. -/
theorem ConditionallyIIDWith.map_values {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν)
    {f : α → β} (hf : Measurable f) :
    ConditionallyIIDWith μ (fun i ω => f (X i ω)) fun ω => (ν ω).map f := by
  have hmapQ : Measurable fun Q : ProbabilityMeasure α => Q.map f :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_map hf
  refine ConditionallyIIDWith.intro (fun i => hf.comp_aemeasurable (h.aemeasurable i))
    (hmapQ.comp h.measurable_directing) fun m k hk => ?_
  set F : (Fin m → α) → Fin m → β := fun x i => f (x i) with hF
  have hFmeas : Measurable F := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hΦ : Measurable
      (Prod.map (fun Q : ProbabilityMeasure α => Q.map f) F) :=
    hmapQ.prodMap hFmeas
  have hinner : AEMeasurable (fun ω => (ν ω, fun i : Fin m => X (k i) ω)) μ :=
    h.measurable_directing.aemeasurable.prodMk
      (AEMeasurable.of_eval fun i => h.aemeasurable (k i))
  have hK : AEMeasurable (fun ω =>
      (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure) μ :=
    (TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure ν
      h.measurable_directing).aemeasurable
  calc μ.map (fun ω => ((ν ω).map f, fun i : Fin m => f (X (k i) ω)))
      = (μ.map fun ω => (ν ω, fun i : Fin m => X (k i) ω)).map
          (Prod.map (fun Q : ProbabilityMeasure α => Q.map f) F) := by
        rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hinner]
        exact congrArg (μ.map ·) (funext fun ω => by simp [hF, Prod.map])
    _ = (μ.bind fun ω => (Measure.dirac (ν ω)).prod
          (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure).map
          (Prod.map (fun Q : ProbabilityMeasure α => Q.map f) F) := by
        rw [h.jointLaw_eq_disintegration k hk]
    _ = μ.bind fun ω => ((Measure.dirac (ν ω)).prod
          (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure).map
          (Prod.map (fun Q : ProbabilityMeasure α => Q.map f) F) :=
        Measure.map_bind hK hΦ.aemeasurable
    _ = μ.bind fun ω => (Measure.dirac ((ν ω).map f)).prod
          (ProbabilityMeasure.pi fun _ : Fin m => (ν ω).map f).toMeasure := by
        refine congrArg (μ.bind ·) (funext fun ω => ?_)
        have : IsProbabilityMeasure ((ν ω : Measure α).map f) := inferInstance
        simp only [ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_map]
        rw [← Measure.map_dirac' hmapQ (ν ω),
          ← Measure.pi_map_pi (f := fun _ : Fin m => f) fun _ => hf.aemeasurable]
        exact (Measure.map_prod_map _ _ hmapQ hFmeas).symm

/-- *Conditional i.i.d.-ness is preserved by a coordinatewise measurable map of the value
space.* -/
theorem ConditionallyIID.map_values {μ : Measure Ω} {X : ι → Ω → α}
    (h : ConditionallyIID μ X) {f : α → β} (hf : Measurable f) :
    ConditionallyIID μ fun i ω => f (X i ω) :=
  let ⟨_, hν⟩ := h.exists_directing
  ConditionallyIID.of_directing (hν.map_values hf)

/-- *Pulling conditional i.i.d.-ness back along a map.* If a process {lean}`X` is conditionally
i.i.d. with directing measure {lean}`ν` under the pushforward {lean}`μ.map φ`, then its composite
with {lean}`φ` is conditionally i.i.d. under {lean}`μ` with directing measure $`\nu \circ \varphi`.

Both sides of the disintegration identity move along {lean}`φ`: the joint law by
{name}`Measure.map_map`, the mixture by {name}`bind_map`. -/
theorem ConditionallyIIDWith.of_map {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    {φ : Ω → Ω'} (hφ : Measurable φ) {X : ι → Ω' → α} {ν : Ω' → ProbabilityMeasure α}
    (hν : ConditionallyIIDWith (μ.map φ) X ν) :
    ConditionallyIIDWith μ (fun i ω => X i (φ ω)) fun ω => ν (φ ω) := by
  have hνm : Measurable ν := hν.measurable_directing
  refine ConditionallyIIDWith.intro (fun i => (hν.aemeasurable i).comp_measurable hφ)
    (hνm.comp hφ) fun m k hk => ?_
  have hker : Measurable (fun ω' : Ω' =>
      (Measure.dirac (ν ω')).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω').toMeasure) :=
    TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure ν hνm
  calc μ.map (fun ω => (ν (φ ω), fun i : Fin m => X (k i) (φ ω)))
      = (μ.map φ).map (fun ω' => (ν ω', fun i : Fin m => X (k i) ω')) :=
        (AEMeasurable.map_map_of_aemeasurable
          (hνm.aemeasurable.prodMk (AEMeasurable.of_eval fun i => hν.aemeasurable (k i)))
          hφ.aemeasurable).symm
    _ = (μ.map φ).bind fun ω' =>
          (Measure.dirac (ν ω')).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω').toMeasure :=
        hν.jointLaw_eq_disintegration k hk
    _ = μ.bind fun ω =>
          (Measure.dirac (ν (φ ω))).prod
            (ProbabilityMeasure.pi fun _ : Fin m => ν (φ ω)).toMeasure :=
        Measure.bind_map hφ.aemeasurable hker.aemeasurable

/-- *Path-law transfer, at a named directing measure.* If the coordinate process is conditionally
i.i.d. under the path law of {lean}`X` with directing measure {lean}`ν`, then {lean}`X` is
conditionally i.i.d. with directing measure $`\nu \circ (\omega \mapsto (i \mapsto X(i, \omega)))`.
This is {name}`ConditionallyIIDWith.of_map` along the path map. -/
theorem ConditionallyIIDWith.of_pathLaw {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_meas : ∀ n, Measurable (X n)) {ν : (ℕ → α) → ProbabilityMeasure α}
    (hν : ConditionallyIIDWith (pathLaw μ X) (fun n p => p n) ν) :
    ConditionallyIIDWith μ X fun ω => ν fun i => X i ω :=
  ConditionallyIIDWith.of_map (Measurable.of_eval hX_meas) (by rwa [pathLaw_def] at hν)

/-- *Path-law transfer for the conditional predicate*, existential form. Its mixture counterpart is
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Map")}`TauCeti.Probability.mixedIID_of_mixedIID_pathLaw`.
-/
theorem conditionallyIID_of_conditionallyIID_pathLaw {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_meas : ∀ n, Measurable (X n))
    (h : ConditionallyIID (pathLaw μ X) fun n p => p n) :
    ConditionallyIID μ X :=
  let ⟨_, hν⟩ := h.exists_directing
  ConditionallyIID.of_directing (hν.of_pathLaw hX_meas)


end Probability

end TauCeti
