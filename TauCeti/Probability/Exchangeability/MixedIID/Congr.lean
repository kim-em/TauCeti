/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.MixedIID.Basic
public import TauCeti.Probability.Exchangeability.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed i.i.d.-ness under almost-everywhere changes

{name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith` of $`\mu`, $`X` and $`\nu` is a
family of identities between measures built from $`X` and $`\nu` by
{name (full := MeasureTheory.Measure.map)}`Measure.map` and
{name (full := MeasureTheory.Measure.bind)}`Measure.bind`, so it sees both arguments only modulo
$`\mu`-a.e. equality. This file records the two resulting congruences: the process may be changed
coordinatewise a.e., and the mixing representative may be changed a.e. — the latter subject to the
measurability the definition builds in, which is not itself an a.e. notion and so must be supplied
for the new witness.

Together these make the predicate usable after the routine null-set surgery that produces, say, a
measurable version of an a.e. measurable coordinate. The conditional analogues are in
{module -checked}`TauCeti.Probability.Exchangeability.ConditionallyIID.Congr`, and the symmetry
predicates are handled in {module}`TauCeti.Probability.Exchangeability.Congr`.

## Main results

* {forward (full := TauCeti.Probability.MixedIIDWith.congr_process)}`MixedIIDWith.congr_process`,
  {forward (full := TauCeti.Probability.MixedIID.congr_process)}`MixedIID.congr_process` —
  coordinatewise a.e. equal processes.
* {forward (full := TauCeti.Probability.MixedIIDWith.congr_mixingRepresentative)}`MixedIIDWith.congr_mixingRepresentative`
  — an a.e. equal, measurable mixing representative. A merely a.e. measurable replacement $`\nu'` is
  handled by applying it at {name}`AEMeasurable.mk` of hν' applied to $`\nu'` (written hν'.mk ν'),
  with {name}`AEMeasurable.measurable_mk` of hν' and {name}`Filter.EventuallyEq.trans` of hνν' with
  {name}`AEMeasurable.ae_eq_mk` of hν'.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- *Changing the process on a null set.* A mixing representative for {lean}`X` is one for any
coordinatewise a.e. equal {lean}`Y`: the block laws the definition constrains are unchanged. -/
theorem MixedIIDWith.congr_process {μ : Measure Ω} {X Y : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν) (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    MixedIIDWith μ Y ν :=
  MixedIIDWith.intro (fun i => (h.aemeasurable i).congr (hXY i))
    h.measurable_mixingRepresentative fun m k hk => by
    rw [← blockLaw_congr hXY k]
    exact h.blockLaw_eq_mixture k hk

/-- *Changing the process on a null set*, existential form. -/
theorem MixedIID.congr_process {μ : Measure Ω} {X Y : ι → Ω → α} (h : MixedIID μ X)
    (hXY : ∀ i, X i =ᵐ[μ] Y i) : MixedIID μ Y :=
  let ⟨_, hν⟩ := h.exists_mixingRepresentative
  MixedIID.of_mixingRepresentative (hν.congr_process hXY)

/-- *Changing the mixing representative on a null set.* An a.e. equal random probability measure is
again a mixing representative, provided it is measurable: the mixture side of the defining identity
is a {name}`Measure.bind` over {lean}`μ`, which only sees {lean}`ν` a.e., but measurability of the
witness is part of the predicate and is not an a.e. notion. -/
theorem MixedIIDWith.congr_mixingRepresentative {μ : Measure Ω} {X : ι → Ω → α}
    {ν ν' : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν) (hν' : Measurable ν')
    (hνν' : ν =ᵐ[μ] ν') : MixedIIDWith μ X ν' :=
  MixedIIDWith.intro h.aemeasurable hν' fun m k hk => by
    rw [h.blockLaw_eq_mixture k hk]
    exact Measure.bind_congr_right (by filter_upwards [hνν'] with ω hω using by rw [hω])

end Probability

end TauCeti
