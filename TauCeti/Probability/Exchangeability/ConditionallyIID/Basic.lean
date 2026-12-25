/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.MixedIID.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conditionally i.i.d. families

The *conditional* strengthening of the mixture identity: a family is _conditionally i.i.d._ with
directing measure $`\nu` when, along every finite selection of distinct coordinates, the *joint* law
of $`(\nu, \text{block})` is the disintegration
$`\int \delta_{\nu(\omega)} \otimes (\nu(\omega))^{\otimes m} \, d\mu(\omega)` — conditionally on
$`\nu`, the block is i.i.d. $`\nu` (Kallenberg 2005, §1.1 eq. (2)). The definition also requires
every coordinate to be $`\mu`-a.e. measurable and $`\nu` itself to be measurable.

Stating it as a joint-law identity means the definition needs no conditional expectations, and sits
in the same {name}`bind`/{name (full := MeasureTheory.Measure.pi)}`pi` vocabulary as
{name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith`.

## Why this is stronger than {name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith`

{name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith` for $`\mu`, $`X` and $`\nu`
constrains only each block's *marginal* law. It therefore does not pin down how $`X` relates to
$`\nu`: for a nondegenerate mixing law, an _independent copy_ of a directing measure
also witnesses {name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith`, while the process is
not conditionally i.i.d. given that copy. The arrow runs one way only, and
{forward (full := TauCeti.Probability.mixedIIDWith_of_conditionallyIIDWith)}`mixedIIDWith_of_conditionallyIIDWith`
is that arrow — obtained by integrating the $`\nu` coordinate out.

A $`\nu` witnessing only the mixture identity is called a _mixing representative_, whereas $`\nu`
here is a genuine *directing measure*.

## Main results

* {forward (full := TauCeti.Probability.ConditionallyIIDWith)}`ConditionallyIIDWith`,
  {forward (full := TauCeti.Probability.ConditionallyIID)}`ConditionallyIID` — the index-generic
  predicate and its existential wrapper, with their constructor, accessor, simp-normal-form, and
  injective-reindexing API.
* {forward (full := TauCeti.Probability.mixedIIDWith_of_conditionallyIIDWith)}`mixedIIDWith_of_conditionallyIIDWith`,
  {forward (full := TauCeti.Probability.mixedIID_of_conditionallyIID)}`mixedIID_of_conditionallyIID`
  — the easy projection down to the mixture identity. Both predicates are index-generic, so the
  projection is too.

The projection rests on the joint-kernel lemma
{name (full := TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure)}`measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure`.

The joint-rectangle common ending
{name (scope := "TauCeti.Probability.DeFinetti.ConditionalCommonEnding")}`TauCeti.Probability.conditionallyIID_of_jointRectangles`
lives in {module -checked}`TauCeti.Probability.DeFinetti.ConditionalCommonEnding`. The de Finetti
theorems that conclude this predicate, together with the equivalence handles
{name (scope := "TauCeti.Probability.DeFinetti.Theorem")}`TauCeti.Probability.deFinetti`,
{name (scope := "TauCeti.Probability.DeFinetti.Theorem")}`TauCeti.Probability.deFinetti_equivalence`
and
{name (scope := "TauCeti.Probability.DeFinetti.Theorem")}`TauCeti.Probability.deFinetti_RyllNardzewski_equivalence`,
live in {module -checked}`TauCeti.Probability.DeFinetti.Theorem`. A.e. uniqueness of the
directing measure
({name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Unique")}`TauCeti.Probability.conditionallyIID_ae_unique`)
lives in {module -checked}`TauCeti.Probability.Exchangeability.ConditionallyIID.Unique`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace Probability

variable {Ω α ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Conditional i.i.d.-ness with a specified directing measure {lean}`ν`: the coordinates are a.e.
measurable, the random measure {lean}`ν` is measurable, and along every finite selection $`k` of
*distinct* coordinates the _joint_ law of $`(\nu, \text{block})` is the {lean}`ν`-disintegration
$`\int \delta_{\nu(\omega)} \otimes (\nu(\omega))^{\otimes m} \, d\mu(\omega)`.

Constraining the joint law, rather than just the block's marginal, is exactly what makes this the
conditional statement: see {name}`MixedIIDWith` for the marginal-only version and
{forward}`mixedIIDWith_of_conditionallyIIDWith` for the arrow between them.

Coordinatewise a.e. measurability is part of the definition because {name}`Measure.map` sends a
function that is not a.e. measurable to a junk Dirac mass, so the joint-law identity alone cannot
see measurability; compare {name (scope := "Mathlib.Probability.HasLaw")}`ProbabilityTheory.HasLaw`
in Mathlib. -/
@[grind unfold]
def ConditionallyIIDWith (μ : Measure Ω) (X : ι → Ω → α) (ν : Ω → ProbabilityMeasure α) : Prop :=
  (∀ i, AEMeasurable (X i) μ) ∧ Measurable ν ∧
    ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
      μ.map (fun ω => (ν ω, fun i : Fin m => X (k i) ω)) =
        μ.bind fun ω =>
          (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure

/-- Constructor: a.e. measurable coordinates and a measurable directing measure together with
the joint-law disintegration. -/
theorem ConditionallyIIDWith.intro {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α}
    (hX : ∀ i, AEMeasurable (X i) μ) (hν : Measurable ν)
    (h : ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
      μ.map (fun ω => (ν ω, fun i : Fin m => X (k i) ω)) =
        μ.bind fun ω =>
          (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure) :
    ConditionallyIIDWith μ X ν :=
  ⟨hX, hν, h⟩

/-- Simp normal form for {name}`ConditionallyIIDWith`. -/
@[simp]
theorem conditionallyIIDWith_iff {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} :
    ConditionallyIIDWith μ X ν ↔
      (∀ i, AEMeasurable (X i) μ) ∧ Measurable ν ∧
        ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
          μ.map (fun ω => (ν ω, fun i : Fin m => X (k i) ω)) =
            μ.bind fun ω =>
              (Measure.dirac (ν ω)).prod
                (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure :=
  Iff.rfl

/-- Conditional i.i.d.-ness: existence of a directing measure. -/
def ConditionallyIID (μ : Measure Ω) (X : ι → Ω → α) : Prop :=
  ∃ ν : Ω → ProbabilityMeasure α, ConditionallyIIDWith μ X ν

/-- Constructor from a directing measure together with its witness. -/
theorem ConditionallyIID.of_directing {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν) : ConditionallyIID μ X :=
  ⟨ν, h⟩

/-- On an empty sample space the measure is zero and every identity is between zero measures, so
every family of coordinates is conditionally i.i.d. -/
theorem ConditionallyIID.of_isEmpty [IsEmpty Ω] {μ : Measure Ω} {X : ι → Ω → α} :
    ConditionallyIID μ X := by
  refine ConditionallyIID.of_directing (ν := fun ω => isEmptyElim ω)
    (.intro (fun _ => Subsingleton.measurable.aemeasurable) Subsingleton.measurable
      fun m k _ => ?_)
  simp [Measure.eq_zero_of_isEmpty μ]

/-- Simp normal form for the existential wrapper {name}`ConditionallyIID`. -/
@[simp]
theorem conditionallyIID_iff {μ : Measure Ω} {X : ι → Ω → α} :
    ConditionallyIID μ X ↔ ∃ ν : Ω → ProbabilityMeasure α, ConditionallyIIDWith μ X ν :=
  Iff.rfl

/-- The coordinates of a {name}`ConditionallyIIDWith` family are a.e. measurable. -/
theorem ConditionallyIIDWith.aemeasurable {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν) (i : ι) :
    AEMeasurable (X i) μ :=
  h.1 i

/-- The directing measure of a {name}`ConditionallyIIDWith` witness is measurable. -/
theorem ConditionallyIIDWith.measurable_directing {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν) : Measurable ν :=
  h.2.1

/-- The directing measure together with the path of a {name}`ConditionallyIIDWith` family is almost
everywhere measurable. -/
theorem ConditionallyIIDWith.aemeasurable_directing_path [Countable ι] {μ : Measure Ω}
    {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν) :
    AEMeasurable (fun ω => (ν ω, fun i => X i ω)) μ :=
  h.measurable_directing.aemeasurable.prodMk (AEMeasurable.of_eval h.aemeasurable)

/-- The defining joint-law disintegration of a {name}`ConditionallyIIDWith` witness. -/
theorem ConditionallyIIDWith.jointLaw_eq_disintegration {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν)
    {m : ℕ} (k : Fin m → ι) (hk : Function.Injective k) :
    μ.map (fun ω => (ν ω, fun i : Fin m => X (k i) ω)) =
      μ.bind fun ω =>
        (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure :=
  h.2.2 m k hk

/-- A {name}`ConditionallyIID` family has a directing measure. -/
theorem ConditionallyIID.exists_directing {μ : Measure Ω} {X : ι → Ω → α}
    (h : ConditionallyIID μ X) :
    ∃ ν : Ω → ProbabilityMeasure α, ConditionallyIIDWith μ X ν :=
  h

/-- Conditional i.i.d.-ness with a named directing measure is preserved by reindexing along an
injection. The directing measure is unchanged. -/
theorem ConditionallyIIDWith.comp_injective
    {μ : Measure Ω} {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α}
    (h : ConditionallyIIDWith μ X ν) {f : κ → ι} (hf : Function.Injective f) :
    ConditionallyIIDWith μ (fun j => X (f j)) ν := by
  refine ConditionallyIIDWith.intro (fun j => h.aemeasurable (f j))
    h.measurable_directing fun m k hk => ?_
  simpa only [Function.comp_apply] using
    h.jointLaw_eq_disintegration (f ∘ k) (hf.comp hk)

/-- Conditional i.i.d.-ness is preserved by reindexing along an injection. -/
theorem ConditionallyIID.comp_injective
    {μ : Measure Ω} {X : ι → Ω → α} (h : ConditionallyIID μ X)
    {f : κ → ι} (hf : Function.Injective f) :
    ConditionallyIID μ fun j => X (f j) :=
  let ⟨_, hν⟩ := h.exists_directing
  ConditionallyIID.of_directing (hν.comp_injective hf)

/-- *The easy arrow.* A directing measure is in particular a mixing representative: the mixture
identity is the joint disintegration with the {lean}`ν` coordinate integrated out.

Taking the second marginal of both sides does exactly that. On the left,
{name}`Measure.snd_map_prodMk₀` discards the {lean}`ν` coordinate needing only measurability of
{lean}`ν` itself, which the predicate supplies. On the right, naturality of {name}`bind` pushes the
marginal inside the mixture, where each $`\delta_{\nu \omega}` factor integrates away. -/
theorem mixedIIDWith_of_conditionallyIIDWith {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : ConditionallyIIDWith μ X ν) : MixedIIDWith μ X ν := by
  refine MixedIIDWith.intro h.aemeasurable h.measurable_directing fun m k hk => ?_
  have hK : AEMeasurable (fun ω =>
      (Measure.dirac (ν ω)).prod (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure) μ :=
    (TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure ν
      h.measurable_directing).aemeasurable
  calc blockLaw μ X k
      = (μ.map fun ω => (ν ω, fun i : Fin m => X (k i) ω)).snd := by
        rw [blockLaw_def, Measure.snd_map_prodMk₀ h.measurable_directing.aemeasurable
          (AEMeasurable.of_eval fun i => h.aemeasurable (k i))]
    _ = (μ.bind fun ω => (Measure.dirac (ν ω)).prod
          (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure).snd := by
        rw [h.jointLaw_eq_disintegration k hk]
    _ = μ.bind fun ω => (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure := by
        simp only [Measure.snd]
        rw [Measure.map_bind hK measurable_snd.aemeasurable]
        simp

/-- The existential form of the easy arrow. -/
theorem mixedIID_of_conditionallyIID {μ : Measure Ω} {X : ι → Ω → α}
    (h : ConditionallyIID μ X) : MixedIID μ X := by
  obtain ⟨ν, hν⟩ := h.exists_directing
  exact MixedIID.of_mixingRepresentative (mixedIIDWith_of_conditionallyIIDWith hν)

/-- A conditionally i.i.d. family has a.e.-measurable coordinates, so no separate coordinate
measurability hypothesis is needed. -/
theorem ConditionallyIID.aemeasurable {μ : Measure Ω} {X : ι → Ω → α}
    (h : ConditionallyIID μ X) (i : ι) : AEMeasurable (X i) μ :=
  (mixedIID_of_conditionallyIID h).aemeasurable i

end Probability

end TauCeti
