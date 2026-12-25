/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.MixedIID.Implications
-- Non-public: used only inside the proof below.
import TauCeti.Probability.Process.PathLaw.FiniteMarginals
import TauCeti.MeasureTheory.Measure.Mixture.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# The path law of a mixed i.i.d. process

A mixed i.i.d. process has, as its *path law*, a mixture of infinite product measures: for a
mixing representative $`\nu`,

```
pathLaw μ X = ∫ P^{⊗ℕ} d(μ.map ν)(P)
```

written in the {name (full := MeasureTheory.Measure.bind)}`Measure.bind` idiom.

## Main results

* {forward (full := TauCeti.Probability.pathLaw_eq_bind_infinitePi_of_mixedIIDWith)}`pathLaw_eq_bind_infinitePi_of_mixedIIDWith`
  — the representation, for an arbitrary mixing representative.
* {forward (full := TauCeti.Probability.mixedIID_mixingLaw_eq_of_pathLaw_eq)}`mixedIID_mixingLaw_eq_of_pathLaw_eq`
  — the mixing law is a function of the path law alone.
* {forward (full := TauCeti.Probability.mixedIID_mixingLaw_unique)}`mixedIID_mixingLaw_unique` — the
  mixing law the pushforward of $`\mu` under $`\nu` is determined by the process.
* {forward (full := TauCeti.Probability.MixedIID.existsUnique_mixingLaw)}`MixedIID.existsUnique_mixingLaw`
  — a mixed i.i.d. process under a probability law has a unique probability mixing law in the
  infinite-product representation.

The witness-level representation and uniqueness results need only a finite measure $`\mu`
({name}`MeasureTheory.IsFiniteMeasure`), a.e.-measurable coordinates, and the witness.
{forward (full := TauCeti.Probability.MixedIID.existsUnique_mixingLaw)}`MixedIID.existsUnique_mixingLaw`
assumes that $`\mu` is a probability measure ({name}`MeasureTheory.IsProbabilityMeasure`) only so
that the unique mixing law can be bundled as a {name}`MeasureTheory.ProbabilityMeasure`. No
standard-Borel hypothesis appears: that is the cost of _supplying_ a canonical witness, not of using
one, so this file carries no de Finetti dependency.

## Implementation

{name (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith` constrains only the _finite_ blocks,
so the work is the passage from finite blocks to the whole path. The two sides are compared through
their finite-dimensional prefix marginals via
{name (full := TauCeti.Probability.measure_eq_of_prefixProj_map_eq)}`measure_eq_of_prefixProj_map_eq`:
on the left {name (full := TauCeti.Probability.map_prefixProj_pathLaw)}`map_prefixProj_pathLaw` and
the block identity, on the right {name}`map_bind` to push the marginal inside the mixture,
{name (full := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const)}`map_prefixProj_infinitePi_const`
to recognise each prefix marginal of an infinite power as the corresponding finite power, and
{name}`bind_map` to re-index the mixture over $`\mu` rather than over the pushforward of $`\mu`
under $`\nu`.

Uniqueness of the mixing law
({forward (full := TauCeti.Probability.mixedIID_mixingLaw_unique)}`mixedIID_mixingLaw_unique`)
follows from the representation: it turns two witnesses into the same
{name (full := MeasureTheory.Measure.bind)}`Measure.bind`, and injectivity of
$`\pi \mapsto \operatorname{bind}(\pi, P \mapsto P^{\otimes \mathbb{N}})`
({name (full := TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq)}`Measure.ext_of_bind_infinitePi_eq`)
identifies the mixing laws. The de Finetti form
{name (scope := "TauCeti.Probability.DeFinetti.Representation")}`TauCeti.Probability.deFinetti_mixture`,
which derives the unique representation from exchangeability rather than assuming a witness, lives
in {module -checked}`TauCeti.Probability.DeFinetti.Representation`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- *The mixture representation of a path law.* If {lean}`ν` is a mixing representative for
{lean}`X`, the path law of {lean}`X` is the {lean}`μ.map ν`-mixture of the infinite product measures
$`P^{\otimes\mathbb{N}}`. -/
theorem pathLaw_eq_bind_infinitePi_of_mixedIIDWith {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} {ν : Ω → ProbabilityMeasure α}
    (h : MixedIIDWith μ X ν) :
    pathLaw μ X = (μ.map ν).bind fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
  have hΦ : AEMeasurable (fun ω => fun i => X i ω : Ω → ℕ → α) μ :=
    AEMeasurable.of_eval h.aemeasurable
  have hν : AEMeasurable ν μ := h.measurable_mixingRepresentative.aemeasurable
  have hpow : AEMeasurable (fun P : ProbabilityMeasure α =>
      Measure.infinitePi fun _ : ℕ => (P : Measure α)) (μ.map ν) :=
    TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
  have : IsFiniteMeasure (pathLaw μ X) := by rw [pathLaw_def]; infer_instance
  refine measure_eq_of_prefixProj_map_eq fun n => ?_
  have hfin : AEMeasurable (fun P : ProbabilityMeasure α =>
      (ProbabilityMeasure.pi fun _ : Fin n => P).toMeasure) (μ.map ν) :=
    TauCeti.MeasureTheory.aemeasurable_probabilityMeasure_pi_const_toMeasure
      (fun P : ProbabilityMeasure α => P) measurable_id.aemeasurable
  -- the prefix marginal of each infinite power is the corresponding finite power
  have hstep : ∀ P : ProbabilityMeasure α,
      (Measure.infinitePi fun _ : ℕ => (P : Measure α)).map (prefixProj α n)
        = (ProbabilityMeasure.pi fun _ : Fin n => P).toMeasure := by
    intro P
    have hp : prefixProj α n = fun x : ℕ → α => fun i : Fin n => x i := rfl
    rw [hp, ProbabilityMeasure.toMeasure_pi,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const P n]
  calc (pathLaw μ X).map (prefixProj α n)
      = μ.bind fun ω => (ProbabilityMeasure.pi fun _ : Fin n => ν ω).toMeasure := by
        rw [map_prefixProj_pathLaw μ hΦ n, h.prefixLaw_eq_mixture n]
    _ = ((μ.map ν).bind fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α)).map
          (prefixProj α n) := by
        rw [Measure.map_bind hpow (measurable_prefixProj n).aemeasurable]
        simp_rw [hstep]
        rw [Measure.bind_map hν hfin]

/-- *The mixing law is a function of the path law.* Two mixed i.i.d. processes with the same path
law — on possibly different sample spaces — have mixing representatives with the same law.

This is the sharp form of mixing-law uniqueness: the mixture representation writes the path law as
$`\operatorname{bind}(\pi, P \mapsto P^{\otimes \mathbb{N}})` for $`\pi` equal to {lean}`μ.map ν`,
and that assignment is injective
({name (full := TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq)}`Measure.ext_of_bind_infinitePi_eq`),
so the path law already determines $`\pi`. Comparing two witnesses for one and the same process
({forward}`mixedIID_mixingLaw_unique`) is the special case where {lean}`hpath` is {name}`rfl`. -/
theorem mixedIID_mixingLaw_eq_of_pathLaw_eq {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} [IsFiniteMeasure μ] {μ' : Measure Ω'}
    {X : ℕ → Ω → α} {Y : ℕ → Ω' → α}
    {ν : Ω → ProbabilityMeasure α} {ν' : Ω' → ProbabilityMeasure α}
    (h : MixedIIDWith μ X ν) (h' : MixedIIDWith μ' Y ν')
    (hpath : pathLaw μ X = pathLaw μ' Y) :
    μ.map ν = μ'.map ν' := by
  have : IsFiniteMeasure (μ'.map fun ω i => Y i ω) := by
    rw [← pathLaw_def, ← hpath, pathLaw_def]
    infer_instance
  have : IsFiniteMeasure μ' :=
    Measure.isFiniteMeasure_of_map (AEMeasurable.of_eval h'.aemeasurable)
  have : IsFiniteMeasure (μ.map ν) := Measure.isFiniteMeasure_map _ _
  refine TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq ?_
  rw [← pathLaw_eq_bind_infinitePi_of_mixedIIDWith h,
    ← pathLaw_eq_bind_infinitePi_of_mixedIIDWith h', hpath]

/-- *Uniqueness of the mixing law.* Two mixing representatives for the same process induce the
same law on {lean}`ProbabilityMeasure α`.

Only the _law_ {lean}`μ.map ν` is unique, not the witness. For a nondegenerate mixing law an
independent copy of a mixing representative is another one, so no witness-level a.e.-equality
theorem can conclude {lean}`ν =ᵐ[μ] ν'` from {name}`MixedIIDWith` alone; a.e. uniqueness of the
witness belongs to the conditional predicate
({name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Unique")}`TauCeti.Probability.conditionallyIID_ae_unique`).

_Finiteness_ of {lean}`μ` is load-bearing rather than decorative: for an infinite base measure,
distinct mixing measures can produce identical $`\infty`-valued finite-dimensional mixtures, so
mixing-law uniqueness fails at the hypothesis-light generality the definitions otherwise enjoy.

Normalization, however, is not needed: the proof goes through for any finite {lean}`μ`. -/
theorem mixedIID_mixingLaw_unique {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    {ν ν' : Ω → ProbabilityMeasure α}
    (h : MixedIIDWith μ X ν) (h' : MixedIIDWith μ X ν') :
    μ.map ν = μ.map ν' :=
  mixedIID_mixingLaw_eq_of_pathLaw_eq h h' rfl

/-- *Existence and uniqueness of the mixing law.* A mixed i.i.d. process under a probability law has
a unique probability measure $`\pi` on {lean}`ProbabilityMeasure α` such that its path law is the
$`\pi`-mixture of the infinite product measures $`P^{\otimes\mathbb{N}}`.

This identifies the mixing law intrinsically from the path law, rather than merely comparing the
pushforwards of two supplied mixing representatives as {name}`mixedIID_mixingLaw_unique` does. -/
theorem MixedIID.existsUnique_mixingLaw {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (h : MixedIID μ X) :
    ∃! π : ProbabilityMeasure (ProbabilityMeasure α),
      pathLaw μ X = (π : Measure (ProbabilityMeasure α)).bind
        fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α) := by
  obtain ⟨ν, hν⟩ := h.exists_mixingRepresentative
  let π : ProbabilityMeasure (ProbabilityMeasure α) :=
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) ν
  refine ⟨π, ?_, ?_⟩
  · change pathLaw μ X = (Measure.map ν μ).bind
      fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α)
    exact pathLaw_eq_bind_infinitePi_of_mixedIIDWith hν
  · intro π' hπ'
    apply ProbabilityMeasure.toMeasure_injective
    refine TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq ?_
    change (π' : Measure (ProbabilityMeasure α)).bind
        (fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α)) =
      (Measure.map ν μ).bind fun P => Measure.infinitePi fun _ : ℕ => (P : Measure α)
    exact hπ'.symm.trans (pathLaw_eq_bind_infinitePi_of_mixedIIDWith hν)

end Probability

end TauCeti
