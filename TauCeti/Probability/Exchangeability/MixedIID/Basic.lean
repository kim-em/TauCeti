/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Basic
public import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.Constructions.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed i.i.d. families

A family is _mixed i.i.d._ when there is a measurable random probability measure
$`\nu : \Omega \to \operatorname{ProbabilityMeasure}(\alpha)` such that every finite block of
*distinct* coordinates has, as its law, the $`\nu`-mixture of the corresponding product measure, and
every coordinate is $`\mu`-a.e. measurable. The predicate
{forward (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith`, applied to $`\mu`, $`X` and
$`\nu`, names the witness $`\nu`;
{forward (full := TauCeti.Probability.MixedIID)}`MixedIID` is the existential wrapper.

⚠ This is a property of the *unconditional* finite-dimensional laws: the mixture identity constrains
each finite block's marginal law, never the joint law of $`(\nu, X)`. It is therefore _not_
conditional independence, and is deliberately not named
{name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Basic")}`TauCeti.Probability.ConditionallyIID`
— that name belongs to the genuine joint-law disintegration
$`\operatorname{Law}(\nu, \mathrm{block}) = \int \delta_{\nu(\omega)} \otimes (\nu(\omega))^{\otimes m} \, d\mu(\omega)`
(Kallenberg 2005, §1.1 eq. (2)), which strictly strengthens the identity below at a fixed $`\nu`:
for a nondegenerate mixing law an *independent copy* of a directing measure also witnesses
{forward (full := TauCeti.Probability.MixedIIDWith)}`MixedIIDWith`, while the family is not
conditionally i.i.d. given it. A $`\nu` witnessing only the mixture identity is called a *mixing
representative*; _directing measure_ is reserved for the conditional predicate's witness.

The index type is arbitrary, matching
{name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Basic")}`TauCeti.Probability.ConditionallyIIDWith`:
the definition quantifies only over injective selections {forward_lean}`Fin m → ι`, and nothing in
it uses the order structure of $`\mathbb{N}`. Sequence-level users get the $`\iota = \mathbb{N}`
case by unification.

Exchangeability splits along that line. At an arbitrary index type the mixture identity gives
{name (scope := "TauCeti.Probability.Exchangeability.Family")}`TauCeti.Probability.MixedIIDWith.exchangeableFamily`,
in {module -checked}`TauCeti.Probability.Exchangeability.Family`; the sequence-level
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.exchangeable`
and
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.exchangeableAt`,
which conclude the $`\mathbb{N}`-indexed {name}`TauCeti.Probability.Exchangeable` predicate, stay in
{module -checked}`TauCeti.Probability.Exchangeability.MixedIID.Implications`.

The other _consequences_ over $`\mathbb{N}` —
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.prefixLaw_eq_mixture`,
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.blockLaw_eq_prefixLaw_of_injective`,
contractability, the path-law representation, and mixing-law uniqueness — remain sequence-level,
because those genuinely use prefixes, shifts, or $`\mathbb{N}`-indexed products.

This file adds the mixed-i.i.d. definitions and destructors, together with the
rectangle-factorization characterization used by the common de Finetti ending. The exchangeability
implications live in two places, along the same line as above: the sequence-level
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.exchangeable`
and
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.exchangeableAt`,
which conclude the $`\mathbb{N}`-indexed {name}`TauCeti.Probability.Exchangeable`, are in
{module -checked}`TauCeti.Probability.Exchangeability.MixedIID.Implications`; the index-generic
{name (scope := "TauCeti.Probability.Exchangeability.Family")}`TauCeti.Probability.MixedIIDWith.exchangeableFamily`
and
{name (scope := "TauCeti.Probability.Exchangeability.Family")}`TauCeti.Probability.MixedIID.exchangeableFamily`,
which conclude
{name (scope := "TauCeti.Probability.Exchangeability.Family")}`TauCeti.Probability.ExchangeableFamily`,
are in {module -checked}`TauCeti.Probability.Exchangeability.Family` beside the conditional analogue
they mirror.

These declarations are adapted from the
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability) sources pinned at
commit [e0532e5][src-commit], with Tau Ceti API names and hypotheses.

[src-commit]: https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace Probability

variable {Ω α ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Mixed i.i.d.-ness with a specified mixing representative {lean}`ν`: the coordinates are a.e.
measurable, the random measure {lean}`ν` is measurable, and along every finite selection $`k` of
*distinct* coordinates the block law is the {lean}`ν`-mixture of the product measure
{name}`ProbabilityMeasure.pi` of the constant family $`\nu(\omega)`. Distinctness
({forward_lean}`Function.Injective k`) is what product laws need, in contrast with the order
condition {name}`StrictMono` of {name}`Contractable`.

Coordinatewise a.e. measurability is part of the definition because {name}`Measure.map` sends a
function that is not a.e. measurable to a junk Dirac mass, so the mixture identity alone cannot see
measurability; compare {name (scope := "Mathlib.Probability.HasLaw")}`ProbabilityTheory.HasLaw` in
Mathlib. -/
@[grind unfold]
def MixedIIDWith (μ : Measure Ω) (X : ι → Ω → α) (ν : Ω → ProbabilityMeasure α) :
    Prop :=
  (∀ i, AEMeasurable (X i) μ) ∧ Measurable ν ∧
    ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
      blockLaw μ X k = μ.bind fun ω => (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure

/-- Constructor: a.e. measurable coordinates and a measurable mixing representative together
with the finite-block mixture identity. -/
theorem MixedIIDWith.intro {μ : Measure Ω} {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α}
    (hX : ∀ i, AEMeasurable (X i) μ) (hν : Measurable ν)
    (h : ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
      blockLaw μ X k = μ.bind fun ω => (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure) :
    MixedIIDWith μ X ν :=
  ⟨hX, hν, h⟩

/-- Simp normal form for {name}`MixedIIDWith`. -/
@[simp]
theorem mixedIIDWith_iff {μ : Measure Ω} {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α} :
    MixedIIDWith μ X ν ↔
      (∀ i, AEMeasurable (X i) μ) ∧ Measurable ν ∧
        ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
          blockLaw μ X k = μ.bind fun ω => (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure :=
  Iff.rfl

/-- Mixed i.i.d.-ness: existence of a mixing representative. -/
def MixedIID (μ : Measure Ω) (X : ι → Ω → α) : Prop :=
  ∃ ν : Ω → ProbabilityMeasure α, MixedIIDWith μ X ν

/-- Constructor from a mixing representative together with its witness. -/
theorem MixedIID.of_mixingRepresentative {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν) : MixedIID μ X :=
  ⟨ν, h⟩

/-- Simp normal form for the existential wrapper {name}`MixedIID`. -/
@[simp]
theorem mixedIID_iff {μ : Measure Ω} {X : ι → Ω → α} :
    MixedIID μ X ↔ ∃ ν : Ω → ProbabilityMeasure α, MixedIIDWith μ X ν :=
  Iff.rfl

/-- The mixing representative of a {name}`MixedIIDWith` witness is measurable. -/
theorem MixedIIDWith.measurable_mixingRepresentative {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν) : Measurable ν :=
  h.2.1

/-- The defining finite-block mixture identity of a {name}`MixedIIDWith` witness: along an injective
selection the block law is the {lean}`ν`-mixture of the product measure. The prefix specialization
is
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Implications")}`TauCeti.Probability.MixedIIDWith.prefixLaw_eq_mixture`.
-/
theorem MixedIIDWith.blockLaw_eq_mixture {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν)
    {m : ℕ} (k : Fin m → ι) (hk : Function.Injective k) :
    blockLaw μ X k = μ.bind fun ω => (ProbabilityMeasure.pi fun _ : Fin m => ν ω).toMeasure :=
  h.2.2 m k hk

/-- The coordinates of a {name}`MixedIIDWith` family are a.e. measurable. -/
theorem MixedIIDWith.aemeasurable {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν) (i : ι) :
    AEMeasurable (X i) μ :=
  h.1 i

/-- *Coordinatewise a.e. measurability from mixed i.i.d.-ness*, without naming a representative.
The conclusion does not mention the mixing representative, so this is the natural level; the
witness-level {name}`MixedIIDWith.aemeasurable` is its specialization. -/
theorem MixedIID.aemeasurable {μ : Measure Ω} {X : ι → Ω → α} (h : MixedIID μ X) (i : ι) :
    AEMeasurable (X i) μ := by
  obtain ⟨ν, hν⟩ := h
  exact hν.aemeasurable i

/-- A {name}`MixedIID` family has a mixing representative. -/
theorem MixedIID.exists_mixingRepresentative {μ : Measure Ω} {X : ι → Ω → α}
    (h : MixedIID μ X) :
    ∃ ν : Ω → ProbabilityMeasure α, MixedIIDWith μ X ν :=
  h

/-- A family with a.e. measurable coordinates is {lean}`MixedIIDWith μ X ν` once every injective
finite block has the same rectangle values as the corresponding random product-measure
mixture. -/
theorem mixedIIDWith_of_forall_rectangles {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α}
    (hX : ∀ i, AEMeasurable (X i) μ) (hν : Measurable ν)
    (h_rect : ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
      ∀ B : Fin m → Set α, (∀ i, MeasurableSet (B i)) →
        blockLaw μ X k (Set.univ.pi B) =
          ∫⁻ ω, ∏ i : Fin m, (ν ω : Measure α) (B i) ∂μ) :
    MixedIIDWith μ X ν := by
  refine MixedIIDWith.intro hX hν ?_
  intro m k hk
  refine Measure.ext_pi ?_
  intro B hB
  rw [h_rect m k hk B hB]
  rw [TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_pi ν hν.aemeasurable B hB]

/-- A {name}`MixedIIDWith` witness gives the expected rectangle factorization for every injective
finite block. -/
@[grind =>]
theorem MixedIIDWith.blockLaw_univ_pi {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν)
    {m : ℕ} (k : Fin m → ι) (hk : Function.Injective k)
    (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    blockLaw μ X k (Set.univ.pi B) =
      ∫⁻ ω, ∏ i : Fin m, (ν ω : Measure α) (B i) ∂μ := by
  rw [h.blockLaw_eq_mixture k hk]
  have hν_ae : AEMeasurable ν μ := h.measurable_mixingRepresentative.aemeasurable
  rw [TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_pi ν hν_ae B hB]

/-- Rectangle factorization is equivalent to the named {name}`MixedIIDWith` relation, for a family
with a.e. measurable coordinates. -/
theorem mixedIIDWith_iff_forall_rectangles {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → α} {ν : Ω → ProbabilityMeasure α} :
    MixedIIDWith μ X ν ↔
      (∀ i, AEMeasurable (X i) μ) ∧ Measurable ν ∧
        ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
          ∀ B : Fin m → Set α, (∀ i, MeasurableSet (B i)) →
            blockLaw μ X k (Set.univ.pi B) =
              ∫⁻ ω, ∏ i : Fin m, (ν ω : Measure α) (B i) ∂μ := by
  constructor
  · intro h
    exact ⟨h.aemeasurable, h.measurable_mixingRepresentative,
      fun m k hk B hB => h.blockLaw_univ_pi k hk B hB⟩
  · rintro ⟨hX, hν, h_rect⟩
    exact mixedIIDWith_of_forall_rectangles hX hν h_rect

/-- Rectangle factorization is equivalent to the existential {name}`MixedIID` relation. -/
theorem mixedIID_iff_exists_forall_rectangles {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → α} :
    MixedIID μ X ↔
      ∃ ν : Ω → ProbabilityMeasure α, (∀ i, AEMeasurable (X i) μ) ∧ Measurable ν ∧
        ∀ (m : ℕ) (k : Fin m → ι), Function.Injective k →
          ∀ B : Fin m → Set α, (∀ i, MeasurableSet (B i)) →
            blockLaw μ X k (Set.univ.pi B) =
              ∫⁻ ω, ∏ i : Fin m, (ν ω : Measure α) (B i) ∂μ := by
  simp_rw [mixedIID_iff, mixedIIDWith_iff_forall_rectangles]

/-- *Reindexing a mixing representative along an injection.* A finite injective selection from the
reindexed family is a finite injective selection from the original, so the mixture identity is
inherited with the same witness. -/
theorem MixedIIDWith.comp_injective {μ : Measure Ω} {X : ι → Ω → α}
    {ν : Ω → ProbabilityMeasure α} (h : MixedIIDWith μ X ν) {f : κ → ι}
    (hf : Function.Injective f) : MixedIIDWith μ (fun j => X (f j)) ν := by
  refine MixedIIDWith.intro (fun j => h.aemeasurable (f j))
    h.measurable_mixingRepresentative fun m k hk => ?_
  simpa only [blockLaw_def, Function.comp_apply] using
    h.blockLaw_eq_mixture (f ∘ k) (hf.comp hk)

/-- *Reindexing a mixed i.i.d. family along an injection*, existential form. -/
theorem MixedIID.comp_injective {μ : Measure Ω} {X : ι → Ω → α} (h : MixedIID μ X) {f : κ → ι}
    (hf : Function.Injective f) : MixedIID μ (fun j => X (f j)) :=
  let ⟨_, hν⟩ := h.exists_mixingRepresentative
  MixedIID.of_mixingRepresentative (hν.comp_injective hf)

end Probability

end TauCeti
