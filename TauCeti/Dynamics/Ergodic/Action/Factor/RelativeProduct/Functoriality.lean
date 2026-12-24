/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the relatively independent product

Let $`\pi : X \to Z` and $`q : Y \to Z` carry finite measures $`\mu` and $`\nu` to $`\rho`. If
$`e : X \to X'` and $`f : Y \to Y'` are measurable maps over the base, $`\pi' \circ e = \pi` and
$`q' \circ f = q`, then the relatively independent product of the image measures over $`\pi'` and
$`q'` is the image of $`\operatorname{relativeIndependentJoining}(\pi, q, \mu, \nu)` under
{forward_lean}`Prod.map e f` ({forward}`TauCeti.relativeIndependentJoining_map_map`). The
disintegration of $`\operatorname{map}(e, \mu)` over $`\pi'` is the image of the disintegration of
$`\mu` over $`\pi` ({name}`TauCeti.factorDisintegration_map_ae_eq`), by Mathlib's
{name}`ProbabilityTheory.condDistrib_map` and {name}`ProbabilityTheory.condDistrib_comp`. In
particular this applies to measurable equivalences over the base, the isomorphisms of factors.

## Main results

* {forward}`TauCeti.relativeIndependentJoining_map_map`: functoriality of the relatively independent
  product under maps over the base.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y Z X' Y' : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  [MeasurableSpace X'] [StandardBorelSpace X'] [Nonempty X']
  [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y']
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] {ρ : Measure Z}
  {π : X → Z} {q : Y → Z} {π' : X' → Z} {q' : Y' → Z}

/-- *Functoriality over the base.* Let {lean}`π` and {lean}`q` carry {lean}`μ` and {lean}`ν` to
{lean}`ρ`, and let {lean}`e` and {lean}`f` be measurable maps over the base, $`\pi' \circ e = \pi`
and $`q' \circ f = q`. Then the relatively independent product of {lean}`μ.map e` and
{lean}`ν.map f` over {lean}`π'` and {lean}`q'` is the image of the relatively independent product of
{lean}`μ` and {lean}`ν` under {lean}`Prod.map e f`. This applies in particular to measurable
equivalences {lean}`e : X ≃ᵐ X'` and {lean}`f : Y ≃ᵐ Y'` over the base, via
{name}`MeasurableEquiv.measurable` of $`e` and {name}`MeasurableEquiv.measurable` of $`f`.
-/
theorem relativeIndependentJoining_map_map (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) {e : X → X'} {f : Y → Y'} (he : Measurable e)
    (hf : Measurable f) (hπ' : Measurable π') (hq' : Measurable q') (hπe : π' ∘ e = π)
    (hqf : q' ∘ f = q) :
    relativeIndependentJoining π' q' (μ.map e) (ν.map f) =
      (relativeIndependentJoining π q μ ν).map (Prod.map e f) := by
  rw [relativeIndependentJoining_eq_comp ((hπe ▸ hπ).map_of_comp hπ' he),
    relativeIndependentJoining_eq_comp hπ, Measure.map_comp _ _ (he.prodMap hf),
    ← Kernel.map_prod_map _ _ he hf]
  refine Measure.comp_congr ?_
  filter_upwards [factorDisintegration_map_ae_eq hπ he hπ' hπe,
    factorDisintegration_map_ae_eq hq hf hq' hqf] with z h₁ h₂
  rw [Kernel.prod_apply, Kernel.prod_apply, h₁, h₂]

end TauCeti
