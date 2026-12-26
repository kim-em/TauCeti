/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Markov kernels, bundled fibrewise

{forward_lean (ns := ProbabilityTheory.Kernel)}`IsMarkovKernel κ` says exactly that every fibre of
$`\kappa`, a {name}`ProbabilityTheory.Kernel` from $`\beta` to $`\Omega` is a probability measure.
Consumers that want a _random probability measure_ — a a function from $`\beta` to
{name}`MeasureTheory.ProbabilityMeasure` $`\Omega`, the shape predicates like
{name (scope := "TauCeti.Probability.Exchangeability.MixedIID.Basic")}`TauCeti.Probability.MixedIIDWith`
and
{name (scope := "TauCeti.Probability.Exchangeability.ConditionallyIID.Basic")}`TauCeti.Probability.ConditionallyIIDWith`
take as their witness — must pair each fibre with that instance by hand.
{forward (full := ProbabilityTheory.Kernel.probabilityMeasure)}`Kernel.probabilityMeasure` does it
once.

The bundling is canonical: there is no choice to make, and correspondingly no probability-measure
lemma here, since the type already carries it.

## Main results

* {forward (full := ProbabilityTheory.Kernel.probabilityMeasure)}`Kernel.probabilityMeasure` — the
  bundled kernel;
* {forward (full := ProbabilityTheory.Kernel.probabilityMeasure_toMeasure)}`Kernel.probabilityMeasure_toMeasure`
  — its underlying measure is the kernel's fibre, and the abstraction boundary for importing
  modules;
* {forward (full := ProbabilityTheory.Kernel.measurable_probabilityMeasure)}`Kernel.measurable_probabilityMeasure`
  — measurability into
  {name}`MeasureTheory.ProbabilityMeasure` $`\Omega`;
* {forward (full := TauCeti.Probability.samplingKernel)}`samplingKernel` — the tautological Markov
  kernel from a probability measure to itself.

Stated for an arbitrary Markov kernel rather than for any particular construction. The regular
conditional distribution
{name (scope := "Mathlib.Probability.Kernel.CondDistrib")}`ProbabilityTheory.condDistrib` is one
instance; conditioning on a sub-σ-algebra is that instance with the conditioning map {name}`id`,
which is how the de Finetti directing measures arise.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {β Ω : Type*} [MeasurableSpace Ω] [mβ : MeasurableSpace β]

/-- A Markov kernel with each fibre bundled as a {name}`ProbabilityMeasure`.
Written in dot notation on the kernel, e.g. {lean}`κ.probabilityMeasure b`. -/
def probabilityMeasure (κ : Kernel β Ω) [IsMarkovKernel κ] (b : β) : ProbabilityMeasure Ω :=
  ⟨κ b, inferInstance⟩

/-- The underlying measure of a bundled fibre is the kernel's fibre.

This is the abstraction boundary: importing modules should reason through this lemma rather than
unfold {name}`probabilityMeasure`, which is why the definition is not {attr}`@[expose]`. -/
@[simp]
theorem probabilityMeasure_toMeasure (κ : Kernel β Ω) [IsMarkovKernel κ] (b : β) :
    (probabilityMeasure κ b : Measure Ω) = κ b := by
  simp only [probabilityMeasure, ProbabilityMeasure.coe_mk]

/-- The bundled kernel is measurable into {lean}`ProbabilityMeasure Ω`. -/
@[fun_prop]
theorem measurable_probabilityMeasure (κ : Kernel β Ω) [IsMarkovKernel κ] :
    Measurable (probabilityMeasure κ) :=
  κ.measurable.subtype_mk

end ProbabilityTheory.Kernel

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α]

variable (α) in
/-- *The tautological Markov kernel.* It sends each bundled probability measure to its
underlying measure on {lean}`α`, so the fibre at $`P` is $`P` itself. -/
def samplingKernel : Kernel (ProbabilityMeasure α) α :=
  ⟨fun P => (P : Measure α), measurable_subtypeVal⟩

@[simp]
theorem samplingKernel_apply (P : ProbabilityMeasure α) :
    samplingKernel α P = (P : Measure α) :=
  (rfl)

instance : IsMarkovKernel (samplingKernel α) :=
  ⟨fun P => P.property⟩

end Probability

end TauCeti
