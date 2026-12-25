/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating a measurable family at a measurable index

Mathlib's {name}`Measurable.eval` evaluates a measurable map into a product at a *fixed* coordinate.
This file records the variant where the coordinate is itself a measurable function of the point,
which is what a recursion whose next index is read off the current state needs.

The hypotheses on the index type are standard sufficient conditions for such a statement: countably
many coordinates, each of them a measurable set, so that the fibres of the index map cut the domain
into countably many measurable pieces on which the evaluation is an ordinary coordinate projection.
They are not individually necessary in degenerate cases. For suitable nontrivial measurable spaces
over an uncountable index type, however, the diagonal $`(x, i) \mapsto x(i)` need not be measurable
for the product σ-algebra.

## Main results

* {forward}`Measurable.eval_index`: measurability of $`b \mapsto g(b, f(b))`.
-/

public section

/-- *A measurable family evaluated at a measurable index is measurable.* Over a countable index type
with measurable points, {lean}`fun b => g b (f b)` is measurable as soon as the family {lean}`g` and
the index {lean}`f` are: the fibres of {lean}`f` are countably many measurable sets, and on each of
them the evaluation is a coordinate projection of {lean}`g`. -/
theorem Measurable.eval_index {β ι γ : Type*} [MeasurableSpace β] [MeasurableSpace ι]
    [MeasurableSpace γ] [Countable ι] [MeasurableSingletonClass ι] {g : β → ι → γ} {f : β → ι}
    (hg : Measurable g) (hf : Measurable f) : Measurable fun b => g b (f b) :=
  (measurable_from_prod_countable_left (f := fun p : (ι → γ) × ι => p.1 p.2)
    measurable_pi_apply).comp (hg.prodMk hf)
