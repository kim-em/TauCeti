/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Map
public import Mathlib.Topology.Defs.Filter
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of functions along a filter

{name}`Filter.limUnder` applied to $`l` and $`f` depends only on the germ of $`f` along $`l`:
functions which agree eventually along $`l` have the same {name (full := Filter.limUnder)}`limUnder`
({forward}`Filter.limUnder_congr`). This holds for the junk value too, so no convergence hypothesis
is needed. Similarly, precomposing with a map pushes forward the underlying filter
({forward}`Filter.limUnder_comp`). Two functions which converge to the same limits along $`l` have
the same {name (full := Filter.limUnder)}`limUnder`
({forward}`Filter.limUnder_congr_of_tendsto_iff`), with no separation hypothesis:
{name (full := Filter.limUnder)}`limUnder` is chosen from the set of limits.
-/

open scoped Topology

public section

namespace Filter

/-- Functions which agree eventually along {lean}`l` have the same limit along {lean}`l`. -/
theorem limUnder_congr {α X : Type*} [TopologicalSpace X] [Nonempty X] {l : Filter α}
    {f g : α → X} (h : f =ᶠ[l] g) : limUnder l f = limUnder l g :=
  congrArg lim (map_congr h)

/-- Precomposing with a map {lean}`φ` pushes forward the filter in {name}`Filter.limUnder`. -/
theorem limUnder_comp {α β γ : Type*} {l : Filter α} [TopologicalSpace γ] [Nonempty γ]
    (g : β → γ) (φ : α → β) :
    limUnder l (g ∘ φ) = limUnder (l.map φ) g := by
  rw [limUnder, limUnder, Filter.map_map]

/-- If {lean}`f` and {lean}`g` converge to the same limits along {lean}`F`, then
{lean}`limUnder F f = limUnder F g`. No separation axiom is needed: {name}`limUnder` picks, by
choice, a point of the set of limits. -/
theorem limUnder_congr_of_tendsto_iff {α X : Type*} [TopologicalSpace X] [Nonempty X]
    {F : Filter α} {f g : α → X} (h : ∀ l, Tendsto f F (𝓝 l) ↔ Tendsto g F (𝓝 l)) :
    limUnder F f = limUnder F g :=
  congrArg Classical.epsilon (funext fun l ↦ propext (h l))

end Filter
