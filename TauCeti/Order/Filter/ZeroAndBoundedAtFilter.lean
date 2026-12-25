/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaps in Mathlib's {name (full := Filter.ZeroAtFilter)}`ZeroAtFilter` /
{name (full := Filter.BoundedAtFilter)}`BoundedAtFilter` API

Mathlib's {name}`Filter.ZeroAtFilter` and {name}`Filter.BoundedAtFilter` are closed under binary
sums ({name}`Filter.ZeroAtFilter.add`, {name}`Filter.BoundedAtFilter.add`), and the bounded
functions are closed under a {name}`Finset.prod` ({name}`Filter.BoundedAtFilter.prod`, via
{forward_lean (ns := Filter.ZeroAtFilter)}`boundedFilterSubalgebra`). The additive counterpart of
that product lemma is not recorded upstream; this file adds it for both predicates.

The gap shows up wherever an operator is a finite sum of slashes: proving that such an operator
stays bounded, or stays vanishing, along the filter at $`i\infty` is an induction over the summands,
and without these each call site reruns it.

Mathlib also has no rule for pushing a vanishing function through a map.
{name (full := Filter.ZeroAtFilter)}`ZeroAtFilter` is convergence to $`0`, so only the behaviour of
that map *at $`0`* matters — global continuity is not needed, and asking for it would exclude the
topological modules that carry {name}`ContinuousAdd` rather than {name}`IsTopologicalAddGroup`.

Along the top filter, {lean}`fun {α β : Type} [Norm β] (f : α → β) => Filter.BoundedAtFilter ⊤ f` is
uniform boundedness of $`f` on the whole domain ({forward}`Filter.boundedAtFilter_top_iff`). The
quotient of real functions by the bounded ones is how heights are compared up to bounded error, so
this criterion is the one that quotient unfolds to.

Functions vanishing along a filter also form an additive subgroup when their target has continuous
negation. The subgroup below uses exactly the carrier of Mathlib's
{name}`Filter.zeroAtFilterAddSubmonoid` and {name}`Filter.zeroAtFilterSubmodule`; it supplies
additive inverses independently of any scalar ring.

## Main results

* {forward}`Filter.zeroAtFilterAddSubgroup`: the additive subgroup of functions vanishing along a
  filter.
* {forward}`Filter.ZeroAtFilter.sum`: a finite sum of functions vanishing along $`l` vanishes along
  $`l`.
* {forward}`Filter.BoundedAtFilter.sum`: a finite sum of functions bounded along $`l` is bounded
  along $`l`.
* {forward}`Filter.boundedAtFilter_top_iff`: a function is bounded along $`\top` exactly when it is
  uniformly bounded.
* {forward}`Filter.ZeroAtFilter.comp`: a function vanishing along $`l`, composed with a
  zero-preserving map continuous at $`0`, still vanishes along $`l`.

## Provenance

No code is transcribed. The gap was identified while porting the cusp chain of the AINTLIB
LeanModularForms project (Chris Birkbeck, Apache-2.0),
LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean at commit
2baa76f742bdb4fb8ee323fabba41203bd390e08: its Hecke-operator lemma on vanishing at the cusps (lines
62-70) open-codes precisely this induction with {name}`Finset.sum_induction`, which is also the
proof plan {forward (full := Filter.BoundedAtFilter.sum)}`BoundedAtFilter.sum` follows below. The
statements here are about Mathlib's {name}`Filter.ZeroAtFilter` / {name}`Filter.BoundedAtFilter` at
an arbitrary filter and index type, not about modular forms.
-/

public section

open Finset

namespace Filter

variable {α β ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → β}

/-- The additive subgroup of functions tending to zero along a filter. Its additive submonoid is
{name}`zeroAtFilterAddSubmonoid`, so it also has the carrier of {name}`zeroAtFilterSubmodule`
without requiring ring scalars. -/
def zeroAtFilterAddSubgroup [TopologicalSpace β] [AddGroup β] [ContinuousAdd β]
    [ContinuousNeg β] (l : Filter α) : AddSubgroup (α → β) where
  toAddSubmonoid := zeroAtFilterAddSubmonoid l
  neg_mem' := ZeroAtFilter.neg

@[simp]
theorem mem_zeroAtFilterAddSubgroup [TopologicalSpace β] [AddGroup β] [ContinuousAdd β]
    [ContinuousNeg β] {f : α → β} : f ∈ zeroAtFilterAddSubgroup l ↔ ZeroAtFilter l f := (Iff.rfl)

@[simp]
theorem zeroAtFilterAddSubgroup_toAddSubmonoid [TopologicalSpace β] [AddGroup β]
    [ContinuousAdd β] [ContinuousNeg β] (l : Filter α) :
    (zeroAtFilterAddSubgroup (β := β) l).toAddSubmonoid = zeroAtFilterAddSubmonoid l := (rfl)

/-- *A finite sum of functions vanishing along {lean}`l` vanishes along {lean}`l`.* The additive
companion of {name}`Filter.BoundedAtFilter.prod`. The {name}`AddCommMonoid` hypothesis is what
{name}`Finset.sum` requires. -/
theorem ZeroAtFilter.sum [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (h : ∀ i ∈ s, ZeroAtFilter l (f i)) : ZeroAtFilter l (∑ i ∈ s, f i) :=
  sum_mem (S := zeroAtFilterAddSubmonoid l) h

/-- *A finite sum of functions bounded along {lean}`l` is bounded along {lean}`l`* — the additive
companion of {name}`Filter.BoundedAtFilter.prod`. -/
theorem BoundedAtFilter.sum [SeminormedAddCommGroup β]
    (h : ∀ i ∈ s, BoundedAtFilter l (f i)) : BoundedAtFilter l (∑ i ∈ s, f i) :=
  Finset.sum_induction f (BoundedAtFilter l) (fun _ _ ↦ BoundedAtFilter.add)
    (const_boundedAtFilter l 0) h

@[simp]
theorem mem_boundedFilterSubmodule {𝕜 : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup β]
    [Module 𝕜 β] [IsBoundedSMul 𝕜 β] {g : α → β} :
    g ∈ boundedFilterSubmodule 𝕜 l ↔ BoundedAtFilter l g := (Iff.rfl)

/-- *Bounded along the top filter means uniformly bounded.* A function is bounded along $`\top`
exactly when one constant bounds its norm at every point. On an empty domain every $`C` works,
including $`C = 0`. -/
@[simp]
theorem boundedAtFilter_top_iff [Norm β] {g : α → β} :
    BoundedAtFilter ⊤ g ↔ ∃ C, ∀ a, ‖g a‖ ≤ C := by
  simp [BoundedAtFilter]

/-- *A vanishing function stays vanishing under a zero-preserving map continuous at $`0`.*

Only continuity *at $`0`* is asked for. {name}`ZeroAtFilter` is convergence to $`0`, so nothing
about {lean}`φ` away from $`0` is involved; requiring {lean}`Continuous φ` would be strictly
stronger, and for a linear map the two coincide only when the topology is translation-invariant. -/
theorem ZeroAtFilter.comp {γ : Type*} [Zero β] [TopologicalSpace β] [Zero γ] [TopologicalSpace γ]
    {g : α → β} {φ : β → γ} (hg : ZeroAtFilter l g) (hφ : ContinuousAt φ 0) (h0 : φ 0 = 0) :
    ZeroAtFilter l (φ ∘ g) := by
  have h := Filter.Tendsto.comp hφ hg
  rwa [h0] at h

/-- *Zeroing values keeps a function zero at a filter.* If {lean}`g` eventually agrees with
{lean}`f` or vanishes, then {lean}`g` inherits {name}`ZeroAtFilter`: since $`0` lies in every
neighbourhood of $`0`, the preimage of such a neighbourhood under {lean}`g` contains the
intersection of the one under {lean}`f` with the set where the hypothesis holds.

Only an eventual hypothesis is needed, because convergence along {lean}`l` sees {lean}`g` only
through sets in {lean}`l`. Stated pointwise rather than for an indicator, so it carries no
decidability hypothesis and also covers truncations that are not indicators. -/
theorem ZeroAtFilter.of_eventually_eq_or_eq_zero [Zero β] [TopologicalSpace β] {f g : α → β}
    (hf : ZeroAtFilter l f) (h : ∀ᶠ a in l, g a = f a ∨ g a = 0) : ZeroAtFilter l g := fun _ hU ↦
  Filter.mem_map.mpr (Filter.mem_of_superset
    (Filter.inter_mem (Filter.mem_map.mp (hf hU)) h) fun a ha ↦ by
      rcases ha.2 with he | he
      · simpa [he] using ha.1
      · simpa [he] using mem_of_mem_nhds hU)

end Filter

end
