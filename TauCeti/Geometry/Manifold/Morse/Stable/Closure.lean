/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
public import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
import scripts.DocRoles

set_option doc.verso true

/-!
# Closures of stable and unstable manifolds

Let $`f` be a Morse function on a compact boundaryless manifold $`M`, and $`X` a pseudo-gradient
adapted to $`f` satisfying the Morse–Smale condition. Write $`p \rightsquigarrow q` when a
trajectory of $`X` runs from $`p` to $`q`, that is, when $`W^u(p) \cap W^s(q)` is nonempty
({name}`TauCeti.IsAdaptedPseudoGradient.FlowsTo`), and $`\rightsquigarrow^*` for its reflexive and
transitive closure ({name}`Relation.ReflTransGen` of {name}`TauCeti.IsAdaptedPseudoGradient.FlowsTo`
for hX, that is, of hX.FlowsTo): $`p \rightsquigarrow^* q` when $`q = p` or a finite chain of
trajectories, broken at critical points, runs from $`p` to $`q`. This file shows that the closure of
an unstable manifold is the union of the unstable manifolds of the critical points below it,

$`\overline{W^u(p)} = \bigcup_{p \rightsquigarrow^* q} W^u(q)`

({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_unstableSet`), and dually
$`\overline{W^s(q)} = \bigcup_{p \rightsquigarrow^* q} W^s(p)`
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_stableSet`).

The relation $`\rightsquigarrow^*` is a partial order, in which $`f` strictly decreases
({name}`TauCeti.IsAdaptedPseudoGradient.apply_lt_apply_of_reflTransGen`) and, under the Morse–Smale
condition, so does the Morse index
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.manifoldMorseIndex_lt_of_reflTransGen`). Only
finitely many points lie below a given one
({name}`TauCeti.IsAdaptedPseudoGradient.finite_setOf_reflTransGen`), all of them critical except
possibly the point itself. These facts about chains are proved in
{module}`TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice`. Consequently the closure of $`W^u(p)`
is a finite union of unstable manifolds, and what it adds to $`W^u(p)` lies in the unstable
manifolds of critical points of smaller index
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_unstableSet_diff_subset`). Since
$`W^u(q)` is a manifold of dimension $`\operatorname{ind}(q)`, this is the frontier condition for
the decomposition of $`M` into the unstable manifolds: what the closure of each piece adds lies in
pieces of lower dimension. Dually, what the closure of $`W^s(q)` adds lies in the stable manifolds
of critical points of larger index.

The two inclusions come from the two halves of the compactness and gluing theory of trajectories.

* *Breaking* gives $`\subseteq`. A point $`y` of the closure of $`W^u(p)` lies on the unstable
  manifold of the critical point $`a` to which it flows backwards. If $`a \ne p`, limits of
  trajectories from $`p` through $`y` break at $`a`: the closure of $`W^u(p)` also meets $`W^s(a)`
  at a point $`z \ne a`
  ({name}`TauCeti.IsAdaptedPseudoGradient.exists_mem_closure_inter_stableSet_of_mem_closure_inter_unstableSet`
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`), which flows backwards to a critical
  point $`b` with $`b \rightsquigarrow a` and $`f(a) < f(b)`. Induction on the number of critical
  points above $`f(a)` gives $`p \rightsquigarrow^* b`, so $`p \rightsquigarrow^* a`
  ({name}`TauCeti.IsAdaptedPseudoGradient.reflTransGen_of_mem_closure_unstableSet`, in
  {module}`TauCeti.Geometry.Manifold.Morse.Stable.Breaking`). This inclusion needs no Morse–Smale
  condition ({forward}`TauCeti.IsAdaptedPseudoGradient.closure_unstableSet_subset`).
* *Gluing* gives $`\supseteq`. If $`p \rightsquigarrow q`, every point $`y \ne q` of $`W^u(q)` flows
  forwards to a critical point $`r \ne q`, and the broken trajectory from $`p` to $`r` through $`q`
  and $`y` is a limit of unbroken trajectories from $`p` to $`r`
  ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.mem_closure_of_mem_unstableSet_inter_stableSet`),
  so $`y` lies in the closure of $`W^u(p)`; so does $`q`, the forward limit of a trajectory from
  $`p`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.closure_unstableSet_subset)}`closure_unstableSet_subset`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.closure_stableSet_subset)}`closure_stableSet_subset`:
  without the Morse–Smale condition, the closure of $`W^u(p)` lies in the unstable manifolds below
  $`p`, and that of $`W^s(q)` in the stable manifolds above $`q`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_unstableSet)}`IsMorseSmale.closure_unstableSet`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_stableSet)}`IsMorseSmale.closure_stableSet`:
  the closures of unstable and stable manifolds.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.mem_closure_unstableSet_iff)}`IsMorseSmale.mem_closure_unstableSet_iff`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.mem_closure_stableSet_iff)}`IsMorseSmale.mem_closure_stableSet_iff`:
  a critical point lies in the closure of $`W^u(p)` exactly when it lies below $`p`, and in the
  closure of $`W^s(q)` exactly when it lies above $`q`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_unstableSet_diff_subset)}`IsMorseSmale.closure_unstableSet_diff_subset`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_stableSet_diff_subset)}`IsMorseSmale.closure_stableSet_diff_subset`:
  the closure of $`W^u(p)` adds only unstable manifolds of smaller index, and that of $`W^s(q)` only
  stable manifolds of larger index.

## References

* F. Laudenbach, _On the Thom–Smale complex_, appendix to J.-M. Bismut and W. Zhang, *An extension
  of a theorem by Cheeger and Müller*, Astérisque *205* (1992) (the closure of an unstable
  manifold of a Morse–Smale gradient is the union of the unstable manifolds below it).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 3 (breaking and gluing of trajectories).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p q : M}

/-! ### Gluing: unstable manifolds below $`p` lie in the closure of $`W^u(p)` -/

/-- If a trajectory runs from {lean}`p` to {lean}`q`, then $`W^u(q)` lies in the closure of
$`W^u(p)`. -/
private theorem IsMorseSmale.unstableSet_subset_closure_unstableSet_of_nonempty
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hpq : (hX.flow.unstableSet p ∩ hX.flow.stableSet q).Nonempty) :
    hX.flow.unstableSet q ⊆ closure (hX.flow.unstableSet p) := by
  rcases eq_or_ne p q with rfl | hpq'
  · exact subset_closure
  obtain ⟨a, ha⟩ := hpq
  intro y hy
  by_cases hyq : y = q
  · -- `q` is the forward limit of the trajectory through `a`, which stays in `W^u(p)`.
    subst hyq
    exact mem_closure_of_tendsto (Flow.mem_stableSet.1 ha.2)
      (Eventually.of_forall fun t ↦ Flow.isInvariant_unstableSet _ p t ha.1)
  -- Otherwise `y` flows forwards to some `r ≠ q`, and the trajectory from `p` to `r` broken at `q`
  -- through `a` and `y` is a limit of unbroken trajectories from `p` to `r`.
  obtain ⟨r, -, hr⟩ := hX.exists_tendsto_atTop y
  have hyr : y ∈ hX.flow.stableSet r := Flow.mem_stableSet.2 hr
  have hqr : q ≠ r := fun hqr ↦
    hyq (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hy, hqr ▸ hyr⟩)
  refine map_mem_closure continuous_snd
    (h.mem_closure_of_mem_unstableSet_inter_stableSet hf hpq' hqr ha ⟨hy, hyr⟩) fun w hw ↦ ?_
  obtain ⟨⟨hw₁, -⟩, -, -, t, ht⟩ := hw
  rw [← ht]
  exact Flow.isInvariant_unstableSet _ p t hw₁

/-- If a trajectory runs from {lean}`p` to {lean}`q`, then $`W^s(p)` lies in the closure of
$`W^s(q)`. -/
private theorem IsMorseSmale.stableSet_subset_closure_stableSet_of_nonempty
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hpq : (hX.flow.unstableSet p ∩ hX.flow.stableSet q).Nonempty) :
    hX.flow.stableSet p ⊆ closure (hX.flow.stableSet q) := by
  rcases eq_or_ne p q with rfl | hpq'
  · exact subset_closure
  obtain ⟨a, ha⟩ := hpq
  intro y hy
  by_cases hyp : y = p
  · -- `p` is the backward limit of the trajectory through `a`, which stays in `W^s(q)`.
    subst hyp
    exact mem_closure_of_tendsto (Flow.mem_unstableSet.1 ha.1)
      (Eventually.of_forall fun t ↦ Flow.isInvariant_stableSet _ q t ha.2)
  -- Otherwise `y` flows backwards to some `x ≠ p`, and the trajectory from `x` to `q` broken at `p`
  -- through `y` and `a` is a limit of unbroken trajectories from `x` to `q`.
  obtain ⟨x, -, hx⟩ := hX.exists_tendsto_atBot y
  have hyx : y ∈ hX.flow.unstableSet x := Flow.mem_unstableSet.2 hx
  have hxp : x ≠ p := fun hxp ↦
    hyp (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hxp ▸ hyx, hy⟩)
  exact map_mem_closure continuous_fst
    (h.mem_closure_of_mem_unstableSet_inter_stableSet hf hxp hpq' ⟨hyx, hy⟩ ha)
    fun w hw ↦ hw.1.2

/-- *Unstable manifolds below {lean}`p` lie in the closure of $`W^u(p)`.* Under the Morse–Smale
condition, if a chain of trajectories runs from {lean}`p` to {lean}`q`, then $`W^u(q)` lies in the
closure of $`W^u(p)`. -/
theorem IsMorseSmale.unstableSet_subset_closure_unstableSet (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpq : Relation.ReflTransGen hX.FlowsTo p q) :
    hX.flow.unstableSet q ⊆ closure (hX.flow.unstableSet p) := by
  induction hpq with
  | refl => exact subset_closure
  | tail _ hbc ih =>
    exact (h.unstableSet_subset_closure_unstableSet_of_nonempty hf (flowsTo_iff.1 hbc)).trans
      (closure_minimal ih isClosed_closure)

/-- *Stable manifolds above {lean}`q` lie in the closure of $`W^s(q)`.* Under the Morse–Smale
condition, if a chain of trajectories runs from {lean}`p` to {lean}`q`, then $`W^s(p)` lies in the
closure of $`W^s(q)`. -/
theorem IsMorseSmale.stableSet_subset_closure_stableSet (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpq : Relation.ReflTransGen hX.FlowsTo p q) :
    hX.flow.stableSet p ⊆ closure (hX.flow.stableSet q) := by
  induction hpq with
  | refl => exact subset_closure
  | tail _ hbc ih =>
    exact ih.trans (closure_minimal
      (h.stableSet_subset_closure_stableSet_of_nonempty hf (flowsTo_iff.1 hbc)) isClosed_closure)

/-! ### The closures -/

/-- *The closure of $`W^u(p)` lies in the unstable manifolds below {lean}`p`.* Every point of the
closure of $`W^u(p)` lies on the unstable manifold $`W^u(q)` of a point $`q` reached from {lean}`p`
by a chain of trajectories. -/
theorem closure_unstableSet_subset (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f)
    (p : M) :
    closure (hX.flow.unstableSet p) ⊆ ⋃ (q) (_ : Relation.ReflTransGen hX.FlowsTo p q),
        hX.flow.unstableSet q := fun y hy ↦ by
  obtain ⟨a, -, ha⟩ := hX.exists_tendsto_atBot y
  have hya : y ∈ hX.flow.unstableSet a := Flow.mem_unstableSet.2 ha
  exact mem_iUnion₂.2 ⟨a, reflTransGen_of_mem_closure_unstableSet hf hy hya, hya⟩

/-- *The closure of $`W^s(q)` lies in the stable manifolds above {lean}`q`.* Every point of the
closure of $`W^s(q)` lies on the stable manifold $`W^s(p)` of a point $`p` from which a chain of
trajectories runs to {lean}`q`. -/
theorem closure_stableSet_subset (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f)
    (q : M) :
    closure (hX.flow.stableSet q) ⊆ ⋃ (p) (_ : Relation.ReflTransGen hX.FlowsTo p q),
        hX.flow.stableSet p := fun y hy ↦ by
  obtain ⟨b, -, hb⟩ := hX.exists_tendsto_atTop y
  have hyb : y ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hb
  exact mem_iUnion₂.2 ⟨b, reflTransGen_of_mem_closure_stableSet hf hy hyb, hyb⟩

/-- *The closure of an unstable manifold.* Under the Morse–Smale condition, the closure of $`W^u(p)`
is the union of the unstable manifolds $`W^u(q)` of the points $`q` reached from {lean}`p` by chains
of trajectories. -/
theorem IsMorseSmale.closure_unstableSet (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (p : M) :
    closure (hX.flow.unstableSet p) = ⋃ (q) (_ : Relation.ReflTransGen hX.FlowsTo p q),
        hX.flow.unstableSet q :=
  (hX.closure_unstableSet_subset hf p).antisymm
    (iUnion₂_subset fun _ hq ↦ h.unstableSet_subset_closure_unstableSet hf hq)

/-- *The closure of a stable manifold.* Under the Morse–Smale condition, the closure of $`W^s(q)`
is the union of the stable manifolds $`W^s(p)` of the points $`p` from which chains of trajectories
run to {lean}`q`. -/
theorem IsMorseSmale.closure_stableSet (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (q : M) :
    closure (hX.flow.stableSet q) = ⋃ (p) (_ : Relation.ReflTransGen hX.FlowsTo p q),
        hX.flow.stableSet p :=
  (hX.closure_stableSet_subset hf q).antisymm
    (iUnion₂_subset fun _ hp ↦ h.stableSet_subset_closure_stableSet hf hp)

/-- *The critical points in the closure of $`W^u(p)`* are the critical points below {lean}`p`: under
the Morse–Smale condition, a critical point {lean}`q` lies in the closure of $`W^u(p)` exactly when
a chain of trajectories runs from {lean}`p` to {lean}`q`. -/
theorem IsMorseSmale.mem_closure_unstableSet_iff (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) :
    q ∈ closure (hX.flow.unstableSet p) ↔ Relation.ReflTransGen hX.FlowsTo p q :=
  ⟨fun hq' ↦ reflTransGen_of_mem_closure_unstableSet hf hq'
      (hX.mem_unstableSet_inter_stableSet_self hq).1,
    fun hpq ↦ h.unstableSet_subset_closure_unstableSet hf hpq
      (hX.mem_unstableSet_inter_stableSet_self hq).1⟩

/-- *The critical points in the closure of $`W^s(q)`* are the critical points above {lean}`q`: under
the Morse–Smale condition, a critical point {lean}`p` lies in the closure of $`W^s(q)` exactly when
a chain of trajectories runs from {lean}`p` to {lean}`q`. -/
theorem IsMorseSmale.mem_closure_stableSet_iff (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) :
    p ∈ closure (hX.flow.stableSet q) ↔ Relation.ReflTransGen hX.FlowsTo p q :=
  ⟨fun hp' ↦ reflTransGen_of_mem_closure_stableSet hf hp'
      (hX.mem_unstableSet_inter_stableSet_self hp).2,
    fun hpq ↦ h.stableSet_subset_closure_stableSet hf hpq
      (hX.mem_unstableSet_inter_stableSet_self hp).2⟩

/-- *The closure of $`W^u(p)` adds only unstable manifolds of smaller index.* Under the Morse–Smale
condition, the points of the closure of $`W^u(p)` outside $`W^u(p)` lie on the unstable manifolds of
critical points $`q` below {lean}`p` with $`\operatorname{ind}(q) < \operatorname{ind}(p)`, which
have smaller dimension than $`W^u(p)`. -/
theorem IsMorseSmale.closure_unstableSet_diff_subset (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (p : M) :
    closure (hX.flow.unstableSet p) \ hX.flow.unstableSet p ⊆
      ⋃ (q) (_ : Relation.ReflTransGen hX.FlowsTo p q)
        (_ : manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f p),
        hX.flow.unstableSet q := by
  rintro y ⟨hy, hyp⟩
  obtain ⟨a, -, ha⟩ := hX.exists_tendsto_atBot y
  have hya : y ∈ hX.flow.unstableSet a := Flow.mem_unstableSet.2 ha
  have hap : a ≠ p := fun hap ↦ hyp (hap ▸ hya)
  simp only [mem_iUnion]
  exact ⟨a, reflTransGen_of_mem_closure_unstableSet hf hy hya,
    h.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf hap ⟨y, hy, hya⟩, hya⟩

/-- *The closure of $`W^s(q)` adds only stable manifolds of larger index.* Under the Morse–Smale
condition, the points of the closure of $`W^s(q)` outside $`W^s(q)` lie on the stable manifolds of
critical points $`p` above {lean}`q` with $`\operatorname{ind}(q) < \operatorname{ind}(p)`. -/
theorem IsMorseSmale.closure_stableSet_diff_subset (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (q : M) :
    closure (hX.flow.stableSet q) \ hX.flow.stableSet q ⊆
      ⋃ (p) (_ : Relation.ReflTransGen hX.FlowsTo p q)
        (_ : manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f p),
        hX.flow.stableSet p := by
  rintro y ⟨hy, hyq⟩
  obtain ⟨b, -, hb⟩ := hX.exists_tendsto_atTop y
  have hyb : y ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hb
  have hbq : b ≠ q := fun hbq ↦ hyq (hbq ▸ hyb)
  simp only [mem_iUnion]
  exact ⟨b, reflTransGen_of_mem_closure_stableSet hf hy hyb,
    h.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf hbq ⟨y, hy, hyb⟩, hyb⟩

end IsAdaptedPseudoGradient

end TauCeti
