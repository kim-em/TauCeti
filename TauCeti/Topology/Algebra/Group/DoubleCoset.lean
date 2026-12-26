/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.OpenSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of double cosets

A double coset is open if its right-hand set is open.

For a compact open subgroup $`K` of a topological group $`G` and $`g \in G`, the double coset
$`K g K` is compact and $`G / K` is discrete, so $`K g K` is a union of finitely many left cosets of
$`K`. In the form used for Hecke operators, the indicator of $`K g K` is supported on finitely many
left cosets ({forward}`QuotientGroup.finite_support_indicator_doubleCoset`).

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC),
[src/Lib/Adelic/Hecke/Basic.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Hecke/Basic.lean)
(the source's lemma that the indicator of a double coset is a Hecke function).
-/

public section

open Function Set

/-- The double coset {lean}`DoubleCoset.doubleCoset a s t` is open whenever {lean}`t` is open. -/
theorem IsOpen.doubleCoset {G : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul G G]
    {t : Set G} (ht : IsOpen t) (a : G) (s : Set G) : IsOpen (DoubleCoset.doubleCoset a s t) := by
  rw [DoubleCoset.doubleCoset]
  exact ht.mul_left

namespace QuotientGroup

/-- For a compact open subgroup {lean}`K` of a topological group and $`g \in G`, the indicator of
the double coset $`K g K` is supported on finitely many left cosets of {lean}`K`, so the double
coset operator $`[K g K]`
({name (scope := "TauCeti.RepresentationTheory.HeckeOperator.Basic")}`Representation.doubleCosetOperator`)
is a finite sum. -/
theorem finite_support_indicator_doubleCoset {A G : Type*} [Zero A] [One A] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
    (hK_open : IsOpen (K : Set G)) (hK : IsCompact (K : Set G)) (g : G) :
    (support fun q : G ⧸ K ↦
      (DoubleCoset.doubleCoset g K K).indicator (1 : G → A) q.out).Finite := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK_open
  have h_cpt : IsCompact (DoubleCoset.doubleCoset g (K : Set G) K) :=
    (hK.mul isCompact_singleton).mul hK
  refine ((h_cpt.image QuotientGroup.continuous_mk).finite_of_discrete).subset fun q hq ↦ ?_
  exact ⟨q.out, support_indicator_subset hq, QuotientGroup.out_eq' q⟩

end QuotientGroup
