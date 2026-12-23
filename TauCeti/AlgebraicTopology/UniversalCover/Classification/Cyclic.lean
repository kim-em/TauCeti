/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Covers of a space with cyclic fundamental group are determined by their degree

A pointed connected cover of $`(X, x)` is determined up to isomorphism by the subgroup of
$`\pi_1(X, x)` it recovers ({name}`IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq`), and the
index of that subgroup is the number of sheets ({name}`IsCoveringMap.card_fiber_eq_index`). In a
cyclic group a subgroup is determined by its index ({name}`IsCyclic.subgroup_eq_iff_index_eq`). So
when $`\pi_1(X, x)` is cyclic, two connected covers of $`X` with the same number of sheets over $`x`
are isomorphic over $`X`, by an isomorphism carrying any chosen point of the first fibre to any
chosen point of the second.

The number of sheets is read with {name}`Nat.card`, so an infinite fibre counts as $`0`; the
statement holds in that case as well, since in an infinite cyclic group the trivial subgroup is the
only one of index $`0`.

The main application is to the punctured disc, whose fundamental group is infinite cyclic: its
connected covers of finite degree $`e \ne 0` are all isomorphic to $`z \mapsto z^e`.

## Main declarations

* {forward}`IsCoveringMap.exists_homeomorph_comp_eq_of_card_fiber_eq`: over a base with cyclic
  $`\pi_1(X, x)`, two pointed connected covers with fibres over $`x` of the same cardinality are
  isomorphic as pointed covers.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 1.32 (the
  number of sheets is the index of the recovered subgroup) and Proposition 1.37 (pointed covers
  are classified by the recovered subgroup).
-/

public section

namespace IsCoveringMap

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X} {x : X}

/-- *Over a base with cyclic fundamental group, a pointed connected cover is determined by its
number of sheets.* If $`\pi_1(X, x)` is cyclic and the fibres of {lean}`p` and {lean}`q` over
{lean}`x` have the same cardinality, then there is a homeomorphism {lean}`E ≃ₜ F` over {lean}`X`
carrying the chosen point {lean}`e₀` of the first fibre to the chosen point {lean}`f₀` of the
second. -/
theorem exists_homeomorph_comp_eq_of_card_fiber_eq
    [IsCyclic (FundamentalGroup X x)]
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace F] [LocallyPathConnectedSpace F]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e₀ : p ⁻¹' {x}) (f₀ : q ⁻¹' {x})
    (hcard : Nat.card (p ⁻¹' {x}) = Nat.card (q ⁻¹' {x})) :
    ∃ h : E ≃ₜ F, h e₀ = f₀ ∧ q ∘ h = p :=
  hp.exists_homeomorph_comp_eq_of_range_eq hq e₀.property f₀.property <| by
    rw [IsCyclic.subgroup_eq_iff_index_eq, ← hp.card_fiber_eq_index e₀,
      ← hq.card_fiber_eq_index f₀, hcard]

end IsCoveringMap
