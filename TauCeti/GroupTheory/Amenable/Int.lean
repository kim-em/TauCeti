/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Average
public import TauCeti.MeasureTheory.Group.Foelner.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Amenability of the integers

The intervals $`\{0, \ldots, n\}` form an additive Følner sequence on $`\mathbb{Z}` for counting
measure ({name}`TauCeti.isAddFoelner_int_Icc`), hence witness {lean}`TauCeti.HasAddFoelnerSets ℤ`
and transport across {name}`Multiplicative.ofAdd` to
{lean}`TauCeti.HasFoelnerSets (Multiplicative ℤ)`. The averaging criterion then makes $`\mathbb{Z}`
an amenable additive topological group for every additive-group topology, and
{lean}`Multiplicative ℤ` an amenable topological group for every group topology.

Amenability of $`\mathbb{Z}` is the base case for proving amenability of finitely generated abelian
groups via finite products of $`\mathbb{Z}` and surjective homomorphisms.

## Main results

* {forward}`TauCeti.hasAddFoelnerSets_int`: $`\mathbb{Z}` has additive Følner sets.
* {forward}`TauCeti.isFoelner_multiplicative_int_Icc`: the images of $`\{0, \ldots, n\}` under
  {name}`Multiplicative.ofAdd` form a counting-measure Følner sequence on {lean}`Multiplicative ℤ`.
* {forward}`TauCeti.hasFoelnerSets_multiplicative_int`: {lean}`Multiplicative ℤ` has Følner sets.
* {forward}`TauCeti.AddAmenable.int`: $`\mathbb{Z}` is additively amenable for every additive-group
  topology.
* {forward}`TauCeti.Amenable.multiplicative_int`: {lean}`Multiplicative ℤ` is amenable for every
  group topology.

## References

* A. Garrido, _An introduction to amenable groups_, Example 3.5.
* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Example G.5.4.
-/

public section

open Filter Finset MeasureTheory
open scoped Pointwise symmDiff

namespace TauCeti

/-- The additive group $`\mathbb{Z}` has Følner sets, witnessed by the intervals
$`\{0, \ldots, n\}`. -/
theorem hasAddFoelnerSets_int : HasAddFoelnerSets ℤ :=
  isAddFoelner_int_Icc.hasAddFoelnerSets

/-- Transporting the intervals $`\{0, \ldots, n\}` along {name}`Multiplicative.ofAdd` gives a
counting-measure Følner sequence on {lean}`Multiplicative ℤ`. -/
theorem isFoelner_multiplicative_int_Icc :
    IsFoelner (Multiplicative ℤ) Measure.count atTop
      (fun n : ℕ => Multiplicative.ofAdd '' (Icc 0 (n : ℤ) : Set ℤ)) :=
  isFoelner_count_image_ofAdd_iff.2 isAddFoelner_int_Icc

/-- The multiplicative integer group {lean}`Multiplicative ℤ` has Følner sets. -/
theorem hasFoelnerSets_multiplicative_int : HasFoelnerSets (Multiplicative ℤ) :=
  hasFoelnerSets_multiplicative_iff.2 hasAddFoelnerSets_int

/-- The additive group of integers is amenable for every additive-group topology. -/
instance AddAmenable.int
    {integerTopology : TopologicalSpace ℤ}
    [hTopology : letI := integerTopology; IsTopologicalAddGroup ℤ] :
    letI := integerTopology; AddAmenable ℤ := by
  let := integerTopology
  exact .of_hasAddFoelnerSets hasAddFoelnerSets_int

/-- The multiplicative integer group is amenable for every group topology. -/
instance Amenable.multiplicative_int
    {integerTopology : TopologicalSpace (Multiplicative ℤ)}
    [hTopology : letI := integerTopology; IsTopologicalGroup (Multiplicative ℤ)] :
    letI := integerTopology; Amenable (Multiplicative ℤ) := by
  let := integerTopology
  exact .of_hasFoelnerSets hasFoelnerSets_multiplicative_int

end TauCeti
