/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic

set_option doc.verso true

/-!
# Negative simple roots of the graph-twisted type-D Steinberg map

The fork-exchange graph factor and Steinberg map of $`{}^2D_n(q)` act on the spin carrier's lowering
subgroups through the selected diagram permutation. The graph factor preserves the additive
parameter; the Steinberg map raises it to the small-field order $`q`.

These are the negative-simple-root counterparts of the equations in
{module}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic`, needed when identifying Steinberg
maps by their values on both signs of the simple roots. The root maps are the existing
{name (full := TauCeti.TypeDSpinCarrier.rootSubgroupPoints)}`TypeDSpinCarrier.rootSubgroupPoints`;
the formulas specialize the carrier's signed graph and Frobenius equations without asserting a
comparison with a different ambient group.

## References

* R. W. Carter, _Finite Groups of Lie Type_, §§1.15–1.17.
* R. Steinberg, _Lectures on Chevalley Groups_, Chapters 10–11.
-/

public section

namespace TauCeti.TypeTwistedDLieIndex

variable (d : TypeTwistedDLieIndex) (i : Fin d.val.rank) (u : Multiplicative d.val.Closure)

/-- The fork-exchange graph factor permutes negative simple roots without changing their
additive parameters. -/
@[simp]
theorem graphAut_rootSubgroupPoints_inr :
    d.graphAut (TypeDSpinCarrier.rootSubgroupPoints d.val.rank
      d.toTypeDDiagramLieIndex.four_le_rank (.inr i) d.val.Closure u) =
      TypeDSpinCarrier.rootSubgroupPoints d.val.rank d.toTypeDDiagramLieIndex.four_le_rank
        (.inr (d.toTypeDDiagramLieIndex.toGraphTwistedIndex.diagramPerm i)) d.val.Closure u := by
  rw [graphAut_def, TypeDSpinCarrier.graphAutPoints_rootSubgroupPoints,
    TypeDSpinCarrier.graphRootPerm_inr, diagramPerm_toGraphTwistedIndex]

/-- The $`{}^2D_n(q)` Steinberg map exchanges the fork nodes on negative simple roots and raises
their additive parameters to $`q`. -/
@[simp]
theorem steinberg_rootSubgroupPoints_inr :
    d.steinberg (TypeDSpinCarrier.rootSubgroupPoints d.val.rank
      d.toTypeDDiagramLieIndex.four_le_rank (.inr i) d.val.Closure u) =
      TypeDSpinCarrier.rootSubgroupPoints d.val.rank d.toTypeDDiagramLieIndex.four_le_rank
        (.inr (d.toTypeDDiagramLieIndex.toGraphTwistedIndex.diagramPerm i)) d.val.Closure
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ d.val.fieldOrder)) := by
  rw [steinberg_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TypeDDiagramLieIndex.frobenius_def, TypeDSpinCarrier.frobenius_rootSubgroupPoints,
    ← d.val.fieldOrder_eq_characteristic_pow, graphAut_rootSubgroupPoints_inr]

end TauCeti.TypeTwistedDLieIndex
