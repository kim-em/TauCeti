/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Commutation.Homotopy.Equation
public import TauCeti.KnotTheory.Grid.Homology.Commutation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutation invariance of $`GH^{-}`

Let $`C` be validated data for a column commutation of a grid diagram $`G`, exchanging the column
$`a = C.\mathrm{column}` with $`b = \operatorname{finRotate}(n, a)`, and let $`G'`, the result of
{name}`TauCeti.GridDiagram.swapColumns` applied to $`G` at $`a` and $`b` be the commuted diagram.
The reverse data {name}`TauCeti.GridDiagram.ColumnCommutationData.reverse` of $`C` commutes $`G'`
back to $`\operatorname{swapColumns}(G', a, b)`, which is $`G` again. Write
$`\Phi : GC^{-}(G) \to GC^{-}(G')` for the pentagon-counting map of $`C`,
$`\Psi : GC^{-}(G') \to GC^{-}(G)` for that of $`\operatorname{reverse}(C)`, and $`H`, $`H'` for the
hexagon-counting maps of $`C` and {name}`TauCeti.GridDiagram.ColumnCommutationData.reverse` of $`C`.
Over a commutative semiring of characteristic two, the homotopy equation
{name (full := TauCeti.GridDiagram.unblockedDifferential_commutationHomotopy_add_eq)}`GridDiagram.unblockedDifferential_commutationHomotopy_add_eq`
of $`\operatorname{reverse}(C)` reads

  $`\partial' \circ H' + H' \circ \partial' = 1 + \Phi \circ \Psi`,

once the double swap is identified with $`G`
({name (full := TauCeti.GridDiagram.unblockedDifferential_commutationHomotopy_reverse_add_eq)}`GridDiagram.unblockedDifferential_commutationHomotopy_reverse_add_eq`),
and $`\Psi` is a chain map $`GC^{-}(G') \to GC^{-}(G)`
({name (full := TauCeti.GridDiagram.commutationMap_reverse_comp_unblockedDifferential)}`GridDiagram.commutationMap_reverse_comp_unblockedDifferential`).
Together with the homotopy equation of $`C` itself, $`\Phi` and $`\Psi` are mutually inverse chain
homotopy equivalences. In particular, on cycles, $`\Psi \circ \Phi` and $`\Phi \circ \Psi` are the
identity up to a boundary.

Over a commutative ring of characteristic two this shows that the map $`\Phi_*` induced on $`GH^{-}`
({name (full := TauCeti.GridDiagram.unblockedHomologyCommutationMap)}`GridDiagram.unblockedHomologyCommutationMap`)
is bijective
({forward (full := TauCeti.GridDiagram.unblockedHomologyCommutationMap_bijective)}`GridDiagram.unblockedHomologyCommutationMap_bijective`).
Since $`\Phi_*` preserves the $`(O\text{-Maslov}, \text{Alexander})` bigrading and is semilinear
along a renaming of the variables, for knot grids it is a bigraded $`R[U]`-isomorphism of degree
zero, so $`GH^{-}` does not change under any elementary commutation
({name (scope := "TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance")}`TauCeti.GridDiagram.IsKnot.bigradedUnblockedHomologyIsomorphic_of_isCommutation`,
in {module -checked}`TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance`).

## Main results

* {forward}`TauCeti.GridDiagram.unblockedHomologyCommutationMap_bijective`: *commutation invariance
  of $`GH^{-}`*, the commutation map on unblocked grid homology is bijective.

## References

Commutation invariance of grid homology is Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Section 5.1, and Manolescu--Ozsváth--Szabó--Thurston, *On combinatorial link Floer
homology*, Geom. Topol. 11 (2007), Section 3.1 (arXiv:math/0610559).
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (C : ColumnCommutationData G) (R : Type*)

local notation "G'" => G.swapColumns C.column (finRotate n C.column)

/-! ### Bijectivity on homology -/

variable [CommRing R] [CharP R 2]

/-- *Commutation invariance of $`GH^{-}`.* The map induced on unblocked grid homology by the
pentagon map of a validated column commutation is bijective. -/
theorem unblockedHomologyCommutationMap_bijective :
    Function.Bijective (G.unblockedHomologyCommutationMap R C) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, fun y => ?_⟩
  · -- If `Φ z = ∂' w`, then `z = Ψ Φ z - ∂ H z = ∂ (Ψ w - H z)`.
    obtain ⟨z, rfl⟩ := G.unblockedHomologyClass_surjective R y
    rw [unblockedHomologyCommutationMap_unblockedHomologyClass,
      unblockedHomologyClass_eq_zero_iff] at hy
    obtain ⟨w, hw⟩ := hy
    rw [unblockedHomologyClass_eq_zero_iff]
    refine ⟨(G').commutationMap R C.reverse w - G.commutationHomotopy R C z, ?_⟩
    have hΨ := LinearMap.congr_fun (G.commutationMap_reverse_comp_unblockedDifferential R C) w
    simp only [LinearMap.comp_apply, hw] at hΨ
    rw [map_sub, ← hΨ, G.commutationMap_reverse_commutationMap_of_mem_ker C R z.property,
      add_sub_cancel_right]
  · -- The class of a cycle `z` of `GC⁻(G')` is the image of the class of `Ψ z`, since
    -- `Φ Ψ z - z = ∂' H' z`.
    obtain ⟨z, rfl⟩ := (G').unblockedHomologyClass_surjective R y
    have hΨz : (G').commutationMap R C.reverse z ∈ LinearMap.ker (G.unblockedDifferential R) := by
      have h := (G').commutationMap_mem_ker_unblockedDifferential R C.reverse z.property
      simpa only [ColumnCommutationData.reverse_column, swapColumns_swapColumns] using h
    refine ⟨G.unblockedHomologyClass R ⟨_, hΨz⟩, ?_⟩
    rw [unblockedHomologyCommutationMap_unblockedHomologyClass, ← sub_eq_zero, ← map_sub,
      unblockedHomologyClass_eq_zero_iff]
    refine ⟨(G').commutationHomotopy R C.reverse z, ?_⟩
    simp only [AddSubgroupClass.coe_sub,
      G.commutationMap_commutationMap_reverse_of_mem_ker C R z.property, add_sub_cancel_left]

end GridDiagram

end TauCeti
