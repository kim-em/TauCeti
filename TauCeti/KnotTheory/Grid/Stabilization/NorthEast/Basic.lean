/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.HalfTurn
public import TauCeti.KnotTheory.Grid.Stabilization.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilization invariance of $`GH^-` for the north-east corner

Up to cyclic permutations and commutations, every grid stabilization is one of two corner types
({name (scope := "TauCeti.KnotTheory.Grid.Move.Stabilization")}`TauCeti.GridDiagram.IsStabilization.exists_commutationMovesTo`):
for a column $`s` of $`G`, either
$`\operatorname{stabilizeX}_G(\operatorname{castSucc}(s), \operatorname{castSucc}(X(s)), s)`, whose
new $`O`-marking is the south-west corner of the new block, or
$`G' = \operatorname{stabilizeX}_G(\operatorname{succ}(s), \operatorname{succ}(X(s)), s)`, whose new
$`O`-marking is the north-east corner. The first is treated in
{module}`TauCeti.KnotTheory.Grid.Stabilization.Homology`. This file treats the second by the
half-turn of the torus, which exchanges the two corners
({name (full := TauCeti.GridDiagram.rotate_stabilizeX_succ)}`GridDiagram.rotate_stabilizeX_succ`):
the half-turn of $`G'` is the south-west stabilization of $`\operatorname{rotate}(G)` at the column
{name}`Fin.rev` of $`s`.

Write $`A = R[V_0, \ldots, V_{n-1}]` and $`S = R[V_0, \ldots, V_n]`. Conjugating the south-west
stabilization chain map of $`\operatorname{rotate}(G)` by the half-turns
$`GC^-(G') \to GC^-(\operatorname{rotate}(G'))` and $`GC^-(\operatorname{rotate}(G)) \to GC^-(G)`
gives a chain map $`GC^-(G') \to GC^-(G)`
({forward (full := TauCeti.GridDiagram.stabilizeXSuccChainMap)}`GridDiagram.stabilizeXSuccChainMap`).
The renamings of the variables along {name}`Fin.rev` on both sides cancel against the merging of
variables along {name}`Fin.predAbove` of $`\operatorname{rev}(s)`, so the chain map is semilinear
along the renaming $`S \to A` along {name}`Fin.predAbove` of $`s`, which merges the two variables of
the columns {name}`Fin.castSucc` of $`s` and $`\operatorname{succ}(s)` of the new block into $`V_s`,
exactly as for the south-west corner. The induced map $`GH^-(G') \to GH^-(G)`
({forward (full := TauCeti.GridDiagram.stabilizeXSuccHomologyMap)}`GridDiagram.stabilizeXSuccHomologyMap`)
is a composite of two half-turn equivalences and the south-west stabilization map of
$`\operatorname{rotate}(G)`, so it is bijective.

That this map preserves the ($`O`-Maslov, Alexander) bigrading is in
{module -checked}`TauCeti.KnotTheory.Grid.Stabilization.NorthEast.Grading`; for a knot grid it shows
that the north-east stabilization preserves $`GH^-` as a bigraded $`R[U]`-module
({name (scope := "TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance")}`TauCeti.GridDiagram.IsKnot.bigradedUnblockedHomologyIsomorphic_stabilizeX_succ`,
in {module -checked}`TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance`).

## Main definitions

* {forward}`TauCeti.GridDiagram.stabilizeXSuccChainMap`: the chain map $`GC^-(G') \to GC^-(G)` of
  the north-east stabilization, as a semilinear map.
* {forward}`TauCeti.GridDiagram.stabilizeXSuccHomologyMap`: the induced semilinear map
  $`GH^-(G') \to GH^-(G)`.

## Main results

* {forward}`TauCeti.GridDiagram.stabilizeXSuccChainMap_unblockedDifferential`:
  {forward (full := TauCeti.GridDiagram.stabilizeXSuccChainMap)}`stabilizeXSuccChainMap` commutes
  with the unblocked differentials.
* {forward}`TauCeti.GridDiagram.stabilizeXSuccHomologyMap_unblockedHomologyClass`: the class of a
  cycle $`z` goes to the class of
  {forward_lean (ns := TauCeti.GridDiagram)}`stabilizeXSuccChainMap z`.
* {forward}`TauCeti.GridDiagram.stabilizeXSuccHomologyMap_bijective`: *stabilization invariance of
  $`GH^-` for the north-east corner*, the map on homology is bijective.

## References

Stabilization invariance of grid homology is Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots
and Links*, Section 5.2, where the stabilization types other than the one treated directly are
reduced to it by the symmetries of grid diagrams of Chapter 3.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (s : Fin n) (R : Type*)

local notation "A" => MvPolynomial (Fin n) R
local notation "S" => MvPolynomial (Fin (n + 1)) R

section Semiring

variable [CommSemiring R]

/-- *The chain map of the north-east {name}`X`-stabilization.* On a chain $`c` of
$`GC^-(\operatorname{stabilizeX}_G(\operatorname{succ}(s), \operatorname{succ}(X(s)), s))` it is the
half-turn of the south-west stabilization chain map of {lean}`G.rotate` at the column {lean}`s.rev`,
applied to the half-turn of $`c`. It is semilinear along the renaming $`S \to A` along
{lean}`s.predAbove`. -/
noncomputable def stabilizeXSuccChainMap :
    GridChainMinus R (n + 1) →ₛₗ[(↑(rename (R := R) s.predAbove) : S →+* A)]
      GridChainMinus R n where
  toFun c := GridChain.halfTurnRenameEquiv R
    (G.rotate.stabilizeXChainMap s.rev R (GridChain.halfTurnRenameEquiv R c))
  map_add' c d := by simp only [map_add]
  map_smul' p c := by
    simp only [map_smulₛₗ, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, renameEquiv_apply,
      rename_rename, Function.comp_def, Fin.revPerm_apply, Fin.rev_predAbove, Fin.rev_rev]

/-- {name}`stabilizeXSuccChainMap` conjugates the south-west stabilization chain map of
{lean}`G.rotate` by the half-turns. -/
theorem stabilizeXSuccChainMap_apply (c : GridChainMinus R (n + 1)) :
    G.stabilizeXSuccChainMap s R c = GridChain.halfTurnRenameEquiv R
      (G.rotate.stabilizeXChainMap s.rev R (GridChain.halfTurnRenameEquiv R c)) :=
  (rfl)

/-- The half-turn intertwines the unblocked differentials of the north-east stabilization of
{lean}`G` and of the south-west stabilization of {lean}`G.rotate`. -/
private theorem unblockedDifferential_stabilizeX_rotate_halfTurnRenameEquiv
    (c : GridChainMinus R (n + 1)) :
    (G.rotate.stabilizeX s.rev.castSucc (G.rotate.X s.rev).castSucc s.rev).unblockedDifferential R
        (GridChain.halfTurnRenameEquiv R c) =
      GridChain.halfTurnRenameEquiv R
        ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R c) := by
  rw [← rotate_stabilizeX_succ]
  exact unblockedDifferential_rotate_halfTurnRenameEquiv _ R c

end Semiring

variable [CommRing R] [CharP R 2]

/-- *{name}`stabilizeXSuccChainMap` is a chain map*: it intertwines the unblocked differentials of
the north-east stabilization {lean}`G.stabilizeX s.succ (G.X s).succ s` and of {lean}`G`. -/
theorem stabilizeXSuccChainMap_unblockedDifferential (c : GridChainMinus R (n + 1)) :
    G.stabilizeXSuccChainMap s R
        ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R c) =
      G.unblockedDifferential R (G.stabilizeXSuccChainMap s R c) := by
  rw [stabilizeXSuccChainMap_apply, stabilizeXSuccChainMap_apply,
    ← unblockedDifferential_stabilizeX_rotate_halfTurnRenameEquiv,
    stabilizeXChainMap_unblockedDifferential, unblockedDifferential_halfTurnRenameEquiv]

/-- {name}`stabilizeXSuccChainMap` sends cycles to cycles. -/
theorem stabilizeXSuccChainMap_mem_ker {c : GridChainMinus R (n + 1)}
    (hc : c ∈ LinearMap.ker ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R)) :
    G.stabilizeXSuccChainMap s R c ∈ LinearMap.ker (G.unblockedDifferential R) := by
  rw [LinearMap.mem_ker] at hc ⊢
  rw [← stabilizeXSuccChainMap_unblockedDifferential, hc, map_zero]

/-- The half-turn from the homology of the north-east stabilization of {lean}`G` to that of the
south-west stabilization of {lean}`G.rotate`. -/
private noncomputable def stabilizeXSuccSourceEquiv :
    (G.stabilizeX s.succ (G.X s).succ s).unblockedHomology R ≃ₛₗ[
      ((renameEquiv R (Fin.revPerm (n := n + 1))).toRingEquiv : S →+* S)]
      (G.rotate.stabilizeX s.rev.castSucc (G.rotate.X s.rev).castSucc s.rev).unblockedHomology R :=
  (G.stabilizeX s.succ (G.X s).succ s).unblockedHomologyEquivOfIntertwining R _
    (GridChain.halfTurnRenameEquiv R)
    (G.unblockedDifferential_stabilizeX_rotate_halfTurnRenameEquiv s R)

/-- *The map of the north-east {name}`X`-stabilization on unblocked grid homology*, from $`GH^-` of
{lean}`G.stabilizeX s.succ (G.X s).succ s` to $`GH^-(G)`: the half-turn of the south-west
stabilization map of {lean}`G.rotate`. It is semilinear along the renaming $`S \to A` along
{lean}`s.predAbove`, and it sends the class of a cycle $`z` to the class of
{forward_lean}`stabilizeXSuccChainMap z`
({forward}`stabilizeXSuccHomologyMap_unblockedHomologyClass`). -/
noncomputable def stabilizeXSuccHomologyMap :
    (G.stabilizeX s.succ (G.X s).succ s).unblockedHomology R →ₛₗ[
      (↑(rename (R := R) s.predAbove) : S →+* A)] G.unblockedHomology R where
  toFun y := (G.unblockedHomologyRotateEquiv R).symm
    (G.rotate.stabilizeXHomologyMap s.rev R (G.stabilizeXSuccSourceEquiv s R y))
  map_add' y z := by simp only [map_add]
  map_smul' p y := by
    rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ]
    congr 1
    simp only [RingHom.coe_coe, AlgEquiv.toRingEquiv_symm, renameEquiv_symm,
      Fin.revPerm_symm, AlgEquiv.coe_toRingEquiv, renameEquiv_apply,
      rename_rename, Function.comp_def, Fin.revPerm_apply, Fin.rev_predAbove, Fin.rev_rev]

/-- {name}`stabilizeXSuccHomologyMap` sends the class of a cycle {lean}`z` to the class of
{forward_lean}`stabilizeXSuccChainMap z`. -/
@[simp]
theorem stabilizeXSuccHomologyMap_unblockedHomologyClass
    (z : LinearMap.ker ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R)) :
    G.stabilizeXSuccHomologyMap s R
        ((G.stabilizeX s.succ (G.X s).succ s).unblockedHomologyClass R z) =
      G.unblockedHomologyClass R
        ⟨G.stabilizeXSuccChainMap s R z, G.stabilizeXSuccChainMap_mem_ker s R z.property⟩ := by
  simp only [stabilizeXSuccHomologyMap, LinearMap.coe_mk, AddHom.coe_mk,
    stabilizeXSuccSourceEquiv, unblockedHomologyEquivOfIntertwining_unblockedHomologyClass,
    unblockedHomologyRotateEquiv_symm_unblockedHomologyClass,
    stabilizeXHomologyMap_unblockedHomologyClass, stabilizeXSuccChainMap_apply]

/-- *Stabilization invariance of $`GH^-` for the north-east corner.* The map from $`GH^-` of
{lean}`G.stabilizeX s.succ (G.X s).succ s` to $`GH^-(G)` induced by the stabilization chain map is
bijective. -/
theorem stabilizeXSuccHomologyMap_bijective :
    Function.Bijective (G.stabilizeXSuccHomologyMap s R) :=
  (G.unblockedHomologyRotateEquiv R).symm.bijective.comp
    ((G.rotate.stabilizeXHomologyMap_bijective s.rev R).comp
      (G.stabilizeXSuccSourceEquiv s R).bijective)

/-- Every unblocked cycle differs from the image of a north-east stabilization cycle by a
boundary. -/
theorem exists_sub_stabilizeXSuccChainMap_mem_range {c : GridChainMinus R n}
    (hc : c ∈ LinearMap.ker (G.unblockedDifferential R)) :
    ∃ z ∈ LinearMap.ker ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R),
      c - G.stabilizeXSuccChainMap s R z ∈ LinearMap.range (G.unblockedDifferential R) :=
  G.exists_sub_map_mem_range_unblockedDifferential_of_surjective _
    (G.stabilizeXSuccChainMap s R) (fun _ hc => G.stabilizeXSuccChainMap_mem_ker s R hc)
    (G.stabilizeXSuccHomologyMap s R)
    (fun z _ => G.stabilizeXSuccHomologyMap_unblockedHomologyClass s R z)
    (G.stabilizeXSuccHomologyMap_bijective s R).2 hc

/-- The north-east stabilization chain map reflects boundaries among unblocked cycles. -/
theorem mem_range_of_stabilizeXSuccChainMap_mem_range {z : GridChainMinus R (n + 1)}
    (hz : z ∈ LinearMap.ker ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R))
    (h : G.stabilizeXSuccChainMap s R z ∈ LinearMap.range (G.unblockedDifferential R)) :
    z ∈ LinearMap.range ((G.stabilizeX s.succ (G.X s).succ s).unblockedDifferential R) :=
  G.mem_range_unblockedDifferential_of_map_mem_range_of_injective _
    (G.stabilizeXSuccChainMap s R)
    (G.stabilizeXSuccHomologyMap s R)
    (fun w _ => G.stabilizeXSuccHomologyMap_unblockedHomologyClass s R w)
    (G.stabilizeXSuccHomologyMap_bijective s R).1 hz h

end GridDiagram

end TauCeti
