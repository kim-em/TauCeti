/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Differential.CyclicPermutation
public import TauCeti.KnotTheory.Grid.Grading.CyclicPermutation
public import TauCeti.KnotTheory.Grid.Homology.Unblocked
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance of $`GH^-` under cyclic permutation

Cyclically permuting the rows or the columns of a grid diagram is a grid move
({name (scope := "TauCeti.KnotTheory.Grid.Moves")}`TauCeti.GridDiagram.IsMove.cyclicRows`,
{name (scope := "TauCeti.KnotTheory.Grid.Moves")}`TauCeti.GridDiagram.IsMove.cyclicColumns`). This
file constructs the equivalences that either move induces on the unblocked grid homology $`GH^-`.

The chain-level input is that relabeling every grid state by the cyclic permutation intertwines the
two unblocked differentials, after renaming the variables $`V_c` along the same permutation in the
case of the columns ({module}`TauCeti.KnotTheory.Grid.Differential.CyclicPermutation`). Any
semilinear equivalence of chain modules that intertwines two unblocked differentials induces a
semilinear equivalence of their homologies
({name (full := TauCeti.GridDiagram.unblockedHomologyEquivOfIntertwining)}`GridDiagram.unblockedHomologyEquivOfIntertwining`,
in {module}`TauCeti.KnotTheory.Grid.Homology.Unblocked`). For a cyclic permutation of the rows this
is an isomorphism of modules over $`R[V_0, \ldots, V_{n-1}]`
({forward (full := TauCeti.GridDiagram.unblockedHomologyRelabelRowsFinRotateEquiv)}`GridDiagram.unblockedHomologyRelabelRowsFinRotateEquiv`);
for the columns it is semilinear along the renaming of the variables
({forward (full := TauCeti.GridDiagram.unblockedHomologyRelabelColumnsFinRotateEquiv)}`GridDiagram.unblockedHomologyRelabelColumnsFinRotateEquiv`).

Both equivalences preserve the full $`(O\text{-Maslov}, \text{Alexander})` bigrading of $`GH^-`
({module -checked}`TauCeti.KnotTheory.Grid.Homology.Bigraded.CyclicPermutation`), so on a knot grid,
where every variable acts as $`U` and renaming the variables does not change the evaluation
$`V_c \mapsto U`, both moves preserve $`GH^-` as a bigraded $`R[U]`-module
({name (scope := "TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance")}`TauCeti.GridDiagram.IsKnot.bigradedUnblockedHomologyIsomorphic_relabelRows_finRotate`,
{name (scope := "TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance")}`TauCeti.GridDiagram.IsKnot.bigradedUnblockedHomologyIsomorphic_relabelColumns_finRotate`,
in {module -checked}`TauCeti.KnotTheory.Grid.Homology.Bigraded.Invariance`). The corresponding
statements for fully blocked grid homology are in
{module -checked}`TauCeti.KnotTheory.Grid.Homology.Symmetry`.

## Main definitions

* {forward}`TauCeti.GridDiagram.unblockedHomologyRelabelRowsFinRotateEquiv`,
  {forward}`TauCeti.GridDiagram.unblockedHomologyRelabelColumnsFinRotateEquiv`: the equivalences
  induced by the cyclic permutations of the rows and of the columns.

## References

The invariance of grid homology under cyclic permutation is part of the invariance proof in
Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Chapter 5; $`\tau` is defined from
$`GH^-` in Chapter 6.
-/

public section

open CategoryTheory MvPolynomial

namespace TauCeti

namespace GridDiagram

variable {n : ℕ}

/-! ### Cyclic permutations -/

variable (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]

/-- *Invariance of $`GH^-` under cyclic permutation of the rows.* Relabeling the grid states along
{lean}`finRotate n` induces an isomorphism of $`R[V_0, \ldots, V_{n-1}]`-modules from $`GH^-(G)` to
the unblocked homology of the row-permuted diagram. -/
noncomputable def unblockedHomologyRelabelRowsFinRotateEquiv :
    G.unblockedHomology R ≃ₗ[MvPolynomial (Fin n) R]
      (G.relabelRows (finRotate n)).unblockedHomology R :=
  G.unblockedHomologyEquivOfIntertwining R _ (GridChain.relabelRowsEquiv (finRotate n))
    (G.unblockedDifferential_relabelRows_finRotate_apply R)

/-- The row equivalence sends the class of a cycle {lean}`z` to the class of its relabeling. -/
@[simp]
theorem unblockedHomologyRelabelRowsFinRotateEquiv_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    G.unblockedHomologyRelabelRowsFinRotateEquiv R (G.unblockedHomologyClass R z) =
      (G.relabelRows (finRotate n)).unblockedHomologyClass R
        ⟨GridChain.relabelRowsEquiv (finRotate n) z,
          G.map_mem_ker_unblockedDifferential_of_intertwining R _ _
            (G.unblockedDifferential_relabelRows_finRotate_apply R) z.property⟩ :=
  G.unblockedHomologyEquivOfIntertwining_unblockedHomologyClass R _ _ _ z

/-- *Invariance of $`GH^-` under cyclic permutation of the columns.* Relabeling the grid states
along {lean}`finRotate n` and renaming the variables along the same permutation induces an
equivalence from $`GH^-(G)` to the unblocked homology of the column-permuted diagram, semilinear
along the renaming. -/
noncomputable def unblockedHomologyRelabelColumnsFinRotateEquiv :
    G.unblockedHomology R ≃ₛₗ[((renameEquiv R (finRotate n)).toRingEquiv :
      MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)]
      (G.relabelColumns (finRotate n)).unblockedHomology R :=
  G.unblockedHomologyEquivOfIntertwining R _ (GridChain.relabelColumnsRenameEquiv R (finRotate n))
    (G.unblockedDifferential_relabelColumns_finRotate_apply R)

/-- The column equivalence sends the class of a cycle {lean}`z` to the class of its relabeling with
renamed coefficients. -/
@[simp]
theorem unblockedHomologyRelabelColumnsFinRotateEquiv_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    G.unblockedHomologyRelabelColumnsFinRotateEquiv R (G.unblockedHomologyClass R z) =
      (G.relabelColumns (finRotate n)).unblockedHomologyClass R
        ⟨GridChain.relabelColumnsRenameEquiv R (finRotate n) z,
          G.map_mem_ker_unblockedDifferential_of_intertwining R _ _
            (G.unblockedDifferential_relabelColumns_finRotate_apply R) z.property⟩ :=
  G.unblockedHomologyEquivOfIntertwining_unblockedHomologyClass R _ _ _ z

end GridDiagram

end TauCeti
