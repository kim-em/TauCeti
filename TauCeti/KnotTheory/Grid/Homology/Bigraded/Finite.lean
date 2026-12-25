/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.KnotTheory.Grid.Grading.Unblocked.Finite
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Basic

set_option doc.verso true

/-!
# Finite generation of the Maslov--Alexander pieces of $`GH^-`

For a grid diagram with an odd number of link components, each Maslov--Alexander chain piece
$`\operatorname{bigradedChainMinusPiece}(R, g)` is finitely generated over $`R`
({name (full := TauCeti.OddComponentGridDiagram.finite_bigradedChainMinusPiece)}`OddComponentGridDiagram.finite_bigradedChainMinusPiece`
in {module}`TauCeti.KnotTheory.Grid.Grading.Unblocked.Chain`; see
{module}`TauCeti.KnotTheory.Grid.Homology.Alexander` for the Alexander-graded homology pieces).

Over a Noetherian commutative ring $`R`, this finiteness passes to the homogeneous cycle pieces
$`\operatorname{bigradedUnblockedCyclesPiece}(R, g)` as submodules of the chain pieces. In
characteristic two, over any commutative ring $`R` (without a Noetherian hypothesis), base change
from {lean}`ZMod 2` gives finite generation of the homogeneous cycle pieces, and hence of the
homogeneous homology pieces $`\operatorname{bigradedUnblockedHomologyPiece}(R, g)` (and the bundled
pieces the piece at $`g` of
{name (full := TauCeti.OddComponentGridDiagram.bigradedUnblockedHomologyGrading)}`bigradedUnblockedHomologyGrading`
over $`R`) as images of those cycles under
{name (full := TauCeti.GridDiagram.unblockedHomologyClass)}`unblockedHomologyClass`. Over a field of
characteristic two, finite-dimensional pieces let readers compare graded dimensions in tower and
torsion decompositions, and compare homogeneous piece {name (full := Module.finrank)}`finrank`s in
{module -checked}`TauCeti.KnotTheory.Grid.Move.Bigraded`.

## References

Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Sections 4.3 and 4.6.
-/

public section

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*)

section Cycles

variable [CommRing R] [IsNoetherianRing R]

/-- Over a Noetherian commutative ring, each Maslov--Alexander cycle piece of $`GC^-` is finitely
generated over the ground ring. -/
instance finite_bigradedUnblockedCyclesPiece (g : ℤ × ℤ) :
    Module.Finite R (G.bigradedUnblockedCyclesPiece R g) := by
  have : IsNoetherian R ((G.bigradedChainMinusGrading R).piece g) :=
    isNoetherian_of_isNoetherianRing_of_finite R ↥((G.bigradedChainMinusGrading R).piece g)
  rw [← G.ker_bigradedChainMinusGrading_piece R g]
  infer_instance

end Cycles

section Homology

variable [CommRing R] [CharP R 2]

/-- Over any commutative ring of characteristic two, each Maslov--Alexander piece of the cycles
of $`GC^-` is finitely generated over the ground ring. -/
instance finite_ker_bigradedChainMinusGrading_piece (g : ℤ × ℤ) :
    Module.Finite R (((G.bigradedChainMinusGrading R).ker
      (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R)).piece g) := by
  have h := G.finite_ker_unblockedDifferential_bigradedChainMinusPiece R g
  rw [← G.bigradedChainMinusGrading_piece R g] at h
  exact Module.Finite.equiv
    ((G.bigradedChainMinusGrading R).kerPieceEquivKerRestrict
      (G.isHomogeneous_unblockedDifferential_bigradedChainMinusGrading R) g).symm

/-- Over any commutative ring of characteristic two, each Maslov--Alexander cycle piece of $`GC^-`
is finitely generated over the ground ring. -/
instance finite_bigradedUnblockedCyclesPiece_of_charP_two (g : ℤ × ℤ) :
    Module.Finite R (G.bigradedUnblockedCyclesPiece R g) := by
  rw [← G.ker_bigradedChainMinusGrading_piece R g]
  infer_instance

/-- Over any commutative ring of characteristic two, each Maslov--Alexander piece of $`GH^-` is
finitely generated over the ground ring. -/
instance finite_bigradedUnblockedHomologyPiece (g : ℤ × ℤ) :
    Module.Finite R (G.bigradedUnblockedHomologyPiece R g) := by
  refine Module.Finite.of_surjective
    (((G.val.unblockedHomologyClass R).restrictScalars R).restrict
      (p := G.bigradedUnblockedCyclesPiece R g) (q := G.bigradedUnblockedHomologyPiece R g)
      fun _ hz ↦ G.unblockedHomologyClass_mem_bigradedUnblockedHomologyPiece R
        ((G.mem_bigradedUnblockedCyclesPiece R).mp hz))
    fun y ↦ ?_
  obtain ⟨z, hz, hzy⟩ := (G.mem_bigradedUnblockedHomologyPiece_iff R).mp y.property
  exact ⟨⟨z, (G.mem_bigradedUnblockedCyclesPiece R).mpr hz⟩, Subtype.ext hzy⟩

/-- Over any commutative ring of characteristic two, each bundled piece of
{name}`bigradedUnblockedHomologyGrading` is finitely generated over the ground ring. -/
instance finite_bigradedUnblockedHomologyGrading_piece (g : ℤ × ℤ) :
    Module.Finite R ((G.bigradedUnblockedHomologyGrading R).piece g) := by
  rw [bigradedUnblockedHomologyGrading_piece]
  infer_instance

end Homology

end TauCeti.OddComponentGridDiagram
