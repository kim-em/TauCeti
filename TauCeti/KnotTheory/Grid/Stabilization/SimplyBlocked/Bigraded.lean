/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Series.SimplyBlocked
public import TauCeti.KnotTheory.Grid.Stabilization.Components
public import TauCeti.KnotTheory.Grid.Stabilization.SimplyBlocked.Grading
public import TauCeti.KnotTheory.Grid.Stabilization.SimplyBlocked.Homology
import Mathlib.LinearAlgebra.Dimension.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Bigraded stabilization invariance of simply blocked grid homology

Let $`G` be a grid diagram of size $`n` with an odd number of link components, let $`s` and $`i` be
columns of $`G`, and let $`G' = \operatorname{stabilizeX}(G, s)` be the south-west corner
$`X`-stabilization
($`\operatorname{stabilizeX}(G_1, \operatorname{castSucc}(s), \operatorname{castSucc}(X(s)), s)` on
the underlying grid) splitting the $`X`-marking of column $`s`, with
$`j = \operatorname{succAbove}(\operatorname{castSucc}(s), i)` the column of $`G'` carrying the old
$`O`-marking of column $`i`. Over any commutative ring $`R` of characteristic two, the homologies of
the one-variable specializations at $`V_j = 0` and $`V_i = 0` carry the internal ($`O`-Maslov,
Alexander) bigradings of {module}`TauCeti.KnotTheory.Grid.Homology.HatBigrading`.

This file shows that the stabilization comparison
{name (full := TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyMap)}`GridDiagram.oneVariableSpecializationStabilizeXHomologyMap`
preserves and reflects both bidegrees, so its restricted-scalar $`R`-linear equivalence is
homogeneous of bidegree $`(0, 0)` and restricts to specified $`R`-linear equivalences on every
homogeneous homology piece
({forward (full := TauCeti.OddComponentGridDiagram.oneVariableSpecializationStabilizeXHomologyPieceEquiv)}`oneVariableSpecializationStabilizeXHomologyPieceEquiv`).

For a knot grid (a proof $`hG` of {name}`TauCeti.GridDiagram.IsKnot` for $`G`), applying this
equivalence to {name}`TauCeti.GridDiagram.IsKnot.toOddComponentGridDiagram` of $`hG` gives bigraded
invariance of simply blocked grid homology $`\widehat{G}` under the south-west corner
$`X`-stabilization
$`\operatorname{stabilizeX}(G, \operatorname{castSucc}(s), \operatorname{castSucc}(X(s)), s)`.
Unlike fully blocked grid homology $`\widetilde{GH}`, whose Poincaré series is multiplied by $`W`
under this stabilization, both the bigraded Poincaré series
({forward (full := TauCeti.GridDiagram.IsKnot.bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX)}`bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX`)
and the Alexander-graded Euler characteristic
({forward (full := TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_stabilizeX)}`gradedSimplyBlockedHomologyEulerChar_stabilizeX`)
of $`\widehat{G}` over a field of characteristic two are unchanged by
$`\operatorname{stabilizeX}(G, \operatorname{castSucc}(s), \operatorname{castSucc}(X(s)), s)`. Only
this south-west corner $`X`-stabilization is treated here.

## Main definitions

* {forward}`TauCeti.OddComponentGridDiagram.oneVariableSpecializationStabilizeXHomologyPieceEquiv`:
  the $`R`-linear equivalence on bidegree-$`g` homology pieces of the one-variable specialization.

## Main results

* {forward (full := TauCeti.OddComponentGridDiagram.oneVariableSpecializationStabilizeXHomologyMap_mem_bigradedHatHomologyPiece_iff)}`oneVariableSpecializationStabilizeXHomologyMap_mem_bigradedHatHomologyPiece_iff`:
  the stabilization comparison preserves and reflects homology bidegrees.
* {forward}`TauCeti.GridDiagram.IsKnot.bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX`: over
  a field of characteristic two, the south-west corner $`X`-stabilization
  $`\operatorname{stabilizeX}(G, \operatorname{castSucc}(s), \operatorname{castSucc}(X(s)), s)`
  preserves the bigraded Poincaré series of $`\widehat{G}`.
* {forward}`TauCeti.GridDiagram.IsKnot.gradedSimplyBlockedHomologyEulerChar_stabilizeX`: over a
  field of characteristic two, the south-west corner $`X`-stabilization
  $`\operatorname{stabilizeX}(G, \operatorname{castSucc}(s), \operatorname{castSucc}(X(s)), s)`
  preserves the Alexander-graded Euler characteristic of $`\widehat{G}`.

## References

* Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Sections 4.6 and 5.2.
* Manolescu--Ozsváth--Szabó--Thurston, _On combinatorial link Floer homology_, Section 3.2
  (arXiv:math/0610559).
-/

public section

open CategoryTheory MvPolynomial

namespace TauCeti.OddComponentGridDiagram

open GridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (s i : Fin n)
  (R : Type*) [CommRing R] [CharP R 2]

local notation "j" => Fin.succAbove (Fin.castSucc s) i
local notation "A" => MvPolynomial {c : Fin n // c ≠ i} R
local notation "S" => MvPolynomial {c : Fin (n + 1) // c ≠ j} R
local notation "BaseA" => ModuleCat.restrictScalars (MvPolynomial.C : R →+* A)
local notation "BaseS" => ModuleCat.restrictScalars (MvPolynomial.C : R →+* S)

/-- As an {lean}`R`-linear equivalence, the stabilization comparison on the homology of the
one-variable specialization is homogeneous of bidegree $`(0, 0)`. -/
theorem isHomogeneous_oneVariableSpecializationStabilizeXHomologyEquiv :
    LinearMap.IsHomogeneous
      (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R).toLinearMap
      ((G.stabilizeX s).bigradedHatHomologyGrading R j).piece
      (G.bigradedHatHomologyGrading R i).piece 0 := by
  -- Expose the stabilized grid before introducing cycles: `rw` below does not unfold the
  -- semireducible wrapper when checking its dependent cycle carrier.
  dsimp only [stabilizeX]
  refine isHomogeneous_bigradedHatHomologyGrading_of_cycles
    ⟨G.val.stabilizeX s.castSucc (G.val.X s).castSucc s, (G.stabilizeX s).property⟩ R j G i
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R).toLinearMap
    (G.val.oneVariableSpecializationStabilizeXCyclesMap s i R) ?_ ?_
  · intro z
    exact (G.val.oneVariableSpecializationStabilizeXHomologyEquiv_apply s i R _).trans
      (G.val.oneVariableSpecializationStabilizeXHomologyMap_oneVariableSpecializationHomologyClass
        s i R z)
  · intro g z hz
    rw [simplyBlockedChainEquiv_oneVariableSpecializationStabilizeXCyclesMap]
    simpa only [add_zero] using G.simplyBlockedStabilizeXMap_mem_bigradedChainHatPiece s i R hz

/-- The total stabilization equivalence preserves and reflects homology bidegrees. -/
@[simp]
theorem oneVariableSpecializationStabilizeXHomologyEquiv_mem_bigradedHatHomologyPiece_iff
    (g : ℤ × ℤ)
    (y : (BaseS).obj ((((G.stabilizeX s).val).simplyBlockedComplex R j).homology ())) :
    G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R y ∈
        G.bigradedHatHomologyPiece R i g ↔
      y ∈ (G.stabilizeX s).bigradedHatHomologyPiece R j g :=
  (G.stabilizeX s).linearEquiv_mem_bigradedHatHomologyPiece_iff R j G i
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R)
    (G.isHomogeneous_oneVariableSpecializationStabilizeXHomologyEquiv s i R) g y

/-- The inverse stabilization equivalence preserves and reflects homology bidegrees. -/
@[simp]
theorem oneVariableSpecializationStabilizeXHomologyEquiv_symm_mem_bigradedHatHomologyPiece_iff
    (g : ℤ × ℤ) (y : (BaseA).obj ((G.val.simplyBlockedComplex R i).homology ())) :
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R).symm y ∈
        (G.stabilizeX s).bigradedHatHomologyPiece R j g ↔
      y ∈ G.bigradedHatHomologyPiece R i g :=
  (G.stabilizeX s).linearEquiv_symm_mem_bigradedHatHomologyPiece_iff R j G i
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R)
    (G.isHomogeneous_oneVariableSpecializationStabilizeXHomologyEquiv s i R) g y

/-- The stabilization comparison on the one-variable specialization reflects homology bidegrees as
well as preserving them. -/
@[simp]
theorem oneVariableSpecializationStabilizeXHomologyMap_mem_bigradedHatHomologyPiece_iff
    (g : ℤ × ℤ)
    (y : (BaseS).obj ((((G.stabilizeX s).val).simplyBlockedComplex R j).homology ())) :
    (G.val.oneVariableSpecializationStabilizeXHomologyMap s i R y :
        (BaseA).obj ((G.val.simplyBlockedComplex R i).homology ())) ∈
        G.bigradedHatHomologyPiece R i g ↔
      y ∈ (G.stabilizeX s).bigradedHatHomologyPiece R j g := by
  have h := G.oneVariableSpecializationStabilizeXHomologyEquiv_mem_bigradedHatHomologyPiece_iff
    s i R g y
  exact (G.val.oneVariableSpecializationStabilizeXHomologyEquiv_apply s i R y) ▸ h

/-- The stabilization comparison identifies each homogeneous piece of the homology of the
one-variable specialization with the piece of the same bidegree in the original grid. -/
noncomputable def oneVariableSpecializationStabilizeXHomologyPieceEquiv (g : ℤ × ℤ) :
    (G.stabilizeX s).bigradedHatHomologyPiece R j g ≃ₗ[R]
      G.bigradedHatHomologyPiece R i g :=
  (G.stabilizeX s).bigradedHatHomologyPieceEquiv R j G i
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R)
    (G.isHomogeneous_oneVariableSpecializationStabilizeXHomologyEquiv s i R) g

/-- On homogeneous classes, {name}`oneVariableSpecializationStabilizeXHomologyPieceEquiv` is the
total stabilization equivalence. -/
@[simp]
theorem coe_oneVariableSpecializationStabilizeXHomologyPieceEquiv_apply (g : ℤ × ℤ)
    (y : (G.stabilizeX s).bigradedHatHomologyPiece R j g) :
    (G.oneVariableSpecializationStabilizeXHomologyPieceEquiv s i R g y :
        (BaseA).obj ((G.val.simplyBlockedComplex R i).homology ())) =
      G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R y.val := by
  exact (G.stabilizeX s).coe_bigradedHatHomologyPieceEquiv_apply R j G i
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R)
    (G.isHomogeneous_oneVariableSpecializationStabilizeXHomologyEquiv s i R) g y

/-- The inverse piece equivalence is the inverse of the total homology equivalence. -/
theorem coe_oneVariableSpecializationStabilizeXHomologyPieceEquiv_symm_apply (g : ℤ × ℤ)
    (y : G.bigradedHatHomologyPiece R i g) :
    ((G.oneVariableSpecializationStabilizeXHomologyPieceEquiv s i R g).symm y :
        (BaseS).obj ((((G.stabilizeX s).val).simplyBlockedComplex R j).homology ())) =
      (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R).symm y := by
  exact (G.stabilizeX s).coe_bigradedHatHomologyPieceEquiv_symm_apply R j G i
    (G.val.oneVariableSpecializationStabilizeXHomologyEquiv s i R)
    (G.isHomogeneous_oneVariableSpecializationStabilizeXHomologyEquiv s i R) g y

/-- The south-west corner $`X`-stabilization {lean}`G.stabilizeX s` preserves the {lean}`R`-rank of
every homogeneous piece of the homology of the one-variable specialization. -/
theorem finrank_bigradedHatHomologyPiece_stabilizeX (g : ℤ × ℤ) :
    Module.finrank R ((G.stabilizeX s).bigradedHatHomologyPiece R j g) =
      Module.finrank R (G.bigradedHatHomologyPiece R i g) :=
  (G.oneVariableSpecializationStabilizeXHomologyPieceEquiv s i R g).finrank_eq

end TauCeti.OddComponentGridDiagram

namespace TauCeti.GridDiagram.IsKnot

open OddComponentGridDiagram

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (s i : Fin n)
  (R : Type*) [Field R] [CharP R 2]

local notation "j" => Fin.succAbove (Fin.castSucc s) i
local notation "hG'" => Iff.mpr
  (GridDiagram.isKnot_stabilizeX G (Fin.castSucc s) (Fin.castSucc (GridDiagram.X G s)) s) hG

/-- *South-west {name}`X`-stabilization invariance of the Poincaré series of $`\widehat{G}`.* Over
any field of characteristic two, the south-west corner {name}`X`-stabilization
{lean}`G.stabilizeX s.castSucc (G.X s).castSucc s` (blocking the transported old {name}`O`-marking
{lean}`s.castSucc.succAbove i`) preserves the bigraded Poincaré series of simply blocked knot-grid
homology. -/
theorem bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX :
    (hG').bigradedSimplyBlockedHomologyPoincareSeries R j =
      hG.bigradedSimplyBlockedHomologyPoincareSeries R i := by
  have hstab : (hG').toOddComponentGridDiagram = hG.toOddComponentGridDiagram.stabilizeX s :=
    Subtype.ext (hG.toOddComponentGridDiagram.val_stabilizeX s).symm
  ext g
  rw [coeff_bigradedSimplyBlockedHomologyPoincareSeries,
    coeff_bigradedSimplyBlockedHomologyPoincareSeries, hstab]
  exact hG.toOddComponentGridDiagram.finrank_bigradedHatHomologyPiece_stabilizeX s i R g

/-- *South-west {name}`X`-stabilization invariance of the Alexander-graded Euler characteristic of
$`\widehat{G}`.* Over any field of characteristic two, the south-west corner {name}`X`-stabilization
{lean}`G.stabilizeX s.castSucc (G.X s).castSucc s` (blocking the transported old {name}`O`-marking
{lean}`s.castSucc.succAbove i`) preserves the Alexander-graded Euler characteristic of simply
blocked knot-grid homology. -/
theorem gradedSimplyBlockedHomologyEulerChar_stabilizeX :
    (hG').gradedSimplyBlockedHomologyEulerChar R j =
      hG.gradedSimplyBlockedHomologyEulerChar R i := by
  rw [gradedSimplyBlockedHomologyEulerChar_eq_euler,
    gradedSimplyBlockedHomologyEulerChar_eq_euler,
    hG.bigradedSimplyBlockedHomologyPoincareSeries_stabilizeX s i R]

end TauCeti.GridDiagram.IsKnot
