/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.KnotTheory.Grid.Stabilization.SimplyBlocked.Basic
public import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Basic

import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilization invariance of simply blocked grid homology

Let $`G` be a grid diagram of size $`n`, let $`s` and $`i` be columns of $`G`, and let
$`G' = \operatorname{stabilizeX}(G, \operatorname{castSucc}(s), \operatorname{castSucc}(X(G, s)), s)`
be the stabilization splitting the $`X`-marking of column $`s`, with
$`j = \operatorname{succAbove}(\operatorname{castSucc}(s), i)` the column of $`G'` carrying the old
$`O`-marking of column $`i`. The specialized $`X`-stabilization chain map
{name (full := TauCeti.GridDiagram.simplyBlockedStabilizeXMap)}`GridDiagram.simplyBlockedStabilizeXMap`
merges the two variables of the stabilization block along {name}`Fin.predAbove` of $`s` and sets
$`V_i` to zero.

This file descends that chain map to a specified semilinear map on the homology of the one-variable
specialization for any grid diagram
({forward (full := TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyMap)}`GridDiagram.oneVariableSpecializationStabilizeXHomologyMap`),
sending each cycle class to the class of its stabilization image. For a knot grid
({name (scope := "TauCeti.KnotTheory.Grid.Diagram.Components")}`TauCeti.GridDiagram.IsKnot` of
$`G`), the one-variable specialization is simply blocked grid homology $`\widehat{GH}`
({name (full := TauCeti.GridDiagram.IsKnot.simplyBlockedHomology)}`GridDiagram.IsKnot.simplyBlockedHomology`),
so these declarations apply directly to $`\widehat{GH}`.

It then proves that this map is bijective
({forward (full := TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyMap_bijective)}`oneVariableSpecializationStabilizeXHomologyMap_bijective`),
establishing invariance of the one-variable specialization—and hence of $`\widehat{GH}` for a knot
grid—under this $`X`-stabilization. Bijectivity is deduced from stabilization invariance of $`GH^-`
via the morphism of short exact sequences $`0 \to GC^- \xrightarrow{V} GC^- \to \widehat{GC} \to 0`
({name (full := TauCeti.GridDiagram.exists_sub_simplyBlockedStabilizeXMap_mem_range)}`GridDiagram.exists_sub_simplyBlockedStabilizeXMap_mem_range`
and
{name (full := TauCeti.GridDiagram.mem_range_of_simplyBlockedStabilizeXMap_mem_range)}`GridDiagram.mem_range_of_simplyBlockedStabilizeXMap_mem_range`).
Since the coefficient homomorphism
{forward_lean (ns := TauCeti.GridDiagram)}`simplyBlockedStabilizeXRingHom` fixes ground-ring
scalars, restricting scalars along {name}`MvPolynomial.C` packages the bijection as an $`R`-linear
equivalence
({forward (full := TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyEquiv)}`oneVariableSpecializationStabilizeXHomologyEquiv`).
Bigrading compatibility is treated in
{module -checked}`TauCeti.KnotTheory.Grid.Stabilization.SimplyBlocked.Bigraded`.

## Main definitions

* {forward}`TauCeti.GridDiagram.oneVariableSpecializationStabilizeXCyclesMap` and
  {forward}`TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyMap`: the stabilization
  comparisons on cycles and homology of the one-variable specialization of an arbitrary grid.
* {forward}`TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyEquiv`: the homology
  comparison as an $`R`-linear equivalence after restricting scalars to the ground ring.

## Main results

* {forward}`TauCeti.GridDiagram.oneVariableSpecializationStabilizeXHomologyMap_bijective`:
  *stabilization invariance for the one-variable specialization* (and therefore of $`\widehat{GH}`
  for a knot grid) under the south-west corner $`X`-stabilization.

## References

* Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Sections 4.6 and 5.2.
* Manolescu--Ozsváth--Szabó--Thurston, _On combinatorial link Floer homology_,
  Section 3.2 (arXiv:math/0610559).
-/

public section

open CategoryTheory

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n) (s i : Fin n)
  (R : Type*) [CommRing R] [CharP R 2]

local notation "j" => Fin.succAbove (Fin.castSucc s) i
local notation "G'" => GridDiagram.stabilizeX G (Fin.castSucc s)
  (Fin.castSucc (GridDiagram.X G s)) s
local notation "A" => MvPolynomial {c : Fin n // c ≠ i} R
local notation "S" => MvPolynomial {c : Fin (n + 1) // c ≠ j} R

/-- Stabilization on cycles of the one-variable specialization, with the chosen old
{name}`O`-marking blocked in each diagram. -/
noncomputable def oneVariableSpecializationStabilizeXCyclesMap :
    LinearMap.ker (((G').simplyBlockedComplex R j).d () ()).hom
      →ₛₗ[simplyBlockedStabilizeXRingHom s i R]
      LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom :=
  oneVariableSpecializationCyclesMapOfIntertwining R j i (simplyBlockedStabilizeXRingHom s i R)
    (G.simplyBlockedStabilizeXMap s i R)
    (G.simplyBlockedStabilizeXMap_simplyBlockedDifferential s i R)

/-- Under the explicit chain identifications, the map on cycles of the one-variable specialization
is {name}`simplyBlockedStabilizeXMap`. -/
@[simp]
theorem simplyBlockedChainEquiv_oneVariableSpecializationStabilizeXCyclesMap
    (z : LinearMap.ker (((G').simplyBlockedComplex R j).d () ()).hom) :
    G.simplyBlockedChainEquiv R i (G.oneVariableSpecializationStabilizeXCyclesMap s i R z) =
      G.simplyBlockedStabilizeXMap s i R ((G').simplyBlockedChainEquiv R j z) :=
  simplyBlockedChainEquiv_oneVariableSpecializationCyclesMapOfIntertwining
    R j i (simplyBlockedStabilizeXRingHom s i R)
    (G.simplyBlockedStabilizeXMap s i R)
    (G.simplyBlockedStabilizeXMap_simplyBlockedDifferential s i R) z

/-- The specified semilinear stabilization comparison on the homology of the one-variable
specialization, from the stabilized grid to the original grid. -/
noncomputable def oneVariableSpecializationStabilizeXHomologyMap :
    ((G').simplyBlockedComplex R j).homology () →ₛₗ[simplyBlockedStabilizeXRingHom s i R]
      (G.simplyBlockedComplex R i).homology () :=
  oneVariableSpecializationHomologyMapOfIntertwining
    R j i (simplyBlockedStabilizeXRingHom s i R)
    (G.simplyBlockedStabilizeXMap s i R)
    (G.simplyBlockedStabilizeXMap_simplyBlockedDifferential s i R)

/-- The stabilization comparison on the one-variable specialization sends a cycle class to the class
of its stabilization image. -/
@[simp]
theorem oneVariableSpecializationStabilizeXHomologyMap_oneVariableSpecializationHomologyClass
    (z : LinearMap.ker (((G').simplyBlockedComplex R j).d () ()).hom) :
    G.oneVariableSpecializationStabilizeXHomologyMap s i R
        ((G').oneVariableSpecializationHomologyClass R j z) =
      G.oneVariableSpecializationHomologyClass R i
        (G.oneVariableSpecializationStabilizeXCyclesMap s i R z) :=
  oneVariableSpecializationHomologyMapOfIntertwining_oneVariableSpecializationHomologyClass
    R j i (simplyBlockedStabilizeXRingHom s i R)
    (G.simplyBlockedStabilizeXMap s i R)
    (G.simplyBlockedStabilizeXMap_simplyBlockedDifferential s i R) z

/-- *Stabilization invariance for the one-variable specialization.* For any grid diagram {lean}`G`,
the stabilization map from the homology of the specialization
$`V_{\operatorname{succAbove}(\operatorname{castSucc}(s), i)} = 0` of $`G'` to the homology of the
specialization $`V_i = 0` of {lean}`G` is bijective. -/
theorem oneVariableSpecializationStabilizeXHomologyMap_bijective :
    Function.Bijective (G.oneVariableSpecializationStabilizeXHomologyMap s i R) := by
  apply oneVariableSpecializationHomologyMapOfIntertwining_bijective
    R j i (simplyBlockedStabilizeXRingHom s i R)
    (G.simplyBlockedStabilizeXMap s i R)
    (G.simplyBlockedStabilizeXMap_simplyBlockedDifferential s i R)
  · intro x hx hfx
    exact G.mem_range_of_simplyBlockedStabilizeXMap_mem_range s i R
      (LinearMap.mem_ker.mpr hx) hfx
  · intro y hy
    simpa only [LinearMap.mem_ker] using
      G.exists_sub_simplyBlockedStabilizeXMap_mem_range s i R (LinearMap.mem_ker.mpr hy)

/-- The stabilization comparison on the homology of the one-variable specialization, packaged as an
{lean}`R`-linear equivalence by restricting scalars along {name}`MvPolynomial.C`. -/
noncomputable def oneVariableSpecializationStabilizeXHomologyEquiv :
    (ModuleCat.restrictScalars (MvPolynomial.C : R →+* S)).obj
        (((G').simplyBlockedComplex R j).homology ()) ≃ₗ[R]
      (ModuleCat.restrictScalars (MvPolynomial.C : R →+* A)).obj
        ((G.simplyBlockedComplex R i).homology ()) :=
  ModuleCat.restrictScalarsLinearEquivOfBijective
    (MvPolynomial.C : R →+* S) (MvPolynomial.C : R →+* A)
    (G.oneVariableSpecializationStabilizeXHomologyMap s i R)
    (simplyBlockedStabilizeXRingHom_C s i R)
    (G.oneVariableSpecializationStabilizeXHomologyMap_bijective s i R)

/-- On elements, {name}`oneVariableSpecializationStabilizeXHomologyEquiv` is the semilinear
stabilization comparison. -/
theorem oneVariableSpecializationStabilizeXHomologyEquiv_apply
    (y : (ModuleCat.restrictScalars (MvPolynomial.C : R →+* S)).obj
      (((G').simplyBlockedComplex R j).homology ())) :
    G.oneVariableSpecializationStabilizeXHomologyEquiv s i R y =
      G.oneVariableSpecializationStabilizeXHomologyMap s i R y :=
  ModuleCat.restrictScalarsLinearEquivOfBijective_apply
    (MvPolynomial.C : R →+* S) (MvPolynomial.C : R →+* A)
    (G.oneVariableSpecializationStabilizeXHomologyMap s i R)
    (simplyBlockedStabilizeXRingHom_C s i R)
    (G.oneVariableSpecializationStabilizeXHomologyMap_bijective s i R) y

end TauCeti.GridDiagram
