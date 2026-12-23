/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the pullback of a DG local system along a based map

Pulling a DG local system $`M` at $`b` back along a based map $`f : (B', b') \to (B, b)` restricts
scalars along $`C_*(\Omega f)` ({name}`TauCeti.DGLocalSystem.pullback`). The underlying complex does
not change, so the homology is that of $`M`
({name}`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`, with $`H(\Omega_{b'} B')` acting
through the cohomology map of $`C_*(\Omega f)`), and a class $`g` of $`\pi_1(B', b')` acts as
$`f_* g` does on $`H(M)` ({forward}`TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`).

## Main definitions

* {forward}`TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`: the homology of a pullback
  is the homology of the system, as representations through $`f_*`.

## Main results

* {forward}`TauCeti.DGLocalSystem.restrictScalarsCohomologyEquiv_cohomologyRepresentation`: on the
  homology of a pullback, $`\pi_1(B', b')` acts through $`f_*`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §6.4.
-/

public section

noncomputable section

namespace TauCeti

universe u v

namespace DGLocalSystem

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {R : Type u} [CommRing R]
  (f : C(B', B)) {b' : B'} {b : B} (hf : f b' = b)
  (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B b R))

/-- *The monodromy of a pullback*: on the homology of the pullback of a DG local system along a
based map $`f : (B', b') \to (B, b)`, a class {lean}`g` of $`\pi_1(B', b')` acts as its image
$`f_* g` in $`\pi_1(B, b)` acts on the homology of the original system, identified with that of the
pullback by {name}`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`. -/
theorem restrictScalarsCohomologyEquiv_cohomologyRepresentation (g : FundamentalGroup B' b')
    (x : ((pullback R f hf).obj M).isDGRightModule.Cohomology) :
    DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f hf) M
        (((pullback R f hf).obj M).isDGRightModule.cohomologyRepresentation g x) =
      M.isDGRightModule.cohomologyRepresentation (FundamentalGroup.mapOfEq f hf g)
        (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f hf) M x) := by
  rw [IsDGRightModule.cohomologyRepresentation_apply,
    IsDGRightModule.cohomologyRepresentation_apply,
    DGRightModuleCat.restrictScalarsCohomologyEquiv_cohomologyAction,
    cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology]
  simp

/-- *The homology of a pullback as a representation*: the homology of the pullback of a DG local
system along a based map $`f : (B', b') \to (B, b)` is the homology of the system, on which
$`\pi_1(B', b')` acts through $`f_* : \pi_1(B', b') \to \pi_1(B, b)`. -/
def pullbackCohomologyRepresentationEquiv :
    ((pullback R f hf).obj M).isDGRightModule.cohomologyRepresentation.Equiv
      (M.isDGRightModule.cohomologyRepresentation.comp (FundamentalGroup.mapOfEq f hf)) :=
  .mk (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f hf) M) fun g ↦
    LinearMap.ext fun x ↦ restrictScalarsCohomologyEquiv_cohomologyRepresentation f hf M g x

/-- The equivalence of representations is the identification of homologies. -/
@[simp]
theorem pullbackCohomologyRepresentationEquiv_apply
    (x : ((pullback R f hf).obj M).isDGRightModule.Cohomology) :
    pullbackCohomologyRepresentationEquiv f hf M x =
      DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f hf) M x :=
  (rfl)

end DGLocalSystem

end TauCeti
