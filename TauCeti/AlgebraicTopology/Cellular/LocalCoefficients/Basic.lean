/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Twisted.Additivity.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Skeletal pairs of a CW complex with local coefficients

For a relative CW complex with skeleta $`X^n` and a local coefficient system $`L` on $`X^n`, the
relative homology $`H_k(X^n, X^{n-1}; L)` vanishes for $`k \ne n`
({forward}`TauCeti.isZero_twistedHomology_skeletonPair_of_ne`). The characteristic maps of the
$`n`-cells identify it with the relative homology of the disjoint union $`\coprod_j (D^n, S^{n-1})`
of disk pairs, with the pulled-back system
({name}`TauCeti.isIso_twistedHomologyMap_characteristicPairMap`). Relative twisted homology is
additive, so this is the coproduct of the groups $`H_k(D^n, S^{n-1}; L_j)` of the single disks, and
each of these vanishes for $`k \ne n` because a local system on a disk is constant
({name}`TopPair.isZero_twistedHomology_diskBoundaryPair_of_ne`).

As for constant coefficients
({name (scope := "TauCeti.AlgebraicTopology.Cellular.Homology")}`TauCeti.isZero_singularHomology_skeletonPair_of_ne`),
this vanishing is what makes the groups $`H_n(X^n, X^{n-1}; L)`, for $`L` restricted from a local
system on the whole complex, with the connecting morphisms of the triples of consecutive skeleta, a
chain complex whose homology is the homology of the complex with coefficients in that system. For a
fibration over a CW complex and the local system of fibre homology, that homology is the second page
of its Serre spectral sequence.

## Main results

* {forward}`TauCeti.isZero_twistedHomology_sigmaDiskPair_of_ne`:
  $`H_k(\coprod_i (D^n, S^{n-1}); L) = 0` for $`k \ne n`.
* {forward}`TauCeti.isZero_twistedHomology_skeletonPair_of_ne`: $`H_k(X^n, X^{n-1}; L) = 0` for
  $`k \ne n`.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, Lemma 2.34, and Section 3.H.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex TauCeti.LocalCoefficientSystem

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R]

/-- *The relative homology of a disjoint union of disk pairs with local coefficients vanishes
outside their dimension*: $`H_k(\coprod_i (D^n, S^{n-1}); L) = 0` for $`k \ne n` and every local
coefficient system {lean}`L` on $`\coprod_i D^n`. -/
theorem isZero_twistedHomology_sigmaDiskPair_of_ne (ι : Type w) {n k : ℕ} (hk : k ≠ n)
    (L : LocalCoefficientSystem.{u, w, max w v} R (sigmaDiskPair ι n).fst) :
    IsZero ((sigmaDiskPair ι n).twistedHomology L k) := by
  let e := sigmaDiskBoundaryPairIso ι n
  -- On the disjoint union of the Euclidean disk pairs, use additivity and the single disks.
  have h : IsZero ((TopPair.sigma fun _ : ι ↦ diskBoundaryPair.{w} n).twistedHomology
      ((LocalCoefficientSystem.pullback (TopPair.Hom.fst e.hom).hom).obj L) k) :=
    (TopPair.isColimitCofanTwistedHomology _ _ k).isZero_pt
      (Functor.isZero _ fun _ ↦ TopPair.isZero_twistedHomology_diskBoundaryPair_of_ne hk _)
  exact h.of_iso (asIso (TopPair.twistedHomologyMap e.hom L k)).symm

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- *The relative homology of consecutive skeleta with local coefficients vanishes outside their
dimension*: $`H_k(X^n, X^{n-1}; L) = 0` for $`k \ne n` and every local coefficient system {lean}`L`
on the {lean}`n`-skeleton $`X^n`. -/
theorem isZero_twistedHomology_skeletonPair_of_ne {n k : ℕ} (hk : k ≠ n)
    (L : LocalCoefficientSystem.{u, w, max w v} R (skeletonPair C n).fst) :
    IsZero ((skeletonPair C n).twistedHomology L k) :=
  (isZero_twistedHomology_sigmaDiskPair_of_ne (cell C n) hk _).of_iso
    (asIso (TopPair.twistedHomologyMap (characteristicPairMap C n) L k)).symm

end TauCeti
