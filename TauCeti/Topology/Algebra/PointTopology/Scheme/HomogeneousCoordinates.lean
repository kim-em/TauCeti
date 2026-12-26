/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import scripts.DocRoles

set_option doc.verso true

/-!
# Homogeneous coordinates along a continuous family of points

Let $`M` be a line bundle on a scheme $`X` with global sections $`s(i)`, and let $`\varphi` be a
family of points of $`X` with values in a topological local ring $`R` whose units form an open set,
continuous at a parameter $`w` for the point topology. Homogeneous coordinates of the points
$`\varphi z` are only defined up to a unit at each $`z`, but whether a coordinate is a unit is not:
$`v(z, i)` is a unit exactly when $`\varphi z` lies in the locus where $`s(i)` does not vanish,
which is open. So a coordinate that is a unit at $`w` stays a unit near $`w`. For a topological
field in which points are closed, such as $`\mathbb{C}`, the units are open and "unit" means
"nonzero".

## Main results

* {forward}`TauCeti.SchemePointTopology.eventually_isUnit_of_isHomogeneousCoordinates`: a
  homogeneous coordinate that is a unit at $`w` is a unit near $`w` along a family of points
  continuous at $`w`, for instance an analytic one, when the units of the ring of values form an
  open set.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.SchemePointTopology

/-- *A unit homogeneous coordinate stays a unit along a continuous family.* Let {lean}`R` be a
topological local ring whose units form an open set, let {lean}`φ` be a family of {lean}`R`-points
of {lean}`X` continuous at {lean}`w` for the point topology (for instance a family analytic at
{lean}`w`, by
{name (scope := "TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily")}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.continuousAt`),
let {lean}`M` be a line bundle on {lean}`X` with global sections {lean}`s i`, and let $`v(z)` be a
vector of homogeneous coordinates of $`\varphi z` for every $`z`. If {lean}`v w i` is a unit, then
$`v(z, i)` is a unit for all $`z` near {lean}`w`. For a topological field in which points are closed
the units are open and this says that a nonzero coordinate stays nonzero. -/
theorem eventually_isUnit_of_isHomogeneousCoordinates {k R : Type u} [CommRing k] [CommRing R]
    [IsLocalRing R] [TopologicalSpace R] [Algebra k R] (hunits : IsOpen {r : R | IsUnit r})
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {P : Type*} [TopologicalSpace P]
    {φ : P → Points (R := R) f} {w : P} {M : X.Modules}
    [AlgebraicGeometry.SheafOfModules.isInvertible X M] {ι : Type*} {s : ι → Γ(M, ⊤)}
    (hφ : ContinuousAt φ w) {v : P → ι → R}
    (hv : ∀ z, (φ z).val.IsHomogeneousCoordinates M s fun i ↦
      (Scheme.ΓSpecIso (.of R)).inv (v z i))
    {i : ι} (hi : IsUnit (v w i)) : ∀ᶠ z in nhds w, IsUnit (v z i) := by
  have key (z : P) : (φ z).val ⁻¹ᵁ M.nonvanishingLocus (s i) = ⊤ ↔ IsUnit (v z i) := by
    rw [(hv z).preimage_nonvanishingLocus i, basicOpen_eq_of_affine]
    exact PrimeSpectrum.basicOpen_eq_top_iff _
  have hw : (φ w).val (closedPoint R) ∈ M.nonvanishingLocus (s i) :=
    closed_point_mem_iff.2 ((key w).2 hi)
  filter_upwards [hφ.preimage_mem_nhds
    ((isOpen_setOf_apply_closedPoint_mem f hunits _).mem_nhds hw)] with z hz
  exact (key z).1 (Scheme.preimage_eq_top_of_closedPoint_mem _ hz)

end TauCeti.SchemePointTopology
