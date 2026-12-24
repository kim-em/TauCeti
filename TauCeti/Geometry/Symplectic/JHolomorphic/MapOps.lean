/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Congruence
public import TauCeti.Geometry.Symplectic.JHolomorphic.Neg
public import TauCeti.Geometry.Symplectic.JHolomorphic.Transport

set_option doc.verso true

/-!
# Operations preserving constant-structure $`J`-holomorphic maps

This file is the aggregate import for elementary map-level operations under which the
normed-vector-space constant-structure $`J`-holomorphic predicates are invariant.

* *Negation.* A real-linear map satisfies $`F \circ J = J' \circ F` exactly when it satisfies the
  same equation after both almost complex structures are negated, $`F \circ (-J) = (-J') \circ F`,
  so the predicate is unchanged when both structures change sign.
* *Congruence.* A constant-structure $`J`-holomorphic condition depends only on a local
  representative of the map near the point or within the source set, because the underlying
  Frechet derivative is local under eventual equality.
* *Transport.* The predicate is invariant under continuous real-linear changes of source and target
  coordinates: if $`f : V \to W` is constant-structure $`J`-holomorphic and a continuous real-linear
  equivalence $`eV` from $`V` to $`V'`, a continuous real-linear equivalence $`eW` from $`W` to
  $`W'`, then $`v' \mapsto eW(f(eV^{-1}(v')))` is constant-structure $`J`-holomorphic for the
  transported almost complex structures. The structures are transported by the linear-algebra API in
  {module}`TauCeti.Geometry.Symplectic.Transport`; the companion $`J`-holomorphic transport file
  adds the matching map-level calculus.

These are invariance lemmas for the flat constant-structure model.

## Main declarations

* {name}`TauCeti.IsConstStructureJHolomorphicAt.neg_neg` and its within-set, setwise, and global
  analogues, with the rewrite-friendly {name}`TauCeti.isConstStructureJHolomorphicAt_neg_neg_iff`
  family: invariance under negating both almost complex structures.
* {name}`TauCeti.IsConstStructureJHolomorphicAt.congr_of_eventuallyEq`,
  {name}`TauCeti.IsConstStructureJHolomorphicWithinAt.congr_mono`,
  {name}`TauCeti.isConstStructureJHolomorphicWithinAt_congr_set_nhdsNE`,
  {name}`TauCeti.IsConstStructureJHolomorphicOn.congr`, and their equivalence forms: the locality
  API.
* {name}`TauCeti.IsConstStructureJHolomorphicAt.transport` and its within-set, setwise, and global
  analogues, with the {name}`TauCeti.isConstStructureJHolomorphicAt_transport_iff` family:
  invariance under continuous real-linear coordinate changes.

The convention follows McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_, Section 2.1:
constant-structure $`J`-holomorphicity is the Cauchy--Riemann equation $`df \circ J = J' \circ df`,
and coordinate changes conjugate both $`J` and $`df`. The congruence proofs are thin wrappers around
Mathlib's Frechet-derivative congruence lemmas in {module}`Mathlib.Analysis.Calculus.FDeriv.Congr`.
-/

public section

namespace TauCeti

end TauCeti
