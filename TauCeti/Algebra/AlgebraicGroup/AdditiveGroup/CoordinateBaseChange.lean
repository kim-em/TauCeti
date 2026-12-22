/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.RingTheory.Spectrum.Prime.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the bundled coordinate Hopf algebra of $`\mathbb{G}_a`

{name}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv` identifies $`K \otimes_{k} O(\mathbb{G}_a)`
with the coordinate bialgebra of $`\mathbb{G}_a` over $`K`. This file bundles that equivalence as an
isomorphism in {name}`CommHopfAlgCat` over $`K`, so that the base change of $`\mathbb{G}_a` over
$`k` _is_ $`\mathbb{G}_a` over $`K` as a commutative Hopf algebra, and not merely as a bialgebra.

The bundled base-change isomorphism transports the connectedness of the prime spectrum of the
coordinate algebra over a domain to every scalar extension whose target is a domain.

The antipode needs no separate argument: a bialgebra map between Hopf algebras automatically
commutes with the antipodes, which is what {name}`CommHopfAlgCat.isoMk` uses.

The bundled form is what a consumer of a _presentation_ needs. It is an abbreviation so that the
existing simp lemmas for
{name (full := TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv)}`gaScalarTensorBialgEquiv` apply
directly to its forward and inverse maps. A closed subgroup scheme of a group scheme over $`k` is a
Hopf-ideal quotient of its coordinate Hopf algebra; base-changing that presentation produces a
quotient of $`K \otimes_{k} O(G)`, and reading the result as a closed subgroup scheme over $`K`
means transporting along an isomorphism in {name}`CommHopfAlgCat` over $`K`. This is the
$`\mathbb{G}_a` companion of
{name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange")}`TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso`,
and, as there, the extension ring's carrier universe must contain the base ring's; the unbundled
bialgebra equivalence has no such restriction.

## Main declarations

* {forward}`TauCeti.AdditiveGroup.coordinateHopfAlgebraBaseChangeIso`: the bundled isomorphism.
* {forward}`TauCeti.AdditiveGroup.connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra`:
  the base-changed coordinate algebra has connected prime spectrum over a domain.
* {forward}`TauCeti.AdditiveGroup.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra`:
  the additive group is geometrically connected over every field.

## References

The underlying equivalence is {name}`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv`, itself the
rank-one case of {name}`SymmetricAlgebra.scalarTensorBialgEquiv`. See W. C. Waterhouse,
_Introduction to Affine Group Schemes_, §1, and J. S. Milne, _Algebraic Groups_ (2017), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AdditiveGroup

universe u v

variable (k : Type u) (K : Type max u v) [CommRing k] [CommRing K] [Algebra k K]

/-- Base change of the bundled coordinate Hopf algebra of $`\mathbb{G}_a` is the coordinate Hopf
algebra of $`\mathbb{G}_a` over the new base. -/
noncomputable abbrev coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra k) ≅ coordinateHopfAlgebra K :=
  _root_.CommHopfAlgCat.isoMk (gaScalarTensorBialgEquiv (k := k) (K := K))

/-- The base change of the coordinate Hopf algebra of $`\mathbb{G}_a` has connected prime spectrum
when the extension ring is a domain. -/
theorem connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra
    (k : Type u) (K : Type max u v) [CommRing k] [CommRing K] [IsDomain K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum
      (CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra k))) := by
  let e := coordinateHopfAlgebraBaseChangeIso k K
  exact RingHom.connectedSpace_primeSpectrum_of_injective e.hom.hom.toAlgHom.toRingHom
    (ConcreteCategory.bijective_of_isIso e.hom).1

/-- The coordinate Hopf algebra of the additive group is geometrically connected over every
field. -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
    (k : Type u) [Field k] :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  have := connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra k K
  let e := Algebra.TensorProduct.comm k (coordinateHopfAlgebra k) K
  exact e.toRingHom.connectedSpace_primeSpectrum_of_injective e.injective

end TauCeti.AdditiveGroup
