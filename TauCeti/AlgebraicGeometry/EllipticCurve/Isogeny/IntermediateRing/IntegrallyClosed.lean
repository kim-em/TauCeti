/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# The intermediate ring is integrally closed

For an isogeny $`\varphi : W_1 \to W_2` (a {name}`TauCeti.Isogeny`), the intermediate ring — the
integral closure of {name}`WeierstrassCurve.Affine.CoordinateRing` of $`W_2` in the function
field of $`W_1` — is itself integrally closed. With
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`
this is the normality half of what the relative ideal norm needs, and through it the pushforward on
classes and the induced map on points.

*No finiteness is involved.* An integral closure is integrally closed in the ambient ring for the
formal reason that integrality is transitive: an element of
{name}`WeierstrassCurve.Affine.FunctionField` of $`W_1` integral over the closure is integral over
the coordinate ring of $`W_2`, hence already in it. Since the function field of $`W_1` is a field,
being integrally closed _in_ it upgrades to {name}`IsIntegrallyClosed`
({name}`IsIntegrallyClosed.of_isIntegrallyClosedIn`). In particular this holds for *inseparable*
isogenies, Frobenius included, and asks for no separability at all, as does the finiteness sibling
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`.

## Main results

* {forward}`TauCeti.Isogeny.isIntegrallyClosed_intermediateRing`: the intermediate ring of
  $`\varphi` is integrally closed.

## Design

*The statement takes the isogeny and nothing else.* Its conclusion mentions only the intermediate
ring of $`\varphi`, so an {name}`Algebra` argument, a scalar tower or a hypothesis pinning a
structure map would all be proof infrastructure escaping into the API: every consumer would have to
rebuild them to use a fact that does not depend on them. The structures the proof does need are the
canonical ones — the pullback acting on the function field of $`W_1`, and its corestriction
{name (full := TauCeti.Isogeny.pullbackToIntermediateRing)}`Isogeny.pullbackToIntermediateRing`
acting on the intermediate ring — so the proof installs them itself.

They stay local rather than becoming global instances:
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic` records that
registering the pullback-induced structure would reintroduce the very diamond the {name}`Subring`
choice avoids, since one curve can receive several pullbacks. A {tactic}`letI` inside a proof is the
scoped use that design leaves open.

*Why the sibling still takes them.*
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`
concludes finiteness ({name}`Module.Finite`) of {name}`TauCeti.Isogeny.intermediateRing` of
$`\varphi` over {name}`WeierstrassCurve.Affine.CoordinateRing` of $`W_2` — its statement names the
base and is therefore _relative to_ a the coordinate ring of $`W_2`-algebra structure, which the
caller must supply and which the statement must let the caller choose. Being integrally closed is an
absolute property of a single ring, so nothing is left for a caller to fix. The difference is in
what the two statements say, not a difference of convention between the two files.

## Provenance

D. Angdinata's isogeny development carries this result as an instance stating that the intermediate
ring is integrally closed, on the way to the pushforward on classes and the induced homomorphism on
points.

The result is also proved in the AINTLIB project ([github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0, by Chris Birkbeck), though not separately: its file on the finiteness of ramification
for Hasse–Weil curves proves a Dedekind domain instance for
$`B`, the integral closure of the coordinate ring of $`C_2` in the function field of $`C_1`, the
same object this file calls the intermediate ring of $`\varphi`, and a Dedekind domain is
integrally closed. What is built here
rather than taken from there is the reduction to {name}`TauCeti.Isogeny.intermediateRing` as this
repository defines it, through the corestricted pullback, and the statement of normality on its own
rather than as a by-product of the Dedekind instance — which is what lets it hold without the
finiteness that instance carries.

The proof route is assembled from Mathlib: {name}`IsIntegrallyClosedIn.of_isIntegralClosure` for the
closure being closed in the ambient field, then {name}`IsIntegrallyClosed.of_isIntegrallyClosedIn`
to read that as an absolute property over a field. Neither step is the source's.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
-/

public section

namespace TauCeti

namespace Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- *The intermediate ring is integrally closed.* It is the integral closure of
{lean}`W₂.CoordinateRing` in {lean}`W₁.FunctionField`, and an integral closure is integrally closed
in the ambient ring by transitivity of integrality; over a field that upgrades to
{name}`IsIntegrallyClosed`.

No hypotheses beyond the isogeny: the algebra structures the proof runs through are the canonical
pullback ones, installed locally rather than asked of the caller.

No finiteness and no separability either, so this covers inseparable isogenies, Frobenius
included, and asks nothing of the source curve. -/
theorem isIntegrallyClosed_intermediateRing (φ : Isogeny W₁ W₂) :
    IsIntegrallyClosed φ.intermediateRing := by
  let _ := φ.pullback.toRingHom.toAlgebra
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  have hpb : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x := fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl hpb
  -- the integral-closure property is not assumed: it is what `intermediateRing` is
  have := φ.isIntegralClosure_intermediateRing hpb
  have : IsIntegrallyClosedIn φ.intermediateRing W₁.FunctionField :=
    IsIntegrallyClosedIn.of_isIntegralClosure W₂.CoordinateRing
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn _ W₁.FunctionField

end Isogeny

end TauCeti
