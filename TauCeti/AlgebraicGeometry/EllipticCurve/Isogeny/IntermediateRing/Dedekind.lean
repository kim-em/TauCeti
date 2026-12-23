/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
-- Proof-only: `finiteDimensional_functionField` is used inside the proof, not in the statement.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
-- Proof-only: the separability-free Dedekind route for an integral closure, used in the proof.
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import scripts.DocRoles

set_option doc.verso true

/-!
# The intermediate ring is a Dedekind domain

For an isogeny $`\varphi : \operatorname{Isogeny}(W_1, W_2)`, the intermediate ring — the integral
closure of the coordinate ring ({name}`WeierstrassCurve.Affine.CoordinateRing`) of $`W_2` in the
function field ({name}`WeierstrassCurve.Affine.FunctionField`) of $`W_1` — is a Dedekind domain
whenever the target's coordinate ring is one. Nothing is assumed about the function-field extension
beyond what the isogeny already gives, so *inseparable isogenies are covered, Frobenius included*.

This is what the relative ideal norm asks of the _middle_ ring:
{name (scope := "TauCeti.RingTheory.ClassGroup.RelNorm")}`ClassGroup.relNorm`, and through it
{name (scope := "TauCeti.RingTheory.ClassGroup.ExtendedRelNorm")}`ClassGroup.extendedRelNormHom`, is
stated over a module-finite extension of Dedekind domains, so
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PushClass")}`TauCeti.Isogeny.pushClass`
needs the ring {name}`TauCeti.Isogeny.intermediateRing` of $`\varphi` to be Dedekind and not merely
normal.

## Main results

* {forward}`TauCeti.Isogeny.isDedekindDomain_intermediateRing`: the ring
  {name}`TauCeti.Isogeny.intermediateRing` of $`\varphi` is a Dedekind domain.

## Design

*Why this is separate from the integral-closedness sibling.* In
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.IntegrallyClosed`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.IntegrallyClosed")}`TauCeti.Isogeny.isIntegrallyClosed_intermediateRing`
is proved from the formal fact that integrality is transitive, and sees neither a trace form nor a
finiteness hypothesis. Being _Dedekind_ is a conjunction — integrally closed, Noetherian, dimension
at most one — and the Noetherian half is where the cost enters: it needs the extension
$`\operatorname{FunctionField}(W_2) \le \operatorname{FunctionField}(W_1)` to be finite, which is
why this file takes the algebra structures and the tower that name that extension while its sibling
takes only the isogeny.

*Where the separability hypothesis went.* Until {name}`TauCeti.IsIntegralClosure.isDedekindDomain`
existed, the Noetherian half could only be had from Mathlib's
{name}`IsIntegralClosure.isDedekindDomain`, whose route is the trace pairing and which therefore
sits under the section variable {name}`Algebra.IsSeparable` for $`L` over $`K` at
{module}`Mathlib.RingTheory.DedekindDomain.IntegralClosure` line 147. This file carried that
hypothesis for exactly that reason, and its own docstring recorded that the conclusion was expected
to hold without it. Krull–Akizuki ({module}`TauCeti.RingTheory.IntegralClosure.NormalizationFinite`)
removed the obstruction, and {module}`TauCeti.RingTheory.DedekindDomain.IntegralClosure` assembles
the Dedekind conclusion from it, so the hypothesis is now gone from the statement.

*The sibling
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite` drops it
too.*
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`
concludes that the ring {name}`TauCeti.Isogeny.intermediateRing` of $`\varphi` is a finite module
over the coordinate ring of $`W_2` by the general separability-free finite-normalization theorem
for a polynomial ring over a field. Krull–Akizuki alone would not supply that stronger
module-finiteness conclusion.

That the coordinate ring of $`W_2` is a Dedekind domain ({name}`IsDedekindDomain`) is taken as a
hypothesis rather than derived, which states exactly what the conclusion needs. For an elliptic
curve it is the instance
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing")}`WeierstrassCurve.Affine.isDedekindDomain_coordinateRing`,
and for an integrally closed coordinate ring it is
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing")}`WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed`.

## Provenance

D. Angdinata's isogeny development carries the intermediate ring with its finiteness lemma and its
integral-closedness lemma, on the way to the push-forward of ideal classes and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Basic")}`TauCeti.Isogeny.toPointHom`;
the Dedekind property is what those two facts are combined for. That development's hypotheses are
minimal — neither fact needs separability — and dropping separability here keeps the Dedekind
property in line with them.

AINTLIB proves the same statement about the same object as the source's instance instDedekindB in
its NormConormIntegralClosure namespace ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, the
file HasseWeil/Curves/NormConormIntegralClosure.lean, by Chris Birkbeck), for $`B` the
{name}`integralClosure` of the coordinate ring of $`C_2` in the function field of $`C_1`, but only
in the separable case and by the Mathlib route this file no longer uses. What is adapted here is the
reduction to {name}`TauCeti.Isogeny.intermediateRing` as this repository defines it — through the
corestricted pullback and
{name (full := TauCeti.Isogeny.isIntegralClosure_intermediateRing)}`Isogeny.isIntegralClosure_intermediateRing`
— rather than to Mathlib's literal {name}`integralClosure` subalgebra.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
-/

public section

namespace TauCeti

namespace Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- *The intermediate ring is a Dedekind domain.* It is the integral closure of
{lean}`W₂.CoordinateRing` in {lean}`W₁.FunctionField`, and the integral closure of a Dedekind domain
in a finite extension of its fraction field is again Dedekind.

No separability of the function-field extension is assumed — the Noetherian half comes from
Krull–Akizuki through {name}`TauCeti.IsIntegralClosure.isDedekindDomain` — so this covers
inseparable isogenies, Frobenius included, exactly as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.IntegrallyClosed")}`TauCeti.Isogeny.isIntegrallyClosed_intermediateRing`
does. -/
theorem isDedekindDomain_intermediateRing (φ : Isogeny W₁ W₂)
    [IsDedekindDomain W₂.CoordinateRing]
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.FunctionField W₁.FunctionField]
    [IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    IsDedekindDomain φ.intermediateRing := by
  -- the algebra structure on the intermediate ring and its tower are the canonical ones built
  -- from `φ`, so they are installed here rather than demanded of the caller
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl h
  -- the integral-closure property is not assumed: it is what `intermediateRing` is
  have := φ.isIntegralClosure_intermediateRing h
  have := φ.finiteDimensional_functionField (φ.algebraMap_functionField_eq_fieldPullback h)
  exact TauCeti.IsIntegralClosure.isDedekindDomain W₂.CoordinateRing W₂.FunctionField
    W₁.FunctionField φ.intermediateRing

end Isogeny

end TauCeti
