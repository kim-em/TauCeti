/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
-- Proof-only: the fraction field of the intermediate ring.
import Mathlib.RingTheory.Localization.Integral
-- Proof-only: the general finite-flat prime-count bound.
import TauCeti.NumberTheory.RamificationInertia.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# The intermediate ring of an isogeny has rank the degree, and its fibres count it

The intermediate ring of an isogeny $`\varphi : W_1 \to W_2` — the integral closure of
$`\operatorname{CoordinateRing}(W_2)` inside {name}`WeierstrassCurve.Affine.FunctionField` of W₁ —
is a {name}`WeierstrassCurve.Affine.CoordinateRing` of W₂-module of rank exactly
{name}`TauCeti.Isogeny.degree` of φ. This is the arithmetic content of the _place-free_ count of an
isogeny's fibres: the degree, defined as a dimension of function fields, is also a rank over the
coordinate ring, so for a maximal prime it can be read off the primes of the intermediate ring lying
over that prime instead of off a field extension.

The bridge is a localization comparison. {name}`WeierstrassCurve.Affine.FunctionField` of W₂ is the
fraction field of {name}`WeierstrassCurve.Affine.CoordinateRing` of W₂ by definition, and
{name}`WeierstrassCurve.Affine.FunctionField` of W₁ is the fraction field of the intermediate ring —
the intermediate ring is an integral closure inside a finite extension of the fraction field below,
and such a closure always has the ambient field as its fraction field. {name}`Module.finrank` is
insensitive to passing to fraction rings on both sides ({name}`IsFractionRing.finrank_eq`), so the
rank downstairs equals the degree upstairs.

Once the extension is finite and flat the rank turns into a fibre count. Over a Dedekind coordinate
ring its torsion-freeness supplies flatness, so Mathlib's fundamental identity
{name}`Ideal.sum_ramification_inertia_eq_finrank` applies verbatim: for a prime $`p` of
{name}`WeierstrassCurve.Affine.CoordinateRing` of W₂, the primes of the intermediate ring lying over
$`p`, weighted by ramification index times inertia degree, total {name}`TauCeti.Isogeny.degree` of
φ. When $`p` is maximal (equivalently, nonzero in the Dedekind case), this is the fibre of the
intermediate ring over the affine point named by $`p`; dropping the weights bounds the number of its
primes by the degree.

Everything here counts _primes_, not points. The primes of the intermediate ring over $`p` are the
points of $`W_1` above the affine point that $`p` names only when $`W_1` is nonsingular, so that the
integral closure is the ring of functions on $`W_1` itself rather than on its normalization. No
statement below assumes that, and none of them is stated in terms of points.

## Main results

* {forward}`TauCeti.Isogeny.isFractionRing_intermediateRing`:
  {name}`WeierstrassCurve.Affine.FunctionField` of W₁ is the fraction field of the intermediate
  ring.
* {forward}`TauCeti.Isogeny.finrank_intermediateRing_eq_degree`: the intermediate ring has rank
  {name}`TauCeti.Isogeny.degree` of φ over {name}`WeierstrassCurve.Affine.CoordinateRing` of W₂.
* {forward}`TauCeti.Isogeny.moduleProjective_intermediateRing`: it is projective, hence locally
  free, over a Dedekind {name}`WeierstrassCurve.Affine.CoordinateRing` of W₂ once it is
  module-finite.
* {forward}`TauCeti.Isogeny.sum_ramificationIdx_mul_inertiaDeg_eq_degree`: the *fundamental
  identity* for an isogeny — $`\sum_{q \mid p} e_q \cdot f_q = \deg \varphi` over every prime $`p`
  of {name}`WeierstrassCurve.Affine.CoordinateRing` of W₂.
* {forward}`TauCeti.Isogeny.ncard_primesOver_le_degree`: hence there are at most $`\deg \varphi`
  primes above $`p`.

## Design

*The rank statement needs no separability, no Dedekind hypothesis and no ellipticity.*
{name}`IsFractionRing.finrank_eq` identifies the two ranks with no finiteness input at all, so
nothing about the module structure of the intermediate ring has to be known in advance. What the
proof does spend is the finiteness of the _function-field_ extension, which every isogeny has
({name (full := TauCeti.Isogeny.finiteDimensional_functionField)}`Isogeny.finiteDimensional_functionField`)
— purely inseparable ones, Frobenius among them, included. So
{forward (full := TauCeti.Isogeny.finrank_intermediateRing_eq_degree)}`finrank_intermediateRing_eq_degree`
is available exactly where {name (full := TauCeti.Isogeny.degree)}`Isogeny.degree` is, and in
particular independent of whichever hypotheses a caller uses to obtain module-finiteness.

*Why not {name}`IsIntegralClosure.rank`.* Mathlib states the same comparison for an integral
closure, but only over a _principal ideal_ base
({module}`Mathlib.RingTheory.DedekindDomain.IntegralClosure`), a hypothesis unavailable from the
current assumptions. For an elliptic curve the coordinate ring's class group is identified with the
group of points, so the base is principal only when that group is trivial; this is context for the
limitation, not an obstruction established here. {name}`IsFractionRing.finrank_eq` compares the
ranks with no hypothesis on the base at all, so it is the route taken here.

*Module-finiteness is an instance argument of projectivity and the fibre statements, not a derived
fact.* The three statements below that do need it take {name}`Module.Finite` instance arguments for
the intermediate ring φ.intermediateRing ({name}`TauCeti.Isogeny.intermediateRing`) over
W₂.CoordinateRing ({name}`WeierstrassCurve.Affine.CoordinateRing`) rather than
{name}`Algebra.IsSeparable` instance arguments for W₁.FunctionField over W₂.FunctionField
({name}`WeierstrassCurve.Affine.FunctionField`) and a call to
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`.
Separability is not what these conclusions are about; it is not needed by the general
finite-normalization route in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite`. Taking
the finiteness as a hypothesis rather than deriving it keeps these statements independent of how it
is obtained; a caller can supply it in one line from
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`.

*Flatness follows automatically in the Dedekind application.* The fundamental identity is stated
under its natural finite-flat hypotheses. Over a Dedekind domain a torsion-free module is flat, and
torsion-freeness of the intermediate ring is injectivity of the structure map {name}`algebraMap`
from W₂.CoordinateRing to φ.intermediateRing, which follows from the hypotheses already present: the
composite into {name}`WeierstrassCurve.Affine.FunctionField` of W₁ is the pullback, and the pullback
of an isogeny is injective. So
{forward (full := TauCeti.Isogeny.moduleProjective_intermediateRing)}`moduleProjective_intermediateRing`
supplies the flatness needed over a Dedekind coordinate ring. The argument is made once there rather
than repeated: {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic`
records that a standalone torsion-freeness lemma about this ring was removed in review as a one-step
wrapper, and nothing here reinstates one.

*Why
{forward (full := TauCeti.Isogeny.isFractionRing_intermediateRing)}`isFractionRing_intermediateRing`
is an instance while its neighbours are theorems.* Its statement mentions only the canonical
structures: the intermediate ring, its coercion into {name}`WeierstrassCurve.Affine.FunctionField`
of W₁, and the subring's own algebra structure. There is no algebra structure over
{name}`WeierstrassCurve.Affine.CoordinateRing` of W₂ to choose, hence no diamond of the kind
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic` avoids by keeping
the pullback-induced structures local, and the discrimination key
{name (full := TauCeti.Isogeny.intermediateRing)}`Isogeny.intermediateRing` confines instance search
to the object it is about. The sibling statements do name a chosen structure and therefore stay
theorems with an explicit hypothesis pinning it, as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`
does.

*The place-free fibre count.* The intermediate ring is locally free of rank $`\deg \varphi` over the
Dedekind coordinate ring, so every fibre over an affine point has $`\deg \varphi` points with
multiplicity, and translation moves the kernel fibre onto one. This file is that rank and the
prime-level fibre count under it; reading those primes as points needs $`W_1` nonsingular, which
this file does not assume. It is also the form in which the fundamental identity
$`\Sigma_{w \mid v} e_w \cdot f_w = [F_1 : F_2]` of function-field extensions reaches the affine
places of $`W_2`, the maximal ideals of its coordinate ring.

## Provenance

The fraction-field statement is the content of the source's fraction-ring instance in the AINTLIB
project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, [dev/hasse-weil @
513e83879e2f][AINTLIB-513e838], by Chris Birkbeck), proved in
[HasseWeil/Curves/RamificationFinite.lean][RamificationFinite] alongside the finiteness that
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite` ports;
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Basic` records its port
here. The proof route — {name}`IsIntegralClosure.isFractionRing_of_finite_extension` — is the
source's. The source states it for a fixed extension with the algebra structures supplied as
instance arguments; here the structures are the pullback-induced ones, installed inside the proof,
so the statement is hypothesis-free. The rank identity, projectivity, fundamental identity, and
prime-count bound are not in that source.

D. Angdinata's isogeny development also carries the intermediate ring and its structural theory.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, second edition, III.1.11.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[RamificationFinite]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Curves/RamificationFinite.lean
-/

public section

namespace TauCeti

namespace Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- *The source function field is the fraction field of the intermediate ring.* The intermediate
ring is the integral closure of {lean}`W₂.CoordinateRing` in {lean}`W₁.FunctionField`, and
{lean}`W₁.FunctionField` is a finite extension of {lean}`W₂.FunctionField` through the pullback, so
the closure has the whole ambient field as its fraction field.

No separability and no Dedekind hypothesis: the only input is finiteness of the function-field
extension, which every isogeny has. -/
instance isFractionRing_intermediateRing (φ : Isogeny W₁ W₂) :
    IsFractionRing φ.intermediateRing W₁.FunctionField := by
  -- the pullback-induced structures are local, as `IntermediateRing/Basic.lean` prescribes
  let _ := φ.pullback.toRingHom.toAlgebra
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := φ.pullbackToIntermediateRing.toAlgebra
  have h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x :=
    φ.pullback.algebraMap_toAlgebra_apply
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    φ.isScalarTower_coordinateRing_of_algebraMap_eq_pullback h
  have : IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField :=
    φ.isScalarTower_intermediateRing rfl h
  have := φ.isIntegralClosure_intermediateRing h
  have := φ.finiteDimensional_functionField (φ.algebraMap_functionField_eq_fieldPullback h)
  exact IsIntegralClosure.isFractionRing_of_finite_extension W₂.CoordinateRing W₂.FunctionField
    W₁.FunctionField φ.intermediateRing

/-- *The intermediate ring has rank the degree of the isogeny.* Both sides of
{lean}`W₂.CoordinateRing` ⊆ {lean}`φ.intermediateRing` become the corresponding function fields
after passing to fraction fields, and {name}`Module.finrank` is unchanged by that passage, so the
rank over the coordinate ring is the degree of the extension of function fields — which is
{name}`Isogeny.degree`.

Stated for an arbitrary algebra structure whose coordinate-level structure map is the pullback,
matching {name}`Isogeny.degree_eq_finrank` and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`:
registering such a structure globally would be a diamond, since different isogenies induce different
ones.

Nothing here is spent on separability or on the coordinate rings being Dedekind. -/
theorem finrank_intermediateRing_eq_degree (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    Module.finrank W₂.CoordinateRing φ.intermediateRing = φ.degree := by
  -- the function-field algebra structure is local, as `IntermediateRing/Basic.lean` prescribes
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₂.CoordinateRing W₂.FunctionField W₁.FunctionField :=
    φ.isScalarTower_coordinateRing_of_algebraMap_eq_pullback h
  rw [φ.degree_eq_finrank φ.fieldPullback.algebraMap_toAlgebra_apply]
  exact (IsFractionRing.finrank_eq W₂.CoordinateRing W₂.FunctionField φ.intermediateRing
    W₁.FunctionField).symm

/-- *The intermediate ring is projective, hence locally free, over the Dedekind target coordinate
ring.* By {name}`finrank_intermediateRing_eq_degree` its rank is {lean}`φ.degree`. This is the form
in which the place-free fibre count is stated.

The structure map is injective, because it factors the pullback of the isogeny and that is
injective, so the intermediate ring is torsion-free and hence flat over the Dedekind coordinate
ring; a finite module over a Noetherian ring is finitely presented, and a finitely presented flat
module is projective. -/
theorem moduleProjective_intermediateRing (φ : Isogeny W₁ W₂)
    [IsDedekindDomain W₂.CoordinateRing]
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    [Module.Finite W₂.CoordinateRing φ.intermediateRing]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x) :
    Module.Projective W₂.CoordinateRing φ.intermediateRing := by
  have : Module.IsTorsionFree W₂.CoordinateRing φ.intermediateRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr <| Function.Injective.of_comp
      (f := algebraMap φ.intermediateRing W₁.FunctionField) fun a b hab ↦ φ.pullback_injective <| by
        rw [← h a, ← h b]
        simpa only [Function.comp_apply, IsScalarTower.algebraMap_apply W₂.CoordinateRing
          φ.intermediateRing W₁.FunctionField] using hab
  have : Module.FinitePresentation W₂.CoordinateRing φ.intermediateRing :=
    Module.finitePresentation_of_finite _ _
  exact Module.Flat.projective_of_finitePresentation

/-- *The fundamental identity for an isogeny* (Stichtenoth III.1.11): over a prime {lean}`p` of
{lean}`W₂.CoordinateRing`, the primes of the intermediate ring lying over {lean}`p`, each weighted
by its ramification index times its inertia degree, total {lean}`φ.degree`.

The sum is over primes and the statement stays there. For a nonsingular {lean}`W₁` and a maximal
{lean}`p` (equivalently, {lean}`p` nonzero when the coordinate ring is Dedekind) the intermediate
ring is the ring of functions on {lean}`W₁` regular away from $`\varphi^{-1}(O_2)`, so its primes
over {lean}`p` are the points of {lean}`W₁` above the affine point of {lean}`W₂` that {lean}`p`
names and the identity counts that fibre with multiplicity; for a singular {lean}`W₁` the integral
closure is a normalization instead, whose primes need not be points of {lean}`W₁`. Neither
hypothesis is taken here.

Module-finiteness is taken directly rather than derived inside this theorem;
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IntermediateRing.Finite")}`TauCeti.Isogeny.moduleFinite_intermediateRing`
supplies it without separability. The {name}`Fintype` binder is what the sum ranges over, so it
belongs to the statement rather than to the proof: finiteness of the module gives only
{name}`Finite` ({name}`Algebra.QuasiFinite.finite_primesOver`), which no {lit}`∑ q : _` elaborates
against. Mathlib's {name}`Ideal.sum_ramification_inertia_eq_finrank` takes the binder the same way,
under the same {name}`Module.Finite`. -/
theorem sum_ramificationIdx_mul_inertiaDeg_eq_degree (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    [Module.Finite W₂.CoordinateRing φ.intermediateRing]
    [Module.Flat W₂.CoordinateRing φ.intermediateRing]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x)
    (p : Ideal W₂.CoordinateRing) [p.IsPrime]
    [Fintype (p.primesOver φ.intermediateRing)] :
    ∑ q : p.primesOver φ.intermediateRing,
        q.val.ramificationIdx W₂.CoordinateRing * q.val.inertiaDeg W₂.CoordinateRing = φ.degree
            := by
  rw [Ideal.sum_ramification_inertia_eq_finrank, φ.finrank_intermediateRing_eq_degree h]

/-- *There are at most $`\deg \varphi` primes above {lean}`p`.* Dropping the weights from the
fundamental identity: every ramification index and every inertia degree is at least one, so the
primes over {lean}`p` number at most the degree. The count is {name}`Set.ncard`, the spelling
Mathlib's own cardinality API for this set uses
({name (scope := "Mathlib.RingTheory.Ideal.Quotient.Over")}`Ideal.ncard_primesOver_lt_of_not_le`).
What is counted are primes of the intermediate ring; reading them as the fibre over the affine place
that {lean}`p` names needs {lean}`p` maximal and {lean}`W₁` nonsingular, neither of which is
assumed.

For prime {lean}`p`, equality holds exactly when every ramification index and every inertia degree
over {lean}`p` is one; a nonprime {lean}`p` has no primes over it, so the condition is vacuous there
while the count is $`0`. Turning the weighted identity above into an honest count of geometric
points therefore needs a separable isogeny to be unramified ($`e_q = 1`), together with a separably
closed base ($`f_q = 1`) and a nonsingular {lean}`W₁`, which makes the primes counted here points of
{lean}`W₁`; none of the three is assumed. -/
theorem ncard_primesOver_le_degree (φ : Isogeny W₁ W₂)
    [Algebra W₂.CoordinateRing W₁.FunctionField]
    [Algebra W₂.CoordinateRing φ.intermediateRing]
    [IsScalarTower W₂.CoordinateRing φ.intermediateRing W₁.FunctionField]
    [Module.Finite W₂.CoordinateRing φ.intermediateRing]
    [Module.Flat W₂.CoordinateRing φ.intermediateRing]
    (h : ∀ x, algebraMap W₂.CoordinateRing W₁.FunctionField x = φ.pullback x)
    (p : Ideal W₂.CoordinateRing) :
    (p.primesOver φ.intermediateRing).ncard ≤ φ.degree := by
  exact (RamificationInertia.ncard_primesOver_le_finrank p).trans_eq
    (φ.finrank_intermediateRing_eq_degree h)

end Isogeny

end TauCeti
