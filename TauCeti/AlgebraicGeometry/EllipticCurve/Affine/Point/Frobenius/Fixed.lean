/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
import scripts.DocRoles

set_option doc.verso true

/-!
# The points of a Weierstrass curve fixed by the $`q`-power map

For a finite field $`K` with $`q` elements and a field extension $`L`, Mathlib's
{name}`WeierstrassCurve.Affine.Point.map` carries the $`q`-power $`K`-algebra map
{name}`FiniteField.frobeniusAlgHom` for $`K` and $`L` to an endomorphism of the $`L`-points of a
Weierstrass curve $`W` base changed to $`L`. This file identifies the points it fixes:

$`\operatorname{map}(\operatorname{frobeniusAlgHom}(K, L), P) = P \iff P \in \operatorname{range}(\operatorname{baseChange}(K, L))`,

the points coming from the $`K`-points, and counts them — the fixed locus has exactly
{name}`Nat.card` of the type {name}`WeierstrassCurve.Affine.Point` of points of $`W/K` elements,
{forward_lean (ns := WeierstrassCurve.Affine.Point)}`baseChange` being injective.

This is the point-level counterpart of
{name}`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`, which says the same of a
single coordinate, and is proved from it one coordinate at a time.

## Main results

* {forward}`WeierstrassCurve.Affine.Point.map_map_frobeniusAlgHom`: a $`K`-algebra map of fields
  commutes with the $`q`-power maps on points.
* {forward}`WeierstrassCurve.Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange`: the
  fixed points are the base-changed ones.
* {forward}`WeierstrassCurve.Affine.Point.ncard_setOf_map_frobeniusAlgHom_eq_self`: the fixed locus
  has {name}`Nat.card` of the type {name}`WeierstrassCurve.Affine.Point` of points of $`W/K`
  elements.

Neither statement assumes $`L` algebraically closed, and neither needs a {name}`Fintype` instance on
the point types: {name}`Nat.card` and {name}`Set.ncard` are defined without one. Finiteness
nonetheless _holds_ where it matters — $`K` is finite, so the $`K`-points are, and the fixed locus
is in bijection with them — while the ambient $`L`-point type may well be infinite.

For point counting over extensions of a finite field (the zeta function), the fixed points of the
$`q`-power Frobenius are the natural model of the points over an extension. The two results below
compare that model with the base-change-to-a-chosen-extension model, and give the count it carries,
for a single $`q`-power step and an arbitrary extension $`L / K`.

## Relation to the Frobenius isogeny

The equation-level Frobenius $`(x, y) \mapsto (x^q, y^q)` is a computation, not a public notion of
isogeny: that role belongs to the Frobenius isogeny
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.frobeniusIsogeny`.
Accordingly *no Frobenius endomorphism of points is defined here.* Both statements are about
Mathlib's {name (full := WeierstrassCurve.Affine.Point.map)}`Affine.Point.map` applied to Mathlib's
{name}`FiniteField.frobeniusAlgHom`; no new notion is introduced that could compete with
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.frobeniusIsogeny`.
Identifying the two — the Frobenius isogeny induces $`(x, y) \mapsto (x^q, y^q)` on points — is a
separate comparison statement and is not attempted here.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, at
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]),
[HasseWeil/Curves/FrobeniusFixedPoint.lean][FrobeniusFixedPoint] (repository path
[projects/HasseWeil/HasseWeil/Curves/FrobeniusFixedPoint.lean][FrobeniusFixedPoint]), declarations
the source's fixed-point characterization lemma,
its fixed-locus range lemma and
its fixed-locus cardinality lemma.

The source's other sixteen declarations are *not* ported: some are already available, in Mathlib or
on main, and the rest are omitted deliberately, for the reasons given below. Its
geomFrobeniusPointFun and geomFrobeniusPoint are both
{name (full := WeierstrassCurve.Affine.Point.map)}`Affine.Point.map` applied to
{name}`FiniteField.frobeniusAlgHom` for $`K` and $`L`. Its includePointBC is not quite that map: it
is the source's own ring-homomorphism transport applied to $`\operatorname{algebraMap}(K, L)`, which
main already carries as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong")}`WeierstrassCurve.Affine.Point.mapAlong`,
itself ported from the source's own import [HasseWeil/EC/AffinePointMap.lean][AffinePointMap], and
whose
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong")}`WeierstrassCurve.Affine.Point.mapAlong_eq_map`
identifies it with Mathlib's
{name (full := WeierstrassCurve.Affine.Point.baseChange)}`Affine.Point.baseChange` for $`K` and
$`L`, used here directly. Its injectivity lemma for includePointBC is
{name (full := WeierstrassCurve.Affine.Point.map_injective)}`Affine.Point.map_injective`; its
geomFrobRingHom, the evaluation lemma for geomFrobRingHom and its lemma that Frobenius fixes
base-changed points belong to an earlier approach the source itself abandoned and are unreachable
from its final chain; and the zero-point and finite-point computation rules for both maps are
Mathlib's {name (full := WeierstrassCurve.Affine.Point.map_zero)}`Affine.Point.map_zero` and
{name (full := WeierstrassCurve.Affine.Point.map_some)}`map_some`, while the two evaluation lemmas
unfold bundles this file does not build. The source's oneSubGeomFrobHom and its two kernel lemmas
are likewise not reproduced: they bundle $`1 - \pi` as an equation-level endomorphism, which the
paragraph on the Frobenius isogeny above keeps out of public statements, and their content is
{name}`sub_eq_zero` away from the fixed-point form kept here.

Changes from the source. $`L` is an arbitrary field extension rather than {name}`AlgebraicClosure`
of $`K`, and no {name}`Fintype` instance on the points is assumed, {name}`Nat.card` and
{name}`Set.ncard` needing none. The source's docstrings describe its cardinality result as "a
{lean}`sorry` stub"; that is stale prose at this pin — the file contains no {lean}`sorry` token in
any proof — and is not carried across.

## References

* Silverman, _The Arithmetic of Elliptic Curves_, V.1.1.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[FrobeniusFixedPoint]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Curves/FrobeniusFixedPoint.lean
[AffinePointMap]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/EC/AffinePointMap.lean
-/

public section

namespace WeierstrassCurve.Affine.Point

variable {K L : Type*} [Field K] [Fintype K] [Field L] [DecidableEq L] [Algebra K L]
  (W : WeierstrassCurve K)

/-- *A {lean}`K`-algebra map of fields commutes with the $`q`-power maps on points*, where $`q` is
the cardinality of {lean}`K`: on coordinates this is {name}`AlgHom.frobeniusAlgHom_comm`. -/
theorem map_map_frobeniusAlgHom {L' : Type*} [Field L'] [DecidableEq L'] [Algebra K L']
    (g : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) g
        (Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P) =
      Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L')
        (Affine.Point.map (W' := W) g P) := by
  rw [Affine.Point.map_map, Affine.Point.map_map, g.frobeniusAlgHom_comm]

/-- *A point over an extension of a finite field is fixed by the $`q`-power map exactly when it
comes from the base field*, where $`q` is the cardinality of the base.

This is {name}`TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap` applied to each
coordinate, the point at infinity being fixed and base changed from the point at infinity. -/
@[simp]
theorem map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange [DecidableEq K]
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P = P ↔
      P ∈ Set.range (Affine.Point.baseChange (W' := W) K L) := by
  have hmap : (Algebra.ofId K L : K → L) = algebraMap K L :=
    funext (Algebra.ofId_apply L)
  rw [Set.mem_range, exists_map_eq_iff, hmap]
  cases P with
  | zero => simp [← Affine.Point.zero_def]
  | some x y h =>
    simpa only [Affine.Point.map_some, Affine.Point.some.injEq, xCoord_some, yCoord_some,
      FiniteField.coe_frobeniusAlgHom] using and_congr
        (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x)
        (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap y)

/-- *The $`q`-power map fixes exactly {lean}`Nat.card W.toAffine.Point` of the {lean}`L`-points.*

Immediate from {name}`map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange` and injectivity of
{name}`Affine.Point.map`. No {name}`Fintype` instance on the point types is needed, and both sides
are finite regardless, {lean}`K` being finite, even when the ambient {lean}`L`-point type is not. -/
theorem ncard_setOf_map_frobeniusAlgHom_eq_self : {P : (W.baseChange L).toAffine.Point |
        Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P = P}.ncard =
      Nat.card W.toAffine.Point := by
  classical
  have hset : {P : (W.baseChange L).toAffine.Point |
      Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) P = P} =
      Set.range (Affine.Point.baseChange (W' := W) K L) :=
    Set.ext fun P => map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange W P
  rw [hset]
  exact Set.ncard_range_of_injective (Affine.Point.map_injective _)

end WeierstrassCurve.Affine.Point
