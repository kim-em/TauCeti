/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PowerTower
public import Mathlib.FieldTheory.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite-field Frobenius tower of a Weierstrass function field

For a finite field $`K` with $`q` elements and a Weierstrass curve $`W`, this file compares the
general power tower $`K(x^q) \subseteq K(x) \subseteq K(W)` with the subfield $`K(W)^q` of $`q`-th
powers and computes $`[K(W) : K(W)^q] = q`.

The argument runs through a third field. Inside $`K(W)` sit the image of the rational function field
$`K(x)` and, inside that, the image $`K(x^q)` of its own subfield of $`q`-th powers, which lies
below $`K(W)^q` as well. Along $`K(x^q) \subseteq K(x) \subseteq K(W)` the degrees are $`q` and
$`2`, so $`[K(W) : K(x^q)] = 2q`. Along $`K(x^q) \subseteq K(W)^q \subseteq K(W)` the first degree
is again $`2`, because raising to the $`q`-th power embeds the pair $`K(x) \subseteq K(W)` as
$`K(x^q) \subseteq K(W)^q` and so preserves its relative degree. Comparing the two routes gives
$`2 \cdot [K(W) : K(W)^q] = 2q`.

## Main results

* {forward}`WeierstrassCurve.Affine.relfinrank_fieldRange_frobeniusAlgHom`:
  $`[K(W)^q : K(x^q)] = 2`.
* {forward}`WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom`: $`[K(W) : K(W)^q] = q`.

$`K(W)^q` is not given a name of its own: it is the field range of
{name}`FiniteField.frobeniusAlgHom` for $`K` and $`W`'s
{name (full := WeierstrassCurve.Affine.FunctionField)}`FunctionField` throughout, which is the
expression
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree")}`TauCeti.Isogeny.degree` —
a {name (full := Module.finrank)}`finrank` over a the {name (full := AlgHom.fieldRange)}`fieldRange`
of the isogeny's field pullback — is taken over, so a consumer needs no rewriting to reach it.

No degree here needs $`W` to be elliptic: these are degrees of $`K(W)` over embedded subfields, and
the Weierstrass equation alone gives the power basis.

The subfield $`K(W)^q` is the field range over which the degree of the Frobenius isogeny is taken,
so
{forward (full := WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom)}`finrank_fieldRange_frobeniusAlgHom`
is the field-theoretic content of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.degree_frobeniusIsogeny`,
available before any isogeny exists and stated in the same {forward_lean}`Nat.card K`. Nothing here
defines an isogeny, a field pullback or a degree.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, at
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]),
[HasseWeil/FrobeniusIsogeny.lean][FrobeniusIsogeny], the private declarations the lemma that the
$`q`-power map commutes with the embedding, the lemma on the degree over the Frobenius image
and [frobenius_finrank_functionField][FrobeniusIsogeny-346]. The source's Frobenius range inside
the fraction field, inclusion of that range in the Frobenius range and degree of the function
field over that range are the finite-field model of the exponent-generic tower, which lives in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PowerTower` and carries their
credit; what remains here is the specialisation of that tower to the $`q`-power map.

Changes from the source. They are private there, inside the file that builds the Frobenius
isogeny, and work over {name}`FractionRing` of $`K[X]`; a large part of their length is spent
transporting the degree of the rational function field over its $`q`-th powers across
$`\operatorname{FractionRing}(K[X]) \simeq_{+*} \operatorname{RatFunc}(K)`. That passage is not
needed here: {name}`TauCeti.RatFunc.finrank_adjoin_X_pow` is stated for {name}`RatFunc` $`K`, and
{name}`_root_.WeierstrassCurve.Affine.finrank_functionField` for an arbitrary fraction field of
$`K[X]`, so both factors are already available over {name}`RatFunc` $`K`. The source also builds its
towers by hand, out of the algebras
{lean}`fun {k L : Type} [Field k] [Field L] [Algebra k L]
{E F : IntermediateField k L} (h : E ≤ F) => (IntermediateField.inclusion h).toRingHom.toAlgebra`
and an {name}`IsScalarTower.of_algebraMap_eq`, and needs
{option}`backward.isDefEq.respectTransparency` set to {lean}`false` for the resulting
{name}`rfl`; and it transports $`[K(W)^q : K(x^q)] = 2` across an explicitly
constructed isomorphism of the two towers. All of that is Mathlib's relative degree
{name}`IntermediateField.relfinrank` here:
{name (full := IntermediateField.relfinrank_map_map)}`relfinrank_map_map` says a relative degree is
unchanged when both fields are carried along an embedding — used once for the embedding of $`K(x)`
into $`K(W)` and once for the $`q`-power map — and
{name (full := IntermediateField.relfinrank_mul_finrank_top)}`relfinrank_mul_finrank_top` is the
tower law. Neither needs a hand-built scalar tower, so no option override is required. The source's
commuting square the lemma that the $`q`-power map commutes with the embedding of the $`q`-power map
with the embedding of the rational function field is not needed either:
{name (full := WeierstrassCurve.Affine.ratFuncAdjoinXPowRange_eq_map_ratFuncRange)}`ratFuncAdjoinXPowRange_eq_map_ratFuncRange`
asks only for the value of the embedding at the affine coordinate, which is
{name}`FiniteField.coe_frobeniusAlgHom`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[FrobeniusIsogeny]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/FrobeniusIsogeny.lean
[FrobeniusIsogeny-346]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/FrobeniusIsogeny.lean#L346
-/

public section

open Polynomial WeierstrassCurve IntermediateField

open scoped RatFunc

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

variable [Finite K]

/-- The $`q`-power map of $`K(W)` raises the affine coordinate to the $`q`-th power: the input the
general power tower asks for. -/
private theorem frobeniusAlgHom_apply_X :
    letI := Fintype.ofFinite K
    (_root_.FiniteField.frobeniusAlgHom K W.FunctionField)
        (algebraMap K[X] W.FunctionField X) =
      algebraMap K[X] W.FunctionField X ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  rw [_root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

/-- *$`[K(W)^q : K(x^q)] = 2`.* Raising $`K(x) \subseteq K(W)` to the $`q`-th power is an embedding
of the pair, so the relative degree $`2` of {name}`finrank_ratFuncRange` is unchanged.

This is not a simp lemma: the {lit}`simpNF` linter first normalizes {lean}`Nat.card K` to
{name}`Fintype.card` $`K` on the left-hand side, so the displayed statement is not in simp-normal
form. -/
theorem relfinrank_fieldRange_frobeniusAlgHom :
    letI := Fintype.ofFinite K
    relfinrank (ratFuncAdjoinXPowRange W (Nat.card K))
      (_root_.FiniteField.frobeniusAlgHom K W.FunctionField).fieldRange = 2 := by
  let _ := Fintype.ofFinite K
  rw [ratFuncAdjoinXPowRange_eq_map_ratFuncRange W _ (frobeniusAlgHom_apply_X W),
    _root_.WeierstrassCurve.Affine.relfinrank_map_ratFuncRange_fieldRange]

/-- *$`[K(W) : K(W)^q] = q`.* The tower $`K(x^q) \subseteq K(W)^q \subseteq K(W)` has degrees $`2`
and $`[K(W) : K(W)^q]`, with product $`2q`. Stated over the field range of the $`q`-power map
itself, which is the form
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree")}`TauCeti.Isogeny.degree` —
a {name (full := IntermediateField.adjoin.finrank)}`finrank` over a the
{name (full := AlgHom.fieldRange)}`fieldRange` of the isogeny's field pullback — is taken over. -/
@[simp]
theorem finrank_fieldRange_frobeniusAlgHom :
    letI := Fintype.ofFinite K
    Module.finrank (_root_.FiniteField.frobeniusAlgHom K W.FunctionField).fieldRange
      W.FunctionField = Nat.card K := by
  let _ := Fintype.ofFinite K
  exact finrank_fieldRange_of_apply_X_eq_pow W _ (frobeniusAlgHom_apply_X W)

end WeierstrassCurve.Affine

end
