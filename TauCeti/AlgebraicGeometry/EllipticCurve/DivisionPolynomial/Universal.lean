/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Cusp
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega
import scripts.DocRoles

set_option doc.verso true

/-!
# Division polynomials of the universal curve

Every Weierstrass curve is a specialization of the universal one, and division polynomials commute
with base change. Composing the two identifies the division polynomials of a curve $`W` over $`R`,
evaluated at a point $`(x, y)` of the affine plane, with those of
{name (full := WeierstrassCurve.Universal.curve)}`Universal.curve` pushed forward along
{name (full := WeierstrassCurve.Universal.polyEval)}`Universal.polyEval`.

Each proof is the same two steps: unfold
{name (full := WeierstrassCurve.Universal.polyEval)}`polyEval` into a
{name (full := Polynomial.map)}`map` followed by {name (full := Polynomial.evalEval)}`evalEval`
({name (full := WeierstrassCurve.Universal.polyEval_apply)}`polyEval_apply`), then rewrite the base
change of the universal curve back to $`W`
({name (full := WeierstrassCurve.map_specialize)}`map_specialize`). The division polynomial in
between is carried across by the relevant Mathlib base-change lemma, such as
{name (full := WeierstrassCurve.map_ψ)}`map_ψ` or {name (full := WeierstrassCurve.map_φ)}`map_φ`.

## Main results

* {forward}`WeierstrassCurve.Universal.evalEval_ψ₂`,
  {forward}`WeierstrassCurve.Universal.evalEval_Ψ₃`,
  {forward}`WeierstrassCurve.Universal.evalEval_preΨ₄`,
  {forward}`WeierstrassCurve.Universal.evalEval_ψ`,
  {forward}`WeierstrassCurve.Universal.evalEval_φ`,
  {forward}`WeierstrassCurve.Universal.evalEval_ω`,
  {forward}`WeierstrassCurve.Universal.evalEval_ψc`: the polynomials $`\psi_2`, $`\Psi_3`,
  $`\psi_n`, $`\varphi_n`, $`\omega_n` and the complement {name (full := WeierstrassCurve.ψc)}`ψc`
  $`n` of $`W` at $`(x, y)`, together with the auxiliary
  {name (full := WeierstrassCurve.preΨ₄)}`preΨ₄`, are the universal ones evaluated through
  {name (full := WeierstrassCurve.Universal.polyEval)}`Universal.polyEval`.
* {forward}`WeierstrassCurve.Universal.isEllipticNet_polyToField_ψ`: the universal $`\psi` family,
  taken into {name (full := WeierstrassCurve.Universal.Field)}`Universal.Field`, is an elliptic net.
* {forward}`WeierstrassCurve.Universal.polyEval_cusp_ψ`,
  {forward}`WeierstrassCurve.Universal.polyEval_cusp_φ`,
  {forward}`WeierstrassCurve.Universal.polyEval_cusp_ψc`,
  {forward}`WeierstrassCurve.Universal.polyEval_cusp_ω`: specialised to the cusp curve at $`(1, 1)`,
  $`\psi_n` evaluates to $`n` itself, the numerator $`\varphi_n` to $`1`, the complement
  {name (full := WeierstrassCurve.ψc)}`ψc` $`n` to $`2`, and $`\omega_n` to $`1`.
* {forward}`WeierstrassCurve.Universal.polyToField_ψ_ne_zero`,
  {forward}`WeierstrassCurve.Universal.polyToField_φ_ne_zero`: in
  {name (full := WeierstrassCurve.Universal.Field)}`Universal.Field`, $`\psi_n` is nonzero for every
  $`n \ne 0` and $`\varphi_n` for every $`n` — the cusp evaluations above, read back through the
  retraction onto $`\mathbb{Z}`.
* {forward}`WeierstrassCurve.Universal.polyToField_Ψ₂Sq`:
  {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` is the square of $`\psi 2` in the universal field,
  the Weierstrass relation being exactly what
  {name (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring` quotients out.

## Implementation notes

$`\Psi_3` and {name (full := WeierstrassCurve.preΨ₄)}`preΨ₄` are univariate, so their statements
evaluate {name}`Polynomial.C` applied to {name}`WeierstrassCurve.Ψ₃` of $`W` rather than
{name}`WeierstrassCurve.Ψ₃` of $`W`; the two extra rewrites in those proofs
({name (full := Polynomial.map_C)}`map_C`,
{name (full := Polynomial.coe_mapRingHom)}`coe_mapRingHom`) only move that $`C` past the base
change.

{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ψ)}`polyEval_cusp_ψ` is where the three
transport lemmas above earn their keep.
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Cusp` collapses $`\psi_2`,
$`\Psi_3` and {name (full := WeierstrassCurve.preΨ₄)}`preΨ₄` on $`\operatorname{cusp}(R)` to $`2Y`,
$`3X^4` and $`2X^6`; rewriting the transports backwards turns
{forward_lean (ns := WeierstrassCurve.Universal)}`polyEval (cusp ℤ) 1 1 (curve.ψ n)` into those
three evaluated at $`(1, 1)`, which are $`2`, $`3` and $`2` — so the sequence is
$`\operatorname{normEDS}(2, 3, 2)`, and
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.NormEDS")}`normEDS_two_three_two_eq_intCast`
({module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.NormEDS`) finishes it. That is
the only reason this file imports
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Cusp`.

*{forward (full := WeierstrassCurve.Universal.polyEval_cusp_φ)}`polyEval_cusp_φ` does not port as
written, and the reason is the module system rather than a missing prerequisite.* The source closes
it with a {tactic}`simp_rw` over {name (full := WeierstrassCurve.φ)}`φ`, {name}`map_sub`, … and
{name (full := WeierstrassCurve.Universal.polyEval)}`polyEval`, unfolding
{name (full := WeierstrassCurve.Universal.polyEval)}`polyEval`'s definition, which is rejected
across a module boundary — *"Invalid simp theorem
{name (full := WeierstrassCurve.Universal.polyEval)}`polyEval`: Expected a definition with an
exposed body"*. Supplying the equation lemma instead does not help either:
{name (full := WeierstrassCurve.Universal.polyEval)}`polyEval`'s image lives in
{forward_lean (ns := WeierstrassCurve.Universal)}`Poly`, whose {name}`Sub` and {name}`Mul` instances
are themselves unexposed, so a bare {name}`map_sub` cannot solve {lean}`?f` in the pattern
$`?f(?a - ?b)` and fails to fire at all. *Naming the ring hom is what fixes it* —
{forward_lean (ns := WeierstrassCurve.Universal)}`map_sub (polyEval (cusp ℤ) 1 1)` makes the match
first-order, and the same for {name}`map_mul` and {name}`map_pow`. That leaves the arithmetic
$`\operatorname{polyEval}(\operatorname{cusp}(\mathbb{Z}), 1, 1, C(X)) \cdot n^2 - (n + 1) \cdot (n - 1) = 1`,
which {tactic}`ring` closes once $`C(X)` evaluates to $`1`.

The remaining two companions,
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ψc)}`polyEval_cusp_ψc` and
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ω)}`polyEval_cusp_ω`, together with the
sixth and seventh transports {forward (full := WeierstrassCurve.Universal.evalEval_ψc)}`evalEval_ψc`
and {forward (full := WeierstrassCurve.Universal.evalEval_ω)}`evalEval_ω`, needed
{name (full := WeierstrassCurve.ψc)}`ψc`, {name (full := WeierstrassCurve.two_mul_ω)}`two_mul_ω`,
{name (full := WeierstrassCurve.map_ψc)}`map_ψc` and {name (full := WeierstrassCurve.map_ω)}`map_ω`
— the $`\omega` API this passage once recorded as not yet here.
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega` now supplies all four, on
top of {name}`reducedInvarNum_eq_reducedInvarDenom_mul`, so they are below:
{forward (full := WeierstrassCurve.Universal.evalEval_ψc)}`evalEval_ψc` and
{forward (full := WeierstrassCurve.Universal.evalEval_ω)}`evalEval_ω` close the transport family,
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ψc)}`polyEval_cusp_ψc` reads the
complement off
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.NormEDS")}`complEDS₂_two_three_two_eq_two`,
and {forward (full := WeierstrassCurve.Universal.polyEval_cusp_ω)}`polyEval_cusp_ω` divides the cusp
evaluation of {name (full := WeierstrassCurve.two_mul_ω)}`two_mul_ω` by two.

## Provenance

Adapted from the file LutzNagell/ZSMul.lean in AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0), at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]. Declarations
{forward (full := WeierstrassCurve.Universal.evalEval_ψ₂)}`Universal.evalEval_ψ₂`,
{forward (full := WeierstrassCurve.Universal.evalEval_Ψ₃)}`evalEval_Ψ₃`,
{forward (full := WeierstrassCurve.Universal.evalEval_preΨ₄)}`evalEval_preΨ₄`,
{forward (full := WeierstrassCurve.Universal.evalEval_ψ)}`evalEval_ψ`,
{forward (full := WeierstrassCurve.Universal.evalEval_φ)}`evalEval_φ` and (added with the $`\omega`
port, read at [main @ 1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746])
{forward (full := WeierstrassCurve.Universal.evalEval_ψc)}`evalEval_ψc` and
{forward (full := WeierstrassCurve.Universal.evalEval_ω)}`evalEval_ω`.
{forward (full := WeierstrassCurve.Universal.isEllipticNet_polyToField_ψ)}`isEllipticNet_polyToField_ψ`
adapts that same file's elliptic-net lemma for $`\psi_u` (line 140); the source's neighbouring
elliptic-sequence lemma for $`\psi_u` (line 139) is the $`s = 0` shift of it and is not separately
ported, since {name}`IsEllipticNet.isEllipticSequence` recovers it. That file's header lists
David Kurniadi Angdinata and Junyan Xu as its authors; following this repository's convention for
adapted material the upstream authorship is credited here rather than in the copyright header.

{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ψ)}`polyEval_cusp_ψ` and
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_φ)}`polyEval_cusp_φ` adapt that same
file's declarations of those names, at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]. Three
changes. $`\psi` and $`\varphi` need qualifying, because this file opens the namespace
WeierstrassCurve.Universal rather than {name}`WeierstrassCurve` alone. The source's
{name}`normEDS_two_three_two` hint is unnecessary here, since the general
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.NormEDS")}`normEDS_two_three_two_eq_intCast`
is {attr}`@[simp]` and reaches the same normal form first. And
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_φ)}`polyEval_cusp_φ`'s proof is
restructured for the reason given above: the source's unfold of
{name (full := WeierstrassCurve.Universal.polyEval)}`polyEval` is unavailable, so each
{name}`map_sub`, {name}`map_mul` and {name}`map_pow` rewrite names its ring hom. The source's
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ψc)}`polyEval_cusp_ψc` and
{forward (full := WeierstrassCurve.Universal.polyEval_cusp_ω)}`polyEval_cusp_ω` are adapted below
(read at [main @ 1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), with the same two
mechanical changes as their siblings — qualified names, ring-hom-named {name}`map_mul` and
{name}`map_sub` rewrites in place of
unfolding {name (full := WeierstrassCurve.Universal.polyEval)}`polyEval` — plus
{name (full := WeierstrassCurve.ψc_def)}`ψc_def` in place of unfolding
{name (full := WeierstrassCurve.ψc)}`ψc`, whose body is likewise unexposed.

The statements of the seven transports,
{forward (full := WeierstrassCurve.Universal.evalEval_ψ₂)}`evalEval_ψ₂` through
{forward (full := WeierstrassCurve.Universal.evalEval_ψc)}`evalEval_ψc`, are the source's unchanged.
Docstrings are added here, and the source's shared {lit}`variable {m n : ℤ}` is narrowed to $`n`:
of the seven transports only
{forward (full := WeierstrassCurve.Universal.evalEval_ψ)}`evalEval_ψ`,
{forward (full := WeierstrassCurve.Universal.evalEval_φ)}`evalEval_φ`,
{forward (full := WeierstrassCurve.Universal.evalEval_ω)}`evalEval_ω` and
{forward (full := WeierstrassCurve.Universal.evalEval_ψc)}`evalEval_ψc` carry an index, and all four
use $`n` alone. elliptic-net lemma for $`\psi_u` is stated upstream through an
$`\operatorname{abbrev}(\psi_u)` and its own lemma identifying $`\psi_u` with {name}`normEDS`; here
the abbreviation is dropped, the identification of $`\psi` with {name}`normEDS` is the named
{name (full := WeierstrassCurve.ψ_eq_normEDS)}`ψ_eq_normEDS`
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NormEDS`), and a {tactic}`have`
transports it through {forward_lean (ns := WeierstrassCurve.Universal)}`polyToField`, so the
statement is spelled on
{forward_lean (ns := WeierstrassCurve.Universal)}`fun n ↦ polyToField (curve.ψ n)` directly.

The nonvanishing block adapts, at the same main revision, nonvanishing lemma for $`\psi_u`
([:142][ZSMul-142], respelt
{forward (full := WeierstrassCurve.Universal.polyToField_ψ_ne_zero)}`polyToField_ψ_ne_zero` with the
abbreviation dropped as above),
{forward (full := WeierstrassCurve.Universal.polyToField_φ_ne_zero)}`polyToField_φ_ne_zero`
([:148][ZSMul-148], source name kept) and the source's lemma on the square of $`\psi_2`
([:154][ZSMul-154], here
{forward (full := WeierstrassCurve.Universal.polyToField_Ψ₂Sq)}`polyToField_Ψ₂Sq`: the constant in
its conclusion is {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq`, capitalised). The first two port
essentially unchanged, both retracting to the cusp curve at $`(1, 1)` through
{name (full := WeierstrassCurve.Universal.ringEval)}`ringEval`, where $`\psi_n` reads off as $`n`
and $`\varphi_n` as $`1`. One departure beyond the $`\psi_u` respelling, and it is confined to
{forward (full := WeierstrassCurve.Universal.polyToField_Ψ₂Sq)}`polyToField_Ψ₂Sq`: the source
expands {name (full := WeierstrassCurve.ψ₂_sq)}`ψ₂_sq` and clears the Weierstrass polynomial term by
hand with
{name (full := WeierstrassCurve.Universal.polyToField_polynomial)}`polyToField_polynomial`. That
lemma exists here too ({module}`TauCeti.AlgebraicGeometry.EllipticCurve.Universal`), but this proof
does not need it — Mathlib packages the same cancellation as the coordinate-ring identity
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_ψ₂_sq)}`Affine.CoordinateRing.mk_ψ₂_sq`,
which is what the proof pushes into the field of fractions.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[ZSMul-142]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/ZSMul.lean#L142
[ZSMul-148]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/ZSMul.lean#L148
[ZSMul-154]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/ZSMul.lean#L154
-/

public section

noncomputable section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}

namespace Universal

/-- The $`2`-division polynomial of {lean}`W` at $`(x, y)` is the universal one under
{name}`polyEval`. -/
lemma evalEval_ψ₂ : W.ψ₂.evalEval x y = polyEval W x y curve.ψ₂ := by
  simp_rw [polyEval_apply, ← map_ψ₂, map_specialize]

/-- The $`3`-division polynomial of {lean}`W` at $`(x, y)` is the universal one under
{name}`polyEval`. -/
lemma evalEval_Ψ₃ : (C W.Ψ₃).evalEval x y = polyEval W x y (C curve.Ψ₃) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_Ψ₃, map_specialize]

/-- The polynomial {name}`preΨ₄` of {lean}`W` at $`(x, y)` is the universal one under
{name}`polyEval`. -/
lemma evalEval_preΨ₄ : (C W.preΨ₄).evalEval x y = polyEval W x y (C curve.preΨ₄) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_preΨ₄, map_specialize]

variable {n : ℤ}

/-- The {lean}`n`-division polynomial $`\psi_n` of {lean}`W` at $`(x, y)` is the universal one under
{name}`polyEval`. -/
lemma evalEval_ψ : (W.ψ n).evalEval x y = polyEval W x y (curve.ψ n) := by
  simp_rw [polyEval_apply, ← map_ψ, map_specialize]

/-- The numerator $`\varphi_n` of {lean}`W` at $`(x, y)` is the universal one under
{name}`polyEval`. -/
lemma evalEval_φ : (W.φ n).evalEval x y = polyEval W x y (curve.φ n) := by
  simp_rw [polyEval_apply, ← map_φ, map_specialize]

/-- *The universal $`\psi` family is an elliptic net.* Pushing $`\psi_n` of the universal curve into
{name}`Universal.Field` gives a normalised EDS, hence an elliptic net — over the universal field,
with no hypothesis on any coefficient.

The proof recognises the family as a {name}`normEDS` outright, which is what puts the whole
{name}`normEDS` API — including
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Universal`'s
{name (full := NormEDSParam.universalNormEDS_eq_zero_iff)}`universalNormEDS_eq_zero_iff` — within
reach of the universal division polynomials. The elliptic-_sequence_ consequence is the shift
$`s = 0`, which {name}`IsEllipticNet.isEllipticSequence` reads off; consumers that need a nonzero
shift, as the addition formula for $`n \cdot (X, Y)` does, need the net. -/
lemma isEllipticNet_polyToField_ψ :
    IsEllipticNet fun n : ℤ ↦ polyToField (curve.ψ n) := by
  have h : (fun n : ℤ ↦ polyToField (curve.ψ n))
      = normEDS (polyToField curve.ψ₂) (polyToField (Polynomial.C curve.Ψ₃))
          (polyToField (Polynomial.C curve.preΨ₄)) := by
    funext n; rw [ψ_eq_normEDS, _root_.map_normEDS]
  rw [h]
  exact IsEllipticNet.normEDS _ _ _

/-- *On the cusp curve at $`(1, 1)`, the {lean}`n`-division polynomial evaluates to {lean}`n`.* -/
lemma polyEval_cusp_ψ : polyEval (cusp ℤ) 1 1 (curve.ψ n) = n := by
  rw [WeierstrassCurve.ψ, map_normEDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂,
    cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval]

/-- *On the cusp curve at $`(1, 1)`, the numerator $`\varphi_n` evaluates to $`1`.* -/
lemma polyEval_cusp_φ : polyEval (cusp ℤ) 1 1 (curve.φ n) = 1 := by
  -- Each `map_*` names its ring hom; the implementation notes say why unification cannot.
  rw [WeierstrassCurve.φ, map_sub (polyEval (cusp ℤ) 1 1), map_mul (polyEval (cusp ℤ) 1 1),
    map_mul (polyEval (cusp ℤ) 1 1), map_pow (polyEval (cusp ℤ) 1 1), polyEval_cusp_ψ,
    polyEval_cusp_ψ, polyEval_cusp_ψ]
  simp [evalEval]
  ring

/-- The $`\omega`-division polynomial of {lean}`W` at $`(x, y)` is the universal one under
{name}`polyEval`. -/
lemma evalEval_ω : (W.ω n).evalEval x y = polyEval W x y (curve.ω n) := by
  simp_rw [polyEval_apply, ← map_ω, map_specialize]

/-- The complement {name (full := WeierstrassCurve.ψc)}`ψc` $`n` of {lean}`W` at $`(x, y)` is the
universal one under {name}`polyEval`. -/
lemma evalEval_ψc : (W.ψc n).evalEval x y = polyEval W x y (curve.ψc n) := by
  simp_rw [polyEval_apply, ← map_ψc, map_specialize]

/-- *On the cusp curve at $`(1, 1)`, the complement {name (full := WeierstrassCurve.ψc)}`ψc` $`n`
evaluates to $`2`.* -/
lemma polyEval_cusp_ψc : polyEval (cusp ℤ) 1 1 (curve.ψc n) = 2 := by
  rw [ψc_def, map_complEDS₂, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂,
    cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval]

/-- *On the cusp curve at $`(1, 1)`, $`\omega n` evaluates to $`1`.* -/
lemma polyEval_cusp_ω : polyEval (cusp ℤ) 1 1 (curve.ω n) = 1 := by
  -- Evaluate `two_mul_ω` at the cusp: `ψc` gives `2`, `φ` gives `1`, the cusp's `a₁` and `a₃`
  -- vanish, so `h` collapses to `2 * (the goal's left side) = 2` and the `2` cancels.
  have h := congr(polyEval (cusp ℤ) 1 1 $(two_mul_ω curve n))
  simp only [map_mul (polyEval (cusp ℤ) 1 1), map_sub (polyEval (cusp ℤ) 1 1), polyEval_cusp_ψc,
    polyEval_cusp_φ] at h
  -- The residual `a₁`/`a₃` terms sit under `CC`, whose body is unexposed and has no cusp value
  -- lemma, so no named rewrite can kill them; evaluating the wrappers is the one route left.
  simpa [polyEval_apply, evalEval] using h

/-- *The universal $`\psi_n` is nonzero in {name}`Universal.Field` for every $`n \ne 0`.* Evaluating
at the cusp curve's point $`(1, 1)` retracts the universal coefficients onto $`\mathbb{Z}`, where
$`\psi_n` reads off as {lean}`n` itself ({name}`polyEval_cusp_ψ`) — so $`\psi_n = 0` would force
$`n = 0`. This is the nonvanishing the $`n \cdot (X, Y)` coordinate formulas divide by. -/
lemma polyToField_ψ_ne_zero (h0 : n ≠ 0) : polyToField (curve.ψ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval (equation_cusp_one_one ℤ) $h)
  rw [ringEval_mk, polyEval_cusp_ψ, map_zero] at h
  exact h0 h

/-- *The universal $`\varphi_n` is nonzero in {name}`Universal.Field`, for every {lean}`n`.* The
same cusp retraction: at $`(1, 1)` it evaluates to $`1` ({name}`polyEval_cusp_φ`). -/
lemma polyToField_φ_ne_zero : polyToField (curve.φ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval (equation_cusp_one_one ℤ) $h)
  rw [ringEval_mk, polyEval_cusp_φ, map_zero] at h
  exact one_ne_zero h

/-- *{name}`Ψ₂Sq` in the universal field is the square of $`\psi 2`*: the coordinate-ring identity
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_ψ₂_sq)}`mk_ψ₂_sq`, pushed into the field of
fractions. -/
lemma polyToField_Ψ₂Sq : polyToField (C curve.Ψ₂Sq) = polyToField (curve.ψ 2) ^ 2 := by
  rw [ψ_two, polyToField_apply, polyToField_apply, ← map_pow]
  exact (congrArg (algebraMap Universal.Ring Universal.Field)
    (Affine.CoordinateRing.mk_ψ₂_sq curve)).symm

end Universal

end WeierstrassCurve
