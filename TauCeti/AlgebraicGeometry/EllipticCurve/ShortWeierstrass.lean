/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

-- Non-public: the nonvanishing of the numerals `12`, `48` and `864` is used only in the
-- proofs below.
import TauCeti.Algebra.Ring.TwoPowMulThreePow
import scripts.DocRoles

set_option doc.verso true

/-!
# The short Weierstrass curve $`y^2 = x^3 + Ax + B`

Mathlib carries short Weierstrass form as a _predicate_, {name}`WeierstrassCurve.IsShortNF`,
asserting $`a_1 = a_2 = a_3 = 0` of a curve one already has, together with the invariants that
follow from it ({name (full := WeierstrassCurve.Δ_of_isShortNF)}`Δ_of_isShortNF`,
{name (full := WeierstrassCurve.j_of_isShortNF)}`j_of_isShortNF`, and the $`b`- and $`c`-families).
What it does not carry is the _constructor_: the curve built from a chosen pair of coefficients.
Statements phrased over an explicit $`y^2 = x^3 + Ax + B` — the classical form of the Nagell–Lutz
theorem among them — need that constructor, so it is supplied here, with the
{name (full := WeierstrassCurve.IsShortNF)}`IsShortNF` instance that connects it to everything
Mathlib already proves.

All five coefficients are stated as {attr}`@[simp]` lemmas, in the {name}`Zero` section. They are
not redundant with Mathlib's {name (full := WeierstrassCurve.a₁_of_isShortNF)}`a₁_of_isShortNF`
family: that family needs the {name (full := WeierstrassCurve.IsShortNF)}`IsShortNF` instance, which
needs {name}`CommRing`, so at {forward_lean}`Zero R` generality it is unavailable and {tactic}`simp`
cannot otherwise reduce a projection of the opaque constructor. Every other fact about
{forward (full := WeierstrassCurve.shortCurve)}`shortCurve` — the $`b`- and $`c`-invariants,
$`\Delta` and $`j` — is inherited through the instance rather than restated.

A second construction sits on top of it over a field in which $`2` and $`3` are invertible: the
short equation {forward (full := WeierstrassCurve.ofCInvariants)}`ofCInvariants` of $`c_4` and
$`c_6`, with prescribed $`c`-invariants. A pair
$`(c_4, c_6)` and a Weierstrass equation carrying it determine each other up to a change of
variables with $`u = 1`, and this is the canonical representative of the pair.

## Main definitions

* {forward}`WeierstrassCurve.shortCurve`: the curve $`y^2 = x^3 + Ax + B`, over any {name}`Zero`.
* {forward}`WeierstrassCurve.ofCInvariants`: the curve $`y^2 = x^3 - (c_4/48)x - c_6/864`, whose
  $`c`-invariants are $`c_4` and $`c_6`.

## Main results

* {forward}`WeierstrassCurve.instIsShortNFShortCurve`: it is in short normal form, which is what
  makes Mathlib's lemmas such as {name}`WeierstrassCurve.c₄_of_isShortNF` and
  {name}`WeierstrassCurve.Δ_of_isShortNF` apply to it.
* {forward}`WeierstrassCurve.map_shortCurve`: short form is preserved by a ring hom, and the
  coefficients transport. Mathlib has no instance propagating
  {name (full := WeierstrassCurve.IsShortNF)}`IsShortNF` along
  {name (full := WeierstrassCurve.map)}`map`, so this is what lets a curve over $`\mathbb{Z}` be
  base changed to $`\mathbb{Q}` and stay recognisably short.
* {forward}`WeierstrassCurve.baseChange_shortCurve`: the same for a base change, which is the
  spelling consumers actually hold. It follows definitionally from
  {forward (full := WeierstrassCurve.map_shortCurve)}`map_shortCurve`, but {tactic}`simp` does not
  automatically unfold {name (full := WeierstrassCurve.baseChange)}`baseChange`, so that lemma never
  fires on this spelling by itself.
* {forward}`WeierstrassCurve.shortCurve_equation_iff`: a point lies on it exactly when
  $`y^2 = x^3 + Ax + B`.
* {forward}`WeierstrassCurve.eval_toPoly_twoTorsionPolynomial_shortCurve`: its two-torsion
  polynomial evaluates to $`4(x^3 + Ax + B)`.
* {forward}`WeierstrassCurve.shortCurve_a₄_a₆`: a curve in short normal form is
  {forward (full := WeierstrassCurve.shortCurve)}`shortCurve` of its own $`a_4` and $`a_6`. This is
  how a statement about an arbitrary {name}`WeierstrassCurve.IsShortNF` instance on a curve $`W`
  reaches the explicit $`y^2 = x^3 + Ax + B` shape and the
  {forward (full := WeierstrassCurve.shortCurve)}`shortCurve` API.
* {forward}`WeierstrassCurve.smul_shortCurve`: the scaling $`(x, y) \mapsto (u^2x, u^3y)` carries
  {forward (full := WeierstrassCurve.shortCurve)}`shortCurve` of $`A` and $`B` to
  {forward (full := WeierstrassCurve.shortCurve)}`shortCurve` of $`u^{-4}A` and $`u^{-6}B`. Over a
  field of characteristic other than $`2` and $`3` these scalings are the only changes of
  variables between short equations
  ({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms")}`WeierstrassCurve.variableChange_a₄_of_isShortNF`),
  so this is the whole coefficient freedom of a short equation.
* {forward}`WeierstrassCurve.isElliptic_iff_of_isShortNF`: a short equation over a field in which
  $`2 \ne 0` is elliptic exactly when $`4A^3 + 27B^2 \ne 0`, the classical condition that the
  discriminant $`-16(4A^3 + 27B^2)` is nonzero.
* {forward}`WeierstrassCurve.isElliptic_shortCurve_zero`: $`y^2 = x^3 + D` is elliptic when $`D`,
  $`2` and $`3` are nonzero in the field.
* {forward}`WeierstrassCurve.isElliptic_baseChange_iff_of_isShortNF`: the same condition for an
  integral short equation over a field of characteristic zero.
* {forward}`WeierstrassCurve.ofCInvariants_c₄`, {forward}`WeierstrassCurve.ofCInvariants_c₆` and
  {forward}`WeierstrassCurve.ofCInvariants_Δ`: its invariants are $`c_4`, $`c_6` and
  $`(c_4^3 - c_6^2)/1728`.
* {forward}`WeierstrassCurve.smul_ofCInvariants`: every Weierstrass equation is the
  $`(b_2/12, a_1/2, a_3/2)`-transform, with scaling factor $`1`, of the canonical equation with its
  own $`c`-invariants. So the equations carrying a given pair of $`c`-invariants form a single orbit
  under the changes of variables with $`u = 1`.
* {forward}`WeierstrassCurve.map_ofCInvariants`,
  {forward}`WeierstrassCurve.baseChange_ofCInvariants` and
  {forward}`WeierstrassCurve.ofCInvariants_equation_iff`: the same transport and equation API that
  {forward (full := WeierstrassCurve.shortCurve)}`shortCurve` carries, phrased on the canonical
  equation.

The classical discriminant $`-16(4A^3 + 27B^2)` is _not_ restated: it is Mathlib's
{name (full := WeierstrassCurve.Δ_of_isShortNF)}`Δ_of_isShortNF`, which the instance below makes
applicable and the coefficient lemmas reduce.

This is a prerequisite of the Nagell–Lutz theorem, whose classical statement is about this curve
and its discriminant.

## Provenance

Adapted from the AINTLIB NagellLutz project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0,
[main @ 1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]),
[LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean][ShortWeierstrass]: shortCurveZ
([:30][ShortWeierstrass-30]), shortCurveQ ([:34][ShortWeierstrass-34]), shortCurveQ\_equation\_iff
([:58][ShortWeierstrass-58]) and shortCurveZ\_delta ([:63][ShortWeierstrass-63], not ported — see
above).

Three departures. The source fixes $`\mathbb{Z}` and $`\mathbb{Q}`; here the construction needs only
{forward_lean}`Zero R` ({name}`WeierstrassCurve` is a bare structure), and
{forward (full := WeierstrassCurve.map_shortCurve)}`map_shortCurve` relates the two — so the
$`\mathbb{Z} \to \mathbb{Q}` pair of the classical statement is one definition plus a base change,
not two definitions. The source's ten {attr}`@[simp]` coefficient lemmas —
[shortCurveZ\_a₁][ShortWeierstrass-37] through [shortCurveZ\_a₆][ShortWeierstrass-41] and
[shortCurveQ\_a₁][ShortWeierstrass-43] through [shortCurveQ\_a₆][ShortWeierstrass-55] — collapse
to five, one per coefficient, because the ℤ and ℚ copies become one general
statement that {forward (full := WeierstrassCurve.map_shortCurve)}`map_shortCurve` transports to any
base change. And shortCurveZ\_delta is not ported at all: it is exactly Mathlib's
{name (full := WeierstrassCurve.Δ_of_isShortNF)}`Δ_of_isShortNF`,
{lean}`∀ {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsShortNF], W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)`,
which the coefficient lemmas above already reduce at
{forward (full := WeierstrassCurve.shortCurve)}`shortCurve` of $`A` and $`B`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[ShortWeierstrass]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean
[ShortWeierstrass-30]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L30
[ShortWeierstrass-34]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L34
[ShortWeierstrass-37]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L37
[ShortWeierstrass-41]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L41
[ShortWeierstrass-43]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L43
[ShortWeierstrass-55]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L55
[ShortWeierstrass-58]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L58
[ShortWeierstrass-63]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/ShortWeierstrass.lean#L63
-/

public section

namespace WeierstrassCurve

section Zero

variable {R : Type*} [Zero R] (A B : R)

/-- The short Weierstrass curve $`y^2 = x^3 + Ax + B`. Only {lean}`Zero R` is needed to write it
down; {name}`WeierstrassCurve` is a bare structure and the three vanishing coefficients are the only
requirement. -/
def shortCurve : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := A
  a₆ := B

@[simp] lemma shortCurve_a₁ : (shortCurve A B).a₁ = 0 := (rfl)

@[simp] lemma shortCurve_a₂ : (shortCurve A B).a₂ = 0 := (rfl)

@[simp] lemma shortCurve_a₃ : (shortCurve A B).a₃ = 0 := (rfl)

@[simp] lemma shortCurve_a₄ : (shortCurve A B).a₄ = A := (rfl)

@[simp] lemma shortCurve_a₆ : (shortCurve A B).a₆ = B := (rfl)

end Zero

variable {R S : Type*} [CommRing R] [CommRing S] (A B : R)

/-- {lean}`shortCurve A B` is in short normal form. This instance is the point of the definition: it
hands the curve to Mathlib's whole family of lemmas such as {name}`c₄_of_isShortNF`, so every
invariant — the $`b`- and $`c`-families, {name}`Δ` and {name}`j` — comes for free rather than
being restated here. -/
instance instIsShortNFShortCurve : (shortCurve A B).IsShortNF := ⟨(rfl), (rfl), (rfl)⟩

/-- A ring hom carries {name}`shortCurve` to {name}`shortCurve` on the images of the coefficients.
Mathlib has no instance propagating {name}`IsShortNF` along {name}`map`, so this is what keeps a
base change — $`\mathbb{Z} \to \mathbb{Q}` in the classical Nagell–Lutz statement — recognisably in
short form. -/
@[simp] lemma map_shortCurve (f : R →+* S) : (shortCurve A B).map f = shortCurve (f A) (f B) := by
  ext <;> simp [WeierstrassCurve.map]

/-- The same statement for a base change, which is the spelling consumers actually meet.
{name}`baseChange` _is_ {name (full := WeierstrassCurve.map)}`map` at {lean}`algebraMap R S` by
definition, which is why the proof below is just {name}`map_shortCurve` at that hom.

It is nonetheless worth stating and tagging {attr}`@[simp]`: {tactic}`simp` does not automatically
unfold {name}`baseChange`, which carries no simp lemma of its own, so {name}`map_shortCurve` never
fires on a {name}`baseChange` spelling. This lemma is that missing normalisation step, not a wrapper
to name by hand. -/
@[simp] lemma baseChange_shortCurve [Algebra R S] :
    (shortCurve A B).baseChange S = shortCurve (algebraMap R S A) (algebraMap R S B) :=
  map_shortCurve A B _

/-- A point lies on $`y^2 = x^3 + Ax + B` exactly when it satisfies that equation. -/
@[simp] lemma shortCurve_equation_iff (x y : R) :
    (shortCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [Affine.equation_iff]
  simp [shortCurve]

/-- The two-torsion polynomial of $`y^2 = x^3 + Ax + B` evaluates to $`4(x^3 + Ax + B)`. -/
theorem eval_toPoly_twoTorsionPolynomial_shortCurve (x : R) :
    (shortCurve A B).twoTorsionPolynomial.toPoly.eval x = 4 * (x ^ 3 + A * x + B) := by
  rw [eval_toPoly_twoTorsionPolynomial, b₂_of_isShortNF, b₄_of_isShortNF, b₆_of_isShortNF,
    shortCurve_a₄, shortCurve_a₆]
  ring

/-- A curve in short normal form is {name}`shortCurve` of its own {name}`a₄` and {name}`a₆`. This is
how a statement about an arbitrary {lean}`[W.IsShortNF]` reaches the explicit $`y^2 = x^3 + Ax + B`
shape and the {name}`shortCurve` API. -/
@[simp] lemma shortCurve_a₄_a₆ (W : WeierstrassCurve R) [W.IsShortNF] :
    shortCurve W.a₄ W.a₆ = W := by
  ext <;> simp

/-- The scaling $`(x, y) \mapsto (u^2x, u^3y)`, the change of variables
$`\langle u, 0, 0, 0\rangle`, carries $`y^2 = x^3 + Ax + B` to $`y^2 = x^3 + u^{-4}Ax + u^{-6}B`. -/
@[simp] lemma smul_shortCurve (u : Rˣ) :
    (⟨u, 0, 0, 0⟩ : VariableChange R) • shortCurve A B =
      shortCurve (u⁻¹ ^ 4 * A) (u⁻¹ ^ 6 * B) := by
  ext <;> simp [variableChange_def]

/-- A short equation $`y^2 = x^3 + Ax + B` over a field in which $`2 \ne 0` is elliptic exactly when
$`4A^3 + 27B^2 \ne 0`: its discriminant is $`-16(4A^3 + 27B^2)`. -/
theorem isElliptic_iff_of_isShortNF {K : Type*} [Field K] [NeZero (2 : K)]
    (W : WeierstrassCurve K) [W.IsShortNF] :
    W.IsElliptic ↔ 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  -- Write `16` as `2 ^ 4`, so that `simp` reduces its nonvanishing to `2 ≠ 0`.
  rw [isElliptic_iff, Δ_of_isShortNF, isUnit_iff_ne_zero, show (-16 : K) = -2 ^ 4 by norm_num]
  simp [two_ne_zero]

/-- The equation $`y^2 = x^3 + D` is elliptic if {lean}`D`, $`2`, and $`3` are nonzero in the field.
-/
theorem isElliptic_shortCurve_zero {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {D : K} (hD : D ≠ 0) : (shortCurve 0 D).IsElliptic := by
  apply (isElliptic_iff_of_isShortNF (shortCurve 0 D)).mpr
  have h27 : (27 : K) ≠ 0 := by
    calc
      (27 : K) = (3 : K) ^ 3 := by norm_num
      _ ≠ 0 := pow_ne_zero 3 (NeZero.ne (3 : K))
  simpa only [shortCurve_a₄, shortCurve_a₆, zero_pow (by decide : (3 : ℕ) ≠ 0),
    mul_zero, zero_add] using mul_ne_zero h27 (pow_ne_zero 2 hD)

/-- An integral short equation $`y^2 = x^3 + Ax + B` is elliptic over a field of characteristic zero
exactly when $`4A^3 + 27B^2 \ne 0`. -/
theorem isElliptic_baseChange_iff_of_isShortNF {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve ℤ) [W.IsShortNF] :
    (W.baseChange K).IsElliptic ↔ 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  rw [← shortCurve_a₄_a₆ W, baseChange_shortCurve, isElliptic_iff_of_isShortNF]
  -- Cast the integral condition into `K`, so that both sides agree once the casts are pushed.
  norm_num [← Int.cast_eq_zero (α := K)]

section CInvariants

variable {K : Type*} [Field K]

/-- *The Weierstrass equation with prescribed $`c`-invariants*, $`y^2 = x^3 - (c_4/48)x - c_6/864`.
Over a field in which $`2` and $`3` are invertible its $`c`-invariants are exactly {name}`c₄` and
{name}`c₆` ({forward}`ofCInvariants_c₄` and {forward}`ofCInvariants_c₆`), and every equation with
those invariants is obtained from it by a change of variables with $`u = 1`
({forward}`smul_ofCInvariants`). It is therefore the canonical representative of a pair of
invariants: the equation one starts from when asking whether the pair is realised over a subring,
and whose transforms are the equations to test for integrality there. -/
def ofCInvariants (c₄ c₆ : K) : WeierstrassCurve K :=
  shortCurve (-c₄ / 48) (-c₆ / 864)

/-- The canonical equation of a pair of $`c`-invariants, unfolded to its {name}`shortCurve`
spelling. This is the bridge to the {name}`shortCurve` API and, through it, to the {name}`IsShortNF`
instance: no such instance is registered for {name}`ofCInvariants` itself, because it would put
Mathlib's {attr}`@[simp]` lemma {name}`c₄_of_isCharNeTwoNF` in competition with
{forward}`ofCInvariants_c₄` below, and {tactic}`simp` would expand {lean}`(ofCInvariants c₄ c₆).c₄`
back into coefficients instead of returning {name}`c₄`. Rewriting with this lemma hands the instance
over on demand. -/
lemma ofCInvariants_eq_shortCurve (c₄ c₆ : K) :
    ofCInvariants c₄ c₆ = shortCurve (-c₄ / 48) (-c₆ / 864) := (rfl)

@[simp] lemma ofCInvariants_a₁ (c₄ c₆ : K) : (ofCInvariants c₄ c₆).a₁ = 0 := (rfl)

@[simp] lemma ofCInvariants_a₂ (c₄ c₆ : K) : (ofCInvariants c₄ c₆).a₂ = 0 := (rfl)

@[simp] lemma ofCInvariants_a₃ (c₄ c₆ : K) : (ofCInvariants c₄ c₆).a₃ = 0 := (rfl)

@[simp] lemma ofCInvariants_a₄ (c₄ c₆ : K) : (ofCInvariants c₄ c₆).a₄ = -c₄ / 48 := (rfl)

@[simp] lemma ofCInvariants_a₆ (c₄ c₆ : K) : (ofCInvariants c₄ c₆).a₆ = -c₆ / 864 := (rfl)

/-- A field hom carries the canonical equation of a pair to the canonical equation of the image
pair: the denominators $`48` and $`864` transport. -/
@[simp] lemma map_ofCInvariants {L : Type*} [Field L] (f : K →+* L) (c₄ c₆ : K) :
    (ofCInvariants c₄ c₆).map f = ofCInvariants (f c₄) (f c₆) := by
  simp [ofCInvariants_eq_shortCurve, map_div₀, map_ofNat]

/-- The same statement for a base change, which is the spelling consumers actually meet;
{tactic}`simp` does not unfold {name}`baseChange`, so {name}`map_ofCInvariants` never fires on it by
itself. -/
@[simp] lemma baseChange_ofCInvariants {L : Type*} [Field L] [Algebra K L] (c₄ c₆ : K) :
    (ofCInvariants c₄ c₆).baseChange L =
      ofCInvariants (algebraMap K L c₄) (algebraMap K L c₆) :=
  map_ofCInvariants _ c₄ c₆

/-- A point lies on the canonical equation of $`(c_4, c_6)` exactly when it satisfies
$`y^2 = x^3 - (c_4/48)x - c_6/864`. -/
@[simp] lemma ofCInvariants_equation_iff (c₄ c₆ x y : K) :
    (ofCInvariants c₄ c₆).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - c₄ / 48 * x - c₆ / 864 := by
  rw [ofCInvariants_eq_shortCurve, shortCurve_equation_iff, neg_div, neg_div]
  ring_nf

variable [Invertible (2 : K)] [Invertible (3 : K)]

variable (c₄ c₆ : K)

/-- The {name}`c₄` of the canonical equation with prescribed $`c`-invariants is the prescribed one.
-/
@[simp] lemma ofCInvariants_c₄ : (ofCInvariants c₄ c₆).c₄ = c₄ := by
  have h48 : (48 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 1) (by norm_num)
  rw [ofCInvariants_eq_shortCurve, c₄_of_isShortNF, shortCurve_a₄]
  field_simp

/-- The {name}`c₆` of the canonical equation with prescribed $`c`-invariants is the prescribed one.
-/
@[simp] lemma ofCInvariants_c₆ : (ofCInvariants c₄ c₆).c₆ = c₆ := by
  have h864 : (864 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 5) (n := 3) (by norm_num)
  rw [ofCInvariants_eq_shortCurve, c₆_of_isShortNF, shortCurve_a₆]
  field_simp

/-- *Every Weierstrass equation is a translate of the canonical equation with its own
$`c`-invariants.* The change of variables exhibited here takes the scaling factor to be $`u = 1`;
sharing {name}`c₄` and {name}`c₆` does not by itself force that choice, since $`u = -1` scales
{name}`c₄` by $`u^{-4} = 1` and {name}`c₆` by $`u^{-6} = 1` as well. Once $`u = 1` is fixed,
$`(r, s, t) = (b_2/12, a_1/2, a_3/2)` is the only triple returning the coefficients {name}`a₁`,
{name}`a₂`, {name}`a₃` of {lean}`W` from the vanishing ones of {name}`ofCInvariants`.

Mathlib's {name}`WeierstrassCurve.toShortNF` makes the opposite move, carrying {lean}`W` to _a_
short equation, also with scaling factor $`1`. This lemma is that move inverted and written out,
which is what a statement phrased on the pair $`(c_4, c_6)` rather than on a curve in hand needs. -/
@[simp] lemma smul_ofCInvariants (W : WeierstrassCurve K) :
    (⟨1, W.b₂ / 12, W.a₁ / 2, W.a₃ / 2⟩ : VariableChange K) • ofCInvariants W.c₄ W.c₆ = W := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h12 : (12 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 2) (n := 1) (by norm_num)
  have h48 : (48 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 4) (n := 1) (by norm_num)
  have h864 : (864 : K) ≠ 0 :=
    TauCeti.ne_zero_of_eq_two_pow_mul_three_pow (m := 5) (n := 3) (by norm_num)
  ext <;>
    simp only [variableChange_def, ofCInvariants_eq_shortCurve, shortCurve_a₁, shortCurve_a₂,
      shortCurve_a₃, shortCurve_a₄, shortCurve_a₆, c₄, c₆, b₂, b₄, b₆, inv_one, Units.val_one,
      one_pow, one_mul] <;>
    field_simp <;>
    ring

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The discriminant attached to a pair of $`c`-invariants, $`(c_4^3 - c_6^2)/1728`. -/
@[simp] lemma ofCInvariants_Δ : (ofCInvariants c₄ c₆).Δ = (c₄ ^ 3 - c₆ ^ 2) / 1728 := by
  have h1728 : (2 : K) ^ 6 * 3 ^ 3 = 1728 := by norm_num
  by_cases h : (1728 : K) = 0
  · -- characteristic `2` or `3`: both `48` and `864` vanish, so the equation is `y² = x³`
    have h48 : (48 : K) = 0 ∧ (864 : K) = 0 := by
      rw [← h1728, mul_eq_zero, pow_eq_zero_iff (by norm_num), pow_eq_zero_iff (by norm_num)] at h
      rcases h with h2 | h3
      · exact ⟨by linear_combination 24 * h2, by linear_combination 432 * h2⟩
      · exact ⟨by linear_combination 16 * h3, by linear_combination 288 * h3⟩
    simp [ofCInvariants_eq_shortCurve, h, h48.1, h48.2, Δ, b₂, b₄, b₆, b₈]
  · have h2 : (2 : K) ≠ 0 := fun h2 ↦ h (by rw [← h1728, h2]; norm_num)
    have h3 : (3 : K) ≠ 0 := fun h3 ↦ h (by rw [← h1728, h3]; norm_num)
    let : Invertible (2 : K) := invertibleOfNonzero h2
    let : Invertible (3 : K) := invertibleOfNonzero h3
    rw [eq_div_iff h, mul_comm, c_relation, ofCInvariants_c₄, ofCInvariants_c₆]

end CInvariants

end WeierstrassCurve
