/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.RingTheory.Norm.Quadratic
-- Proof-only: `Point.cast_some`, the coordinates of a point transported along `AddEquiv.cast`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.Data.Nat.Cast.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic twist of a Weierstrass curve: definition and invariants

The quadratic twist {forward}`WeierstrassCurve.quadraticTwistOf` applied to $`E`, $`t`, $`n` of a
Weierstrass curve by parameters $`(t, n)` — to be thought of as the trace and norm of a generator
$`\theta` of a separable quadratic extension $`L/K`, with $`D := t^2 - 4n` the discriminant of its
minimal polynomial — together with the behaviour of the standard invariants under twisting,
uniformly in the characteristic: over any commutative ring $`b_2, b_4, b_6` scale by $`D, D^2, D^3`,
$`c_4, c_6` by $`D^2, D^3`, and $`\Delta` by $`D^6`, so the twist of an elliptic curve is elliptic
exactly when $`D` is a unit — over a field, when $`D \ne 0` — with the same $`j`-invariant. Twisting
by a split quadratic, twisting twice by $`(t, n)`, or changing $`(t, n)` to the trace and norm of
another generator, all move the twist by an explicit change of variables, again over any commutative
ring in which the relevant parameter is a unit.

## Main definitions

* {forward}`WeierstrassCurve.quadraticTwistOf`: the quadratic twist of a Weierstrass curve by
  $`(t, n)`, an explicit Weierstrass model over any commutative ring.
* {forward}`WeierstrassCurve.nodePolynomial_coeff_zero_quadraticTwistOf`: the constant coefficient
  of {name}`WeierstrassCurve.nodePolynomial` is the one quantity here that does *not* simply scale
  by a power of $`t^2 - 4n`; it acquires $`+ D^2 n a_1^2 c_4`. Splitting of the node polynomial is
  not determined by this coefficient alone, so this is a record of how it transforms, not a
  reduction statement.
* {forward}`WeierstrassCurve.nodePolynomial_quadraticTwistOf_neg_a₁`: twisting by the trace $`-a_1`
  and norm $`n` of a root of the node quadratic $`T^2 + a_1 T + n` makes the node polynomial split,
  with roots $`a_1^2 - 2n` and $`2n`.
* {forward}`WeierstrassCurve.Δ_quadraticTwistOf`, {forward}`WeierstrassCurve.c₄_quadraticTwistOf`,
  {forward}`WeierstrassCurve.c₆_quadraticTwistOf`: the invariants of the twist.
* {forward}`WeierstrassCurve.Ψ₂Sq_quadraticTwistOf_comp_C_mul_X` and
  {forward}`WeierstrassCurve.eval_Ψ₂Sq_quadraticTwistOf`: the $`2`-division cubic of the twist at
  $`Dx` is $`D^3` times that of $`E` at $`x`, with $`D = t^2 - 4n`.
* {forward}`WeierstrassCurve.isElliptic_quadraticTwistOf_iff` and its field specialisation
  {forward}`WeierstrassCurve.isElliptic_quadraticTwistOf`, and
  {forward}`WeierstrassCurve.j_quadraticTwistOf`: the twist of an elliptic curve is elliptic exactly
  when $`t^2 - 4n` is a unit — over a field, when it is nonzero — with equal $`j`.
* {forward}`WeierstrassCurve.exists_smul_eq_quadraticTwistOf_quadraticTwistOf`,
  {forward}`WeierstrassCurve.exists_smul_quadraticTwistOf_eq`: the double twist is isomorphic to the
  original curve, and changing the generator moves the twist by a change of variables.
* {forward}`WeierstrassCurve.exists_smul_quadraticTwistOf_zero_eq`: in characteristic other than
  $`2`, completing the square makes the trace parameter $`0`;
  {forward}`WeierstrassCurve.exists_smul_quadraticTwistOf_zero_neg_discrim_eq` does so with the norm
  parameter $`-(t^2 - 4n)` itself.
* {forward}`WeierstrassCurve.exists_smul_eq_quadraticTwistOf_zero_neg_sq`: in characteristic other
  than $`2`, the twist by $`(0, -c^2)` with $`c \ne 0` is trivial.
* {forward}`WeierstrassCurve.quadraticTwistOfVariableChange_smul_quadraticTwistOf_zero_neg_sq`: the
  explicit change of variables, with scaling $`-2c`, undoing the twist by $`(0, -c^2)`.
* {forward}`WeierstrassCurve.isElliptic_quadraticTwistOf_trace_norm`,
  {forward}`WeierstrassCurve.exists_smul_quadraticTwistOf_trace_norm_eq`: the twist by the trace and
  norm of a generator $`\theta` of a _separable_ quadratic extension $`L/K` is elliptic when $`E`
  is. Changing the generator moves the twist by a change of variables in any commutative quadratic
  $`K`-algebra, including split and non-reduced algebras.
* {forward}`WeierstrassCurve.quadraticTwist`: *the* quadratic twist of $`E` by a _separable_
  quadratic extension $`L/K`, the twist by the trace and norm of a generator chosen by
  {name}`Algebra.IsQuadraticExtension.exists_discrim_ne_zero`. Separability is required: without it
  the extension could be purely inseparable, where the trace form vanishes and the model is singular
  for every $`E`.
* {forward}`WeierstrassCurve.exists_quadraticTwist_eq`: elimination — the twist _equals_ the twist
  by the trace and norm of some generator, so everything above about
  {forward (full := WeierstrassCurve.quadraticTwistOf)}`quadraticTwistOf` transfers.
  {forward}`WeierstrassCurve.exists_smul_quadraticTwist_eq` adds that any other generator gives the
  same curve up to a change of variables.
* {forward}`WeierstrassCurve.isElliptic_quadraticTwist` (an {attr}`instance`) and
  {forward}`WeierstrassCurve.j_quadraticTwist`: the twist of an elliptic curve is elliptic, with the
  same $`j`-invariant.
* {forward}`WeierstrassCurve.quadraticTwistOfTraceNormVariableChange`: the explicit change of
  variables over $`L` carrying the twist by $`\theta` back to $`E`, with
  {forward}`WeierstrassCurve.quadraticTwistOfTraceNormVariableChange_smul_baseChange` saying that it
  does so — the twist is an $`L`-form of $`E` — and
  {forward}`WeierstrassCurve.map_quadraticTwistOfTraceNormVariableChange` giving the Galois cocycle
  it carries: conjugating it by the nontrivial $`\sigma \in \operatorname{Gal}(L/K)` changes it by
  {name}`WeierstrassCurve.negVariableChange`. The witness is a definition rather than an existential
  precisely because the cocycle identity is a statement about _this_ change of variables and not
  about an arbitrary one carrying the twist to $`E`.
  {forward}`WeierstrassCurve.exists_smul_quadraticTwist_baseChange_eq` is the corresponding
  statement for {forward (full := WeierstrassCurve.quadraticTwist)}`quadraticTwist` itself, where
  the generator is the one chosen internally.
* {forward}`WeierstrassCurve.quadraticTwistVariableChange`: the same change of variables in the
  other direction, carrying $`E` to the twist, at the generator
  {forward (full := WeierstrassCurve.quadraticTwist)}`quadraticTwist` chooses internally — the
  inverse of the previous one, with {forward}`WeierstrassCurve.quadraticTwistVariableChange_smul`
  and the cocycle {forward}`WeierstrassCurve.map_quadraticTwistVariableChange`, where the
  {name}`WeierstrassCurve.negVariableChange` factor sits on the right because inverting a product
  reverses it.
* {forward}`WeierstrassCurve.not_exists_smul_quadraticTwist_eq` and
  {forward}`WeierstrassCurve.exists_smul_eq_or_exists_smul_eq_quadraticTwist`: *the classification*,
  for $`j \notin \{0, 1728\}`. The twist is not $`K`-isomorphic to $`E`, and any curve becoming
  isomorphic to $`E` over $`L` is $`K`-isomorphic to one of the two. This is where the cocycle is
  used: forms are classified by
  $`H^1(\operatorname{Gal}(L/K), \operatorname{Aut} E^L) = \operatorname{Hom}(\mathbb{Z}/2, \{\pm 1\})`,
  of order two, and the two branches of the proof are its two classes.

The twist formulas here, in particular
{forward (full := WeierstrassCurve.nodePolynomial_quadraticTwistOf_neg_a₁)}`nodePolynomial_quadraticTwistOf_neg_a₁`,
are applied to curves with multiplicative reduction in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.SplitMultiplicative`.

## The point isomorphism

Over any field $`M` in a tower $`K \subseteq L \subseteq M`, the base change of
{forward (full := WeierstrassCurve.quadraticTwistVariableChange)}`quadraticTwistVariableChange`
carries $`E` to its twist
({forward (full := WeierstrassCurve.quadraticTwistVariableChange_smul_baseChange)}`quadraticTwistVariableChange_smul_baseChange`)
and satisfies the cocycle identity
({forward (full := WeierstrassCurve.map_quadraticTwistVariableChange_baseChange)}`map_quadraticTwistVariableChange_baseChange`).
Transporting along it gives
{forward}`WeierstrassCurve.quadraticTwistPointEquiv`, an additive isomorphism
$`E^L(M) \simeq_{+} E(M)` between the $`M`-points of the twist and of $`E`, with
{forward (full := WeierstrassCurve.quadraticTwistPointEquiv_some)}`quadraticTwistPointEquiv_some`
the coordinate equation a consumer needs. It is natural in $`M`
({forward (full := WeierstrassCurve.quadraticTwistPointEquiv_map)}`quadraticTwistPointEquiv_map`)
and *anti-equivariant* for the Galois elements that move $`L`
({forward (full := WeierstrassCurve.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed)}`quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed`):
that sign is what makes the twist a twist.
{forward (full := WeierstrassCurve.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map)}`quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map`
packages the two cases as $`\varphi(\sigma P) = \chi(\sigma|_L) \cdot \sigma(\varphi P)`, uniformly
in $`\sigma`, where $`\chi` is {name}`Algebra.IsQuadraticExtension.quadraticCharacter` — the monoid
homomorphism from $`\operatorname{Gal}(L/K)` to $`\mathbb{Z}^\times` sending the nontrivial
automorphism to $`-1`. That is the canonical form of the statement: the isomorphism is defined over
$`L` rather than over $`K`, and $`\chi` measures precisely that failure.

The twist by a generator is deliberately *not* given its own constructor here. Such a definition
would accept any field extension, and outside the finite-dimensional case Mathlib's
{name}`Algebra.trace` and {name}`Algebra.norm` are $`0` and $`1`, so every $`\theta` would yield the
same unrelated $`(0, 1)` twist. The results below instead name the trace
$`\operatorname{Tr}_{L/K}(\theta)` and the norm $`\operatorname{N}_{L/K}(\theta)` directly and carry
an instance of {name}`Algebra.IsQuadraticExtension` for $`K` and $`L`, where the construction
has its intended meaning.

Adapted from the FLT project's quadratic-twist development
([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT),
[FLT/KnownIn1980s/EllipticCurves/QuadraticTwists/QuadraticTwists.lean](https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396/FLT/KnownIn1980s/EllipticCurves/QuadraticTwists/QuadraticTwists.lean)
at revision bc2fe8ff7396, FLT PR #1088, Apache 2.0). That file's own header reads “Authors: Kevin
Buzzard, Claude”. Following this repository's convention for adapted material, the upstream
authorship is credited here rather than in the copyright header.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.§10, X.§2 and X.§5
-/

public section

namespace WeierstrassCurve

section QuadraticTwistOfRing

variable {A : Type*} [CommRing A] (E : WeierstrassCurve A)

/-- The quadratic twist of a Weierstrass curve {lean}`E` over $`K` by parameters {lean}`t`,
{lean}`n`, to be thought of as the trace and norm of a generator $`\theta` of a separable quadratic
extension $`L/K` (so that $`\theta^2 = t\theta - n`, and $`D := t^2 - 4n` is the discriminant of the
minimal polynomial of $`\theta`). The parameters are arbitrary elements of any commutative ring
{lean}`A`; the reading of $`(t, n)` as the trace and norm of a generator of a separable quadratic
extension, with $`D \ne 0` the separability criterion, is the field case. Over a general commutative
ring the condition that makes the twist behave — and the hypothesis the results below take — is that
$`D` be a _unit_.

The construction: writing the equation of {lean}`E` as $`y^2 + A(x)y = f(x)` with
$`A(x) = a_1x + a_3`, the functions $`x` and $`Y := (t - 2\theta)y - \theta\cdot A(x)` on {lean}`E`
are invariant under the Galois action twisted by the quadratic character of $`L/K`, and satisfy
$`Y^2 + t\cdot A(x)\cdot Y = D\cdot(y^2 + A(x)y) - n\cdot A(x)^2`; clearing denominators via
$`(x, Y) \mapsto (Dx, DY)` turns this relation into the Weierstrass model below of the twist:

$`y^2 + ta_1\cdot xy + Dta_3\cdot y = x^3 + (Da_2 - na_1^2)\cdot x^2 + (D^2a_4 - 2Dna_1a_3)\cdot x + (D^3a_6 - D^2na_3^2)`.

Its discriminant is $`D^6\cdot\Delta(E)` ({forward}`Δ_quadraticTwistOf`), so the twist of an
elliptic curve is elliptic exactly when $`D` is a unit ({forward}`isElliptic_quadraticTwistOf_iff`)
— over a field, when $`D \ne 0` ({forward}`isElliptic_quadraticTwistOf`) — with the same
{name}`j`-invariant ({forward}`j_quadraticTwistOf`).

Sanity checks. If $`\operatorname{char} K \ne 2` we may take $`\theta = \sqrt{d}`, so $`t = 0`,
$`n = -d`, $`D = 4d`; for $`E : y^2 = x^3 + a_2x^2 + a_4x + a_6` the model is
$`y^2 = x^3 + 4da_2x^2 + 16d^2a_4x + 64d^3a_6`, the classical twist by
$`4d \equiv d \bmod (K^\times)^2`. If $`\operatorname{char} K = 2` we may take $`\theta` with
$`\theta^2 + \theta = d` (Artin–Schreier), so $`t = 1`, $`n = -d`, $`D = 1`; for ordinary
$`E : y^2 + xy = x^3 + a_2x^2 + a_6` the model is the classical twist
$`y^2 + xy = x^3 + (a_2 + d)x^2 + a_6`, and for supersingular $`E : y^2 + a_3y = x^3 + a_4x + a_6`
it is $`y^2 + a_3y = x^3 + a_4x + (a_6 + da_3^2)`. -/
def quadraticTwistOf (t n : A) : WeierstrassCurve A where
  a₁ := t * E.a₁
  a₂ := (t ^ 2 - 4 * n) * E.a₂ - n * E.a₁ ^ 2
  a₃ := (t ^ 2 - 4 * n) * t * E.a₃
  a₄ := (t ^ 2 - 4 * n) ^ 2 * E.a₄ - 2 * (t ^ 2 - 4 * n) * n * E.a₁ * E.a₃
  a₆ := (t ^ 2 - 4 * n) ^ 3 * E.a₆ - (t ^ 2 - 4 * n) ^ 2 * n * E.a₃ ^ 2

variable (t n : A)

/-- The coefficient {name}`a₁` of the quadratic twist. -/
@[simp] theorem a₁_quadraticTwistOf : (E.quadraticTwistOf t n).a₁ = t * E.a₁ := by
  simp only [quadraticTwistOf]

/-- The coefficient {name}`a₂` of the quadratic twist. -/
@[simp] theorem a₂_quadraticTwistOf :
    (E.quadraticTwistOf t n).a₂ = (t ^ 2 - 4 * n) * E.a₂ - n * E.a₁ ^ 2 := by
  simp only [quadraticTwistOf]

/-- The coefficient {name}`a₃` of the quadratic twist. -/
@[simp] theorem a₃_quadraticTwistOf :
    (E.quadraticTwistOf t n).a₃ = (t ^ 2 - 4 * n) * t * E.a₃ := by
  simp only [quadraticTwistOf]

/-- The coefficient {name}`a₄` of the quadratic twist. -/
@[simp] theorem a₄_quadraticTwistOf :
    (E.quadraticTwistOf t n).a₄
      = (t ^ 2 - 4 * n) ^ 2 * E.a₄ - 2 * (t ^ 2 - 4 * n) * n * E.a₁ * E.a₃ := by
  simp only [quadraticTwistOf]

/-- The coefficient {name}`a₆` of the quadratic twist. -/
@[simp] theorem a₆_quadraticTwistOf :
    (E.quadraticTwistOf t n).a₆
      = (t ^ 2 - 4 * n) ^ 3 * E.a₆ - (t ^ 2 - 4 * n) ^ 2 * n * E.a₃ ^ 2 := by
  simp only [quadraticTwistOf]

/-- Twisting by $`(t, n) = (1, 0)` — the split quadratic $`x^2 - x`, with $`D = 1` — returns the
curve itself. -/
@[simp] theorem quadraticTwistOf_one_zero : E.quadraticTwistOf 1 0 = E := by
  ext <;>
    simp only [a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
      a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;>
    ring

/-- The invariant {name}`b₂` of the quadratic twist: $`b_2 \mapsto Db_2` with $`D = t^2 - 4n`. -/
@[simp] theorem b₂_quadraticTwistOf : (E.quadraticTwistOf t n).b₂ = (t ^ 2 - 4 * n) * E.b₂ := by
  simp only [quadraticTwistOf, b₂]; ring

/-- The invariant {name}`b₄` of the quadratic twist: $`b_4 \mapsto D^2b_4` with $`D = t^2 - 4n`. -/
@[simp] theorem b₄_quadraticTwistOf : (E.quadraticTwistOf t n).b₄ = (t ^ 2 - 4 * n) ^ 2 * E.b₄ := by
  simp only [quadraticTwistOf, b₄]; ring

/-- The invariant {name}`b₆` of the quadratic twist: $`b_6 \mapsto D^3b_6` with $`D = t^2 - 4n`. -/
@[simp] theorem b₆_quadraticTwistOf : (E.quadraticTwistOf t n).b₆ = (t ^ 2 - 4 * n) ^ 3 * E.b₆ := by
  simp only [quadraticTwistOf, b₆]; ring

/-- The invariant {name}`b₈` of the quadratic twist: $`b_8 \mapsto D^4b_8` with $`D = t^2 - 4n`. -/
@[simp] theorem b₈_quadraticTwistOf : (E.quadraticTwistOf t n).b₈ = (t ^ 2 - 4 * n) ^ 4 * E.b₈ := by
  simp only [quadraticTwistOf, b₈]; ring

/-- The invariant {name}`c₄` of the quadratic twist: $`c_4 \mapsto D^2c_4` with $`D = t^2 - 4n`. -/
@[simp] theorem c₄_quadraticTwistOf : (E.quadraticTwistOf t n).c₄ = (t ^ 2 - 4 * n) ^ 2 * E.c₄ := by
  simp only [c₄, b₂_quadraticTwistOf, b₄_quadraticTwistOf]
  ring

/-- The invariant {name}`c₆` of the quadratic twist: $`c_6 \mapsto D^3c_6` with $`D = t^2 - 4n`. -/
@[simp] theorem c₆_quadraticTwistOf : (E.quadraticTwistOf t n).c₆ = (t ^ 2 - 4 * n) ^ 3 * E.c₆ := by
  simp only [c₆, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf]
  ring

/-- The discriminant of the quadratic twist: $`\Delta \mapsto D^6\Delta` with $`D = t^2 - 4n`. -/
@[simp] theorem Δ_quadraticTwistOf : (E.quadraticTwistOf t n).Δ = (t ^ 2 - 4 * n) ^ 6 * E.Δ := by
  simp only [Δ, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    b₈_quadraticTwistOf]
  ring

/-- The $`2`-division cubic $`\Psi_2\mathrm{Sq} = 4X^3 + b_2X^2 + 2b_4X + b_6` of the quadratic
twist, rescaled by $`X \mapsto DX`, is $`D^3` times that of {lean}`E`, with $`D = t^2 - 4n`: this is
the scaling of $`b_2, b_4, b_6` by $`D, D^2, D^3`. -/
theorem Ψ₂Sq_quadraticTwistOf_comp_C_mul_X :
    (E.quadraticTwistOf t n).Ψ₂Sq.comp (Polynomial.C (t ^ 2 - 4 * n) * Polynomial.X) =
      Polynomial.C ((t ^ 2 - 4 * n) ^ 3) * E.Ψ₂Sq := by
  simp only [Ψ₂Sq, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.pow_comp, map_mul, map_pow]
  ring

/-- The $`2`-division cubic of the quadratic twist at $`Dz` is $`D^3` times {name}`Ψ₂Sq` evaluated
at $`z`, with $`D = t^2 - 4n`. -/
theorem eval_Ψ₂Sq_quadraticTwistOf (z : A) :
    (E.quadraticTwistOf t n).Ψ₂Sq.eval ((t ^ 2 - 4 * n) * z) =
      (t ^ 2 - 4 * n) ^ 3 * E.Ψ₂Sq.eval z := by
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    using congrArg (Polynomial.eval z) (E.Ψ₂Sq_quadraticTwistOf_comp_C_mul_X t n)

/-- *The constant coefficient of the node polynomial, under twisting.* Unlike {name}`b₂`,
{name}`b₄`, {name}`b₆`, {name}`c₄`, {name}`c₆` and {name}`Δ`, which all simply scale by a power of
$`D = t^2 - 4n`, this coefficient picks up an extra $`+ D^2 n a_1^2 c_4`. That term vanishes when
any of {name}`a₁`, {lean}`n`, {name}`c₄` or $`D` does — and, over a general commutative ring, it can
vanish from zero divisors without any factor being zero.

Whether the node polynomial splits over the residue field is what distinguishes split from
non-split multiplicative reduction, so a twist can change that behaviour — but splitting is not
determined by this coefficient alone, and this lemma establishes no reduction statement by itself.
It records the coefficient's transformation, which such an argument would use (for instance in the
characteristic-two Artin–Schreier calculation), and nothing more. -/
@[simp]
theorem nodePolynomial_coeff_zero_quadraticTwistOf :
    (E.quadraticTwistOf t n).nodePolynomial.coeff 0
      = (t ^ 2 - 4 * n) ^ 3 * E.nodePolynomial.coeff 0
        + (t ^ 2 - 4 * n) ^ 2 * n * E.a₁ ^ 2 * E.c₄ := by
  simp only [nodePolynomial_coeff_zero, b₆_quadraticTwistOf, b₂_quadraticTwistOf,
    b₄_quadraticTwistOf, c₄_quadraticTwistOf, a₂_quadraticTwistOf]
  ring

/-- *Twisting by the node quadratic splits the node polynomial.* Let {lean}`n` be such that $`c_4 n`
is the constant coefficient of the node polynomial, so that the node polynomial is
$`c_4 \cdot (T^2 + a_1 T + n)` ({name}`nodePolynomial_eq_C_mul`). Twisting by the trace $`-a_1` and
norm {lean}`n` of a root of $`T^2 + a_1 T + n` gives a curve whose node polynomial is
$`D^2 c_4 \cdot (T - (a_1^2 - 2n)) \cdot (T - 2n)`, with $`D = a_1^2 - 4n`: its roots lie in the
base ring. This holds over any commutative ring, with no hypothesis on {name}`c₄` or $`D`. -/
theorem nodePolynomial_quadraticTwistOf_neg_a₁ (hn : E.c₄ * n = E.nodePolynomial.coeff 0) :
    (E.quadraticTwistOf (-E.a₁) n).nodePolynomial =
      .C ((E.a₁ ^ 2 - 4 * n) ^ 2 * E.c₄) * (.X - .C (E.a₁ ^ 2 - 2 * n)) * (.X - .C (2 * n)) := by
  rw [nodePolynomial_coeff_zero] at hn
  rw [nodePolynomial_def, a₁_quadraticTwistOf, a₂_quadraticTwistOf, b₂_quadraticTwistOf,
    b₄_quadraticTwistOf, b₆_quadraticTwistOf, c₄_quadraticTwistOf]
  have hC := congrArg Polynomial.C hn
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat] at hC ⊢
  linear_combination (-(Polynomial.C E.a₁ ^ 2 - 4 * Polynomial.C n) ^ 3) * hC

/-- The quadratic twist commutes with a ring homomorphism {lean}`f` (in particular with base
change): {lean}`(E.quadraticTwistOf t n).map f = (E.map f).quadraticTwistOf (f t) (f n)`. -/
@[simp] theorem map_quadraticTwistOf {B : Type*} [CommRing B] (f : A →+* B) :
    (E.quadraticTwistOf t n).map f = (E.map f).quadraticTwistOf (f t) (f n) := by
  ext <;>
    simp only [quadraticTwistOf, map_a₁, map_a₂,
      map_a₃, map_a₄, map_a₆, map_mul, map_sub,
      map_pow, map_ofNat]

/-- Quadratic twisting commutes with extension of scalars: the twist of the base change is the
base change of the twist, by the images of the parameters. -/
@[simp] theorem baseChange_quadraticTwistOf {B : Type*} [CommRing B] [Algebra A B] :
    (E.quadraticTwistOf t n).baseChange B
      = (E.baseChange B).quadraticTwistOf (algebraMap A B t) (algebraMap A B n) := by
  simp only [WeierstrassCurve.baseChange, map_quadraticTwistOf]

/-- The quadratic twist of an elliptic curve is elliptic exactly when the discriminant
$`D = t^2 - 4n` of the twisting parameters is a unit. Over a general commutative ring $`D \ne 0` is
not the right criterion (take $`A = \mathbb{Z}`, $`D = 2`); over a field the two coincide, which is
{forward}`isElliptic_quadraticTwistOf`. -/
theorem isElliptic_quadraticTwistOf_iff :
    (E.quadraticTwistOf t n).IsElliptic ↔ IsUnit (t ^ 2 - 4 * n) ∧ E.IsElliptic := by
  rw [isElliptic_iff, isElliptic_iff, Δ_quadraticTwistOf]
  refine ⟨fun h ↦ ⟨(isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_left h),
    isUnit_of_mul_isUnit_right h⟩, fun ⟨hD, hΔ⟩ ↦ (hD.pow 6).mul hΔ⟩

/-- The {name}`j`-invariant is a twist invariant: $`j(E_{t,n}) = j(E)`. -/
theorem j_quadraticTwistOf [E.IsElliptic] (h : (E.quadraticTwistOf t n).IsElliptic) :
    (E.quadraticTwistOf t n).j = E.j := by
  have hΔ : E.Δ * ((E.Δ'⁻¹ : Aˣ) : A) = 1 := by
    rw [← coe_Δ']
    exact E.Δ'.mul_inv
  rw [j, j, Units.inv_mul_eq_iff_eq_mul, c₄_quadraticTwistOf, coe_Δ', Δ_quadraticTwistOf]
  linear_combination (-((t ^ 2 - 4 * n) ^ 6 * E.c₄ ^ 3)) * hΔ

/-- Twisting twice by the same parameters is twisting once by their composite: the quadratic
$`x^2 - t^2x + (2t^2n - 4n^2)` is _split_, with roots $`t^2 - 2n` and $`2n` — it represents the
trivial twist, which is why the double twist is isomorphic to {lean}`E` whenever $`t^2 - 4n` is a
unit. No hypothesis. -/
theorem quadraticTwistOf_quadraticTwistOf :
    (E.quadraticTwistOf t n).quadraticTwistOf t n
      = E.quadraticTwistOf (t ^ 2) (2 * t ^ 2 * n - 4 * n ^ 2) := by
  ext <;> simp only [quadraticTwistOf] <;> ring

/-- The change of variables carrying the twist by the trace and norm of $`a\theta + b` back to the
twist by those of $`\theta`. It is the single witness behind every isomorphism in this file:
{forward}`exists_smul_quadraticTwistOf_eq` supplies its inverse, and
{forward}`quadraticTwistOfTraceNormVariableChange` is its base change at $`(t, n) = (1, 0)`.

Stated over any commutative ring, since the identity it satisfies is polynomial; only
invertibility of $`a` is needed.

Its four projections are {forward}`quadraticTwistOfVariableChange_u`,
{forward}`quadraticTwistOfVariableChange_r`, {forward}`quadraticTwistOfVariableChange_s` and
{forward}`quadraticTwistOfVariableChange_t`, as {name}`negVariableChange` has
{name}`negVariableChange_u`, {name}`negVariableChange_r`, {name}`negVariableChange_s` and
{name}`negVariableChange_t`: the body does not unfold outside this module, and the action
identity below does not pin the value down on its own, since composing with an automorphism of the
twisted curve gives another change of variables satisfying it. -/
def quadraticTwistOfVariableChange (u : Aˣ) (b : A) : VariableChange A :=
  ⟨u, 0, -(b * E.a₁), -((u : A) ^ 2 * b * (t ^ 2 - 4 * n) * E.a₃)⟩

@[simp] lemma quadraticTwistOfVariableChange_u (u : Aˣ) (b : A) :
    (E.quadraticTwistOfVariableChange t n u b).u = u := by
  simp only [quadraticTwistOfVariableChange]

@[simp] lemma quadraticTwistOfVariableChange_r (u : Aˣ) (b : A) :
    (E.quadraticTwistOfVariableChange t n u b).r = 0 := by
  simp only [quadraticTwistOfVariableChange]

@[simp] lemma quadraticTwistOfVariableChange_s (u : Aˣ) (b : A) :
    (E.quadraticTwistOfVariableChange t n u b).s = -(b * E.a₁) := by
  simp only [quadraticTwistOfVariableChange]

@[simp] lemma quadraticTwistOfVariableChange_t (u : Aˣ) (b : A) :
    (E.quadraticTwistOfVariableChange t n u b).t
      = -((u : A) ^ 2 * b * (t ^ 2 - 4 * n) * E.a₃) := by
  simp only [quadraticTwistOfVariableChange]

/-- *The defining identity of {name}`quadraticTwistOfVariableChange`:* it carries the twist by the
transformed parameters $`(ut + 2b, b^2 + ubt + u^2n)` — those of the generator $`u\theta + b` — back
to the twist by $`(t, n)` themselves. Every isomorphism in this file is an instance of this one. -/
@[simp]
theorem quadraticTwistOfVariableChange_smul (u : Aˣ) (b : A) :
    E.quadraticTwistOfVariableChange t n u b •
        E.quadraticTwistOf ((u : A) * t + 2 * b)
          (b ^ 2 + (u : A) * b * t + (u : A) ^ 2 * n)
      = E.quadraticTwistOf t n := by
  have hi : (↑u⁻¹ : A) * (u : A) = 1 := u.inv_mul
  rw [variableChange_def]
  ext <;> simp only [quadraticTwistOfVariableChange, quadraticTwistOf] <;> grobner

/-- Changing the parameters $`(t, n)` — the trace and norm of a generator $`\theta` of a quadratic
extension — into the trace and norm $`(at + 2b, b^2 + abt + a^2n)` of another generator
$`a\theta + b` changes the quadratic twist by an explicit change of variables. Over a field the
hypothesis is $`a \ne 0` ({name}`isUnit_iff_ne_zero`). -/
theorem exists_smul_quadraticTwistOf_eq {a : A} (b : A) (ha : IsUnit a) :
    ∃ C : VariableChange A, C • E.quadraticTwistOf t n
      = E.quadraticTwistOf (a * t + 2 * b) (b ^ 2 + a * b * t + a ^ 2 * n) :=
  let ⟨v, hv⟩ := ha
  ⟨(E.quadraticTwistOfVariableChange t n v b)⁻¹, by
    rw [inv_smul_eq_iff, ← hv]
    exact (E.quadraticTwistOfVariableChange_smul t n v b).symm⟩

/-- *Twisting by the discriminant.* When $`2` is a unit, the twist by parameters $`(t, n)` is the
twist by $`(0, -D)` with $`D = t^2 - 4n`: these are the trace and norm of the generator
$`2\theta - t`, a square root of $`D`. -/
theorem exists_smul_quadraticTwistOf_zero_neg_discrim_eq (h2 : IsUnit (2 : A)) :
    ∃ C : VariableChange A,
      C • E.quadraticTwistOf 0 (-(t ^ 2 - 4 * n)) = E.quadraticTwistOf t n := by
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwistOf_eq t n (-t) h2
  refine ⟨C⁻¹, ?_⟩
  rw [inv_smul_eq_iff, hC]
  congr 1 <;> ring

/-- Twisting by a *split* quadratic $`(x - r)(x - s)` is trivial up to isomorphism: the twist
by its trace and norm $`(r + s, rs)` is a change of variables away from {lean}`E`, provided the
difference of the roots is a unit (that difference squared is the discriminant). -/
theorem exists_smul_eq_quadraticTwistOf_add_mul (r s : A) (h : IsUnit (s - r)) :
    ∃ C : VariableChange A, C • E = E.quadraticTwistOf (r + s) (r * s) := by
  -- twisting by `(1, 0)` is the identity, and the generator change `a = s - r`, `b = r` sends
  -- its parameters to `(r + s, rs)`; the two agree after polynomial normalisation.
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwistOf_eq 1 0 (a := s - r) r h
  rw [quadraticTwistOf_one_zero] at hC
  exact ⟨C, by convert hC using 2 <;> ring⟩

/-- Twisting by the *split* quadratic $`x^2 - c^2` with roots $`\pm c` is undone explicitly:
{name}`quadraticTwistOfVariableChange` with scaling $`u = -2c`, the difference of the roots, carries
the twist by the trace $`0` and norm $`-c^2` back to {lean}`E`. -/
theorem quadraticTwistOfVariableChange_smul_quadraticTwistOf_zero_neg_sq {u : Aˣ} {c : A}
    (hu : (u : A) = -2 * c) :
    E.quadraticTwistOfVariableChange 1 0 u c • E.quadraticTwistOf 0 (-c ^ 2) = E := by
  have h := E.quadraticTwistOfVariableChange_smul 1 0 u c
  rw [quadraticTwistOf_one_zero, hu] at h
  convert h using 3 <;> ring

/-- Twisting twice by the same parameters $`(t, n)` gives an isomorphic curve, provided the
discriminant $`D = t^2 - 4n` is a unit. -/
theorem exists_smul_eq_quadraticTwistOf_quadraticTwistOf (hD : IsUnit (t ^ 2 - 4 * n)) :
    ∃ C : VariableChange A, C • E = (E.quadraticTwistOf t n).quadraticTwistOf t n := by
  -- the split case at roots `t² - 2n` and `2n`: their difference is `-(t² - 4n)`, and their
  -- sum and product are the composite parameters of `quadraticTwistOf_quadraticTwistOf`.
  have hrs : IsUnit (2 * n - (t ^ 2 - 2 * n)) := by convert hD.neg using 1; ring
  obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_add_mul (t ^ 2 - 2 * n) (2 * n) hrs
  rw [quadraticTwistOf_quadraticTwistOf]
  exact ⟨C, by convert hC using 2 <;> ring⟩

/-- *Quadratic twisting commutes with changes of variables.* If $`C = (u, r, s, w)`, then the change
of variables $`(u, Dr, ts, Dtw)`, with $`D = t^2 - 4n`, carries the twist of {lean}`E` by $`(t, n)`
to the twist of $`C \cdot E` by the same parameters. So isomorphic curves have isomorphic twists. No
hypothesis on {lean}`t` or {lean}`n` is needed. -/
theorem exists_smul_quadraticTwistOf_eq_quadraticTwistOf_smul (C : VariableChange A) :
    ∃ C' : VariableChange A, C' • E.quadraticTwistOf t n = (C • E).quadraticTwistOf t n := by
  refine ⟨⟨C.u, (t ^ 2 - 4 * n) * C.r, t * C.s, (t ^ 2 - 4 * n) * t * C.t⟩, ?_⟩
  rw [variableChange_def, variableChange_def]
  ext <;> simp only [quadraticTwistOf] <;> ring

end QuadraticTwistOfRing

section Field

variable {K : Type*} [Field K] (E : WeierstrassCurve K) (t n : K)

/-- Over a field, the quadratic twist of an elliptic curve is elliptic when the discriminant
$`D = t^2 - 4n` of the twisting parameters is nonzero. The ring-level equivalence is
{name}`isElliptic_quadraticTwistOf_iff`. -/
theorem isElliptic_quadraticTwistOf [E.IsElliptic] (hD : t ^ 2 - 4 * n ≠ 0) :
    (E.quadraticTwistOf t n).IsElliptic :=
  (E.isElliptic_quadraticTwistOf_iff t n).mpr ⟨isUnit_iff_ne_zero.mpr hD, ‹E.IsElliptic›⟩

/-- *Completing the square.* In characteristic other than $`2`, the twist by parameters $`(t, n)`
is the twist by $`(0, -D / 4)`, the trace and norm of a square root of $`D / 4`, where
$`D = t^2 - 4n`. -/
theorem exists_smul_quadraticTwistOf_zero_eq (h2 : (2 : K) ≠ 0) :
    ∃ C : VariableChange K,
      C • E.quadraticTwistOf 0 (-((t ^ 2 - 4 * n) / 4)) = E.quadraticTwistOf t n := by
  have h4 := mt TauCeti.four_eq_zero_iff_two_eq_zero.1 h2
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwistOf_eq t n (a := 1) (-(t / 2)) isUnit_one
  refine ⟨C⁻¹, ?_⟩
  rw [inv_smul_eq_iff, hC]
  congr 1 <;> field_simp <;> ring

/-- *Twisting by a split quadratic with trace $`0`.* In characteristic other than $`2`, the twist
by $`(0, -c^2)`, the trace and norm of a root of $`(x + c)(x - c)`, is isomorphic to {lean}`E` when
$`c \ne 0`. -/
theorem exists_smul_eq_quadraticTwistOf_zero_neg_sq (h2 : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) :
    ∃ C : VariableChange K, C • E = E.quadraticTwistOf 0 (-c ^ 2) := by
  obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_add_mul (-c) c
    (isUnit_iff_ne_zero.mpr (by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hc))
  exact ⟨C, by rw [hC, neg_add_cancel, neg_mul, ← sq]⟩

/-- *Rational tangent slopes on a curve and on its twist give a root of the twisting quadratic.* Let
{lean}`ρ` be a root of the node polynomial of {lean}`E` and {lean}`l` a root of the node polynomial
of its twist by $`(t, n)`. If {name}`c₄`, {name}`c₆` and $`D = t^2 - 4n` are nonzero, then
$`(t\rho - l) / (2\rho + a_1)` is a root of $`X^2 - tX + n`. Over $`K(\theta)` with
$`\theta^2 - t\theta + n = 0`, the slopes of the twist are the values
$`(t - 2\theta)\lambda - \theta a_1` at the slopes $`\lambda` of {lean}`E`, and this formula solves
that relation for $`\theta`. -/
theorem sq_sub_mul_add_eq_zero_of_isRoot_nodePolynomial (hc₄ : E.c₄ ≠ 0) (hc₆ : E.c₆ ≠ 0)
    (hD : t ^ 2 - 4 * n ≠ 0) {ρ l : K} (hρ : E.nodePolynomial.IsRoot ρ)
    (hl : (E.quadraticTwistOf t n).nodePolynomial.IsRoot l) :
    ((t * ρ - l) / (2 * ρ + E.a₁)) ^ 2 - t * ((t * ρ - l) / (2 * ρ + E.a₁)) + n = 0 := by
  have hρ' := hρ.eq_zero
  have hl' := hl.eq_zero
  simp only [nodePolynomial_def, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, a₁_quadraticTwistOf,
    a₂_quadraticTwistOf, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    c₄_quadraticTwistOf] at hρ' hl'
  -- `c₄ (2ρ + a₁)² = 4 P(ρ) - c₆`, where `P` is the node polynomial of `E`
  have hδ : 2 * ρ + E.a₁ ≠ 0 := by
    intro h0
    have hsq : E.c₄ * (2 * ρ + E.a₁) ^ 2 = -E.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆] at hρ' ⊢
      linear_combination 4 * hρ'
    rw [h0, zero_pow two_ne_zero, mul_zero, zero_eq_neg] at hsq
    exact hc₆ hsq
  -- the numerator of the claimed identity, cleared of the denominator `(2ρ + a₁)²`
  have key : (t * ρ - l) ^ 2 - t * (2 * ρ + E.a₁) * (t * ρ - l) + n * (2 * ρ + E.a₁) ^ 2 = 0 := by
    refine mul_right_injective₀ (mul_ne_zero hc₄ (pow_ne_zero 2 hD)) ?_
    simp only [mul_zero]
    linear_combination hl' - (t ^ 2 - 4 * n) ^ 3 * hρ'
  have hx := div_mul_cancel₀ (t * ρ - l) hδ
  generalize (t * ρ - l) / (2 * ρ + E.a₁) = x at hx ⊢
  refine mul_right_injective₀ (pow_ne_zero 2 hδ) ?_
  simp only [mul_zero]
  linear_combination (x * (2 * ρ + E.a₁) + (t * ρ - l) - t * (2 * ρ + E.a₁)) * hx + key

variable {L : Type*} [CommRing L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- The quadratic twist by a generator {lean}`θ` of a commutative quadratic {lean}`K`-algebra
{lean}`L` depends on the choice of {lean}`θ` only up to isomorphism over {lean}`K`: all generators
give isomorphic twists. This includes split and non-reduced quadratic algebras; neither a field
structure on {lean}`L` nor separability is needed. For a separable quadratic field extension, it
makes the twist by the extension itself well posed. -/
theorem exists_smul_quadraticTwistOf_trace_norm_eq {θ θ' : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθ' : θ' ∉ Set.range (algebraMap K L)) :
    ∃ C : VariableChange K,
      C • E.quadraticTwistOf (Algebra.trace K L θ) (Algebra.norm K θ)
        = E.quadraticTwistOf (Algebra.trace K L θ') (Algebra.norm K θ') := by
  obtain ⟨a, b, ha, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_ne_zero_eq_algebraMap_add_algebraMap_mul K L hθ hθ'
  simp only [Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul K L a b θ,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul K L a b θ]
  exact E.exists_smul_quadraticTwistOf_eq _ _ b (isUnit_iff_ne_zero.mpr ha)

end Field

section QuadraticTwistBy

open Algebra.IsQuadraticExtension

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] (E : WeierstrassCurve K)
variable [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]

/-- The twist of an elliptic curve by a generator of a separable quadratic extension is
elliptic: the discriminant $`t^2 - 4n` of the generator's minimal polynomial is nonzero. -/
theorem isElliptic_quadraticTwistOf_trace_norm [E.IsElliptic] {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) :
    (E.quadraticTwistOf (Algebra.trace K L θ) (Algebra.norm K θ)).IsElliptic :=
  E.isElliptic_quadraticTwistOf _ _ (discrim_ne_zero K L hθ)

variable (K L) in
/-- The generator {forward}`quadraticTwist` picks does generate: nonzero discriminant characterises
the generators ({name}`discrim_eq_zero_iff_mem_range_algebraMap`), and the chosen element has
nonzero discriminant. -/
private theorem choose_exists_discrim_notMem_range_algebraMap :
    (exists_discrim_ne_zero K L).choose ∉ Set.range (algebraMap K L) :=
  fun h => (exists_discrim_ne_zero K L).choose_spec
    ((discrim_eq_zero_iff_mem_range_algebraMap K L).mpr h)

/-- *The quadratic twist of {lean}`E` by the separable quadratic extension $`L/K`*: the twist by the
trace and norm of a generator of $`L/K`. The choice of generator is harmless —
{forward}`exists_quadraticTwist_eq` names one, and {forward}`exists_smul_quadraticTwist_eq` says
every other gives the same curve up to a change of variables over {lean}`K`.

Separability is not decoration. On a purely inseparable quadratic extension the trace form vanishes,
so $`t = 0` and — in characteristic $`2`, the only characteristic where such an extension exists —
the discriminant $`D = t^2 - 4n` is $`0`, and the model is singular for every {lean}`E` and barely
depends on {lean}`E`. This is a different failure from the one the module docstring gives for
refusing a twist-by-a-generator constructor, which is $`(t, n) = (0, 1)` and so $`D = -4`: there the
parameters cease to reflect the extension but the twist stays generically nonsingular. The two
coincide only in characteristic $`2`. Choosing the generator by
{name}`Algebra.IsQuadraticExtension.exists_discrim_ne_zero` rules this case out, so the *twist
parameters* never degenerate. That is all it can rule out: {lean}`E` is arbitrary here, so a
singular {lean}`E` still gives a singular twist. Nonsingularity of the result needs {lean}`E`
elliptic too, which is {forward}`isElliptic_quadraticTwist`. -/
noncomputable def quadraticTwist (E : WeierstrassCurve K) (L : Type*) [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] : WeierstrassCurve K :=
  E.quadraticTwistOf (Algebra.trace K L (exists_discrim_ne_zero K L).choose)
    (Algebra.norm K (exists_discrim_ne_zero K L).choose)

variable (L) in
/-- *Elimination for {name}`quadraticTwist`.* The twist _is_ the twist by the trace and norm of some
generator of $`L/K` — an equation, not merely an isomorphism, so everything proved about
{name}`quadraticTwistOf` (the coefficients, {name}`Δ`, {name}`c₄`, {name}`c₆`) transfers to
{name}`quadraticTwist`. Use it to discharge a {name}`quadraticTwist` goal. {lean}`L` is explicit
because it occurs only inside the existential. -/
theorem exists_quadraticTwist_eq :
    ∃ θ : L, θ ∉ Set.range (algebraMap K L) ∧
      E.quadraticTwist L = E.quadraticTwistOf (Algebra.trace K L θ) (Algebra.norm K θ) :=
  ⟨_, choose_exists_discrim_notMem_range_algebraMap K L, by simp only [quadraticTwist]⟩

/-- The twist of an elliptic curve by a separable quadratic extension is elliptic. Registered as an
instance so that downstream statements needing {lean}`[(E.quadraticTwist L).IsElliptic]` discharge
it by typeclass inference. -/
instance isElliptic_quadraticTwist [E.IsElliptic] : (E.quadraticTwist L).IsElliptic := by
  obtain ⟨θ, hθ, h⟩ := E.exists_quadraticTwist_eq L
  rw [h]
  exact E.isElliptic_quadraticTwistOf_trace_norm hθ

variable (L) in
/-- Twisting does not change the {name}`j`-invariant. -/
@[simp]
theorem j_quadraticTwist [E.IsElliptic] : (E.quadraticTwist L).j = E.j := by
  obtain ⟨θ, hθ, h⟩ := E.exists_quadraticTwist_eq L
  -- `j` takes the `IsElliptic` instance of its argument, so `rw [h]` is a dependent rewrite and
  -- fails; `simp_rw` transfers the instance, as Mathlib's `WeierstrassCurve.j` docstring
  -- prescribes.
  simp_rw [h]
  exact E.j_quadraticTwistOf _ _ (E.isElliptic_quadraticTwistOf_trace_norm hθ)

/-- *A quadratic twist has no rational tangent slope when {lean}`E` has one.* If the node polynomial
of {lean}`E` has a root in {lean}`K` and {name}`c₄`, {name}`c₆` are nonzero, then the node
polynomial of the twist of {lean}`E` by the separable quadratic extension $`L/K` has no root in
{lean}`K`. -/
theorem not_isRoot_nodePolynomial_quadraticTwist (hc₄ : E.c₄ ≠ 0) (hc₆ : E.c₆ ≠ 0) {ρ : K}
    (hρ : E.nodePolynomial.IsRoot ρ) (l : K) :
    ¬ (E.quadraticTwist L).nodePolynomial.IsRoot l := by
  obtain ⟨θ, hθ, h⟩ := E.exists_quadraticTwist_eq L
  rw [h]
  intro hl
  have hx := E.sq_sub_mul_add_eq_zero_of_isRoot_nodePolynomial _ _ hc₄ hc₆
    (discrim_ne_zero K L hθ) hρ hl
  generalize (_ - l) / (2 * ρ + E.a₁) = x at hx
  -- `θ` and the image of `x` are both roots of `X² - tX + n`, and `θ ∉ K`
  have hθ₂ := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero K θ
  have hx' := congrArg (algebraMap K L) hx
  rw [Algebra.smul_def] at hθ₂
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hx'
  have hprod : (θ - algebraMap K L x) *
      (θ - algebraMap K L (Algebra.trace K L θ - x)) = 0 := by
    rw [map_sub]
    linear_combination hθ₂ - hx'
  rcases mul_eq_zero.mp hprod with h0 | h0
  · exact hθ ⟨x, (sub_eq_zero.mp h0).symm⟩
  · exact hθ ⟨_, (sub_eq_zero.mp h0).symm⟩

/-- The twist by the extension agrees, up to a change of variables over {lean}`K`, with the twist by
_any_ generator {lean}`θ`: the arbitrary choice in {name}`quadraticTwist` is harmless. -/
theorem exists_smul_quadraticTwist_eq {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    ∃ C : VariableChange K, C • E.quadraticTwist L
      = E.quadraticTwistOf (Algebra.trace K L θ) (Algebra.norm K θ) := by
  obtain ⟨θ', hθ', h⟩ := E.exists_quadraticTwist_eq L
  rw [h]
  exact E.exists_smul_quadraticTwistOf_trace_norm_eq hθ' hθ

section TraceNormVariableChange

/-! The explicit change of variables below and its API need only a nontrivial automorphism
$`\sigma`, not separability: $`\sigma` alone makes the quadratic extension Galois. -/

omit [Algebra.IsSeparable K L]

/-- The change of variables over {lean}`L` that carries the twist by {lean}`θ` back to {lean}`E`. It
rescales by {lean}`σ θ - θ`, a square root of the discriminant of {lean}`θ`'s minimal polynomial,
and shears and translates by the amounts that clear the twisted model's {name}`a₁` and {name}`a₃`
terms.

This is the witness of {forward}`quadraticTwistOfTraceNormVariableChange_smul_baseChange`; it is a
definition rather than an existential because {forward}`map_quadraticTwistOfTraceNormVariableChange`
is a statement about _this_ change of variables, and does not hold of an arbitrary one carrying the
twist to {lean}`E` — two such differ by an automorphism of {lean}`E`, which the cocycle identity
does not tolerate. -/
def quadraticTwistOfTraceNormVariableChange {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) : VariableChange L :=
  (E.baseChange L).quadraticTwistOfVariableChange 1 0
    (Units.mk0 (σ θ - θ) (Algebra.IsQuadraticExtension.apply_sub_self_ne_zero K L hσ hθ)) θ

@[simp] lemma quadraticTwistOfTraceNormVariableChange_u {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (E.quadraticTwistOfTraceNormVariableChange hθ hσ).u
      = Units.mk0 (σ θ - θ) (Algebra.IsQuadraticExtension.apply_sub_self_ne_zero K L hσ hθ) := by
  simp only [quadraticTwistOfTraceNormVariableChange, quadraticTwistOfVariableChange]

@[simp] lemma quadraticTwistOfTraceNormVariableChange_r {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (E.quadraticTwistOfTraceNormVariableChange hθ hσ).r = 0 := by
  simp only [quadraticTwistOfTraceNormVariableChange, quadraticTwistOfVariableChange]

@[simp] lemma quadraticTwistOfTraceNormVariableChange_s {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (E.quadraticTwistOfTraceNormVariableChange hθ hσ).s = -(θ * (E.baseChange L).a₁) := by
  simp only [quadraticTwistOfTraceNormVariableChange, quadraticTwistOfVariableChange]

@[simp] lemma quadraticTwistOfTraceNormVariableChange_t {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (E.quadraticTwistOfTraceNormVariableChange hθ hσ).t
      = -((σ θ - θ) ^ 2 * θ * (E.baseChange L).a₃) := by
  simp only [quadraticTwistOfTraceNormVariableChange, quadraticTwistOfVariableChange,
    Units.val_mk0]
  ring

/-- *The twist becomes isomorphic to {lean}`E` over {lean}`L`*, by the explicit change of variables
{name}`quadraticTwistOfTraceNormVariableChange`. Over a field, isomorphisms of Weierstrass curves
are exactly the admissible changes of variables, acting via $`\bullet` ({name}`HSMul.hSMul`). -/
-- not `@[simp]`: `baseChange_quadraticTwistOf` is itself a simp lemma and rewrites this
-- left-hand side first, so `simpNF` reports the statement is not in simp-normal form and the
-- lemma could never fire. Consumers rewrite with it explicitly, as
-- `exists_smul_quadraticTwist_baseChange_eq` does.
theorem quadraticTwistOfTraceNormVariableChange_smul_baseChange {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    E.quadraticTwistOfTraceNormVariableChange hθ hσ •
        (E.quadraticTwistOf (Algebra.trace K L θ) (Algebra.norm K θ)).baseChange L
      = E.baseChange L := by
  have hT : algebraMap K L (Algebra.trace K L θ) = θ + σ θ :=
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ θ
  have hN : algebraMap K L (Algebra.norm K θ) = θ * σ θ :=
    Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ θ
  -- the twist parameters of `θ` are those of the generator `(σ θ - θ) · 1 + θ`,
  -- taken at `(t, n) = (1, 0)`, where the twist is `E` itself
  have h := (E.baseChange L).quadraticTwistOfVariableChange_smul 1 0
    (Units.mk0 (σ θ - θ) (Algebra.IsQuadraticExtension.apply_sub_self_ne_zero K L hσ hθ)) θ
  rw [quadraticTwistOf_one_zero] at h
  rw [baseChange_quadraticTwistOf, hT, hN]
  convert h using 3 <;> first | rfl | (simp only [Units.val_mk0]; ring)

/-- *The Galois cocycle carried by that isomorphism.* Conjugating
{name}`quadraticTwistOfTraceNormVariableChange` by the nontrivial
$`\sigma \in \operatorname{Gal}(L/K)` changes it by {name}`negVariableChange`, the change of
variables $`[-1]`: this is the cocycle identity for
$`H^1(\operatorname{Gal}(L/K), \operatorname{Aut} E)`.

It does *not* say the class is nontrivial. {lean}`E` here is an arbitrary Weierstrass curve, and
when {lean}`E.negVariableChange = 1` — a singular curve in characteristic 2 with $`a_1 = a_3 = 0`,
say — the identity below is plain equivariance. Nontriviality needs hypotheses this statement does
not carry.
-/
@[simp]
theorem map_quadraticTwistOfTraceNormVariableChange {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (E.quadraticTwistOfTraceNormVariableChange hθ hσ).map (σ : L →+* L)
      = (E.baseChange L).negVariableChange * E.quadraticTwistOfTraceNormVariableChange hθ hσ := by
  have hσσ : σ (σ θ) = θ := by
    rw [← AlgEquiv.mul_apply, Algebra.IsQuadraticExtension.algEquiv_mul_self K L σ,
      AlgEquiv.one_apply]
  ext <;>
    -- a `public section` leaves `negVariableChange`'s body unexposed here, so the proof goes
    -- through its accessor lemmas rather than unfolding the definition
    simp only [quadraticTwistOfTraceNormVariableChange, quadraticTwistOfVariableChange,
      VariableChange.map, VariableChange.mul_def,
      negVariableChange_u, negVariableChange_r, negVariableChange_s, negVariableChange_t,
      Units.coe_map, Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0,
      MonoidHom.coe_ofClass, RingHom.coe_coe,
      map_neg, map_mul, map_pow, map_sub, map_zero, map_one, map_a₁, map_a₃, baseChange,
      σ.commutes, hσσ] <;>
    ring

end TraceNormVariableChange

variable (L) in
/-- *The quadratic twist becomes isomorphic to {lean}`E` after base change to {lean}`L`.* Over a
field, isomorphisms of Weierstrass curves are exactly the admissible changes of variables
{name}`WeierstrassCurve.VariableChange`, acting via $`\bullet` ({name}`HSMul.hSMul`). -/
theorem exists_smul_quadraticTwist_baseChange_eq :
    ∃ C : VariableChange L, C • (E.quadraticTwist L).baseChange L = E.baseChange L := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  obtain ⟨θ, hθ, h⟩ := E.exists_quadraticTwist_eq L
  exact ⟨E.quadraticTwistOfTraceNormVariableChange hθ hσ, by
    rw [h, E.quadraticTwistOfTraceNormVariableChange_smul_baseChange hθ hσ]⟩

variable (L) in
/-- *The change of variables over {lean}`L` carrying {lean}`E` to its quadratic twist.* It is the
inverse of {name}`quadraticTwistOfTraceNormVariableChange`, taken at the generator
{name}`quadraticTwist` chooses internally, so no bridging change of variables is needed: at that
generator the twist _is_ {name}`quadraticTwistOf` of its trace and norm, by definition.

Naming an explicit witness rather than an existential is what makes the cocycle identity
{forward}`map_quadraticTwistVariableChange` statable: that identity is false of an arbitrary change
of variables carrying {lean}`E` to the twist, since two such differ by an automorphism of the twist.
-/
noncomputable def quadraticTwistVariableChange : VariableChange L :=
  (E.quadraticTwistOfTraceNormVariableChange
    (choose_exists_discrim_notMem_range_algebraMap K L)
    (Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L).choose_spec)⁻¹

variable (L) in
/-- *{name}`quadraticTwistVariableChange` does carry {lean}`E` to the twist*, after base change to
{lean}`L`. -/
@[simp]
theorem quadraticTwistVariableChange_smul :
    E.quadraticTwistVariableChange L • E.baseChange L = (E.quadraticTwist L).baseChange L := by
  rw [quadraticTwistVariableChange, inv_smul_eq_iff]
  exact (E.quadraticTwistOfTraceNormVariableChange_smul_baseChange _ _).symm

variable (L) in
/-- *The defining cocycle of the quadratic twist.* The nontrivial
$`\sigma \in \operatorname{Gal}(L/K)` conjugates {name}`quadraticTwistVariableChange` by the
automorphism $`[-1]` of {lean}`E`. This is the mirror of
{name}`map_quadraticTwistOfTraceNormVariableChange`, and the factor lands on the _right_ here
because inverting a product reverses it and $`[-1]` is its own inverse
({name}`negVariableChange_inv`).

As there, this is the cocycle identity and not a nontriviality claim. -/
@[simp]
theorem map_quadraticTwistVariableChange {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (E.quadraticTwistVariableChange L).map (σ : L →+* L)
      = E.quadraticTwistVariableChange L * (E.baseChange L).negVariableChange := by
  set σ₀ := (Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L).choose
  have hσ₀ : σ₀ ≠ 1 := (Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L).choose_spec
  -- `Gal(L/K)` has order two, so `σ` is the automorphism chosen inside
  -- `quadraticTwistVariableChange`
  obtain rfl : σ = σ₀ :=
    (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ₀ σ).resolve_left hσ
  rw [quadraticTwistVariableChange, VariableChange.map_inv,
    E.map_quadraticTwistOfTraceNormVariableChange,
    mul_inv_rev,
    (E.baseChange L).negVariableChange_inv]

section Classification

variable [E.IsElliptic]

variable (L) in
/-- *The quadratic twist is not isomorphic to {lean}`E` over {lean}`K`*, when
$`j(E) \notin \{0, 1728\}`. Twisting is a genuinely nontrivial operation: this is what
{name}`map_quadraticTwistOfTraceNormVariableChange` deliberately stopped short of claiming, and the
{name}`j`-hypotheses are exactly what it lacked.

What the {name}`j`-hypotheses buy is $`\operatorname{Aut}(E^L) = \{\pm 1\}`
({name}`eq_one_or_eq_negVariableChange_map`). At $`j \in \{0, 1728\}` the automorphism group can be
strictly larger, and the statement is not claimed there; nor is a counterexample asserted. -/
theorem not_exists_smul_quadraticTwist_eq (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728) :
    ¬∃ C : VariableChange K, C • E.quadraticTwist L = E := by
  rintro ⟨CK, hCK⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  have hinj := FaithfulSMul.algebraMap_injective K L
  -- `b := CKᴸ · T` fixes `Eᴸ`, where `T` is the change of variables carrying `Eᴸ` to the twist
  set b := CK.baseChange L * E.quadraticTwistVariableChange L with hb
  have haut : b • E.baseChange L = E.baseChange L := by
    rw [hb, mul_smul, E.quadraticTwistVariableChange_smul L, baseChange_smul_baseChange, hCK]
  -- `σ` fixes the base change of a `K`-change and multiplies `T` by `[-1]`, so `σb = b · [-1]`
  have hCKmap : (CK.baseChange L).map (σ : L →+* L) = CK.baseChange L :=
    VariableChange.map_baseChange (C := CK) (σ : L →ₐ[K] L)
  have hnegmap : (E.baseChange L).negVariableChange.map (σ : L →+* L)
      = (E.baseChange L).negVariableChange :=
    E.negVariableChange_baseChange_map L (σ : L →ₐ[K] L)
  have hbmap : b.map (σ : L →+* L) = b * (E.baseChange L).negVariableChange := by
    rw [hb, VariableChange.map_mul, hCKmap, E.map_quadraticTwistVariableChange L hσ, mul_assoc]
  -- both values the dichotomy allows for `b` force `[-1] = 1`
  apply (E.baseChange L).negVariableChange_ne_one
  -- the dichotomy is stated for `E.map (algebraMap K L)`, which is `E.baseChange L` by definition
  have hEL : E.map (algebraMap K L) = E.baseChange L := rfl
  rcases E.eq_one_or_eq_negVariableChange_map (f := algebraMap K L) hinj hj₀ hj₁₇₂₈ haut with
    hcase | hcase
  on_goal 2 => rw [hEL] at hcase
  · rw [hcase, VariableChange.map_one, one_mul] at hbmap
    exact hbmap.symm
  · rw [hcase, hnegmap, (E.baseChange L).negVariableChange_mul_self] at hbmap
    exact hbmap

omit [E.IsElliptic] in
/-- *An {lean}`L`-isomorphism $`E'^L \cong E^L` whose Galois conjugate differs from it by $`[-1]`
makes {lean}`E'` {lean}`K`-isomorphic to the quadratic twist of {lean}`E`.* -/
private theorem exists_smul_eq_quadraticTwist_of_map_eq_negVariableChange_mul
    {E' : WeierstrassCurve K} {ρ : VariableChange L}
    (hρ : ρ • E'.baseChange L = E.baseChange L) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    (hρmap : ρ.map (σ : L →+* L) = (E.baseChange L).negVariableChange * ρ) :
    ∃ C : VariableChange K, C • E' = E.quadraticTwist L := by
  -- the twist's own change of variables carries the opposite cocycle, so `T · ρ` is
  -- `σ`-invariant and descends to `K`
  have hχiso : (E.quadraticTwistVariableChange L * ρ) • E'.baseChange L
      = (E.quadraticTwist L).baseChange L := by
    rw [mul_smul, hρ, E.quadraticTwistVariableChange_smul L]
  have hχinv : (E.quadraticTwistVariableChange L * ρ).map (σ : L →+* L)
      = E.quadraticTwistVariableChange L * ρ := by
    rw [VariableChange.map_mul, E.map_quadraticTwistVariableChange L hσ, hρmap, mul_assoc,
      ← mul_assoc (E.baseChange L).negVariableChange,
      (E.baseChange L).negVariableChange_mul_self, one_mul]
  obtain ⟨χK, hχK⟩ := VariableChange.exists_baseChange_eq_of_map_eq L hσ hχinv
  exact ⟨χK, smul_eq_of_baseChange_smul_eq L (FaithfulSMul.algebraMap_injective K L) χK
    (by rw [hχK]; exact hχiso)⟩

variable (L) in
/-- *Classification of the forms of {lean}`E` split by $`L/K`, for $`j(E) \notin \{0, 1728\}`.* A
curve over {lean}`K` that becomes isomorphic to {lean}`E` over {lean}`L` is isomorphic over
{lean}`K` either to {lean}`E` or to its quadratic twist by {lean}`L` — and, by
{name}`not_exists_smul_quadraticTwist_eq`, those two alternatives are distinct.

There are exactly two alternatives because such forms are classified by
$`H^1(\operatorname{Gal}(L/K), \operatorname{Aut} E^L) = \operatorname{Hom}(\mathbb{Z}/2, \{\pm 1\})`,
a group of order two. The {name}`j`-hypotheses are what give $`\operatorname{Aut} E^L = \{\pm 1\}`
({name}`eq_one_or_eq_negVariableChange_map`); for the excluded {name}`j` the automorphism group can
be larger and there can be more forms. -/
theorem exists_smul_eq_or_exists_smul_eq_quadraticTwist (hj₀ : E.j ≠ 0) (hj₁₇₂₈ : E.j ≠ 1728)
    (E' : WeierstrassCurve K)
    (h : ∃ C : VariableChange L, C • E'.baseChange L = E.baseChange L) :
    (∃ C : VariableChange K, C • E' = E) ∨
      ∃ C : VariableChange K, C • E' = E.quadraticTwist L := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  have hinj := FaithfulSMul.algebraMap_injective K L
  -- the Galois conjugate of `ρ` is again an isomorphism `E'ᴸ ≅ Eᴸ`, so `σρ · ρ⁻¹` fixes `Eᴸ`
  have hσρ : (ρ.map (σ : L →+* L)) • E'.baseChange L = E.baseChange L :=
    map_smul_baseChange_eq L (σ : L →ₐ[K] L) hρ
  have hρinv : ρ⁻¹ • E.baseChange L = E'.baseChange L := by rw [← hρ, inv_smul_smul]
  have hb : (ρ.map (σ : L →+* L) * ρ⁻¹) • E.baseChange L = E.baseChange L := by
    rw [mul_smul, hρinv, hσρ]
  rcases E.eq_one_or_eq_negVariableChange_map (f := algebraMap K L) hinj hj₀ hj₁₇₂₈ hb with
    hbcase | hbcase
  · -- trivial cocycle: `ρ` is `σ`-invariant, so it descends and `E' ≅ E` over `K`
    left
    obtain ⟨ρK, hρK⟩ :=
      VariableChange.exists_baseChange_eq_of_map_eq L hσ (mul_inv_eq_one.mp hbcase)
    exact ⟨ρK, smul_eq_of_baseChange_smul_eq L hinj ρK (by rw [hρK]; exact hρ)⟩
  · -- nontrivial cocycle: `E'` is the twist
    exact .inr (E.exists_smul_eq_quadraticTwist_of_map_eq_negVariableChange_mul hρ hσ
      (mul_inv_eq_iff_eq_mul.mp hbcase))

end Classification

/-! ### The isomorphism on points and its Galois anti-equivariance -/

section PointEquiv

/-! The curve-level identity below is about base change alone, so it asks only for a commutative
$`L`-algebra. Everything after it — the Galois cocycle, the isomorphism on points, and the
equivariance statements — genuinely needs $`M` to be a field, and lives in the section after. -/

section BaseChange

variable (M : Type*) [CommRing M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
/-- *The change of variables carries {lean}`E` to its twist over every commutative {lean}`L`-algebra
{lean}`M`*, not just over {lean}`L`: {name}`quadraticTwistVariableChange_smul` base changed along
$`L \to M`. -/
theorem quadraticTwistVariableChange_smul_baseChange :
    (E.quadraticTwistVariableChange L).baseChange M • E.baseChange M
      = (E.quadraticTwist L).baseChange M := by
  have hb : ∀ W : WeierstrassCurve K, (W.baseChange L).baseChange M = W.baseChange M :=
    fun W ↦ by simpa [baseChange] using W.map_baseChange (IsScalarTower.toAlgHom K L M)
  rw [← hb E, baseChange_smul_baseChange, quadraticTwistVariableChange_smul, hb]

end BaseChange

-- `M` is any extension field of `L` compatible with the `K`-algebra tower; e.g. `L` itself.
variable (M : Type*) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- *The twist's defining cocycle over {lean}`M`.* Applying any
$`\sigma \in \operatorname{Aut}(M/K)` that does not fix {lean}`L` pointwise multiplies the base
change of {name}`quadraticTwistVariableChange` on the right by the automorphism $`[-1]` of
{lean}`E`. This is {name}`map_quadraticTwistVariableChange` base changed to {lean}`M`: {lean}`σ`
restricts to the nontrivial element of $`\operatorname{Gal}(L/K)` precisely because it moves
{lean}`L`, which is what {name}`AlgEquiv.restrictNormal_eq_one_iff_algebraMap` records. -/
theorem map_quadraticTwistVariableChange_baseChange {σ : M ≃ₐ[K] M}
    (hσ : ¬ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x) :
    ((E.quadraticTwistVariableChange L).baseChange M).map (σ : M →+* M)
      = (E.quadraticTwistVariableChange L).baseChange M * (E.baseChange M).negVariableChange := by
  obtain ⟨σ₀, hσ₀⟩ := exists_algEquiv_ne_one K L
  have hres : σ.restrictNormal L = σ₀ :=
    (algEquiv_eq_one_or_eq K L hσ₀ _).resolve_left
      (fun h ↦ hσ ((AlgEquiv.restrictNormal_eq_one_iff_algebraMap K L M σ).mp h))
  have hcomp : (σ : M →+* M).comp (algebraMap L M) = (algebraMap L M).comp (σ₀ : L →+* L) := by
    ext l
    have h := (AlgEquiv.restrictNormal_commutes σ L l).symm
    rw [hres] at h
    simpa using h
  have hb : ∀ W : WeierstrassCurve K, (W.baseChange L).map (algebraMap L M) = W.baseChange M :=
    fun W ↦ by simpa using W.map_baseChange (IsScalarTower.toAlgHom K L M)
  rw [VariableChange.baseChange, VariableChange.map_map, hcomp, ← VariableChange.map_map,
    map_quadraticTwistVariableChange (E := E) (L := L) hσ₀, VariableChange.map_mul,
    ← VariableChange.baseChange,
    ← negVariableChange_map, hb]

variable [DecidableEq M]

variable (L) in
/-- *The isomorphism $`E^L(M) \cong E(M)` on {lean}`M`-points*, for any field {lean}`M` in a tower
$`K \subseteq L \subseteq M`: the base change to {lean}`M` of the change of variables carrying
{lean}`E` to its twist over {lean}`L`. It is natural in {lean}`M`
({forward}`quadraticTwistPointEquiv_map`) and anti-equivariant for the Galois elements that move
{lean}`L` ({forward}`quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed`);
{forward}`quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map` bundles those two branches
into a single statement, uniform in $`\sigma`, twisted by the quadratic character of $`L/K`.

Like the twist itself this is well defined only up to an {lean}`L`-automorphism of {lean}`E` —
generically up to sign — and this definition makes one arbitrary choice, consistently across all
{lean}`M`. -/
noncomputable def quadraticTwistPointEquiv :
    ((E.quadraticTwist L).baseChange M).toAffine.Point ≃+ (E.baseChange M).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve M ↦ V.toAffine.Point)
      (E.quadraticTwistVariableChange_smul_baseChange L M).symm).trans
    (Affine.Point.addEquivVariableChange (E.baseChange M)
      ((E.quadraticTwistVariableChange L).baseChange M))

variable (L) in
/-- *What the isomorphism does to a point given by coordinates.* The change of variables acting
is {name}`quadraticTwistVariableChange` base changed to {lean}`M`. -/
@[simp] lemma quadraticTwistPointEquiv_some {x y : M}
    (h : ((E.quadraticTwist L).baseChange M).toAffine.Nonsingular x y) :
    E.quadraticTwistPointEquiv L M (.some x y h)
      = .some ((((E.quadraticTwistVariableChange L).baseChange M).u : M) ^ 2 * x
            + ((E.quadraticTwistVariableChange L).baseChange M).r)
          ((((E.quadraticTwistVariableChange L).baseChange M).u : M) ^ 3 * y
            + (((E.quadraticTwistVariableChange L).baseChange M).u : M) ^ 2
              * ((E.quadraticTwistVariableChange L).baseChange M).s * x
            + ((E.quadraticTwistVariableChange L).baseChange M).t)
          ((Affine.variableChange_nonsingular (E.baseChange M)
            ((E.quadraticTwistVariableChange L).baseChange M) x y).mpr
              ((E.quadraticTwistVariableChange_smul_baseChange L M).symm ▸ h)) := by
  rw [quadraticTwistPointEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (E.quadraticTwistVariableChange_smul_baseChange L M).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]

/-- *What the inverse isomorphism does to a point given by coordinates.* It is the map induced
by the inverse of the base-changed change of variables. -/
@[simp] lemma quadraticTwistPointEquiv_symm_some {x y : M}
    (h : (E.baseChange M).toAffine.Nonsingular x y) :
    (E.quadraticTwistPointEquiv L M).symm (.some x y h)
      = .some (((((E.quadraticTwistVariableChange L).baseChange M)⁻¹).u : M) ^ 2 * x
            + (((E.quadraticTwistVariableChange L).baseChange M)⁻¹).r)
          (((((E.quadraticTwistVariableChange L).baseChange M)⁻¹).u : M) ^ 3 * y
            + ((((E.quadraticTwistVariableChange L).baseChange M)⁻¹).u : M) ^ 2
              * (((E.quadraticTwistVariableChange L).baseChange M)⁻¹).s * x
            + (((E.quadraticTwistVariableChange L).baseChange M)⁻¹).t)
          (by
            rw [← E.quadraticTwistVariableChange_smul_baseChange L M]
            exact (Affine.variableChange_nonsingular
              (((E.quadraticTwistVariableChange L).baseChange M) • E.baseChange M)
              (((E.quadraticTwistVariableChange L).baseChange M)⁻¹) x y).mpr
                ((inv_smul_smul ((E.quadraticTwistVariableChange L).baseChange M)
                  (E.baseChange M)).symm ▸ h)) := by
  rw [AddEquiv.symm_apply_eq, quadraticTwistPointEquiv, AddEquiv.trans_apply,
    AddEquiv.cast_apply,
    Affine.Point.cast_some (E.quadraticTwistVariableChange_smul_baseChange L M).symm,
    Affine.Point.coe_addEquivVariableChange,
    Affine.Point.equivVariableChange_some, Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩ <;>
    simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val] <;> field

/-- *Naturality of {name}`quadraticTwistPointEquiv` in {lean}`M`.* The isomorphisms on
{lean}`M`-points over varying $`M \supseteq L` all come from one isomorphism of curves over
{lean}`L`, so they commute with the maps on points induced by any {lean}`L`-algebra homomorphism. -/
@[simp]
theorem quadraticTwistPointEquiv_map {N : Type*} [Field N] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [DecidableEq N] (f : M →ₐ[L] N)
    (P : ((E.quadraticTwist L).baseChange M).toAffine.Point) :
    E.quadraticTwistPointEquiv L N (Affine.Point.map f P)
      = Affine.Point.map f (E.quadraticTwistPointEquiv L M P) := by
  have hu : (((E.quadraticTwistVariableChange L).baseChange N).u : N)
      = f (((E.quadraticTwistVariableChange L).baseChange M).u : M) := by
    simp only [VariableChange.baseChange, VariableChange.map, Units.coe_map, MonoidHom.coe_ofClass]
    exact (f.commutes _).symm
  have hr : ((E.quadraticTwistVariableChange L).baseChange N).r
      = f ((E.quadraticTwistVariableChange L).baseChange M).r := (f.commutes _).symm
  have hs : ((E.quadraticTwistVariableChange L).baseChange N).s
      = f ((E.quadraticTwistVariableChange L).baseChange M).s := (f.commutes _).symm
  have ht : ((E.quadraticTwistVariableChange L).baseChange N).t
      = f ((E.quadraticTwistVariableChange L).baseChange M).t := (f.commutes _).symm
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [quadraticTwistPointEquiv_some, Affine.Point.map_some,
      Affine.Point.some.injEq]
    constructor
    · simp only [map_add, map_mul, map_pow, hu, hr]
    · simp only [map_add, map_mul, map_pow, hu, hs, ht]


variable (L) in
/-- *Anti-equivariance*: if $`\sigma \in \operatorname{Aut}(M/K)` does not fix {lean}`L` pointwise,
transporting its action through $`E^L(M) \cong E(M)` gives minus its action. -/
@[simp]
theorem quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed {σ : M ≃ₐ[K] M}
    (hσ : ¬ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x)
    (P : ((E.quadraticTwist L).baseChange M).toAffine.Point) :
    E.quadraticTwistPointEquiv L M (Affine.Point.map σ.toAlgHom P)
      = -Affine.Point.map σ.toAlgHom (E.quadraticTwistPointEquiv L M P) := by
  have hM := map_quadraticTwistVariableChange_baseChange (E := E) (L := L) (M := M) hσ
  -- the four components of the cocycle identity, read off by `mul_negVariableChange_u/_r/_s/_t`
  have hu : σ.toAlgHom (((E.quadraticTwistVariableChange L).baseChange M).u : M)
      = -(((E.quadraticTwistVariableChange L).baseChange M).u : M) := by
    simpa using congrArg (fun C ↦ (VariableChange.u C : M)) hM
  have hr : σ.toAlgHom ((E.quadraticTwistVariableChange L).baseChange M).r
      = ((E.quadraticTwistVariableChange L).baseChange M).r := by
    simpa using congrArg VariableChange.r hM
  have hs : σ.toAlgHom ((E.quadraticTwistVariableChange L).baseChange M).s
      = -((E.quadraticTwistVariableChange L).baseChange M).s - (E.baseChange M).a₁ := by
    simpa using congrArg VariableChange.s hM
  have ht : σ.toAlgHom ((E.quadraticTwistVariableChange L).baseChange M).t
      = -((E.quadraticTwistVariableChange L).baseChange M).t
        - ((E.quadraticTwistVariableChange L).baseChange M).r * (E.baseChange M).a₁
        - (E.baseChange M).a₃ := by
    simpa using congrArg VariableChange.t hM
  rcases P with _ | ⟨x, y, hns⟩
  · simp [← Affine.Point.zero_def]
  · simp only [quadraticTwistPointEquiv_some, Affine.Point.map_some, Affine.Point.neg_some,
      Affine.Point.some.injEq]
    refine ⟨?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, hu, hr]; ring
    · simp only [Affine.negY, map_add, map_mul, map_pow, hu, hr, hs, ht]; ring

variable (L) in
/-- *Galois equivariance of the point isomorphism, twisted by the quadratic character.* For _every_
$`\sigma \in \operatorname{Aut}(M/K)`, transporting the action of {lean}`σ` through
$`E^L(M) \cong E(M)` multiplies it by $`\chi(\sigma|_L) = \pm1`, the quadratic character of $`L/K`.
This is the uniform statement that {name}`quadraticTwistPointEquiv_map` (the $`\sigma|_L = 1`
branch, where the isomorphism is {lean}`L`-linear) and
{name}`quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed` (the moved branch, where it is
anti-equivariant) together assert: the isomorphism is defined over {lean}`L`, not over {lean}`K`,
and the character measures exactly that failure. -/
theorem quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map (σ : M ≃ₐ[K] M)
    (P : ((E.quadraticTwist L).baseChange M).toAffine.Point) :
    E.quadraticTwistPointEquiv L M (Affine.Point.map σ.toAlgHom P)
      = (Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) : ℤ) •
          Affine.Point.map σ.toAlgHom (E.quadraticTwistPointEquiv L M P) := by
  by_cases hσ : ∀ x : L, σ (algebraMap L M x) = algebraMap L M x
  · -- `σ` fixes `L` pointwise, so it *is* an `L`-algebra map and naturality applies verbatim
    have key := quadraticTwistPointEquiv_map (E := E) (L := L) (M := M) (N := M)
      (f := ({ σ.toAlgHom.toRingHom with commutes' := hσ } : M →ₐ[L] M)) (P := P)
    rw [(AlgEquiv.restrictNormal_eq_one_iff_algebraMap K L M σ).2 hσ, map_one]
    exact_mod_cast key
  · rw [(Algebra.IsQuadraticExtension.quadraticCharacter_eq_neg_one_iff _ _).mpr
      fun h ↦ hσ ((AlgEquiv.restrictNormal_eq_one_iff_algebraMap K L M σ).1 h)]
    simpa using quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed
      (E := E) (L := L) (M := M) (σ := σ) hσ P

end PointEquiv

end QuadraticTwistBy

end WeierstrassCurve

end
