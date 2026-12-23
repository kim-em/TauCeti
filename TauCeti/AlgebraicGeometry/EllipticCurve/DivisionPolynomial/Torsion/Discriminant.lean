/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The only import whose contents reach an exported signature.
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
-- Proof-only. None of these is reachable transitively: `NagellLutz` imports the first two
-- non-publicly, `Torsion/Basic.lean` likewise imports TauCeti's `Discriminant` non-publicly, and
-- TauCeti's `DivisionPolynomial.Basic` is a different module from the Mathlib one of that name
-- which `Discriminant` re-exports.
import TauCeti.Algebra.Squarefree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant companion of Nagell–Lutz

Over $`\mathbb{Z}`, a torsion point with integral coordinates either has $`\psi_2 = 0` there or has
$`\psi_2^2` dividing $`4\Delta`. Writing $`\kappa = \psi_2(x_0, y_0) = 2y_0 + a_1x_0 + a_3`, that is
the discriminant form $`y = 0 \lor y^2 \mid \Delta` of the Nagell–Lutz disjunct, in the form a long
Weierstrass model supports. On a short model $`y^2 = x^3 + Ax + B`, where
$`\Delta = -16(4A^3 + 27B^2)`, the discriminant form is weaker by the factor $`16` than the
classical $`y^2 \mid 4A^3 + 27B^2`.

Over the fraction field of a general unique factorisation domain the same holds *given a
squarefreeness hypothesis*, exactly as in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz`: this route applies
integrality at $`2 \cdot P`, so what it needs is squarefreeness at the primes dividing that point's
order. Over $`\mathbb{Z}` that discharges for free, which is why the specialisation carries no
arithmetic hypothesis.

The arithmetic is already in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant`, which
proves — for any commutative ring, any $`x`
and *any* divisor $`d` — that $`d \mid \Psi_2\mathrm{Sq}(x)` and $`d \mid 4\cdot\Psi_3(x)` together
give $`d \mid 4\Delta`, by an explicit Bézout certificate in the $`b`-invariants. What this file
adds is the torsion input that discharges the second premise, $`\kappa^2 \mid 4\cdot\Psi_3(x)`,
which that file takes as a hypothesis.

The route is doubling. $`\kappa \ne 0` forces $`2 \cdot P \ne 0`, so $`2 \cdot P` has an affine
representative $`(x', y')`, and the cleared doubling relation
$`x' \cdot \Psi\mathrm{Sq}_2(x_0) = \Phi_2(x_0)` turns $`\Psi_3(x_0)` into
$`(x_0 - x') \cdot \Psi_2\mathrm{Sq}(x_0)`, which on the curve is $`(x_0 - x') \cdot \kappa^2`.
Nagell–Lutz integrality applied at $`2 \cdot P` makes $`x'` integral — or, in its order-two case,
makes $`4x'` integral — and either way the $`4` already present on the left absorbs the difference.

For a model with $`a_1 = a_3 = 0` the torsion input gives more: there $`\kappa = 2y_0`, so it reads
$`y_0^2 \mid \Psi_3(x_0)`, which
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.CubicDiscriminant`'s
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.CubicDiscriminant")}`WeierstrassCurve.sq_dvd_cubic_discr`
turns into divisibility of the cubic's discriminant, $`\Delta / 16`. That sharp form is
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz`'s
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz")}`WeierstrassCurve.y_eq_zero_or_sq_dvd_cubic_discr_of_torsion`.

## Main results

* {forward}`WeierstrassCurve.sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃`: the torsion input,
  $`\kappa^2 \mid 4\cdot\Psi_3(x_0)` when $`\psi_2` does not vanish at the point, under the same
  hypothesis as the companion.
* {forward}`WeierstrassCurve.evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ`: the companion over a UFD
  $`R`, taking the same sharp disjunction as
  {name (full := WeierstrassCurve.isInteger_or_order_two_of_torsion)}`isInteger_or_order_two_of_torsion`
  but read at $`2 \cdot P`, guarded by $`2 < \operatorname{addOrderOf}(2 \cdot P)`.
* {forward}`WeierstrassCurve.evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_of_squarefree`: the same
  conclusion from a _uniform_ hypothesis — squarefreeness at every prime dividing
  $`\operatorname{addOrderOf}(2 \cdot P)` — which is strictly stronger but is the form a caller
  usually has.
* {forward}`WeierstrassCurve.evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat`: the
  $`\mathbb{Z}`/$`\mathbb{Q}` specialisation, assuming only that the point is torsion with integral
  coordinates.
* {forward}`WeierstrassCurve.sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃_rat`: the
  $`\mathbb{Z}`/$`\mathbb{Q}` form of the torsion input, with no arithmetic hypothesis.

## Why the hypothesis sits at $`2 \cdot P`, and why its guard is $`2 <` rather than $`\ne 2`

Integrality is applied at $`2 \cdot P`, not at $`P`, and the sharp disjunction does *not* transfer
along $`\operatorname{addOrderOf}(2 \cdot P) \mid \operatorname{addOrderOf}(P)`: at
$`\operatorname{addOrderOf}(P) = 12` it is satisfied by its left disjunct, supplying only
squarefreeness of $`2` in $`R`, whereas $`\operatorname{addOrderOf}(2 \cdot P) = 6` has $`4 \nmid 6`
and so forces the right disjunct, needing squarefreeness of $`3` in $`R`, which nothing provided.
Asking it at $`2 \cdot P` instead removes the transfer, and is what the proof genuinely consumes.

The guard is then $`2 < \operatorname{addOrderOf}(2 \cdot P)` rather than the $`\ne 2` used one file
down, and the difference is not cosmetic: it is what keeps the hypothesis *satisfiable*. If $`P` has
order two then $`2 \cdot P = 0` and $`\operatorname{addOrderOf}(2 \cdot P) = 1`, where $`\ne 2`
holds but neither $`4 \mid 1` nor {lean}`∃ p prime, p ∣ 1` does — a caller would be asked for a
false disjunction. Order $`1` cannot arise in
{name (full := WeierstrassCurve.isInteger_or_order_two_of_torsion)}`isInteger_or_order_two_of_torsion`,
whose point is a {name}`WeierstrassCurve.Affine.Point.some`, which is why $`\ne 2` suffices there;
here the point is a double and may vanish, so the guard must exclude $`1` as well.

## Provenance

Ported from C. Birkbeck and D. K. Angdinata's
[projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean)
in AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]): the source's torsion divisibility
$`\kappa^2 \mid 4\Psi_3(x)` ([line
356](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L356))
and the source's torsion form of its discriminant theorem
([line
415](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L415)).
That file is byte-identical at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb], verified by
blob hash, so the citations hold at either.

Two further declarations of that source file land elsewhere. the source's lemma that $`\kappa \ne 0`
excludes order two ([line
279](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L279))
is ported *into the ZSMul file*, beside
{name (full := WeierstrassCurve.evalEval_ψ_eq_zero_of_zsmul_eq_zero)}`evalEval_ψ_eq_zero_of_zsmul_eq_zero`,
and strengthened twice on the way. It is *generalised*: the source states it over the fraction field
of a PID at integral coordinates, but nothing in the argument sees the base ring, so it is stated
over the point's own field and the transport across {name}`algebraMap` happens here, at the call
site. And it is *an equivalence*,
{name (full := WeierstrassCurve.addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero)}`addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero`:
a vanishing $`\psi_n` annihilates the point, which at $`n = 2` is the converse direction, and this
file uses the {name}`Iff.mp` direction contrapositively. the source's on-curve lemma for integral
coordinates ([line
266](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L266))
is not ported at all: it is Mathlib's
{name (full := WeierstrassCurve.Affine.map_equation)}`Affine.map_equation` with the coordinates
substituted, so this file applies that lemma directly.

*Most of the source's discriminant section is not ported, because this repository already carries
it.* the source's identity $`\kappa^2 = \Psi_2\mathrm{Sq}` ([line
183](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L183)),
its Bézout identity ([line
192](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L192))
and its divisibility $`\kappa^2 \mid 4\Delta` ([line
202](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L202))
are {module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant`'s
{name (full := WeierstrassCurve.evalEval_ψ₂_sq)}`evalEval_ψ₂_sq`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant")}`WeierstrassCurve.bezout_four_mul_Δ`
and
{name (full := WeierstrassCurve.dvd_four_mul_Δ_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃)}`dvd_four_mul_Δ_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃`
— the last of which is _more general_, taking an arbitrary $`d` where the source fixes $`\kappa^2`.
The four {name}`Polynomial.eval`-level wrappers ([line
300](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L300)–[line
352](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L352))
collapse into {module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic`'s
{name (full := WeierstrassCurve.eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff)}`eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff`,
and the source's integrality lemma for multiplying by a multiple of the denominator ([line
338](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L338))
is {module}`TauCeti.RingTheory.Localization.NumDen`'s
{name (full := IsFractionRing.den_dvd_iff_isInteger_mul)}`den_dvd_iff_isInteger_mul`. The source's
discriminant theorem itself ([line
242](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L242))
is likewise declined: it is the on-curve specialisation of the general divisibility, and stating it
separately would add a name for what the headline below already does with the point in hand.

Two adaptations. The base ring is a *UFD*, matching
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic` and
{name (full := WeierstrassCurve.isInteger_or_order_two_of_torsion)}`isInteger_or_order_two_of_torsion`,
rather than the source's principal ideal domain of characteristic zero. And $`\kappa` is written as
{lean}`fun (W : WeierstrassCurve ℤ) (x₀ y₀ : ℤ) => W.ψ₂.evalEval x₀ y₀` rather than the raw
$`2y_0 + a_1x_0 + a_3`, so that {name (full := WeierstrassCurve.evalEval_ψ₂_sq)}`evalEval_ψ₂_sq`
applies without a normalisation step.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
-/

public section

open Polynomial

namespace WeierstrassCurve

open WeierstrassCurve

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve R)

/-- *The {name}`Ψ₃` divisibility, from torsion.* Let $`P = (x, y)` be a torsion point over {lean}`K`
at which {name}`ψ₂` does not vanish, and let $`(x_0, y_0)` be a point of the integral model with
{lean}`x₀` over {lean}`x`. Then $`\kappa = \psi_2(x_0, y_0)` has $`\kappa^2` dividing
$`4\cdot\Psi_3(x_0)`.

The arithmetic hypothesis is the one {forward}`evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ` takes, and
this is that theorem's torsion input. For a model with $`a_1 = a_3 = 0` it is also the input of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.CubicDiscriminant")}`WeierstrassCurve.sq_dvd_cubic_discr`,
which gives the sharp form
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz")}`WeierstrassCurve.y_eq_zero_or_sq_dvd_cubic_discr_of_torsion`.
-/
theorem sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃ {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : 2 < addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) →
      (4 ∣ addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) ∧ Squarefree (2 : R)) ∨
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) ∧
          Squarefree ((p : ℤ) : R))
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hEq : W.toAffine.Equation x₀ y₀)
    (hκK : (W.baseChange K).ψ₂.evalEval x y ≠ 0) :
    W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * (W.Ψ₃).eval x₀ := by
  set P := Affine.Point.some _ _ hns
  -- `κ ≠ 0` makes `2 • P` nonzero, so it has an affine representative `(x', y')`.
  have hord2 : addOrderOf P ≠ 2 := fun h ↦
    hκK ((addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero (W.baseChange K) hns).mp h)
  have hord1 : addOrderOf P ≠ 1 := fun h ↦
    Affine.Point.some_ne_zero hns (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hpos : 0 < addOrderOf P := htor.addOrderOf_pos
  have h2P_ne : (2 : ℕ) • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega)
  obtain ⟨x', y', hns', h2P_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2P_ne
  -- The cleared doubling relation, then `Ψ₃ = (x - x') · Ψ₂Sq` over `K`.
  -- The doubling lemma is indexed by `ℤ`, so restate the doubling with an integer scalar.
  have h2P_zsmul : (2 : ℤ) • P = Affine.Point.some x' y' hns' := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from Nat.cast_ofNat.symm, natCast_zsmul]
    exact h2P_eq
  have hcoord := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (W.baseChange K) hns hns' (n := 2) h2P_zsmul
  have hΨ₃K := (eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff (W.baseChange K)).mpr hcoord
  -- Both evaluations descend: `Ψ₃` and `Ψ₂Sq` commute with base change, and on the curve
  -- `Ψ₂Sq(x₀) = κ²`.
  have hΨ₃ : ((W.baseChange K).Ψ₃).eval x = algebraMap R K ((W.Ψ₃).eval x₀) := by
    rw [← hx, WeierstrassCurve.baseChange, _root_.WeierstrassCurve.map_Ψ₃, eval_map,
      eval₂_at_apply]
  have hΨ₂Sq : ((W.baseChange K).Ψ₂Sq).eval x = algebraMap R K (W.ψ₂.evalEval x₀ y₀) ^ 2 := by
    rw [← hx, eval_baseChange_Ψ₂Sq, ← evalEval_ψ₂_sq W hEq, map_pow]
  rw [hΨ₃, hΨ₂Sq] at hΨ₃K
  -- Nagell–Lutz at `2 • P`. Both disjuncts hand back the same datum — some `c : R` with
  -- `c = 4x'` — so the divisibility is extracted once rather than twice: the integral case
  -- supplies `c = 4x'₀`, the order-two case supplies `c` directly from the `4x'` bound.
  have hinj := IsFractionRing.injective R K
  have key : ∀ c : R, algebraMap R K c = 4 * x' →
      W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * (W.Ψ₃).eval x₀ := fun c hc ↦
    ⟨4 * x₀ - c, hinj <| by
      simp only [map_mul, map_sub, map_pow, map_ofNat, hx, hc]
      linear_combination (norm := ring_nf) 4 * hΨ₃K⟩
  -- The hypothesis is read at `2 • P`, which `h2P_eq` identifies with the representative
  -- `(x', y')` Nagell–Lutz is applied to. Its guard `2 < addOrderOf (2 • P)` assembles from three
  -- facts already in hand: the order is positive, it is not `1` because `2 • P ≠ 0`, and it is
  -- not `2` because that is exactly what Nagell–Lutz's own guard hands back.
  have h2tor : IsOfFinAddOrder ((2 : ℕ) • P) := htor.nsmul
  have h2pos : 0 < addOrderOf ((2 : ℕ) • P) := h2tor.addOrderOf_pos
  have h2one : addOrderOf ((2 : ℕ) • P) ≠ 1 := fun h ↦
    h2P_ne (AddMonoid.addOrderOf_eq_one_iff.mp h)
  rcases isInteger_or_order_two_of_torsion W hns' (h2P_eq ▸ h2tor)
      (fun hg ↦ by rw [← h2P_eq] at hg ⊢; exact hsf (by omega)) with
    ⟨⟨x'₀, hx'₀⟩, _⟩ | ⟨_, ⟨n₀, hn₀⟩, _⟩
  · exact key (4 * x'₀) (by rw [map_mul, map_ofNat, hx'₀])
  · exact key n₀ hn₀

/-- *The discriminant companion of Nagell–Lutz.* For a torsion point with integral coordinates,
either {name}`ψ₂` vanishes there — equivalently the point is two-torsion — or its square divides
$`4\Delta`.

This is the second disjunct in its discriminant form: on a short model, where $`\kappa = 2y` and
$`\Delta = -16(4A^3 + 27B^2)`, it reads $`y^2 \mid \Delta`, weaker by the factor $`16` than the
classical $`y^2 \mid 4A^3 + 27B^2`. The arithmetic hypothesis is exactly the sharp disjunction
{name}`isInteger_or_order_two_of_torsion` takes, transposed to $`2 \cdot P` — the point at which the
proof applies it — and guarded by $`2 < \operatorname{addOrderOf}(2 \cdot P)`. Nothing weaker is
available along this route, and nothing stronger is asked. -/
theorem evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : 2 < addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) →
      (4 ∣ addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) ∧ Squarefree (2 : R)) ∨
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) ∧
          Squarefree ((p : ℤ) : R))
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y) :
    W.ψ₂.evalEval x₀ y₀ = 0 ∨ W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * W.Δ := by
  by_cases hκ : W.ψ₂.evalEval x₀ y₀ = 0
  · exact Or.inl hκ
  -- The point satisfies the equation over `R` itself, by injectivity of `algebraMap R K`.
  have hEq : W.toAffine.Equation x₀ y₀ :=
    (W.toAffine.map_equation (IsFractionRing.injective R K) x₀ y₀).mp (hx ▸ hy ▸ hns.left)
  -- `ψ₂` commutes with base change, so nonvanishing over `R` is nonvanishing over `K`.
  have hκK : (W.baseChange K).ψ₂.evalEval x y ≠ 0 := by
    have hbase : (W.baseChange K).ψ₂.evalEval x y = algebraMap R K (W.ψ₂.evalEval x₀ y₀) := by
      rw [← hx, ← hy, WeierstrassCurve.baseChange, map_ψ₂, map_mapRingHom_evalEval]
    rw [hbase]
    exact fun h ↦ hκ (IsFractionRing.injective R K (by rwa [map_zero]))
  -- On the curve `κ² = Ψ₂Sq(x₀)`, so the first premise is that equation read as a divisibility.
  refine Or.inr (dvd_four_mul_Δ_of_dvd_Ψ₂Sq_of_dvd_four_mul_Ψ₃ W (evalEval_ψ₂_sq W hEq).dvd ?_)
  exact sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃ W hns htor hsf hx hEq hκK

/-- *The discriminant companion from a uniform hypothesis.* The same conclusion, asking
squarefreeness at _every_ prime dividing $`\operatorname{addOrderOf}(2 \cdot P)` rather than at the
one branch the proof lands in.

That is strictly stronger, and it is the form a caller usually has, because it needs no knowledge of
which branch the order falls into. The bridge between the two is
{module}`TauCeti.Algebra.Squarefree`'s
{name}`Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree`, shared with
{name}`isInteger_or_order_two_of_torsion_of_squarefree` one file down, which this mirrors —
including its guard: the branch that $`2 < \operatorname{addOrderOf}(2 \cdot P)` excludes consumes
no squarefreeness, so requiring it there would exclude order-four points over a base in which $`2`
ramifies. -/
theorem evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_of_squarefree {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : 2 < addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf ((2 : ℕ) • Affine.Point.some _ _ hns) →
        Squarefree ((p : ℤ) : R))
    {x₀ y₀ : R} (hx : algebraMap R K x₀ = x) (hy : algebraMap R K y₀ = y) :
    W.ψ₂.evalEval x₀ y₀ = 0 ∨ W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * W.Δ :=
  evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ W hns htor
    (fun h2 ↦ Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree h2 (hsf h2)) hx hy

/-- *The discriminant companion over $`\mathbb{Q}`*: for an integral long Weierstrass model, a
torsion point with integral coordinates has $`\psi_2 = 0` there, or $`\psi_2^2` divides $`4\Delta`.
For a short model ($`a_1 = a_3 = 0`) {name}`ψ₂` is $`2y`, so this reads $`y = 0` or
$`4y^2 \mid 4\Delta`.

As with {name}`isInteger_or_order_two_of_torsion_rat`, no arithmetic hypothesis survives: over
$`\mathbb{Z}` every rational prime is squarefree, so the uniform hypothesis discharges outright. -/
theorem evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat {W : WeierstrassCurve ℤ} {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    {x₀ y₀ : ℤ} (hx : algebraMap ℤ ℚ x₀ = x) (hy : algebraMap ℤ ℚ y₀ = y) :
    W.ψ₂.evalEval x₀ y₀ = 0 ∨ W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * W.Δ :=
  evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_of_squarefree W hns htor
    (fun _ p hp _ ↦ by simpa using (Nat.prime_iff_prime_int.mp hp).squarefree) hx hy

/-- *The {name}`Ψ₃` divisibility over $`\mathbb{Q}`*: for an integral long Weierstrass model, a
torsion point over $`\mathbb{Q}` at which {name}`ψ₂` does not vanish, and a point $`(x_0, y_0)` of
the integral model with {lean}`x₀` over {lean}`x`, the square of $`\kappa = \psi_2(x_0, y_0)`
divides $`4\cdot\Psi_3(x_0)`.

As with {name}`evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat`, no arithmetic hypothesis survives:
over $`\mathbb{Z}` every rational prime is squarefree. -/
theorem sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃_rat {W : WeierstrassCurve ℤ} {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    {x₀ y₀ : ℤ} (hx : algebraMap ℤ ℚ x₀ = x) (hEq : W.toAffine.Equation x₀ y₀)
    (hκK : (W.baseChange ℚ).ψ₂.evalEval x y ≠ 0) :
    W.ψ₂.evalEval x₀ y₀ ^ 2 ∣ 4 * (W.Ψ₃).eval x₀ :=
  sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃ W hns htor
    (fun h2 ↦ Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree h2 fun _ hp _ ↦
      (Nat.prime_iff_prime_int.mp hp).squarefree) hx hEq hκK

end WeierstrassCurve
