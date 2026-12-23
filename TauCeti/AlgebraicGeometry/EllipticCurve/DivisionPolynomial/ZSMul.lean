/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul.Universal
-- Proof-only: the elementary order-two criterion `P + P = 0 ↔ ψ₂(x, y) = 0`, from which the
-- `addOrderOf` form below is derived.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
-- Proof-only: the two evaluation bridges `ψₙ = Ψₙ` and `Ψₙ ² = ΨSqₙ` on the curve, which turn the
-- `ψ`-vanishing criterion below into one on `ΨSqₙ`.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates of scalar multiplication through the division polynomials

{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul.Universal` proves two
kinds of statement on the universal curve. Over
{name (full := WeierstrassCurve.Universal.Field)}`Universal.Field`,
{name (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_eq_smulField)}`Universal.Jacobian.zsmul_point_eq_smulField`
identifies the point class of $`n \cdot (X, Y)` with the class of the triple
$`(\varphi_n : \omega_n : \psi_n)` of division polynomials. Over
{name (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring`,
{name (full := WeierstrassCurve.Universal.Jacobian.dblXYZ_smulRing)}`dblXYZ_smulRing` and
{name (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulRing)}`addXYZ_smulRing` are equalities
of triples: Mathlib's Jacobian doubling formula carries the triple at $`n` to the triple at $`2n`,
and its addition formula carries the triples at $`m` and $`n` to the triple at $`n + m` scaled by
$`\psi_{n-m}`. This file specializes those two ring identities to a point of a concrete curve.

A point $`(x, y)` on a curve $`W` over any commutative ring induces
{name (full := WeierstrassCurve.Universal.ringEval)}`Universal.ringEval`, and
{forward (full := WeierstrassCurve.Universal.ringEval_comp_smulRing)}`ringEval_comp_smulRing` says
it carries the universal triple to {forward}`WeierstrassCurve.smulEval` at $`W`, $`x`, $`y`, $`n`,
the division polynomials of $`W` evaluated at $`(x, y)`. The doubling and addition identities
therefore hold for $`W` at $`(x, y)`, the negation rule
{forward (full := WeierstrassCurve.smulEval_neg)}`smulEval_neg` holds by direct computation, and
feeding them to an even-odd induction proves
*{forward (full := WeierstrassCurve.zsmul_point_eq_smulEval)}`zsmul_point_eq_smulEval`*: over a
field, $`n \cdot (x, y)` has Jacobian coordinates $`(\varphi_n(x,y) : \omega_n(x,y) : \psi_n(x,y))`,
for every $`n` and with no hypothesis on the characteristic. That is the statement the Nagell–Lutz
layer consumes.

## Main definitions

* {forward}`WeierstrassCurve.smulEval`: the triple $`(\varphi_n, \omega_n, \psi_n)` for a concrete
  curve $`W`, evaluated at a point $`(x, y)` of the affine plane over any commutative ring.

## Main results

* {forward}`WeierstrassCurve.Universal.ringEval_comp_smulRing`:
  {forward (full := WeierstrassCurve.smulEval)}`smulEval` is the specialization of
  {name (full := WeierstrassCurve.Universal.Jacobian.smulRing)}`smulRing` along the homomorphism a
  point of $`W` induces — the bridge from the universal identities to a concrete curve, and what
  {forward (full := WeierstrassCurve.dblXYZ_smulEval)}`dblXYZ_smulEval` and
  {forward (full := WeierstrassCurve.addXYZ_smulEval)}`addXYZ_smulEval` are proved through.
* {forward}`WeierstrassCurve.zsmul_point_eq_smulEval`: *the headline*. Over a field,
  $`n \cdot (x, y)` in Jacobian coordinates is $`(\varphi_n(x,y) : \omega_n(x,y) : \psi_n(x,y))`,
  for every nonsingular $`(x, y)` and every $`n`.
* {forward}`WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero`: *the converse* — a vanishing
  $`\psi_n` at a nonsingular point forces $`n \cdot P = 0`. Unrestricted in $`n`, and so an
  annihilation statement rather than a torsion one: at $`n = 0` both sides hold of every point.
* {forward}`WeierstrassCurve.eval_preΨ_eq_zero_of_zsmul_eq_zero` and
  {forward}`WeierstrassCurve.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd`: the same criterion on
  $`\operatorname{pre\Psi}_n`, the univariate factor of $`\psi_n`. A point killed by $`n` but not by
  $`2` has $`\operatorname{pre\Psi}_n` vanishing at its abscissa; at odd $`n` this is an equivalence
  and the $`2`-torsion exclusion is not needed.
* {forward}`WeierstrassCurve.addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero`: the characterisation of
  two-torsion, $`\operatorname{addOrderOf}(P) = 2 \leftrightarrow \psi_2(x, y) = 0`, read off from
  the doubling formula through
  {name (full := WeierstrassCurve.Affine.Point.some_add_self_eq_zero_iff)}`Affine.Point.some_add_self_eq_zero_iff`.
  Its contrapositive is what discharges the {name}`addOrderOf` $`\ne 2` guard the Nagell–Lutz
  theorems carry.
* {forward}`WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero`,
  {forward}`WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero`: $`\psi_2` and $`\Psi_3` vanish at a
  nonsingular affine point exactly when $`2 \cdot P = 0`, respectively $`3 \cdot P = 0`.

## Provenance

Ported from J. Xu and D. K. Angdinata's [projects/NagellLutz/LutzNagell/ZSMul.lean][ZSMul] in
AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0,
branch main at commit 1c1c74664e40071c2c2165bc55ca2616a67ccd6b), whose earlier part is ported in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul.Universal`. This file
ports {forward (full := WeierstrassCurve.smulEval)}`smulEval` ([:560][ZSMul-560]),
{forward (full := WeierstrassCurve.Universal.ringEval_comp_smulRing)}`ringEval_comp_smulRing`
([:566][ZSMul-566]), {forward (full := WeierstrassCurve.dblXYZ_smulEval)}`dblXYZ_smulEval`
([:577][ZSMul-577]), {forward (full := WeierstrassCurve.addXYZ_smulEval)}`addXYZ_smulEval`
([:581][ZSMul-581]) and the source's headline theorem ([:599][ZSMul-599]), the last under the name
{forward (full := WeierstrassCurve.zsmul_point_eq_smulEval)}`zsmul_point_eq_smulEval` because its
conclusion is about the {name (full := WeierstrassCurve.Jacobian.Point.point)}`point` projection.
{forward (full := WeierstrassCurve.Universal.ringEval_comp_smulRing)}`ringEval_comp_smulRing` is
placed in the Universal namespace rather than at {name}`WeierstrassCurve` level as upstream, beside
the rest of the {name (full := WeierstrassCurve.Universal.ringEval)}`ringEval` API in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Universal`. The source's counterpart lemma about
the curve ring is this repository's
{name (full := WeierstrassCurve.Universal.map_ringEval)}`map_ringEval`.

Not ported: the source's evaluation lemma for $`\psi` ([:572][ZSMul-572]), the third coordinate of
{forward (full := WeierstrassCurve.Universal.ringEval_comp_smulRing)}`ringEval_comp_smulRing`, which
is a local {tactic}`have` in its one use in
{forward (full := WeierstrassCurve.addXYZ_smulEval)}`addXYZ_smulEval`; and the three
$`{}_1`-suffixed adjacent-index lemmas ([:539][ZSMul-539], [:546][ZSMul-546], [:589][ZSMul-589]),
each its parent at $`n = m + 1` (respectively
{name (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulField)}`addXYZ_smulField`,
{name (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulRing)}`addXYZ_smulRing` and
{forward (full := WeierstrassCurve.addXYZ_smulEval)}`addXYZ_smulEval`), where the scaling factor is
$`\psi_1 = 1`.

[ZSMul]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[ZSMul-560]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L560
[ZSMul-566]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L566
[ZSMul-577]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L577
[ZSMul-581]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L581
[ZSMul-599]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L599
[ZSMul-572]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L572
[ZSMul-539]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L539
[ZSMul-546]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L546
[ZSMul-589]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L589
-/

public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

open Universal WeierstrassCurve.Jacobian

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x y : R}

variable (x y) in
/-- The division polynomials of {lean}`W` evaluated at a point $`(x, y)`, as a Jacobian triple
$`(\varphi_n(x,y), \omega_n(x,y), \psi_n(x,y))`. The definition needs only a commutative ring. *Over
a field*, and for a nonsingular $`(x, y)`, these are the Jacobian coordinates of $`n \cdot (x, y)` —
that reading is {forward}`zsmul_point_eq_smulEval` below, which assumes {forward_lean}`[Field F]`,
and it is not claimed over a general {lean}`R`. -/
abbrev smulEval (n : ℤ) : Fin 3 → R := evalEval x y ∘ ![W.φ n, W.ω n, W.ψ n]

/-- {name}`smulEval` at $`0` is $`(1, 1, 0)`, the Jacobian triple of the point at infinity. -/
@[simp] lemma smulEval_zero : smulEval W x y 0 = ![1, 1, 0] := by
  simp [smulEval, comp_fin3, evalEval]

/-- {name}`smulEval` at $`1` is $`(x, y, 1)`: the point $`(x, y)` itself, in Jacobian coordinates.
-/
@[simp] lemma smulEval_one : smulEval W x y 1 = ![x, y, 1] := by
  simp [smulEval, comp_fin3, evalEval]

variable {W} (eqn : Affine.Equation W x y)

namespace Universal

/-- *{name}`smulEval` is the specialization of
{name (full := WeierstrassCurve.Universal.Jacobian.smulRing)}`smulRing`*: the universal triple
$`(\varphi_n, \omega_n, \psi_n)`, pushed along the homomorphism a point of {lean}`W` induces, is
that point's evaluated triple. This is what turns each identity over {name}`curveRing` into the same
identity for {lean}`W` at $`(x, y)`. -/
@[simp] lemma ringEval_comp_smulRing (n : ℤ) :
    ringEval eqn ∘ Jacobian.smulRing n = smulEval W x y n := by
  -- Coordinatewise, each coordinate being `ringEval_mk` followed by the matching `evalEval_*`.
  -- `fin_cases` leaves the index as `⟨i, ⋯⟩` rather than a numeral, so `simp only` with explicit
  -- `Matrix.cons_val_*` lemmas cannot match it; the default `simp` set reduces it through the
  -- `Fin.reduceFinMk` simproc, and the three coordinates then close uniformly.
  funext i
  fin_cases i <;> simp [Jacobian.smulRing, smulEval, evalEval_φ, evalEval_ω, evalEval_ψ]

end Universal

/-- *{name}`smulEval` at $`-n`*: negating the index negates the triple, in the same
$`(-1) \cdot \operatorname{neg}` form as
{name (full := WeierstrassCurve.Universal.Jacobian.smulPoly_neg)}`smulPoly_neg`,
{name (full := WeierstrassCurve.Universal.Jacobian.smulRing_neg)}`smulRing_neg` and
{name (full := WeierstrassCurve.Universal.Jacobian.smulField_neg)}`smulField_neg`. This is an
identity of polynomial evaluations and needs no equation on $`(x, y)`. -/
@[simp] lemma smulEval_neg (n : ℤ) :
    smulEval W x y (-n) = (-1 : R) • Jacobian.neg W (smulEval W x y n) := by
  funext i
  fin_cases i <;> simp [smulEval, smul_fin3, Jacobian.neg, Jacobian.negY]; ring

include eqn in
/-- *The doubling formula for a concrete curve*:
{name (full := WeierstrassCurve.Universal.Jacobian.dblXYZ_smulRing)}`dblXYZ_smulRing` specialized
along the point $`(x, y)` of {lean}`W`. -/
lemma dblXYZ_smulEval (n : ℤ) : dblXYZ W (smulEval W x y n) = smulEval W x y (2 * n) := by
  simp_rw [← Universal.ringEval_comp_smulRing eqn, ← Jacobian.dblXYZ_smulRing, ← map_dblXYZ,
    map_ringEval]

include eqn in
/-- *The addition formula for a concrete curve*:
{name (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulRing)}`addXYZ_smulRing` specialized
along $`(x, y)`, scaling factor and all. -/
lemma addXYZ_smulEval (m n : ℤ) :
    addXYZ W (smulEval W x y m) (smulEval W x y n) =
      evalEval x y (W.ψ (n - m)) • smulEval W x y (n + m) := by
  -- The scaling factor is a bare `ψ`, not a triple, so it needs the third coordinate of
  -- `ringEval_comp_smulRing` on its own — `congr_fun … 2` is that projection. Kept as a local
  -- `have` rather than a named lemma: this is its only use.
  have hψ : ∀ k : ℤ, Universal.ringEval eqn (AdjoinRoot.mk _ (curve.ψ k)) = evalEval x y (W.ψ k) :=
    fun k ↦ congr_fun (Universal.ringEval_comp_smulRing eqn k) 2
  simp_rw [← Universal.ringEval_comp_smulRing eqn, ← hψ]
  rw [← comp_smul, ← Jacobian.addXYZ_smulRing, ← map_addXYZ]
  simp_rw [map_ringEval]

end WeierstrassCurve

namespace WeierstrassCurve

open Universal WeierstrassCurve.Jacobian

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- *The integer multiples of a nonsingular rational point are given by the division polynomials.*
For every {lean}`n`, the Jacobian coordinates of $`n \cdot (x, y)` on a Weierstrass curve over a
field are $`(\varphi_n(x,y) : \omega_n(x,y) : \psi_n(x,y))`.

Stated for a nonsingular $`(x, y)` on a curve over a field, with no hypothesis on {lean}`n` and none
on the characteristic. -/
-- This is the theorem the whole universal development exists to prove, and it holds that
-- generally because its ingredients do: the doubling, addition and negation identities the
-- induction consumes are equalities in the universal coordinate ring `Universal.Ring` —
-- polynomials in `A₁,⋯,A₆,X,Y` taken modulo the Weierstrass polynomial — and specialize along
-- `ringEval` to any point on any curve. Only the third coordinates (`dblZ_smulPoly`,
-- `addZ_smulPoly`) and the negation rule `smulPoly_neg` hold already over `Poly`, before that
-- quotient. The theorem is an induction over those identities, not a specialization of one.
-- Even-odd strong induction on `n ≥ 0`, then `Int.negInduction` for the sign. The base cases
-- `n = 0` and `n = 1` are `(1 : 1 : 0)` and `(x : y : 1)`. The even step writes `2 * (m + 1) • P`
-- through Mathlib's `add_self` and `dblXYZ_smulEval`; the odd step writes
-- `(m + 1) • P + (m + 2) • P` through `add_of_not_equiv` and `addXYZ_smulEval`. The two
-- summands are distinct because their difference is `P`, which is a nonzero affine point — not
-- because `P` is non-torsion, which this theorem does not assume. The negative case rescales by
-- `-1`, which is `smulRing_neg` specialized along the point.
theorem zsmul_point_eq_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    (n • Point.fromAffine (Affine.Point.some _ _ h)).point = ⟦smulEval W x y n⟧ := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _ | _ | n := n
    · rw [Nat.cast_zero, zero_smul, smulEval_zero]
      rfl
    · rw [Nat.cast_one, one_smul, smulEval_one]
      rfl
    obtain ⟨n, rfl | rfl⟩ := n.even_or_odd'
    · rw [show (2 * n + 1 + 1 : ℕ) = 2 * (n + 1) by omega, Nat.cast_mul, mul_smul, natCast_zsmul,
        two_nsmul, Point.add_point, ih _ (by omega), addMap_eq, add_self, dblXYZ_smulEval h.1]
      rfl
    · rw [show 2 * n + 1 + 1 + 1 = (n + 1) + (n + 1 + 1) by omega, Nat.cast_add, add_smul]
      have hne : (↑(n + 1) : ℤ) • Point.fromAffine (Affine.Point.some _ _ h) ≠
          (↑(n + 1 + 1) : ℤ) • Point.fromAffine (Affine.Point.some _ _ h) := by
        rw [ne_comm, ← sub_ne_zero, ← sub_smul]
        push_cast
        simp only [add_sub_cancel_left, one_smul]
        exact Point.fromAffine_some_ne_zero h
      have hnequiv : ¬ (smulEval W x y ↑(n + 1) ≈ smulEval W x y ↑(n + 1 + 1)) := by
        intro hequiv
        refine hne (Point.ext_iff.mpr ?_)
        rw [ih (n + 1) (by omega), ih (n + 1 + 1) (by omega)]
        exact Quotient.sound hequiv
      have hcast : ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      -- `addXYZ_smulEval` at the adjacent indices scales by `ψ` of the gap, which is `ψ 1 = 1`;
      -- the three rewrites after it discharge that factor.
      rw [Point.add_point, ih (n + 1) (by omega), ih (n + 1 + 1) (by omega), addMap_eq,
        add_of_not_equiv hnequiv, hcast, addXYZ_smulEval h.1, add_sub_cancel_left,
        WeierstrassCurve.ψ_one, Polynomial.evalEval_one, one_smul]
      congrm(⟦W.smulEval x y ?_⟧)
      ring
  | neg ih n =>
    simp_rw [_root_.neg_smul, Point.neg_point, ih n, eq_comm]
    refine Quotient.sound ⟨-1, ?_⟩
    simp_rw [smulEval_neg]
    rfl

/-- The coordinate triple $`(\varphi_n : \omega_n : \psi_n)` evaluated at a nonsingular affine point
is a nonsingular Jacobian point. It is $`n \cdot P` written in coordinates, and a point of the curve
is nonsingular by construction. -/
theorem nonsingular_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    Jacobian.Nonsingular W.toAffine.toJacobian (smulEval W x y n) := by
  rw [← Jacobian.nonsingularLift_iff, ← zsmul_point_eq_smulEval W h n]
  exact (n • Jacobian.Point.fromAffine (Affine.Point.some _ _ h)).nonsingular

/-- *A root of $`\psi_n` is annihilated by {lean}`n`*, the converse of
{forward}`evalEval_ψ_eq_zero_of_zsmul_eq_zero`. If $`\psi_n` vanishes at $`P` then $`n \cdot P = 0`.

Stated as annihilation rather than torsion, and deliberately left unrestricted in {lean}`n`. At
$`n = 0` it is tautological on both sides — $`\psi_0 = 0` vanishes at every point and
$`0 \cdot P = 0` for every $`P` — so that case exhibits no torsion and the equation carries no
content there. Genuine torsion at an index needs $`n \ne 0` in addition. -/
-- Same mechanism as the forward direction, read the other way: `zsmul_point_eq_smulEval` presents
-- `n • P` as the Jacobian class of `(φₙ(x,y) : ωₙ(x,y) : ψₙ(x,y))`, and a nonsingular class whose
-- `Z`-coordinate vanishes is the point at infinity.
theorem zsmul_eq_zero_of_evalEval_ψ_eq_zero {x y : F}
    (hns : W.toAffine.Nonsingular x y) (n : ℤ) (hψ : (W.ψ n).evalEval x y = 0) :
    n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0 := by
  have heval := zsmul_point_eq_smulEval W hns n
  rw [Jacobian.Point.ext_iff, heval, Jacobian.Point.zero_point]
  exact Quotient.sound (Jacobian.equiv_zero_of_Z_eq_zero (nonsingular_smulEval W hns n) hψ)

/-- *A torsion point is a root of its division polynomial.* If $`n \cdot P = 0` in the Jacobian
point group, then $`\psi_n` vanishes at $`P`.

This is where {name}`zsmul_point_eq_smulEval` is consumed: it identifies $`n \cdot P` with the class
of $`(\varphi_n(x,y) : \omega_n(x,y) : \psi_n(x,y))`, and a Jacobian class is the point at infinity
exactly when its $`Z`-coordinate vanishes. -/
theorem evalEval_ψ_eq_zero_of_zsmul_eq_zero {x y : F}
    (hns : W.toAffine.Nonsingular x y) (n : ℤ)
    (htors : n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0) :
    (W.ψ n).evalEval x y = 0 := by
  have heval := zsmul_point_eq_smulEval W hns n
  have hzero := Jacobian.Point.zero_point (W' := W.toJacobian)
  rw [Jacobian.Point.ext_iff] at htors
  rw [heval, hzero] at htors
  exact (Jacobian.Z_eq_zero_of_equiv (Quotient.exact htors)).mpr rfl

/-- *A point is {lean}`n`-torsion exactly when $`\operatorname{\Psi Sq}_n` vanishes at its
abscissa.*

$`\operatorname{\Psi Sq}_n` is the square of $`\Psi_n`, which on the curve is $`\psi_n`, so this is
the $`\psi`-criterion above read through the two evaluation bridges. Both directions hold pointwise,
for a supplied {lean}`y` completing {lean}`x` to a point: no closure assumption is needed, because
the point is given rather than produced, and no ellipticity, because neither bridge uses it. -/
-- Not `@[simp]`: the left-hand side determines `x` but not `y`, which the right-hand side needs
-- to name the point, so `simpNF` rejects the attribute as one `simp` could never apply.
theorem eval_ΨSq_eq_zero_iff_zsmul_eq_zero {x y : F} (hns : W.toAffine.Nonsingular x y) (n : ℤ) :
    (W.ΨSq n).eval x = 0 ↔ n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0 := by
  rw [← evalEval_Ψ_sq_eq_eval_ΨSq W hns.left n, ← evalEval_ψ_eq_evalEval_Ψ W hns.left n,
    pow_eq_zero_iff two_ne_zero]
  exact ⟨zsmul_eq_zero_of_evalEval_ψ_eq_zero W hns n,
    evalEval_ψ_eq_zero_of_zsmul_eq_zero W hns n⟩

/-- *At odd {lean}`n`, a point is {lean}`n`-torsion exactly when $`\operatorname{pre\Psi}_n`
vanishes at its abscissa.* At odd {lean}`n` the factor {name}`Ψ₂Sq` is absent from
$`\operatorname{\Psi Sq}_n = \operatorname{pre\Psi}_n^2 \cdot \Psi_2\mathrm{Sq}`, so
$`\operatorname{pre\Psi}_n` carries the whole criterion {name}`eval_ΨSq_eq_zero_iff_zsmul_eq_zero`.
-/
-- Not `@[simp]`, for the same reason as `eval_ΨSq_eq_zero_iff_zsmul_eq_zero`.
theorem eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd {n : ℤ} (hodd : ¬Even n) {x y : F}
    (hns : W.toAffine.Nonsingular x y) :
    (W.preΨ n).eval x = 0 ↔ n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0 := by
  rw [← eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns n, ΨSq, ite_eq_right hodd, mul_one, eval_pow,
    pow_eq_zero_iff two_ne_zero]

/-- *A point killed by {lean}`n` but not by $`2` has $`\operatorname{pre\Psi}_n` vanishing at its
abscissa.* At odd {lean}`n` this is {name}`eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd`; at even
{lean}`n`, $`\psi_n = \operatorname{pre\Psi}_n \cdot \psi_2` on the curve, and {name}`ψ₂` vanishes
only on the $`2`-torsion. -/
theorem eval_preΨ_eq_zero_of_zsmul_eq_zero {n : ℤ} {x y : F} (hns : W.toAffine.Nonsingular x y)
    (htors : n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0)
    (h2ne : (2 : ℤ) • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) ≠ 0) :
    (W.preΨ n).eval x = 0 := by
  by_cases heven : Even n
  · have hψ := evalEval_ψ_eq_zero_of_zsmul_eq_zero W hns n htors
    rw [evalEval_ψ_eq_evalEval_Ψ W hns.left n, _root_.WeierstrassCurve.Ψ,
      ite_eq_left heven, evalEval_mul, evalEval_C] at hψ
    exact (mul_eq_zero.mp hψ).resolve_right fun hψ₂ ↦
      h2ne (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hns 2 (by rwa [ψ_two]))
  · exact (eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd W heven hns).mpr htors

/-- *Torsion transports between the affine and Jacobian point groups.* $`n \cdot P = 0` affinely,
with $`n : \mathbb{N}`, is the same statement as $`(n : \mathbb{Z}) \cdot P = 0` on the Jacobian
side.

Stated as an *iff* because both directions are wanted: {name}`addOrderOf` is $`\mathbb{N}`-valued
and affine while the theorems above take their torsion hypothesis on
{name}`Jacobian.Point.fromAffine`, so a vanishing statement travels forwards and a non-vanishing one
backwards. The proof is the additive equivalence alone, so {lean}`P` ranges over every affine point,
the point at infinity included.

The integer-scalar form {name}`zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero` is the one this rests on;
the $`\mathbb{N}`-cast reading below is its specialisation, and is what a consumer holding an
$`\mathbb{N}`-torsion hypothesis wants.

*Not a {tactic}`simp` lemma.* Its left-hand side is not in simp normal form: {name}`natCast_zsmul`
rewrites $`(n : \mathbb{Z}) \cdot Q` to $`n \cdot Q`, so tagging it {attr}`@[simp]` fails
{name}`Batteries.Linter.simpNF`. The $`\mathbb{Z}`-cast orientation is nevertheless the useful one,
because every consumer's torsion hypothesis is a $`\mathbb{Z}`-scalar multiple; stating it in
$`\mathbb{N}`-normal form would only move the cast to each call site. -/
lemma zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero [DecidableEq F] {E : WeierstrassCurve F}
    {P : Affine.Point E.toAffine} {n : ℤ} :
    n • Jacobian.Point.fromAffine P = 0 ↔ n • P = 0 := by
  -- `fromAffine` is the `invFun` field of `toAffineAddEquiv`, so the two agree definitionally —
  -- but `toAffineAddEquiv` is a plain `noncomputable def`, so `simp` cannot unfold it at
  -- reducible transparency. Rewrite into equiv form first.
  rw [← Jacobian.Point.toAffineAddEquiv_symm_apply,
    ← map_zsmul (Jacobian.Point.toAffineAddEquiv E).symm, AddEquiv.map_eq_zero_iff]

lemma zsmul_fromAffine_eq_zero_iff [DecidableEq F] {E : WeierstrassCurve F}
    {P : Affine.Point E.toAffine} {n : ℕ} :
    (n : ℤ) • Jacobian.Point.fromAffine P = 0 ↔ n • P = 0 := by
  rw [zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]

/-- *Two-torsion is exactly the vanishing of {name}`ψ₂`.* For a nonsingular affine point, having
order two and {name}`ψ₂` vanishing there are the same condition. This is
{name}`Affine.Point.some_add_self_eq_zero_iff` ($`P + P = 0 \leftrightarrow \psi_2(x, y) = 0`, from
the doubling formula) read through {name}`addOrderOf`: a
{name (full := WeierstrassCurve.Affine.Point.some)}`some` point is never $`0`, so $`2 \cdot P = 0`
means order exactly $`2`.

Stated over the point's own field, with no arithmetic on the coefficients: consumers working over
a fraction field transport their hypothesis across {name}`algebraMap` at the call site.

*Not a {tactic}`simp` lemma.* Neither side is a normal form the other should rewrite towards, and
both directions are wanted — the $`\ne`-form below is what discharges Nagell–Lutz's guard, while the
$`= 2` direction is what an order computation wants. -/
theorem addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) :
    addOrderOf (Affine.Point.some _ _ hns) = 2 ↔ W.ψ₂.evalEval x y = 0 := by
  rw [ψ₂, ← Affine.Point.some_add_self_eq_zero_iff hns, ← two_nsmul]
  exact ⟨fun h ↦ h ▸ addOrderOf_nsmul_eq_zero _,
    fun h ↦ addOrderOf_eq_prime h (Affine.Point.some_ne_zero hns)⟩

/-- *{name}`ψ₂` vanishes exactly at the points killed by $`2`.* This is
{name}`Affine.Point.some_add_self_eq_zero_iff` with $`P + P` read as $`2 \cdot P`. -/
theorem evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) :
    W.ψ₂.evalEval x y = 0 ↔ 2 • Affine.Point.some _ _ hns = 0 := by
  rw [ψ₂, ← Affine.Point.some_add_self_eq_zero_iff hns, two_nsmul]

/-- *{name}`Ψ₃` vanishes exactly at the abscissae of the points killed by $`3`.* This is
{name}`eval_ΨSq_eq_zero_iff_zsmul_eq_zero` at $`n = 3`, where
$`\operatorname{\Psi Sq}_3 = \Psi_3^2`. -/
theorem eval_Ψ₃_eq_zero_iff_nsmul_eq_zero [DecidableEq F] {x y : F}
    (hns : W.toAffine.Nonsingular x y) :
    W.Ψ₃.eval x = 0 ↔ 3 • Affine.Point.some _ _ hns = 0 := by
  rw [← pow_eq_zero_iff two_ne_zero, ← Polynomial.eval_pow, ← ΨSq_three,
    eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns, zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
    ofNat_zsmul]

end WeierstrassCurve
