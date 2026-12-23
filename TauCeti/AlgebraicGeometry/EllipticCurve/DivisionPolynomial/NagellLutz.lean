/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Squarefree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic
public import TauCeti.RingTheory.Localization.NumDen
import scripts.DocRoles

set_option doc.verso true

/-!
# Nagell–Lutz integrality

Over $`\mathbb{Z}`, a nonzero torsion point of a Weierstrass curve has integral coordinates — unless
it has order exactly two, where the honest bound is that $`4x` and $`8y` are integral. Over the
fraction field $`K` of a general unique factorisation domain $`R` the same holds *given
squarefreeness of the right factor*: {name}`Squarefree` of $`2` in $`R` when $`4` divides the order,
or squarefreeness of an odd prime divisor of it. An arbitrary squarefree factor will not do — at
order $`6`, {lean}`Squarefree 2` supplies neither branch. That hypothesis is what the $`\mathbb{Z}`
statement discharges for free, and it is not removable in general. This file is the assembly:
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic` proves the cases
a squarefree hypothesis makes accessible, the descent file pulls a conclusion back from a multiple
of a point to the point itself, and what remains is the case analysis that connects them.

The split is on the order $`m` of the point, and $`m \ne 1`, $`m \ne 2` put it in the range where
Mathlib's {name}`Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt` applies: either $`4 \mid m`, or
$`m` has an odd prime factor $`p`. In the first case $`(m / 4) \cdot P` is killed by $`4` but not by
$`2` and the order-four theorem applies; in the second $`(m / p) \cdot P` is nonzero and killed by
$`p`, so the odd-index theorem does. Descent along $`m / 4` resp. $`m / p` returns the conclusion at
$`P`. The excluded case $`m = 2` *need not* be integral; there
{name (full := WeierstrassCurve.den_dvd_four_of_order_two)}`den_dvd_four_of_order_two` bounds the
denominator of $`x` instead, and $`\psi_2` vanishing bounds $`y`.

Squarefreeness is a hypothesis rather than a typeclass, and it is *guarded by $`m \ne 2`*. The
order-two disjunct needs none of it, and an unguarded hypothesis would be unsatisfiable *for
two-torsion points* over any $`R` in which $`2` ramifies —
$`\operatorname{Squarefree}(2 : \mathbb{Z}[i])` is false, since $`2 = -i(1 + i)^2`. Points of odd
order over such an $`R` are unaffected, since the hypothesis only ever concerns primes dividing that
point's own order; the guard is what keeps the order-two case usable rather than what rescues the
theorem. Over $`\mathbb{Z}` it costs nothing, which is why the specialisation below carries no
arithmetic hypothesis at all.

## Main results

* {forward}`WeierstrassCurve.isInteger_or_order_two_of_torsion`: the statement over a UFD $`R`. Its
  squarefreeness hypothesis is *guarded* by $`\operatorname{addOrderOf}(P) \ne 2` and asks only for
  the _one branch_ the proof consumes, not for every prime factor.
* {forward}`WeierstrassCurve.isInteger_or_order_two_of_torsion_of_squarefree`: the same conclusion
  from a _uniform_ hypothesis — squarefreeness at *every* prime factor of the order. That is
  strictly stronger, and therefore not weaker to prove; it is simply the form a caller usually
  already has, because it needs no knowledge of which branch the order falls into.
* {forward}`WeierstrassCurve.isInteger_or_order_two_of_torsion_rat`: the $`\mathbb{Z}`/$`\mathbb{Q}`
  specialisation, assuming only that the point is torsion.
* {forward}`WeierstrassCurve.isInteger_four_mul_x_and_eight_mul_y_of_order_two`: the order-two bound
  on its own, from a Jacobian two-torsion hypothesis and needing no squarefreeness at all.

## Provenance

Ported from J. Xu and D. K. Angdinata's AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0, [main @ 1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), from *two* files of
[projects/NagellLutz/LutzNagell/LutzNagellTheorem/](https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem),
both byte-identical at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb], verified by blob hash,
so the citations hold at either.

[PIDMain.lean](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean)
supplies the statement shape: the transfer of $`n \cdot P = 0` from affine to Jacobian points ([line
48](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L48)),
the existence of affine coordinates for a nonzero point ([line
60](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L60)),
integrality from an odd prime factor of the order ([line
83](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L83)),
integrality when $`4` divides the order ([line
110](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L110))
and the source's PID integrality theorem ([line
145](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L145)),
which is already stated over a general base in {name}`IsLocalization.IsInteger` terms.

[GeneralMain.lean](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralMain.lean)
supplies the order-two conclusion. Its general integrality theorem ([line
112](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralMain.lean#L112))
ends in $`4x, 8y` integral, which is the form proved here, where the PID theorem ends in the weaker
denominator bound $`\operatorname{den}(x) \mid 4`. That file states the theorem over $`\mathbb{Q}`
only, so
{forward (full := WeierstrassCurve.isInteger_or_order_two_of_torsion_rat)}`isInteger_or_order_two_of_torsion_rat`
is _its_ statement and
{forward (full := WeierstrassCurve.isInteger_or_order_two_of_torsion)}`isInteger_or_order_two_of_torsion`
generalises it.

Three adaptations. The base ring is a *UFD* rather than the source's principal ideal domain of
characteristic zero, matching
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic` — no ideal is
ever formed here, and {name}`CharZero` is unused. The squarefreeness hypothesis is *guarded by
$`\operatorname{addOrderOf}(P) \ne 2`*, which the source leaves unguarded; see the note above on why
an unguarded form is unsatisfiable over a ramifying base — for two-torsion points, that is; a point
of odd order never invokes {name}`Squarefree` of $`2` in $`R`. And the arithmetic of the case split
is *not ported at all*: both sources derive $`4 \mid m` from "no odd prime factor" by hand, roughly
a dozen lines each, but that is exactly Mathlib's
{name}`Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt`, so the split is one {tactic}`rcases`.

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

/-- *The odd branch.* If some odd prime {lean}`p` divides the order of a torsion point, both its
coordinates are integral.

Set $`k = \operatorname{ord} / p`; then $`k \cdot P` is nonzero of order exactly {lean}`p`, so the
odd-index theorem applies there, and integrality descends along $`k`. -/
-- Only `x'`-integrality is extracted at `k • P`: `isInteger_of_zsmul_isInteger` returns *both*
-- coordinates at `P` from the `x`-coordinate alone, so the source's `hy'_int` is not needed.
private lemma isInteger_of_odd_prime_factor {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hpm : p ∣ addOrderOf (Affine.Point.some _ _ hns))
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : Squarefree ((p : ℤ) : R)) :
    IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y := by
  have := IsDomain.of_faithfulSMul R K
  set P := Affine.Point.some _ _ hns
  -- `(m / p) • P` has order exactly `p`, by Mathlib's order-of-a-multiple lemma. Both facts the
  -- descent needs — nonvanishing, and being killed by `p` — read off that one equality.
  have hord : addOrderOf ((addOrderOf P / p) • P) = p :=
    addOrderOf_nsmul_addOrderOf_sub htor.addOrderOf_pos.ne' hpm
  have hQ_ne : (addOrderOf P / p) • P ≠ 0 := fun h ↦ by
    rw [h, addOrderOf_zero] at hord; exact hp.ne_one hord.symm
  have hpQ : p • ((addOrderOf P / p) • P) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp hord.dvd
  obtain ⟨x', y', hns', hQ_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_ne
  have hx' : IsLocalization.IsInteger R x' :=
    isInteger_x_of_odd_torsion_of_squarefree W hns'
      (Int.not_even_iff_odd.mpr ((Int.odd_natCast p).mpr (hp.odd_of_ne_two hodd)))
      (zsmul_fromAffine_eq_zero_iff.mpr (hQ_eq ▸ hpQ)) hsf
  exact isInteger_of_zsmul_isInteger W hns hns'
    (by rw [natCast_zsmul]; exact hQ_eq) hx'

/-- *The 2-primary branch.* If $`4` divides the order of a torsion point, both its coordinates
are integral.

Set $`k = \operatorname{ord} / 4`; then $`k \cdot P` is killed by $`4` but not by $`2`, so the
order-four theorem applies there, and integrality descends along $`k`. The hypothesis is exactly
$`4 \mid \operatorname{addOrderOf}(P)`; the order need not be a power of two, and $`12` is an
admissible case. -/
private lemma isInteger_of_four_dvd_order {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (h4 : 4 ∣ addOrderOf (Affine.Point.some _ _ hns))
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : Squarefree (2 : R)) :
    IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y := by
  have := IsDomain.of_faithfulSMul R K
  set P := Affine.Point.some _ _ hns
  -- As in the odd branch, one order equality from Mathlib supplies everything: `(m / 4) • P` has
  -- order exactly `4`, hence is nonzero, is killed by `4`, and is *not* killed by `2`.
  set Q := (addOrderOf P / 4) • P
  have hord : addOrderOf Q = 4 := addOrderOf_nsmul_addOrderOf_sub htor.addOrderOf_pos.ne' h4
  have hQ_ne : Q ≠ 0 := fun h ↦ by rw [h, addOrderOf_zero] at hord; omega
  have h4Q : (4 : ℕ) • Q = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord.dvd
  have h2Q_ne : (2 : ℕ) • Q ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) (addOrderOf_dvd_of_nsmul_eq_zero h)
    omega
  obtain ⟨x', y', hns', hQ_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_ne
  have hx' : IsLocalization.IsInteger R x' :=
    isInteger_x_of_order_four_of_squarefree W hns'
      (by exact_mod_cast zsmul_fromAffine_eq_zero_iff.mpr (hQ_eq ▸ h4Q))
      (fun h ↦ (hQ_eq ▸ h2Q_ne) (zsmul_fromAffine_eq_zero_iff.mp (by exact_mod_cast h))) hsf
  exact isInteger_of_zsmul_isInteger W hns hns'
    (by rw [natCast_zsmul]; exact hQ_eq) hx'

omit [DecidableEq K] in
/-- *The order-two exception.* A two-torsion point need not have integral coordinates, but
$`4x` and $`8y` are always integral. No squarefreeness is needed: the bound is a denominator
estimate, not a factorisation argument. -/
-- Three steps, none of which is a single existing lemma: `den_dvd_four_of_order_two` bounds the
-- denominator, `IsFractionRing.den_dvd_iff_isInteger_mul` turns that bound into integrality of
-- `algebraMap R K 4 * x` — note it is an **iff**, so `.mp` — and `map_ofNat` identifies that with
-- the numeral `4 * x`. The `y` half then needs `polynomialY` to vanish, which is `ψ₂` vanishing
-- rephrased through `ψ_two`.
-- The `omit` above: unlike the odd and order-four branches, this one never forms `n • P` in the
-- affine group, so it does not need the `DecidableEq K` they do — matching `Torsion/Basic.lean`,
-- which omits it on all four of its theorems.
theorem isInteger_four_mul_x_and_eight_mul_y_of_order_two {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (h2 : (2 : ℤ) • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) = 0) :
    IsLocalization.IsInteger R (4 * x) ∧ IsLocalization.IsInteger R (8 * y) := by
  have := IsDomain.of_faithfulSMul R K
  have hx : IsLocalization.IsInteger R (4 * x) := by
    have := IsFractionRing.den_dvd_iff_isInteger_mul.mp (den_dvd_four_of_order_two W hns h2)
    rwa [map_ofNat] at this
  refine ⟨hx, isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero W ?_ hx⟩
  -- `2 • P = 0` makes `ψ₂` vanish at `(x, y)`, and `ψ₂` *is* `polynomialY` for the base-changed
  -- curve — the rephrasing belongs here, in the consumer, not inside the `y`-bound lemma.
  have hψ := evalEval_ψ_eq_zero_of_zsmul_eq_zero (W.baseChange K) hns 2 h2
  rwa [WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂] at hψ

omit [UniqueFactorizationMonoid R] [IsFractionRing R K] in
/-- *A {name}`WeierstrassCurve.Affine.Point.some` point of order other than two has order above
two.* The arithmetic bridge from uniform to sharp squarefreeness is
{module}`TauCeti.Algebra.Squarefree`'s
{name}`Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree`, which asks for $`2 < n`; this
supplies that side condition, which is the only part of it specific to points. -/
private theorem two_lt_addOrderOf {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hord2 : addOrderOf (Affine.Point.some _ _ hns) ≠ 2) :
    2 < addOrderOf (Affine.Point.some _ _ hns) := by
  have hm_ne_one : addOrderOf (Affine.Point.some _ _ hns) ≠ 1 := fun h ↦
    Affine.Point.some_ne_zero hns (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hm_pos : 0 < addOrderOf (Affine.Point.some _ _ hns) := htor.addOrderOf_pos
  omega

/-- *Nagell–Lutz integrality.* A nonzero torsion point either has integral coordinates, or has
order exactly two, in which case $`4x` and $`8y` are integral.

The squarefreeness hypothesis is *guarded by $`\operatorname{addOrderOf}(P) \ne 2`*: the order-two
disjunct is proved by a denominator bound that needs no squarefreeness at all, and demanding it
there would make _the order-two case_ unusable over any {lean}`R` in which $`2` ramifies —
$`\mathbb{Z}[i]` has $`2 = -i(1+i)^2`, so $`\operatorname{Squarefree}(2 : \mathbb{Z}[i])` is false
and no two-torsion point could meet an unguarded hypothesis. Odd-order points over the same
{lean}`R` are unaffected. Over $`\mathbb{Z}` the guard costs nothing, since a rational prime is
squarefree there. -/
-- Case split on the order `m`, delegated to `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt`:
-- past `m = 1` and `m = 2` it gives `4 ∣ m` or an odd prime factor, which are exactly the two
-- branches above. Both sources derive that dichotomy by hand instead.
theorem isInteger_or_order_two_of_torsion {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : addOrderOf (Affine.Point.some _ _ hns) ≠ 2 →
      (4 ∣ addOrderOf (Affine.Point.some _ _ hns) ∧ Squarefree (2 : R)) ∨
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ addOrderOf (Affine.Point.some _ _ hns) ∧
          Squarefree ((p : ℤ) : R)) :
    (IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y)
    ∨ (addOrderOf (Affine.Point.some _ _ hns) = 2 ∧
        IsLocalization.IsInteger R (4 * x) ∧ IsLocalization.IsInteger R (8 * y)) := by
  set P := Affine.Point.some _ _ hns
  by_cases hord2 : addOrderOf P = 2
  · have h2P : (2 : ℕ) • P = 0 := by rw [← hord2]; exact addOrderOf_nsmul_eq_zero P
    exact Or.inr ⟨hord2, isInteger_four_mul_x_and_eight_mul_y_of_order_two W hns
      (zsmul_fromAffine_eq_zero_iff.mpr h2P)⟩
  rcases hsf hord2 with ⟨h4_dvd, hs2⟩ | ⟨p, hp, hp_ne_two, hpm, hsp⟩
  · exact Or.inl (isInteger_of_four_dvd_order W hns h4_dvd htor hs2)
  · exact Or.inl (isInteger_of_odd_prime_factor W hns hp hp_ne_two hpm htor hsp)

/-- *Nagell–Lutz integrality, in the form most callers want.* Same conclusion as
{name}`isInteger_or_order_two_of_torsion`, but asking for squarefreeness at _every_ prime factor of
the order rather than at the one branch the proof consumes.

That hypothesis is strictly stronger — only one branch is ever used — so it is not a weaker thing to
prove. It is exported because it is usually the one a caller already has: establishing it needs no
knowledge of which branch the order falls into, whereas the sharp form does. Both are exported for
that reason, bridged by {module}`TauCeti.Algebra.Squarefree`'s
{name}`Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree`. The guard
$`\operatorname{addOrderOf}(P) \ne 2` is on both: the order-two disjunct is proved without
squarefreeness, and requiring it there would make the statement vacuous over a base in which $`2`
ramifies. -/
theorem isInteger_or_order_two_of_torsion_of_squarefree {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hsf : addOrderOf (Affine.Point.some _ _ hns) ≠ 2 →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf (Affine.Point.some _ _ hns) →
        Squarefree ((p : ℤ) : R)) :
    (IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y)
    ∨ (addOrderOf (Affine.Point.some _ _ hns) = 2 ∧
        IsLocalization.IsInteger R (4 * x) ∧ IsLocalization.IsInteger R (8 * y)) :=
  isInteger_or_order_two_of_torsion W hns htor fun hord2 ↦
    Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree
      (two_lt_addOrderOf W hns htor hord2) (hsf hord2)

/-- *Nagell–Lutz over $`\mathbb{Q}`*: for an integral long Weierstrass
model, a nonzero torsion point has integral coordinates unless it has order exactly $`2`, where the
honest bound is $`4x, 8y \in \mathbb{Z}`.

No squarefreeness hypothesis survives here. Over $`\mathbb{Z}` a rational prime *is* squarefree, so
the guard in the general statement discharges outright — which is why that statement carries the
hypothesis rather than a {name}`CharZero`/unramified typeclass: the generality is free at
$`\mathbb{Z}` and only costs something over rings where a rational prime ramifies. -/
theorem isInteger_or_order_two_of_torsion_rat {W : WeierstrassCurve ℤ} {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns)) :
    (IsLocalization.IsInteger ℤ x ∧ IsLocalization.IsInteger ℤ y)
    ∨ (addOrderOf (Affine.Point.some _ _ hns) = 2 ∧
        IsLocalization.IsInteger ℤ (4 * x) ∧ IsLocalization.IsInteger ℤ (8 * y)) :=
  -- Over `ℤ` every rational prime is squarefree, so the convenient form is free; the sharp form
  -- the theorem takes then follows by `Nat.four_dvd_or_exists_odd_prime_and_dvd_of_squarefree`.
  isInteger_or_order_two_of_torsion_of_squarefree W hns htor fun _ p hp _ ↦ by
    simpa using (Nat.prime_iff_prime_int.mp hp).squarefree

end WeierstrassCurve
