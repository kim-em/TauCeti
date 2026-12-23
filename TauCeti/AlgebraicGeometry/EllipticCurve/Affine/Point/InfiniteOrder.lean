/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of infinite order, certified by reduction at two primes

Let $`A` be a Dedekind domain with fraction field $`F`, and let $`W` be an elliptic curve over $`F`
with good reduction at a height-one prime $`u` of $`A`, so that reduction of points is a group
homomorphism $`W(F) \to_{+} W_k(k)` to the points of the reduced curve. Reduction is injective on
the torsion of order prime to $`u` (Silverman AEC VII.3.1). So if a natural number
$`\mathcal{l} \notin u` divides the order of a torsion point $`P`, it also divides the order of the
reduction of $`P` ({forward}`WeierstrassCurve.Affine.Point.dvd_addOrderOf_reductionHom`).

This gives a finite certificate that a rational point has infinite order. Suppose $`P \ne 0`, that
$`p \in u` and $`q \in u'` for two primes $`u` and $`u'` of good reduction, and that the reductions
of $`P` are killed by $`m` and $`n` respectively. A prime $`\mathcal{l}` dividing the order of a
torsion point $`P` divides $`p \cdot m`: it divides $`p` when $`\mathcal{l} \in u`, and otherwise it
divides the order of the reduction, which divides $`m`. Likewise $`\mathcal{l} \mid q \cdot n`. So
when $`p \cdot m` and $`q \cdot n` are coprime, $`P` is not torsion
({forward}`WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_of_coprime`). For a curve over
$`\mathbb{Q}` this is a computation in two finite point groups $`W(\mathbb{F}_p)` and
$`W(\mathbb{F}_q)`, and a point of infinite order shows that the Mordell–Weil rank is positive.

Only the injectivity on torsion prime to the residue characteristic is used, which is why the
residue characteristics $`p` and $`q` enter the coprimality condition: torsion of $`p`-power order
may reduce to zero modulo $`u`.

## Main results

All results are in the namespace {name}`WeierstrassCurve.Affine.Point`.

* {forward (full := WeierstrassCurve.Affine.Point.dvd_addOrderOf_reductionHom)}`dvd_addOrderOf_reductionHom`:
  at good reduction, a natural number $`\mathcal{l} \notin u` dividing the order of a torsion point
  divides the order of its reduction.
* {forward (full := WeierstrassCurve.Affine.Point.prime_dvd_mul_of_dvd_addOrderOf)}`prime_dvd_mul_of_dvd_addOrderOf`:
  if $`p \in u` and the reduction of a torsion point $`P` is killed by $`m`, every prime dividing
  the order of $`P` divides $`p \cdot m`.
* {forward (full := WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_of_coprime)}`not_isOfFinAddOrder_of_coprime`:
  the two-prime certificate that a point has infinite order.

## Provenance

The two-prime certificate follows the lemma showing that a point whose reductions at two primes have
coprime orders has infinite order in Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, commit
[3bfe124][EllipticCurves-3bfe124]), [EllipticCurves/InfiniteOrder.lean][InfiniteOrder]. That version
assumes injectivity of reduction on all torsion, available when $`p \notin u^{p - 1}`, and asks only
that $`m` and $`n` be coprime. The version here uses injectivity on torsion prime to $`u` alone, so
the residue characteristics enter the coprimality condition, and it is derived from the
prime-by-prime statement
{forward (full := WeierstrassCurve.Affine.Point.prime_dvd_mul_of_dvd_addOrderOf)}`prime_dvd_mul_of_dvd_addOrderOf`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.3.1 and VIII.7.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-3bfe124]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/3bfe12446d7b2f5ac5c4ca138c932620fe24331c
[InfiniteOrder]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/3bfe12446d7b2f5ac5c4ca138c932620fe24331c/EllipticCurves/InfiniteOrder.lean
-/

public section

namespace WeierstrassCurve.Affine.Point

open IsDedekindDomain IsLocalRing

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F] [DecidableEq F]
  (u : HeightOneSpectrum A) {W : Affine F}

section Prime

variable [IsIntegral (u.valuation F).valuationSubring W]
  [(integralModel (u.valuation F).valuationSubring W).IsElliptic]
  [DecidableEq (ResidueField (u.valuation F).valuationSubring)]

/-- *At good reduction, reduction keeps the divisors $`\mathcal{l} \notin u` of the order of a
torsion point*: if a natural number $`\mathcal{l} \notin u` divides the order of a torsion point
{lean}`P`, it divides the order of the reduction of {lean}`P`. -/
theorem dvd_addOrderOf_reductionHom {P : W.Point} (hP : IsOfFinAddOrder P) {ℓ : ℕ}
    (hℓu : (ℓ : A) ∉ u.asIdeal) (hℓP : ℓ ∣ addOrderOf P) :
    ℓ ∣ addOrderOf (reductionHom (u.valuation F) P) := by
  -- `Q = (n / ℓ) • P` has order `ℓ`
  set Q := (addOrderOf P / ℓ) • P with hQ
  have hQo : addOrderOf Q = ℓ := addOrderOf_nsmul_addOrderOf_sub hP.addOrderOf_pos.ne' hℓP
  have hℓQ : ℓ • Q = 0 := hQo ▸ addOrderOf_nsmul_eq_zero Q
  -- reduction is injective on `ℓ`-torsion, so `Q` and its reduction have the same order
  have key : addOrderOf Q ∣ addOrderOf (reductionHom (u.valuation F) Q) :=
    addOrderOf_dvd_of_nsmul_eq_zero (eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero u hℓu
      (by rw [map_nsmul, addOrderOf_nsmul_eq_zero]) (by rw [smul_comm, hℓQ, smul_zero]))
  rw [hQo, hQ, map_nsmul] at key
  exact key.trans (addOrderOf_smul_dvd _)

/-- *The primes of the order of a torsion point, seen at one prime of good reduction*: if $`p \in u`
and the reduction of a torsion point {lean}`P` is killed by {lean}`m`, every prime dividing the
order of {lean}`P` divides $`p \cdot m`. -/
theorem prime_dvd_mul_of_dvd_addOrderOf {P : W.Point} (hP : IsOfFinAddOrder P) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓP : ℓ ∣ addOrderOf P) {p m : ℕ} (hp : (p : A) ∈ u.asIdeal)
    (hm : m • reductionHom (u.valuation F) P = 0) : ℓ ∣ p * m := by
  by_cases hℓu : (ℓ : A) ∈ u.asIdeal
  · -- `ℓ` and `p` both lie in `u`, so they are not coprime
    exact (by_contra fun h ↦ Ideal.IsPrime.notMem_of_isCoprime_of_mem
      ((hℓ.coprime_iff_not_dvd.mpr h).cast (R := A)) hℓu hp : ℓ ∣ p).mul_right m
  · exact ((dvd_addOrderOf_reductionHom u hP hℓu hℓP).trans
      (addOrderOf_dvd_of_nsmul_eq_zero hm)).mul_left p

end Prime

/-- *A point of infinite order, certified by reduction at two primes.* Let {lean}`u` and {lean}`u'`
be primes of good reduction for {lean}`W`, with $`p \in u` and $`q \in u'`, and let $`P \ne 0` be a
point whose reductions at {lean}`u` and {lean}`u'` are killed by {lean}`m` and {lean}`n`. If
$`p \cdot m` and $`q \cdot n` are coprime, {lean}`P` has infinite order. Over $`\mathbb{Q}`,
{lean}`p` and {lean}`q` are the residue characteristics and the hypotheses on {lean}`m` and
{lean}`n` are computations in the finite groups $`W(\mathbb{F}_p)` and $`W(\mathbb{F}_q)`. -/
theorem not_isOfFinAddOrder_of_coprime (u' : HeightOneSpectrum A)
    [IsIntegral (u.valuation F).valuationSubring W]
    [(integralModel (u.valuation F).valuationSubring W).IsElliptic]
    [DecidableEq (ResidueField (u.valuation F).valuationSubring)]
    [IsIntegral (u'.valuation F).valuationSubring W]
    [(integralModel (u'.valuation F).valuationSubring W).IsElliptic]
    [DecidableEq (ResidueField (u'.valuation F).valuationSubring)]
    {P : W.Point} (hP : P ≠ 0) {p q m n : ℕ} (hp : (p : A) ∈ u.asIdeal)
    (hq : (q : A) ∈ u'.asIdeal) (hmn : (p * m).Coprime (q * n))
    (hm : m • reductionHom (u.valuation F) P = 0)
    (hn : n • reductionHom (u'.valuation F) P = 0) : ¬IsOfFinAddOrder P := by
  intro hfin
  -- a prime factor of the order of `P` would divide both `p * m` and `q * n`
  have h1 : addOrderOf P ≠ 1 := fun h ↦ hP (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have hℓ := Nat.minFac_prime h1
  exact hℓ.not_dvd_one (hmn ▸ Nat.dvd_gcd
    (prime_dvd_mul_of_dvd_addOrderOf u hfin hℓ (Nat.minFac_dvd _) hp hm)
    (prime_dvd_mul_of_dvd_addOrderOf u' hfin hℓ (Nat.minFac_dvd _) hq hn))

end WeierstrassCurve.Affine.Point

end
