/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.RingTheory.PowerSeries.InvOneSubPow

set_option doc.verso true

/-!
# Hilbert series of a symmetric algebra

The degree-$`n` part of the symmetric algebra of a finite free module of rank $`r` has rank
$`\left(\!\binom{r}{n}\!\right)`. Its Hilbert series is therefore $`(1 - t)^{-r}`, expressed using
Mathlib's unit {name}`PowerSeries.invOneSubPow` and by the denominator-cleared identity
$`\operatorname{Hilb}(\operatorname{Sym} M, t) \cdot (1 - t)^r = 1`.

The base is any commutative semiring satisfying the strong rank condition. The series
coefficients can lie in any commutative ring, independently of the base. In particular,
integer coefficients retain the dimensions over a field of positive characteristic.
Rank zero is included: its series is $`1`, with zero coefficients in positive degrees.

For polynomial functions on a vector space $`V`, apply the results to $`M = V^*`.
The denominator-cleared form combines with homogeneous regular-sequence quotient
formulas to compute coinvariant Hilbert series.

The coefficient calculation uses {name}`Module.Basis.symmetricAlgebraHomogeneous` and Mathlib's
{name (scope := "Mathlib.Data.Sym.Card")}`Sym.card_sym_eq_multichoose`; the series calculation is
{name}`PowerSeries.mk_multichoose_eq_invOneSubPow`.

## References

* R. P. Stanley, _Invariants of finite groups and their applications to combinatorics_,
  Bull. Amer. Math. Soc. (N.S.) *1* (1979), §§2–3.
-/

public section

namespace TauCeti.SymmetricAlgebra

variable (R M : Type*) [CommSemiring R] [StrongRankCondition R]
  [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- The Hilbert series of the symmetric algebra of a finite free module of rank $`r`
is the inverse of $`(1 - X)^r`. The coefficients may be taken independently of the base,
so taking them in $`\mathbb{Z}` retains ranks without reduction modulo the characteristic. -/
theorem mk_finrank_eq_invOneSubPow (S : Type*) [CommRing S] :
    PowerSeries.mk (fun n ↦ (Module.finrank R (homogeneousSubmodule R M n) : S)) =
      (PowerSeries.invOneSubPow S (Module.finrank R M) : PowerSeries S) := by
  simp_rw [finrank_homogeneousSubmodule]
  exact PowerSeries.mk_multichoose_eq_invOneSubPow S _

/-- The denominator-cleared Hilbert-series formula for a symmetric algebra. It is valid
over an arbitrary commutative coefficient ring, including integer coefficients when
the underlying module is over a field of positive characteristic. -/
theorem mk_finrank_mul_one_sub_X_pow (S : Type*) [CommRing S] :
    PowerSeries.mk (fun n ↦ (Module.finrank R (homogeneousSubmodule R M n) : S)) *
      (1 - PowerSeries.X) ^ Module.finrank R M = 1 := by
  rw [mk_finrank_eq_invOneSubPow,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  exact (PowerSeries.invOneSubPow S (Module.finrank R M)).val_inv

end TauCeti.SymmetricAlgebra
