/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Etale.Reduced
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of points of a zero-dimensional ideal

Let $`I` be an ideal of $`k[X_{\sigma}]` over a perfect field $`k` whose quotient
$`A = k[X_{\sigma}] / I` is finite-dimensional. Its points $`\operatorname{zeroLocus}(K, I)` in a
separably closed (for instance algebraically closed) extension $`K` of $`k` number exactly
$`\operatorname{finrank}(k, A)` if and only if $`I` is radical
({forward}`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical`).

A point $`a : \sigma \to K` of $`I` is the same as the $`k`-algebra map $`A \to K` sending the class
of $`X_i` to $`a(i)` ({name}`Ideal.zeroLocusEquivAlgHom`), so this is the count of points of a
finite algebra over a perfect field, {name}`TauCeti.card_algHom_eq_finrank_iff_isReduced`, applied
to $`A`, which is reduced exactly when $`I` is radical. Perfectness is needed: over
$`k = \mathbb{F}_2(t)` the prime ideal $`(X^2 + t)` has a two-dimensional quotient and a single
point over an algebraic closure.

## References

* B. Sturmfels, _Solving Systems of Polynomial Equations_, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1 (the related count of points with multiplicity).
-/

public section

namespace TauCeti

open MvPolynomial

/-- *A zero-dimensional ideal has as many points as the dimension of its quotient exactly when it is
radical.* Let {lean}`k` be a perfect field, {lean}`K` a separably closed field extending {lean}`k`,
and {lean}`I` an ideal of {lean}`MvPolynomial σ k` whose quotient is finite-dimensional over
{lean}`k`. The number of points of {lean}`I` with coordinates in {lean}`K` equals the dimension of
the quotient if and only if {lean}`I` is radical. -/
theorem card_zeroLocus_eq_finrank_iff_isRadical {σ k : Type*} [Field k] [PerfectField k]
    (K : Type*) [Field K] [IsSepClosed K] [Algebra k K] (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    Nat.card (zeroLocus K I) = Module.finrank k (MvPolynomial σ k ⧸ I) ↔ I.IsRadical := by
  rw [Nat.card_congr (Ideal.zeroLocusEquivAlgHom I), TauCeti.card_algHom_eq_finrank_iff_isReduced,
    Ideal.isRadical_iff_quotient_reduced]

end TauCeti
