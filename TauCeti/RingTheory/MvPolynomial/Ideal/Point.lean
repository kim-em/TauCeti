/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Nullstellensatz
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideals of rational points

For a rational point $`a : \sigma \to k` of affine space over a field $`k`, the vanishing ideal
{name}`MvPolynomial.vanishingIdeal` of $`k` and $`\{a\}` is the kernel of evaluation at $`a`. The
corresponding point {name}`MvPolynomial.pointToPoint` of $`a` in the prime spectrum lies in the
basic open set of a polynomial exactly when the polynomial does not vanish at $`a`, and distinct
rational points give distinct points of the prime spectrum.

## Main results

* {forward}`MvPolynomial.vanishingIdeal_singleton_eq_ker_eval`: the vanishing ideal of a rational
  point is the kernel of evaluation at that point.
* {forward}`MvPolynomial.pointToPoint_asIdeal`: the prime attached to a point by
  {name}`MvPolynomial.pointToPoint` is the vanishing ideal of that point.
* {forward}`MvPolynomial.pointToPoint_mem_basicOpen`: the prime of a point lies in the basic open
  set of a polynomial exactly when the polynomial does not vanish at the point.
* {forward}`MvPolynomial.pointToPoint_injective`: distinct rational points give distinct primes.

## References

* L. Alpöge and L. Sernau, grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), the file src/Lib/General/Algebra/MultivariatePolynomials.lean
  (the source's lemma bounding the weight of elements of powers of a vanishing ideal).
-/

public section

namespace MvPolynomial

/-- The vanishing ideal of a rational point is the kernel of evaluation at that point. -/
theorem vanishingIdeal_singleton_eq_ker_eval {σ k : Type*} [Field k] (a : σ → k) :
    vanishingIdeal k {a} = RingHom.ker (eval a) := by
  ext f
  simp only [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, aeval_eq_eval]

/-- The prime of the polynomial ring attached to a point {lean}`x` is the ideal of polynomials
vanishing at {lean}`x`. -/
@[simp]
theorem pointToPoint_asIdeal {σ k K : Type*} [Field k] [Field K] [Algebra k K] (x : σ → K) :
    (pointToPoint (k := k) x).asIdeal = vanishingIdeal k {x} :=
  rfl

/-- The prime of the polynomial ring attached to a point {lean}`x` lies in the basic open set of a
polynomial {lean}`p` exactly when {lean}`p` does not vanish at {lean}`x`. -/
theorem pointToPoint_mem_basicOpen {σ k K : Type*} [Field k] [Field K] [Algebra k K] (x : σ → K)
    (p : MvPolynomial σ k) : pointToPoint (k := k) x ∈ PrimeSpectrum.basicOpen p ↔ aeval x p ≠ 0 :=
  by rw [PrimeSpectrum.mem_basicOpen, pointToPoint_asIdeal, mem_vanishingIdeal_singleton_iff]

/-- Distinct rational points give distinct primes of the polynomial ring. -/
theorem pointToPoint_injective {σ K : Type*} [Field K] :
    Function.Injective (pointToPoint (σ := σ) (k := K) (K := K)) :=
  fun _ _ h ↦ vanishingIdeal_singleton_injective <| by
    simpa only [pointToPoint_asIdeal] using congr(($h).asIdeal)

end MvPolynomial
