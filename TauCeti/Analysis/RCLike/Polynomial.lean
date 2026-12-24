/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.RingTheory.Polynomial.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation and integer polynomials over {name}`RCLike` fields

Mathlib's {name}`Polynomial.aeval_conj` says that conjugation in an {name}`RCLike` field commutes
with evaluating a real polynomial. This file records the same fact for integer polynomials.

## Main results

* {forward}`Polynomial.aeval_conj_int`: conjugation commutes with evaluating an integer polynomial.

## References

The proof is adapted from B. Braams, lean-POLY ({url}`https://github.com/bjbraams/lean-POLY`),
file POLY/Cyclotomic/Discriminant.lean.
-/

public section

open ComplexConjugate

namespace Polynomial

/-- Conjugation commutes with evaluating an integer polynomial:
$`g(\operatorname{conj}(z)) = \operatorname{conj}(g(z))`. -/
theorem aeval_conj_int {K : Type*} [RCLike K] (g : ℤ[X]) (z : K) :
    aeval (conj z) g = conj (aeval z g) := by
  simpa only [aeval_map_algebraMap] using aeval_conj (g.map (algebraMap ℤ ℝ)) z

end Polynomial
