/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.Derivative
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import scripts.DocRoles

set_option doc.verso true

/-!
# The Christoffel–Darboux formula for the Legendre polynomials

Bonnet's recurrence $`(n + 2) P_{n+2} = (2n + 3) x P_{n+1} - (n + 1) P_n` telescopes the weighted
sum $`\sum_{k \le n} (2k + 1) P_k(x) P_k(y)`: multiplied by $`x - y` it is
$`(n + 1)(P_{n+1}(x) P_n(y) - P_n(x) P_{n+1}(y))` (DLMF 14.18.6 at integer degree). Evaluation at
dual numbers gives the confluent form $`y = x`,
$`\sum_{k \le n} (2k + 1) P_k(x)^2 = (n + 1)(P_{n+1}'(x) P_n(x) - P_n'(x) P_{n+1}(x))`.

As in {module -checked}`TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction`, $`P_n(z)` is
Mathlib's shifted Legendre polynomial $`P^*_n = \operatorname{shiftedLegendre}(n)` at $`(1 - z)/2`,
written out in the statements; the theorem names use {lit}`legP` for it. Both identities are first
proved for $`P^*_n`, the first one evaluated in an arbitrary commutative ring and the confluent one
in $`\mathbb{Z}[X]`. For integer degree the Legendre function $`P_n` on
$`\mathbb{C} \setminus (-\infty, 1]` and the Ferrers function on $`(-1, 1)` are both this
polynomial, so the complex form covers both.

## Main results

* {name}`TauCeti.shiftedLegendre_christoffelDarboux`: the Christoffel–Darboux formula for $`P^*_k`
  at points $`u`, $`v` of any commutative ring.
* {name}`TauCeti.shiftedLegendre_christoffelDarboux_confluent`: its confluent form, in
  $`\mathbb{Z}[X]`.
* {forward}`TauCeti.legP_christoffelDarboux`: DLMF 14.18.6 for $`P_k` over fields where $`2 \ne 0`.
* {forward}`TauCeti.legP_christoffelDarboux_confluent`: the confluent form for $`P_k` over
  nontrivially normed fields where $`2 \ne 0`.

## References

* NIST Digital Library of Mathematical Functions, 14.18.6, {url}`https://dlmf.nist.gov/14.18`.

The induction is adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`),
file DLMF/Legendre/Sums.lean (the source's Christoffel–Darboux lemma for DLMF 14.18.6), rewritten
for Mathlib's {name}`Polynomial.shiftedLegendre`.
-/

public section

open Polynomial

namespace TauCeti

/-- *The Christoffel–Darboux formula* for the Legendre polynomials (DLMF 14.18.6 at integer degree):
over any field where $`2 \ne 0`,
$`(x - y) \sum_{k \le n} (2k + 1) P_k(x) P_k(y) = (n + 1)(P_{n+1}(x) P_n(y) - P_n(x) P_{n+1}(y))`,
with $`P_k(z) = P^*_k((1 - z)/2)`. -/
theorem legP_christoffelDarboux {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (x y : K) :
    (x - y) * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : K) * ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - x) / 2) *
          ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - y) / 2) =
      (n + 1 : K) *
        (((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - x) / 2) *
            ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - y) / 2) -
          ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - x) / 2) *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - y) / 2)) := by
  have h := shiftedLegendre_christoffelDarboux n ((1 - x) / 2) ((1 - y) / 2)
  have hprefactor : 2 * ((1 - y) / 2 - (1 - x) / 2) = x - y := by
    field_simp
    ring
  rwa [hprefactor] at h

/-- *The confluent Christoffel–Darboux formula* for the Legendre polynomials (divide DLMF
14.18.6 by $`x - y` for $`x \ne y`, then take $`y \to x`):
$`\sum_{k \le n} (2k + 1) P_k(x)^2 = (n + 1)(P_{n+1}'(x) P_n(x) - P_n'(x) P_{n+1}(x))`
over any nontrivially normed field where $`2 \ne 0`, with $`P_k(z) = P^*_k((1 - z)/2)`. -/
theorem legP_christoffelDarboux_confluent {K : Type*} [NontriviallyNormedField K] [NeZero (2 : K)]
    (n : ℕ) (x : K) :
    ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : K) * ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - x) / 2) ^ 2 =
      (n + 1 : K) *
        (deriv (fun z => ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - z) / 2))
            x * ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - x) / 2) -
          deriv (fun z => ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) x *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - x) / 2)) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom K) ((1 - x) / 2))
    (shiftedLegendre_christoffelDarboux_confluent n)
  simp [Polynomial.wronskian, eval₂_finsetSum, eval₂_pow] at h
  simp only [eval₂_eq_eval_map] at h
  simp only [deriv_legP]
  apply (mul_left_injective₀ (NeZero.ne (2 : K)))
  field_simp
  linear_combination h

end TauCeti
