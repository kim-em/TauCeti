/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.LinearAlgebra.PolynomialFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar action from polynomial annihilators along powers of a semiconjugate element

Let $`A` be a torsion-free algebra over an integral domain $`R`, and let $`F, T, S : A` satisfy
$`F S = S F` and $`S \cdot T = \zeta \cdot S` for some nonzero $`\zeta : R`. If a polynomial
$`q : R[X]` with $`\operatorname{coeff}(q, 0) \ne 0` has the property that
$`q \cdot (X - C(\alpha \cdot \zeta^b))` annihilates $`F \cdot T^b` for
$`0 \le b \le \operatorname{natDegree}(q)`, and the powers $`\zeta^b`
($`0 \le b \le \operatorname{natDegree}(q)`) are pairwise distinct, then
$`F \cdot S = \alpha \cdot S` ({forward}`TauCeti.mul_eq_smul_of_aeval_mul_pow_eq_zero`).

The proof moves $`S` across the polynomial evaluation via {name}`SemiconjBy.smeval_right`, cancels
the nonzero factor $`\zeta^b`, and extracts the constant term using Cramer's rule for the
Vandermonde matrix ({name}`TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul`).

Specializing to $`S = T - 1` (so $`(T - 1) \cdot T = d(0) \cdot (T - 1)`) and to a product of linear
factors $`\prod_{i : \operatorname{Fin} N} (X - C(\alpha(i) \cdot d(i)^b))` with $`d(i) = 1` and
$`\alpha i \ne 0` for $`i \ne 0` yields $`F \cdot (T - 1) = \alpha(0) \cdot (T - 1)`
({forward}`TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero`).

## Main results

* {forward}`TauCeti.mul_eq_smul_of_aeval_mul_pow_eq_zero`: if $`F S = S F`,
  $`S \cdot T = \zeta \cdot S`, $`\operatorname{coeff}(q, 0) \ne 0`, $`\zeta \ne 0`, the powers
  $`\zeta^b` are distinct for $`b \le \operatorname{natDegree}(q)`, and
  $`q \cdot (X - C(\alpha \cdot \zeta^b))` kills $`F \cdot T^b` for each such $`b`, then
  $`F \cdot S = \alpha \cdot S`.
* {forward}`TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero`: specialization to
  $`S = T - 1` and linear-factor products $`\prod_i (X - C(\alpha(i) \cdot d(i)^b))`.

## Provenance

Adapted from the source's auxiliary lemma in
[src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grh-lean-commit], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized
from matrices over a field to any torsion-free algebra over an integral domain, replacing the
product of linear factors with an arbitrary polynomial with nonzero constant term and dropping the
unused assumption $`\alpha 0 \ne 0`.

[grh-lean-commit]: https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
-/

public section

open Polynomial

namespace TauCeti

/-- Let {lean}`A` be a torsion-free algebra over an integral domain {lean}`R`. Suppose
$`F, T, S : A` satisfy {lean}`Commute F S` and $`S \cdot T = \zeta \cdot S` with $`\zeta \ne 0`, and
$`q : R[X]` satisfies {lean}`q.coeff 0 ≠ 0`. If the powers $`\zeta^b` for $`b` in
{lean}`Fin (q.natDegree + 1)` are pairwise distinct and $`q \cdot (X - C(\alpha \cdot \zeta^b))`
annihilates $`F \cdot T^b` for each such $`b`, then $`F \cdot S = \alpha \cdot S`. -/
theorem mul_eq_smul_of_aeval_mul_pow_eq_zero {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Module.IsTorsionFree R A] {F T S : A} {ζ α : R} {q : R[X]}
    (hFS : Commute F S) (hST : S * T = ζ • S) (hq : q.coeff 0 ≠ 0) (hζ_ne : ζ ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (q.natDegree + 1) ↦ ζ ^ b.val)
    (hF : ∀ b : Fin (q.natDegree + 1),
      aeval (F * T ^ b.val) (q * (X - C (α * ζ ^ b.val))) = 0) :
    F * S = α • S := by
  have hT_semi : SemiconjBy S T (ζ • (1 : A)) := by
    simpa [SemiconjBy] using hST
  have h_semi (b : ℕ) : SemiconjBy S (F * T ^ b) (ζ ^ b • F) := by
    simpa [_root_.smul_pow] using hFS.symm.semiconjBy.mul_right (hT_semi.pow_right b)
  let u : ℕ → A := fun i ↦ q.coeff i • F ^ i * (F - α • 1) * S
  have h_sum (b : Fin (q.natDegree + 1)) :
      ∑ i ∈ Finset.range (q.natDegree + 1), (ζ ^ b.val) ^ i • u i = 0 := by
    have h_move : aeval (ζ ^ b.val • F) q * (ζ ^ b.val • (F - α • 1)) * S = 0 := by
      have hs := (h_semi b.val).smeval_right (q * (X - C (α * ζ ^ b.val)))
      rw [← aeval_eq_smeval, ← aeval_eq_smeval] at hs
      have h0 : aeval (ζ ^ b.val • F) (q * (X - C (α * ζ ^ b.val))) * S = 0 := by
        rw [← hs.eq, hF b, mul_zero]
      simpa [Algebra.algebraMap_eq_smul_one, _root_.smul_pow, smul_sub, smul_smul,
        mul_comm α] using h0
    have h_cancel : aeval (ζ ^ b.val • F) q * (F - α • 1) * S = 0 := by
      have h_pow_ne : ζ ^ b.val ≠ 0 := pow_ne_zero b.val hζ_ne
      rw [mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right h_pow_ne] at h_move
      exact h_move
    rw [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul] at h_cancel
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h_cancel
    simp only [u, _root_.smul_pow, smul_mul_assoc, smul_smul]
    rw [mul_comm ((ζ ^ b.val) ^ i)]
  have hV : (Matrix.vandermonde fun b : Fin (q.natDegree + 1) ↦ ζ ^ b.val).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hζ_inj
  have hu0 : u 0 = 0 := by
    rw [← smul_eq_zero_iff_right hV]
    simpa [h_sum] using
      det_vandermonde_smul_eq_sum_adjugate_smul (fun b : Fin (q.natDegree + 1) ↦ ζ ^ b.val) u 0
  have h_sub : (F - α • 1) * S = 0 := by
    have h0 : q.coeff 0 • ((F - α • 1) * S) = 0 := by
      simpa [u, pow_zero, smul_mul_assoc, one_mul, mul_assoc] using hu0
    exact (smul_eq_zero_iff_right hq).mp h0
  simpa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] using h_sub

/-- Let {lean}`A` be a torsion-free algebra over an integral domain {lean}`R`, and let $`F, T : A`
commute with {lean}`(T - 1) * T = d 0 • (T - 1)`, where {lean}`d : Fin N → R` satisfies $`d(i) = 1`
for $`i \ne 0`, {lean}`d 0 ≠ 0`, and the powers $`d 0^b` ($`b` in {lean}`Fin N`) are pairwise
distinct. If {lean}`α : Fin N → R` satisfies $`\alpha i \ne 0` for $`i \ne 0` and
$`\prod_i (X - C(\alpha(i) \cdot d(i)^b))` annihilates $`F \cdot T^b` for every $`b` in
{lean}`Fin N`, then {lean}`F * (T - 1) = α 0 • (T - 1)`. -/
theorem mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero {R A : Type*} {N : ℕ}
    [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.IsTorsionFree R A] [NeZero N]
    {F T : A} {α d : Fin N → R} (hd : ∀ i : Fin N, i ≠ 0 → d i = 1) (hd_ne : d 0 ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin N ↦ d 0 ^ b.val)
    (hα : ∀ i : Fin N, i ≠ 0 → α i ≠ 0) (hFT : Commute F T)
    (hT : (T - 1) * T = d 0 • (T - 1))
    (hF : ∀ b : Fin N, aeval (F * T ^ b.val) (∏ i : Fin N, (X - C (α i * d i ^ b.val))) = 0) :
    F * (T - 1) = α 0 • (T - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let q : R[X] := ∏ i : Fin m, (X - C (α i.succ))
  have hq_deg : q.natDegree = m := by
    simp [q]
  have hq_coeff : q.coeff 0 ≠ 0 := by
    simp [q, Polynomial.coeff_zero_prod, Finset.prod_eq_zero_iff, hα _ (Fin.succ_ne_zero _)]
  have hF_q (b : Fin (q.natDegree + 1)) :
      aeval (F * T ^ b.val) (q * (X - C (α 0 * d 0 ^ b.val))) = 0 := by
    let b' : Fin (m + 1) := b.cast (congrArg (· + 1) hq_deg)
    have h_prod : ∏ i : Fin (m + 1), (X - C (α i * d i ^ b.val)) =
        q * (X - C (α 0 * d 0 ^ b.val)) := by
      rw [Fin.prod_univ_succ, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hd i.succ (Fin.succ_ne_zero i), one_pow, mul_one]
    rw [← h_prod]
    simpa [b'] using hF b'
  have hζ_q : Function.Injective fun b : Fin (q.natDegree + 1) ↦ d 0 ^ b.val :=
    hζ_inj.comp (Fin.castOrderIso (congrArg (· + 1) hq_deg)).injective
  exact mul_eq_smul_of_aeval_mul_pow_eq_zero (hFT.sub_right (Commute.one_right F)) hT hq_coeff
    hd_ne hζ_q hF_q

end TauCeti
