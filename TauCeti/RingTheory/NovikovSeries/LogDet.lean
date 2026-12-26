/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.ExpLog
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.LogDet
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of powers and $`\det (1 - A)` in Novikov series

Let $`K` be a commutative $`\mathbb{Q}`-algebra, for instance $`\mathbb{Q}`, and $`H` an additive
commutative monoid with a period homomorphism $`N \colon H \to \mathbb{R}`. For a square matrix
$`A` of Novikov series whose entries lie in the positive ideal, for instance monomials $`e^h` with
$`N(h) > 0` and their combinations, $`\det (1 - A)` is a principal unit of the nonnegative subring
({name}`Matrix.det_one_sub_sub_one_mem`), and

$`\log \det (1 - A) = -\sum_k \operatorname{tr}(A^k) / k`, that is,
$`\exp\left(\sum_k \operatorname{tr}(A^k) / k\right) = \det (1 - A)^{-1}`.

This is the trace/determinant identity for zeta functions of linear maps, in the Novikov ring.
Applied to the action $`\varphi_*` of a map $`\varphi` on each rational homology group
$`H_i(S; \mathbb{Q})`, with $`A = t \varphi_*` for a monomial $`t` of positive period, it identifies
the exponential of the series $`\sum_k L(\varphi^k) t^k / k` of alternating traces
$`L(\varphi^k) = \sum_i (-1)^i \operatorname{tr}(\varphi_*^k \mid H_i(S; \mathbb{Q}))` with the
alternating product $`\prod_i \det(1 - t \varphi_* \mid H_i(S; \mathbb{Q}))^{-(-1)^i}`. Matrices
whose entries are general Novikov series, such as the action of a lift of $`\varphi` to a covering
space with its deck transformations recorded by monomials, give the identities refined by the
homology of the cover. The Lefschetz fixed point theorem, which makes $`L(\varphi^k)` a count of
fixed points, is not part of this file.

The identities are the trace–determinant identity {name}`Matrix.hasSum_log_det_one_sub` for matrices
with topologically nilpotent entries, applied in the nonnegative subring, whose positive ideal
consists of topologically nilpotent elements.

## Main results

* {forward}`TauCeti.NovikovSeries.exp_tsum_trace_mul_det_one_sub`: for $`A` with entries in the
  positive ideal,
  $`\exp\left(\sum_k \operatorname{tr}(A^{k+1}) / (k + 1)\right) \cdot \det (1 - A) = 1` in the
  Novikov series.
* {forward}`TauCeti.NovikovSeries.aeval_charpolyRev_sub_one_mem_posIdeal`: for $`a` in the positive
  ideal and a matrix $`A` over $`K`, $`\det(1 - a(A)) - 1` lies in the positive ideal.
* {forward}`TauCeti.NovikovSeries.exp_tsum_trace_mul_aeval_charpolyRev`: for $`a` in the positive
  ideal and a matrix $`A` over $`K`,
  $`\exp\left(\sum_k \operatorname{tr}(A^{k+1}) a^{k+1} / (k + 1)\right) \cdot \det (1 - a A) = 1`
  in the Novikov series.

## References

* M. Hutchings and Y.-J. Lee, _Circle-valued Morse theory and Reidemeister torsion_,
  Geom. Topol. 3 (1999), 369–396.
* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  209–244.
-/

public section

noncomputable section

open Polynomial Filter

namespace TauCeti.NovikovSeries

variable {H K : Type*} [AddCommMonoid H] {N : H →+ ℝ} [CommRing K] [Algebra ℚ K]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [Algebra ℚ K] in
/-- For {lean}`a` in the positive ideal, $`\det(1 - a(A)) - 1` lies in the positive ideal. -/
theorem aeval_charpolyRev_sub_one_mem_posIdeal {a : nonnegSubring K N}
    (ha : a ∈ posIdeal K N) (A : Matrix n n K) :
    aeval a A.charpolyRev - 1 ∈ posIdeal K N := by
  -- `det (1 - X A) = 1 + X q` for a polynomial `q`.
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero] :
    (A.charpolyRev - 1).coeff 0 = 0)
  have h : A.charpolyRev = 1 + X * q := by rw [← hq]; ring
  rw [h, _root_.map_add, _root_.map_one, _root_.map_mul, aeval_X, add_sub_cancel_left]
  exact (posIdeal K N).mul_mem_right _ ha

/-- *The trace/determinant identity for matrices of Novikov series.* For a square matrix {lean}`A`
of Novikov series whose entries lie in the positive ideal,
$`\exp\left(\sum_k \operatorname{tr}(A^{k+1}) / (k + 1)\right)` is the inverse of $`\det (1 - A)` in
the Novikov series. -/
theorem exp_tsum_trace_mul_det_one_sub {A : Matrix n n (nonnegSubring K N)}
    (hA : ∀ i j, A i j ∈ posIdeal K N) :
    NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A.map ((↑) : nonnegSubring K N → NovikovSeries K H N)) ^ (k + 1)).trace) *
      (1 - A.map ((↑) : nonnegSubring K N → NovikovSeries K H N)).det = 1 := by
  have hA' (i j : n) := isTopologicallyNilpotent_of_mem_posIdeal' (hA i j)
  have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace := by
    simpa using (Matrix.hasSum_log_det_one_sub hA').neg.summable
  -- The inclusion into the Novikov series, whose underlying function is the coercion
  -- (`Subring.coe_subtype`), commutes with the series of traces and with `det (1 - A)`.
  have htsum : ((∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace : nonnegSubring K N) :
      NovikovSeries K H N) = ∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A.map ((↑) : nonnegSubring K N → NovikovSeries K H N)) ^ (k + 1)).trace := by
    simpa only [map_rat_smul, RingHom.map_trace_pow, Subring.coe_subtype] using
      hsum.map_tsum (nonnegSubring K N).subtype continuous_subtypeVal
  have hdet : (((1 - A).det : nonnegSubring K N) : NovikovSeries K H N) =
      (1 - A.map ((↑) : nonnegSubring K N → NovikovSeries K H N)).det := by
    simpa only [Subring.coe_subtype] using RingHom.map_det_one_sub (nonnegSubring K N).subtype A
  -- Push the identity in the nonnegative subring forward to the Novikov series.
  have h := congrArg ((↑) : nonnegSubring K N → NovikovSeries K H N)
    (Matrix.exp_tsum_trace_mul_det_one_sub hA')
  rwa [Subring.coe_mul, coe_exp_nonnegSubring, htsum, hdet, Subring.coe_one] at h

/-- *The trace/determinant identity.* For a square matrix {lean}`A` over a commutative
$`\mathbb{Q}`-algebra {lean}`K` and a series {lean}`a` of the positive ideal,
$`\exp\left(\sum_k \operatorname{tr}(A^{k+1}) a^{k+1} / (k + 1)\right)` is the inverse of
$`\det(1 - a(A))` in the Novikov series. -/
theorem exp_tsum_trace_mul_aeval_charpolyRev {a : nonnegSubring K N} (ha : a ∈ posIdeal K N)
    (A : Matrix n n K) :
    NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A ^ (k + 1)).trace • (a : NovikovSeries K H N) ^ (k + 1))) *
      aeval (a : NovikovSeries K H N) A.charpolyRev = 1 := by
  -- This is `exp_tsum_trace_mul_det_one_sub` for the matrix `a A` over the nonnegative subring.
  have h := exp_tsum_trace_mul_det_one_sub (A := a • A.map (algebraMap K (nonnegSubring K N)))
    fun i j ↦ by simpa using (posIdeal K N).mul_mem_right (algebraMap K _ (A i j)) ha
  have hA : (a • A.map (algebraMap K (nonnegSubring K N))).map
      ((↑) : nonnegSubring K N → NovikovSeries K H N) =
        (a : NovikovSeries K H N) • A.map (algebraMap K (NovikovSeries K H N)) := by
    ext i j
    simp
  rw [Matrix.aeval_charpolyRev_eq_det_one_sub_smul]
  simpa only [hA, Matrix.trace_smul_map_algebraMap_pow] using h

end TauCeti.NovikovSeries
