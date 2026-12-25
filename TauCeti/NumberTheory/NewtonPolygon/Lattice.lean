/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.InvariantFactor
public import TauCeti.NumberTheory.NewtonPolygon.Hodge
import Mathlib.Algebra.BigOperators.WithTop
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge polygon of a lattice endomorphism lies below its Newton polygon

Let $`A` be an $`n \times n` matrix over a commutative ring $`R` with an additive valuation $`v`
that is nonnegative on $`R`, for instance a full-rank endomorphism of the lattice $`R^n` over a
discrete valuation ring. Let $`L \cdot A \cdot Q = \operatorname{diagonal}(s)` be a Smith normal
form: $`L`, $`Q` have unit determinant and the invariant factors form a divisibility chain
$`s_0 \mid s_1 \mid \cdots \mid s_{n-1}`. The _Hodge polygon_ of $`A` is the convex polygon starting
at $`(0, 0)` with the nondecreasing slopes $`v s_0 \le v s_1 \le \cdots \le v s_{n-1}`.

The Hodge polygon lies below the Newton polygon of the Fredholm determinant $`\det(1 - X A) = `
{name}`Matrix.charpolyRev` $`A`, and both end at height $`v(\det A)` at $`n`. The proof bounds every
principal $`k \times k` minor of $`A` by the least valuation $`v s_0 + \cdots + v s_{k-1}` of a
$`k \times k` minor ({name}`Matrix.prefixSum_le_valuation_principalMinor_of_mul_mul_eq_diagonal`),
and then applies the principal-minor Hodge bound
{name}`Matrix.heights_le_newtonPolygon_charpolyRev_of_principalMinor`. This is the
Newton-above-Hodge theorem for the Fredholm convention, whose polygons start at the origin.

The Hodge polygon depends on the matrix and not only on its Fredholm determinant: with $`v(p) = 1`,
the matrices $`[[p, 1], [0, p]]` and $`\operatorname{diag}(p, p)` have the same Fredholm determinant
$`(1 - p X)^2`, with Newton slopes $`(1, 1)`, but Hodge slopes $`(0, 2)` and $`(1, 1)` respectively.

## Main results

* {forward}`Matrix.heights_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal`: slope data below
  the partial sums of the valuations of the invariant factors lies below the Newton polygon of
  $`\det(1 - X(A))`.
* {forward}`Matrix.prefixSum_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal`: when $`\det A`
  has finite valuation, the Hodge polygon itself lies below the Newton polygon.
* {forward}`Matrix.newtonPolygon_charpolyRev_apply_card_of_mul_mul_eq_diagonal`: the two polygons
  have the same right endpoint $`\sum_i v(s_i)`.

## References

* K. S. Kedlaya, [_A little p-adic numerical analysis_](https://kskedlaya.org/18.787/numerical.pdf),
  MIT 18.787 notes (2007), §3, Theorem 16.
-/

public section

open Polynomial TauCeti

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ} {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R}
  {v : AddValuation R (WithTop ℝ)}

/-- *Newton above Hodge.* Let {lean}`L * A * Q = diagonal s` be a Smith normal form of {lean}`A` and
{lean}`v` a valuation which is nonnegative on the whole ring. Finite slope data starting at $`0`, of
length at least {lean}`n`, whose heights at $`k \le n` are at most $`v s_0 + \cdots + v s_{k-1}`,
lies below the Newton polygon of $`\det(1 - X(A))`. -/
theorem heights_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal (hv : ∀ x, 0 ≤ v x)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j)
    (h : L * A * Q = diagonal s) {d : FiniteSlopeData ℝ} (hstart : d.start = 0)
    (hlength : n ≤ d.length)
    (hd : ∀ k ≤ n, ((d.initialHeight + prefixSum k d.slope : ℝ) : WithTop ℝ) ≤
      prefixSum k fun i ↦ v (s i)) :
    d.heights ≤ A.charpolyRev.newtonPolygon v :=
  heights_le_newtonPolygon_charpolyRev_of_principalMinor hstart (by simpa using hlength)
    fun t ↦ (hd _ (t.card_le_univ.trans_eq (Fintype.card_fin n))).trans
      (prefixSum_le_valuation_principalMinor_of_mul_mul_eq_diagonal hv hL hQ hs h t)

/-- *The Hodge polygon lies below the Newton polygon.* Let {lean}`L * A * Q = diagonal s` be a Smith
normal form of {lean}`A`, {lean}`v` a valuation which is nonnegative on the whole ring, and suppose
that {lean}`det A` has finite valuation. For every $`k \le n`, the Newton polygon of
$`\det(1 - X(A))` at {lean}`k` is at least $`v s_0 + \cdots + v s_{k-1}`. -/
theorem prefixSum_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal (hv : ∀ x, 0 ≤ v x)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j)
    (h : L * A * Q = diagonal s) (hA : v A.det ≠ ⊤) {k : ℕ} (hk : k ≤ n) :
    (prefixSum k fun i ↦ v (s i)) ≤ A.charpolyRev.newtonPolygon v k := by
  -- the invariant factors have finite valuations, the real slopes of the Hodge polygon
  have hfin (i : Fin n) : v (s i) ≠ ⊤ := by
    rw [valuation_det_eq_sum_of_mul_mul_eq_diagonal hv hL hQ h, Ne, WithTop.sum_eq_top] at hA
    exact fun hi ↦ hA ⟨i, Finset.mem_univ _, hi⟩
  set w : Fin n → ℝ := fun i ↦ (v (s i)).untop (hfin i)
  have hw : (fun i ↦ v (s i)) = fun i ↦ ((w i : ℝ) : WithTop ℝ) :=
    funext fun i ↦ (WithTop.coe_untop _ (hfin i)).symm
  have hmono : Monotone w := fun i j hij ↦ WithTop.coe_le_coe.mp <| by
    simpa only [w, WithTop.coe_untop] using AddValuation.map_le_map_of_dvd hv (hs hij)
  have hcoe (k : ℕ) : (prefixSum k fun i ↦ v (s i)) = ((prefixSum k w : ℝ) : WithTop ℝ) := by
    rw [hw, prefixSum_def, prefixSum_def, WithTop.coe_sum]
  have hle := heights_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal hv hL hQ hs h
    (d := ⟨0, 0, n, w, hmono⟩) rfl le_rfl fun k _ ↦ by simp [hcoe]
  simpa [FiniteSlopeData.heights_def, hk, hcoe] using hle k

/-- *The right endpoints agree.* For a Smith normal form {lean}`L * A * Q = diagonal s` and a
valuation which is nonnegative on the whole ring, the Newton polygon of $`\det(1 - X(A))` has height
$`v s_0 + \cdots + v s_{n-1}` at {lean}`n`, the endpoint of the Hodge polygon. -/
theorem newtonPolygon_charpolyRev_apply_card_of_mul_mul_eq_diagonal (hv : ∀ x, 0 ≤ v x)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    A.charpolyRev.newtonPolygon v n = ∑ i, v (s i) := by
  rw [← valuation_det_eq_sum_of_mul_mul_eq_diagonal hv hL hQ h,
    ← newtonPolygon_charpolyRev_apply_card, Fintype.card_fin]

/-! ### Example -/

/-- A Smith normal form of `[[p, 1], [0, p]]`: its invariant factors are `1` and `-p ^ 2`, so its
Hodge slopes are `0` and `2 v p`. -/
example (p : R) :
    !![1, 0; -p, 1] * !![p, 1; 0, p] * !![0, 1; 1, -p] = diagonal ![1, -p ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq]

/-- The Fredholm determinant of `[[p, 1], [0, p]]` is `(1 - p X) ^ 2`, the same as that of
`diag(p, p)`, whose Hodge slopes are `v p` and `v p`. -/
example (p : R) : (!![p, 1; 0, p] : Matrix (Fin 2) (Fin 2) R).charpolyRev = (1 - C p * X) ^ 2 := by
  simp [charpolyRev, det_fin_two, one_fin_two]
  ring

end Matrix
