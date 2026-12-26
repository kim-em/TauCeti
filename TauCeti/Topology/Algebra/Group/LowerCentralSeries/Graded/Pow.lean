/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Power and bracket in degree zero of the lower $`p`-series

Away from degree zero the power operator $`\pi` on the graded pieces of the lower $`p`-series
commutes with the bracket ({name}`TauCeti.gradedPow_gradedBracket_left`,
{name}`TauCeti.gradedPow_gradedBracket_right`). This file treats the remaining case, where the
powered input has degree zero. The binomial collection formula for $`[a^n, b]` and $`[a, b^n]`
produces a correction term: for $`x` of degree zero,

  $`[\pi x, y] = \pi [x, y] + \binom{p}{2} \cdot [x, [x, y]]`,

and symmetrically $`[x, \pi y] = \pi [x, y] + \binom{p}{2} \cdot [y, [x, y]]` for $`y` of degree
zero. For odd $`p` the correction vanishes, so $`\pi` commutes with the bracket in every degree; for
$`p = 2` it is the iterated bracket $`[[x, y], x]`, resp. $`[[x, y], y]`. These are the counterparts
for the bracket of the degree-zero additivity defect
$`\pi (x + y) = \pi x + \pi y + \binom{p}{2} \cdot [y, x]` ({name}`TauCeti.gradedPow_add_zero`), and
together with the results away from degree zero they describe $`\pi` on the whole graded Lie
algebra. The file also records that a degree-zero class brackets trivially with its iterated
$`p`-powers, $`[\pi^j x, x] = 0` ({forward}`TauCeti.gradedBracket_gradedPowIter_self`).

## Main results

* {forward}`TauCeti.mk_commutatorElement_pow_left`,
  {forward}`TauCeti.mk_commutatorElement_pow_right`: the collection formulas for $`[a^n, b]` and
  $`[a, b^n]` modulo $`\lambda_{k+3}` when the unpowered input lies in $`\lambda_k`.
* {forward}`TauCeti.gradedBracket_gradedPow_zero_left`,
  {forward}`TauCeti.gradedBracket_gradedPow_zero_right`: the degree-zero corrections
  $`\binom{p}{2} \cdot [x, [x, y]]` and $`\binom{p}{2} \cdot [y, [x, y]]`.
* {forward}`TauCeti.gradedPow_gradedBracket_left_of_odd`,
  {forward}`TauCeti.gradedPow_gradedBracket_right_of_odd`: for odd $`p`,
  $`\pi [x, y] = [\pi x, y] = [x, \pi y]` in every degree.
* {forward}`TauCeti.gradedBracket_gradedPow_zero_left_of_two`,
  {forward}`TauCeti.gradedBracket_gradedPow_zero_right_of_two`: for $`p = 2`,
  $`[\pi x, y] = \pi [x, y] + [[x, y], x]` and $`[x, \pi y] = \pi [x, y] + [[x, y], y]`.
* {forward}`TauCeti.gradedPow_gradedBracket_left_zero`,
  {forward}`TauCeti.gradedPow_gradedBracket_left_zero_of_odd`,
  {forward}`TauCeti.gradedPow_gradedBracket_zero_zero`: the identities for a bracket $`[x, y]` with
  $`y` of degree zero, where $`\pi [x, y]` and $`[\pi x, y]` have the same degree and no transport
  is needed.
* {forward}`TauCeti.gradedBracket_gradedPowIter_self`: $`[\pi^j x, x] = 0` for $`x` of degree zero,
  the class of $`[g^{p^j}, g] = 1`.

## References

* J. Labute, _Classification of Demushkin groups_, Canadian J. Math. 19 (1967), §1,
  Propositions 1 and 2.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti

universe u

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Collection of a powered commutator modulo $`\lambda_{k+3}`. The iterated commutator lies in
$`\lambda_{k+2}`, so its image is central and the binomial formula applies. -/
theorem mk_commutatorElement_pow_left {k : ℕ} {a b : G}
    (hb : b ∈ pLowerCentralSeries p G k) (n : ℕ) :
    ((⁅a ^ n, b⁆ : G) : G ⧸ pLowerCentralSeries p G (k + 2 + 1)) =
      ((⁅a, b⁆ ^ n * ⁅a, ⁅a, b⁆⁆ ^ n.choose 2 : G) : G ⧸ _) := by
  have ha : a ∈ pLowerCentralSeries p G 0 := by simp
  have hd : ⁅a, ⁅a, b⁆⁆ ∈ pLowerCentralSeries p G (k + 2) := by
    simpa only [zero_add, Nat.add_assoc] using
      commutator_mem_pLowerCentralSeries ha (commutator_mem_pLowerCentralSeries ha hb)
  simp only [← QuotientGroup.mk'_apply, map_commutatorElement, map_pow, map_mul]
  refine commutatorElement_pow_left_of_commute ?_ ?_ n
  · simpa only [← QuotientGroup.mk'_apply, map_commutatorElement] using
      commute_mk_of_mem_pLowerCentralSeries hd a
  · simpa only [← QuotientGroup.mk'_apply, map_commutatorElement] using
      commute_mk_of_mem_pLowerCentralSeries hd ⁅a, b⁆

/-- Collection in the right input modulo $`\lambda_{j+3}`. The correction involves
{lean}`⁅b, ⁅a, b⁆⁆`; reversing the outer commutator would change its sign. -/
theorem mk_commutatorElement_pow_right {j : ℕ} {a b : G}
    (ha : a ∈ pLowerCentralSeries p G j) (n : ℕ) :
    ((⁅a, b ^ n⁆ : G) : G ⧸ pLowerCentralSeries p G (j + 2 + 1)) =
      ((⁅a, b⁆ ^ n * ⁅b, ⁅a, b⁆⁆ ^ n.choose 2 : G) : G ⧸ _) := by
  have hb : b ∈ pLowerCentralSeries p G 0 := by simp
  have hd : ⁅b, ⁅a, b⁆⁆ ∈ pLowerCentralSeries p G (j + 2) := by
    simpa only [zero_add, add_zero, Nat.add_assoc] using
      commutator_mem_pLowerCentralSeries hb (commutator_mem_pLowerCentralSeries ha hb)
  simp only [← QuotientGroup.mk'_apply, map_commutatorElement, map_pow, map_mul]
  refine commutatorElement_pow_right_of_commute ?_ ?_ n
  · simpa only [← QuotientGroup.mk'_apply, map_commutatorElement] using
      commute_mk_of_mem_pLowerCentralSeries hd b
  · simpa only [← QuotientGroup.mk'_apply, map_commutatorElement] using
      commute_mk_of_mem_pLowerCentralSeries hd ⁅a, b⁆

/-- The correction to $`[\pi x, y] = \pi [x, y]` when {lean}`x` has degree zero is
$`\binom{p}{2} \cdot [x, [x, y]]`, transported to the degree of $`\pi [x, y]`. -/
theorem gradedBracket_gradedPow_zero_left {k : ℕ} (x : gradedPiece p G 0)
    (y : gradedPiece p G k) :
    gradedCast p G (by omega) (gradedBracket p G 1 k (gradedPow p G 0 x) y) =
      gradedPow p G (0 + k + 1) (gradedBracket p G 0 k x y) +
        p.choose 2 • gradedCast p G (by omega)
          (gradedBracket p G 0 (0 + k + 1) x (gradedBracket p G 0 k x y)) := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective 0 x
  obtain ⟨y, rfl⟩ := gradedMk_surjective k y
  simp only [gradedPow_gradedMk, gradedBracket_gradedMk, gradedCast_gradedMk,
    ← gradedMk_pow, ← gradedMk_mul, gradedMk_eq_gradedMk_iff, coe_mul, coe_pow]
  have hdegree : k + 2 + 1 = 0 + k + 1 + 1 + 1 := by omega
  exact hdegree ▸ mk_commutatorElement_pow_left (a := (x : G)) y.property p

/-- The correction to $`[x, \pi y] = \pi [x, y]` when {lean}`y` has degree zero is
$`\binom{p}{2} \cdot [y, [x, y]]`, with the inner bracket in this order. -/
theorem gradedBracket_gradedPow_zero_right {j : ℕ} (x : gradedPiece p G j)
    (y : gradedPiece p G 0) :
    gradedCast p G (by omega) (gradedBracket p G j 1 x (gradedPow p G 0 y)) =
      gradedPow p G (j + 0 + 1) (gradedBracket p G j 0 x y) +
        p.choose 2 • gradedCast p G (by omega)
          (gradedBracket p G 0 (j + 0 + 1) y (gradedBracket p G j 0 x y)) := by
  obtain ⟨x, rfl⟩ := gradedMk_surjective j x
  obtain ⟨y, rfl⟩ := gradedMk_surjective 0 y
  simp only [gradedPow_gradedMk, gradedBracket_gradedMk, gradedCast_gradedMk,
    ← gradedMk_pow, ← gradedMk_mul, gradedMk_eq_gradedMk_iff, coe_mul, coe_pow]
  simpa only [add_zero, Nat.add_assoc] using
    mk_commutatorElement_pow_right (b := (y : G)) x.property p

/-- For odd {lean}`p`, the power operator commutes with the bracket on the left in every degree,
including degree zero. No primality assumption is needed. -/
theorem gradedPow_gradedBracket_left_of_odd (hp : Odd p) {j k : ℕ}
    (x : gradedPiece p G j) (y : gradedPiece p G k) :
    gradedPow p G (j + k + 1) (gradedBracket p G j k x y) =
      gradedCast p G (by omega) (gradedBracket p G (j + 1) k (gradedPow p G j x) y) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h := gradedBracket_gradedPow_zero_left x y
    rw [choose_two_nsmul_gradedPiece_eq_zero_of_odd hp] at h
    simpa only [add_zero] using h.symm
  · exact gradedPow_gradedBracket_left hj x y

/-- For odd {lean}`p`, the power operator commutes with the bracket on the right in every degree,
including degree zero. No primality assumption is needed. -/
theorem gradedPow_gradedBracket_right_of_odd (hp : Odd p) {j k : ℕ}
    (x : gradedPiece p G j) (y : gradedPiece p G k) :
    gradedPow p G (j + k + 1) (gradedBracket p G j k x y) =
      gradedCast p G (by omega) (gradedBracket p G j (k + 1) x (gradedPow p G k y)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := gradedBracket_gradedPow_zero_right x y
    rw [choose_two_nsmul_gradedPiece_eq_zero_of_odd hp] at h
    simpa only [add_zero] using h.symm
  · exact gradedPow_gradedBracket_right hk x y

/-- For $`p = 2` and {lean}`x` of degree zero, $`[\pi x, y] = \pi [x, y] + [[x, y], x]`.
The last term has this orientation because every graded piece is killed by $`2`. -/
theorem gradedBracket_gradedPow_zero_left_of_two (hp : p = 2) {k : ℕ}
    (x : gradedPiece p G 0) (y : gradedPiece p G k) :
    gradedCast p G (by omega) (gradedBracket p G 1 k (gradedPow p G 0 x) y) =
      gradedPow p G (0 + k + 1) (gradedBracket p G 0 k x y) +
        gradedCast p G (by omega)
          (gradedBracket p G (0 + k + 1) 0 (gradedBracket p G 0 k x y) x) := by
  subst hp
  rw [gradedBracket_gradedPow_zero_left, Nat.choose_self, one_nsmul]
  congr 1
  -- Skew-symmetry reverses the outer bracket up to a sign, which is trivial for `p = 2`.
  rw [← ZModModule.neg_eq_self (gradedBracket 2 G 0 (0 + k + 1) x (gradedBracket 2 G 0 k x y)),
    ← gradedCast_gradedBracket_swap, gradedCast_gradedCast]

/-- For $`p = 2` and {lean}`y` of degree zero, $`[x, \pi y] = \pi [x, y] + [[x, y], y]`.
The inner bracket retains the order $`[x, y]`. -/
theorem gradedBracket_gradedPow_zero_right_of_two (hp : p = 2) {j : ℕ}
    (x : gradedPiece p G j) (y : gradedPiece p G 0) :
    gradedCast p G (by omega) (gradedBracket p G j 1 x (gradedPow p G 0 y)) =
      gradedPow p G (j + 0 + 1) (gradedBracket p G j 0 x y) +
        gradedCast p G (by omega)
          (gradedBracket p G (j + 0 + 1) 0 (gradedBracket p G j 0 x y) y) := by
  subst hp
  rw [gradedBracket_gradedPow_zero_right, Nat.choose_self, one_nsmul]
  congr 1
  -- Skew-symmetry reverses the outer bracket up to a sign, which is trivial for `p = 2`.
  rw [← ZModModule.neg_eq_self (gradedBracket 2 G 0 (j + 0 + 1) y (gradedBracket 2 G j 0 x y)),
    ← gradedCast_gradedBracket_swap, gradedCast_gradedCast]

/-! ### Brackets with a degree-zero class, without transport of degrees -/

/-- *$`\pi` against a bracket with a degree-zero class*, away from degree zero:
$`\pi [x, y] = [\pi x, y]` for $`x \in gr_j(G)` with $`j \ge 1` and $`y \in gr_0(G)`. Both sides lie
in $`gr_{j+2}(G)`, so no transport of degrees is needed. -/
theorem gradedPow_gradedBracket_left_zero {j : ℕ} (hj : 1 ≤ j) (x : gradedPiece p G j)
    (y : gradedPiece p G 0) :
    gradedPow p G (j + 1) (gradedBracket p G j 0 x y) =
      gradedBracket p G (j + 1) 0 (gradedPow p G j x) y :=
  (gradedPow_gradedBracket_left hj x y).trans (gradedCast_rfl _)

/-- For odd {lean}`p`, $`\pi [x, y] = [\pi x, y]` for {lean}`y` of degree zero, in every degree of
{lean}`x`. -/
theorem gradedPow_gradedBracket_left_zero_of_odd (hp : Odd p) {j : ℕ} (x : gradedPiece p G j)
    (y : gradedPiece p G 0) :
    gradedPow p G (j + 1) (gradedBracket p G j 0 x y) =
      gradedBracket p G (j + 1) 0 (gradedPow p G j x) y :=
  (gradedPow_gradedBracket_left_of_odd hp x y).trans (gradedCast_rfl _)

/-- *$`\pi` against a bracket of two degree-zero classes*:
$`\pi [x, y] = [\pi x, y] + \binom{p}{2} \cdot [[x, y], x]` in $`gr_2(G)`. For odd {lean}`p` the
correction vanishes, and for $`p = 2` it is $`[[x, y], x]`. -/
theorem gradedPow_gradedBracket_zero_zero (x y : gradedPiece p G 0) :
    gradedPow p G 1 (gradedBracket p G 0 0 x y) =
      gradedBracket p G 1 0 (gradedPow p G 0 x) y +
        p.choose 2 • gradedBracket p G 1 0 (gradedBracket p G 0 0 x y) x := by
  have h := gradedBracket_gradedPow_zero_left x y
  have hswap := gradedCast_gradedBracket_swap x (gradedBracket p G 0 0 x y)
  rw [gradedCast_rfl, gradedCast_rfl] at h
  rw [gradedCast_rfl] at hswap
  rw [← neg_eq_iff_eq_neg] at hswap
  rw [h, ← hswap, smul_neg, neg_add_cancel_right]

/-! ### Brackets with iterated $`p`-powers -/

/-- *A degree-zero class brackets trivially with its iterated {lean}`p`-powers*:
$`[\pi^j x, x] = 0`, since it is the class of the commutator $`[g^{p^j}, g] = 1`. -/
@[simp]
theorem gradedBracket_gradedPowIter_self (j : ℕ) (x : gradedPiece p G 0) :
    gradedBracket p G j 0 (gradedPowIter p G j x) x = 0 := by
  obtain ⟨g, rfl⟩ := gradedMkZero_surjective x
  rw [gradedPowIter_gradedMkZero, gradedBracket_gradedMk_gradedMkZero, gradedMk_eq_zero_iff]
  simp only [commutatorElement_eq_one_iff_commute.mpr (Commute.pow_self g _)]
  exact one_mem _

end TauCeti
