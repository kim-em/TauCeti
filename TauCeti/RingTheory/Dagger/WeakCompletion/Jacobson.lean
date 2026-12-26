/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.Dagger.WeakCompletion.Quotient
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.Algebra.BigOperators.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobson radical and units of a weak completion

For any commutative ring $`O`, parameter $`\pi : O`, and finitely generated $`O`-algebra $`S`, the
image of $`\pi` in the Monsky–Washnitzer weak completion $`S^\dagger` lies in the Jacobson radical
of $`S^\dagger`.

The point is that the geometric series $`(1 - \pi z)^{-1} = \sum_{m \ge 0} (\pi z)^m` of an
overconvergent expansion $`z = \sum_{j \ge 0} \pi^j P_j(x)` with $`\deg P_j \le c (j + 1)` remains
overconvergent: shifting by the factor $`\pi` gives $`\pi z = \sum_{k \ge 1} \pi^k P_{k-1}(x)` with
homogeneous degree bound $`c k`, so the Cauchy recurrence $`R_0 = 1`,
$`R_{n+1} = \sum_{j \le n} P_j R_{n-j}` produces polynomials of total degree at most
$`c n \le c (n + 1)` whose $`\pi`-adic series solves $`(1 - \pi z) u = 1` inside the degree-growth
set.

Consequently, reduction modulo any positive power $`\pi^n` is a local homomorphism, and an element
of $`S^\dagger` is a unit if and only if its reduction modulo $`\pi` is a unit of $`S / \pi S`. In
particular, while for module-finite $`S` the map $`S \to S^\dagger` is bijective if and only if $`S`
is $`\pi`-adically complete, in at least one variable $`1 \pm \pi X_i` are invertible in
$`S[X]^\dagger`, so $`S[X] \to S[X]^\dagger` is bijective if and only if the image of $`\pi` in $`S`
is nilpotent.

Nothing here requires $`O` to be noetherian, a valuation ring, or $`\pi`-adically complete.

## Main results

* {forward}`TauCeti.Dagger.exists_mem_weakCompletionSet_one_sub_algebraMap_mul_mul_eq_one`:
  $`1 - \pi z` has an inverse in $`\operatorname{weakCompletionSet}(\pi, x)` whenever
  $`z \in \operatorname{weakCompletionSet}(\pi, x)`.
* {forward}`TauCeti.Dagger.weakCompletion.algebraMap_mem_jacobson` and
  {forward}`TauCeti.Dagger.weakCompletion.span_algebraMap_le_jacobson`:
  $`\operatorname{algebraMap}(O, S^\dagger, \pi)` lies in the Jacobson radical of $`S^\dagger`.
* {forward}`TauCeti.Dagger.weakCompletion.isLocalHom_eval` and
  {forward}`TauCeti.Dagger.weakCompletion.isUnit_of_iff`: reduction modulo any positive power
  $`\pi^n` is a local homomorphism, so the image of $`s : S` in $`S^\dagger` is a unit iff its
  residue class in $`S / \pi S` is a unit.
* {forward}`TauCeti.Dagger.weakCompletion.of_mvPolynomial_bijective_iff`: for nonempty finite
  $`\sigma`, $`S[X_\sigma] \to S[X_\sigma]^\dagger` is bijective iff
  $`\operatorname{algebraMap}(O, S, \pi)` is nilpotent.

## References

* P. Monsky and G. Washnitzer, _Formal cohomology. I_, Ann. of Math. 88 (1968), §2, Theorem 2.1.
* M. van der Put, _The cohomology of Monsky and Washnitzer_, Mém. Soc. Math. France 23 (1986),
  §2, (2.1).
-/

public section

namespace TauCeti.Dagger

open Finset MvPolynomial

section GeometricSeries

variable {O S ι : Type*} [CommRing O] [CommRing S] [Algebra O S]

/-- Recursive polynomial coefficients for the formal geometric inverse $`u = 1 + (\pi z) u` of
$`1 - \pi z`, when $`z` has expansion polynomials {lean}`P`. -/
private noncomputable def geomPoly (P : ℕ → MvPolynomial ι O) : ℕ → MvPolynomial ι O
  | 0 => 1
  | n + 1 =>
    ∑ j ∈ (range (n + 1)).attach,
      P j.val *
        have : n - j.val < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j.val)
        geomPoly P (n - j.val)

private theorem geomPoly_zero (P : ℕ → MvPolynomial ι O) : geomPoly P 0 = 1 := by
  rw [geomPoly]

private theorem geomPoly_succ (P : ℕ → MvPolynomial ι O) (n : ℕ) :
    geomPoly P (n + 1) = ∑ j ∈ range (n + 1), P j * geomPoly P (n - j) := by
  rw [geomPoly]
  exact sum_attach (range (n + 1)) fun k ↦ P k * geomPoly P (n - k)

private theorem totalDegree_geomPoly_le {P : ℕ → MvPolynomial ι O} {c : ℕ}
    (hP : ∀ j, (P j).totalDegree ≤ c * (j + 1)) :
    ∀ n, (geomPoly P n).totalDegree ≤ c * n
  | 0 => by simp [geomPoly_zero]
  | n + 1 => by
    rw [geomPoly_succ]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsum : j + 1 + (n - j) = n + 1 := by omega
    have ih : (geomPoly P (n - j)).totalDegree ≤ c * (n - j) :=
      have : n - j < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j)
      totalDegree_geomPoly_le hP (n - j)
    refine (totalDegree_mul _ _).trans ((add_le_add (hP j) ih).trans ?_)
    rw [← mul_add, hsum]

private theorem geomPoly_eq_ite_add_sum_antidiagonal (P : ℕ → MvPolynomial ι O) (m : ℕ) :
    geomPoly P m =
      (if m = 0 then 1 else 0) +
        ∑ ab ∈ antidiagonal m, (Nat.casesOn ab.1 0 P) * geomPoly P ab.2 := by
  rcases m with _ | n
  · simp [geomPoly_zero]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ' (fun i ↦ Nat.casesOn i 0 P * geomPoly P (n + 1 - i)), geomPoly_succ]
    simp

/-- For any {lean}`z` in the degree-growth set of {lean}`x`, $`1 - \pi z` has a multiplicative
inverse in the same degree-growth set. -/
theorem exists_mem_weakCompletionSet_one_sub_algebraMap_mul_mul_eq_one (π : O) {x : ι → S}
    {z : piAdicCompletion π S} (hz : z ∈ weakCompletionSet π x) :
    ∃ u ∈ weakCompletionSet π x,
      (1 - algebraMap O (piAdicCompletion π S) π * z) * u = 1 := by
  obtain ⟨c, P, hP, hz⟩ := mem_weakCompletionSet_iff.mp hz
  let Q : ℕ → MvPolynomial ι O := fun j ↦ Nat.casesOn j 0 P
  have hdeg (n : ℕ) : (geomPoly P n).totalDegree ≤ c * (n + 1) :=
    (totalDegree_geomPoly_le hP n).trans (Nat.mul_le_mul_left c (Nat.le_succ n))
  obtain ⟨u, hu, hue⟩ := exists_mem_weakCompletionSet_of_degree_le π x (geomPoly P) hdeg
  refine ⟨u, hu, ?_⟩
  suffices hfix : 1 + algebraMap O (piAdicCompletion π S) π * z * u = u by
    linear_combination -hfix
  apply AdicCompletion.ext_evalₐ
  intro k
  set e : S ⧸ Ideal.span {algebraMap O S π} ^ k :=
    Ideal.Quotient.mk (Ideal.span {algebraMap O S π} ^ k) (algebraMap O S π) with he
  have hek : e ^ k = 0 := by
    rw [he, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) k
  have hπz : AdicCompletion.evalₐ _ k (algebraMap O (piAdicCompletion π S) π * z) =
      ∑ m ∈ range k, e ^ m *
        Ideal.Quotient.mk (Ideal.span {algebraMap O S π} ^ k) (aeval x (Q m)) := by
    rw [map_mul, IsScalarTower.algebraMap_apply O S (piAdicCompletion π S), AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, hz k, ← map_mul, mul_sum]
    have hshift :
        Ideal.Quotient.mk (Ideal.span {algebraMap O S π} ^ k)
          (∑ j ∈ range k, algebraMap O S π * (algebraMap O S π ^ j * aeval x (P j))) =
        ∑ m ∈ range (k + 1), e ^ m *
          Ideal.Quotient.mk (Ideal.span {algebraMap O S π} ^ k) (aeval x (Q m)) := by
      rw [sum_range_succ']
      simp [Q, ← he, pow_succ', mul_assoc]
    rw [hshift, sum_range_succ, hek, zero_mul, add_zero]
  rw [map_add, map_one, map_mul, hπz, hue k]
  simp only [map_sum, map_mul, map_pow, ← he]
  rw [TauCeti.sum_range_pow_mul_mul_sum_range_pow_mul_of_pow_eq_zero hek]
  rcases k with _ | k
  · have : Subsingleton (S ⧸ Ideal.span {algebraMap O S π} ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  · have hone : (1 : S ⧸ Ideal.span {algebraMap O S π} ^ (k + 1)) =
        ∑ m ∈ range (k + 1), e ^ m *
          (if m = 0 then (1 : S ⧸ Ideal.span {algebraMap O S π} ^ (k + 1)) else 0) := by
      simp
    rw [hone, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← mul_add, geomPoly_eq_ite_add_sum_antidiagonal P m]
    congr 1
    simp [Q, apply_ite]

end GeometricSeries

namespace weakCompletion

variable {O : Type*} [CommRing O] (π : O) {S : Type*} [CommRing S] [Algebra O S]
  [Algebra.FiniteType O S]

/-- Every element of the form $`1 - \pi z` in a weak completion is a unit. -/
theorem isUnit_one_sub_algebraMap_mul (z : weakCompletion π S) :
    IsUnit (1 - algebraMap O (weakCompletion π S) π * z) := by
  classical
  obtain ⟨g, hg⟩ := Algebra.FiniteType.out (R := O) (A := S)
  have hx : Algebra.adjoin O (Set.range ((↑) : g → S)) = ⊤ := by
    simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using hg
  have hz : (z : piAdicCompletion π S) ∈ weakCompletionSet π ((↑) : g → S) := by
    rw [← coe_weakCompletion π _ hx]
    exact z.property
  obtain ⟨u, hu, hmul⟩ := exists_mem_weakCompletionSet_one_sub_algebraMap_mul_mul_eq_one π hz
  have hu' : u ∈ weakCompletion π S := by
    rw [← SetLike.mem_coe, coe_weakCompletion π _ hx]
    exact hu
  refine IsUnit.of_mul_eq_one ⟨u, hu'⟩ (Subtype.ext ?_)
  simpa using hmul

/-- Every element of the form $`1 + \pi z` in a weak completion is a unit. -/
theorem isUnit_one_add_algebraMap_mul (z : weakCompletion π S) :
    IsUnit (1 + algebraMap O (weakCompletion π S) π * z) := by
  simpa [sub_neg_eq_add] using isUnit_one_sub_algebraMap_mul π (-z)

variable (S) in
/-- The image of the parameter {lean}`π` lies in the Jacobson radical of the weak completion
$`S^\dagger`.
-/
theorem algebraMap_mem_jacobson :
    algebraMap O (weakCompletion π S) π ∈ Ring.jacobson (weakCompletion π S) :=
  Ring.mem_jacobson_iff.mpr fun z ↦ by
    simpa [add_comm] using isUnit_one_add_algebraMap_mul π z

variable (S) in
/-- The principal ideal generated by {lean}`π` in $`S^\dagger` is contained in the Jacobson radical
of $`S^\dagger`.
-/
theorem span_algebraMap_le_jacobson :
    Ideal.span {algebraMap O (weakCompletion π S) π} ≤ Ring.jacobson (weakCompletion π S) :=
  (Ring.jacobson (weakCompletion π S)).span_singleton_le_iff_mem.mpr (algebraMap_mem_jacobson π S)

/-- Reduction modulo any positive power $`\pi^n` is a local homomorphism on $`S^\dagger`. -/
instance isLocalHom_eval (n : ℕ) [NeZero n] : IsLocalHom (eval π n (S := S)) := by
  have h : IsLocalHom (eval π n (S := S)).toRingHom := by
    rw [RingHom.isLocalHom_iff_ker_le_jacobson (eval_surjective π n), AlgHom.toRingHom_eq_coe,
      ker_eval]
    exact (Ideal.pow_le_self (NeZero.ne n)).trans (span_algebraMap_le_jacobson π S)
  exact ⟨h.map_nonunit⟩

/-- The image of $`s : S` in $`S^\dagger` is a unit if and only if the residue class of {lean}`s`
modulo {lean}`π` is a unit in $`S / \pi S`. -/
theorem isUnit_of_iff (s : S) :
    IsUnit (of π S s) ↔ IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap O S π}) s) := by
  rw [← isUnit_map_iff (eval π 1), eval_of,
    ← MulEquiv.isUnit_map (Ideal.quotEquivOfEq (pow_one (Ideal.span {algebraMap O S π}))),
    Ideal.quotEquivOfEq_mk]

/-- For a nonempty finite index type {lean}`σ`, the canonical map
$`S[X_\sigma] \to S[X_\sigma]^\dagger` is bijective if and only if the image of {lean}`π` in
{lean}`S` is nilpotent. -/
theorem of_mvPolynomial_bijective_iff {σ : Type*} [Nonempty σ] [Finite σ] :
    Function.Bijective (of π (MvPolynomial σ S)) ↔ IsNilpotent (algebraMap O S π) := by
  refine ⟨fun hbij ↦ ?_, fun hπ ↦ of_bijective_of_isNilpotent ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty σ›
    let e := AlgEquiv.ofBijective (of π (MvPolynomial σ S)) hbij
    let p : MvPolynomial σ S := 1 + MvPolynomial.C (algebraMap O S π) * MvPolynomial.X i
    have hu : IsUnit (of π (MvPolynomial σ S) p) := by
      simp only [p, map_add, map_one, map_mul, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply O S (MvPolynomial σ S), AlgHom.commutes]
      exact isUnit_one_add_algebraMap_mul π _
    have hu' : IsUnit p := by
      rw [← e.symm_apply_apply p, AlgEquiv.ofBijective_apply]
      exact hu.map e.symm
    have h10 : Finsupp.single i 1 ≠ (0 : σ →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
    have hnil := (MvPolynomial.isUnit_iff.mp hu').2 (Finsupp.single i 1) h10
    have hc : p.coeff (Finsupp.single i 1) = algebraMap O S π := by
      classical
      simp [p, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rwa [hc] at hnil
  · rw [IsScalarTower.algebraMap_apply O S (MvPolynomial σ S)]
    exact hπ.map _

end weakCompletion

end TauCeti.Dagger
