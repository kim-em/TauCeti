/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.ContentIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Families of vectors and operators depending polynomially on a parameter

A family $`c \mapsto \sum_{m < d} c^m \cdot u(m)` of vectors of a module, or of linear maps between
modules, is the general shape of a family depending polynomially on a scalar parameter. This file
proves the two statements such a family is used through.

_Recovering the coefficients._ Let $`R` be an infinite integral domain and $`M` a torsion-free
$`R`-module. Then the coefficients of a power sum in $`M` are determined by its values: if
$`\sum_{m < d} c^m \cdot u(m) = 0` for every $`c : R`, then $`u(m) = 0` for every $`m < d`
({forward}`TauCeti.eq_zero_of_forall_sum_range_pow_smul_eq_zero`), and two power sums of the same
length that agree at every $`c : R` have the same coefficients below that length
({forward}`TauCeti.eq_of_forall_sum_range_pow_smul_eq`). Neither hypothesis can be dropped. Over the
finite field $`\mathbb{F}_2` the functions $`c \mapsto c` and $`c \mapsto c^2` agree. In the
$`\mathbb{Z}`-module $`\mathbb{Z}/2`, which has torsion, $`c \mapsto c \cdot 1` and
$`c \mapsto c^2 \cdot 1` agree. Over an arbitrary commutative ring the values still determine the
coefficients up to the Vandermonde determinant of the evaluation points, by Cramer's rule
({forward}`TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul`). For instance, if the points and the
values lie in a subring $`S`, then the determinant times each coefficient lies in $`S`. If the
pairwise differences of the points are units, so is the determinant, and the values at the points of
a polynomial of smaller degree generate its content ideal, the ideal of its coefficients
({forward}`Polynomial.span_eval_eq_contentIdeal_of_natDegree_lt`).

_Producing the coefficients._ Conversely, let $`K` be a commutative semiring and $`f(c)` a family
of $`K`-linear maps between modules with finite bases. If every matrix entry of $`f(c)` against
these bases is a fixed polynomial evaluated at $`c`, then $`f` is such a power sum: there are a
length $`d` and linear maps $`A(m)` with $`f(c) = \sum_{m < d} c^m \cdot A(m)` for every $`c : K`
({forward}`Module.Basis.exists_forall_eq_sum_pow_smul_of_toMatrix_eq_eval`).

Together they are how a representation of a matrix group whose matrix entries are polynomial
functions is expanded along a one-parameter subgroup and its terms then identified.

## Main results

* {forward}`TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul`: over any commutative ring, the
  Vandermonde determinant of $`d` points times a coefficient of a power sum of length $`d` is a
  linear combination of the values of the power sum at the points.
* {forward}`Polynomial.span_eval_eq_contentIdeal_of_natDegree_lt`: the values of a polynomial at
  more points than its degree, with unit pairwise differences, generate its content ideal.
* {forward}`TauCeti.eq_zero_of_forall_sum_range_pow_smul_eq_zero`: the coefficients below $`d` of an
  identically vanishing power sum $`\sum_{m < d} c^m \cdot u(m)` are zero.
* {forward}`TauCeti.eq_of_forall_sum_range_pow_smul_eq`: two power sums of length $`d` agreeing at
  every point have the same coefficients below $`d`.
* {forward}`TauCeti.mem_of_forall_sum_range_pow_smul_mem`: over a field, a subspace containing the
  values of a power sum of length $`d` at $`d` distinct points contains its coefficients.
* {forward}`Module.Basis.exists_forall_eq_sum_pow_smul_of_toMatrix_eq_eval`: a family of linear maps
  with polynomial matrix entries is a finite power sum of fixed linear maps.
-/

public section

universe u v v' w w'

namespace TauCeti

/-! ## Recovering the coefficients from the values -/

section Coefficients

/-- *Cramer's rule for power sums.* Over any commutative ring, the Vandermonde determinant of
{lean}`d` points $`x(i)` times a coefficient {lean}`u m` of a power sum
$`c \mapsto \sum_{k < d} c^k \cdot u(k)` is a fixed linear combination of the values of the power
sum at the points, with coefficients the entries of the adjugate of the Vandermonde matrix. -/
theorem det_vandermonde_smul_eq_sum_adjugate_smul {R : Type u} [CommRing R] {M : Type v}
    [AddCommMonoid M] [Module R M] {d : ℕ} (x : Fin d → R) (u : ℕ → M) (m : Fin d) :
    (Matrix.vandermonde x).det • u m = ∑ i, (Matrix.vandermonde x).adjugate m i •
      ∑ k ∈ Finset.range d, x i ^ k • u k := by
  set V := Matrix.vandermonde x
  have hdet : V.det • u m = ∑ k, (V.adjugate * V) m k • u k := by
    simp [Matrix.adjugate_mul, Matrix.one_apply, ite_smul]
  rw [hdet]
  simp_rw [Matrix.mul_apply, Finset.sum_smul, mul_smul, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ x _ ^ k • u k), Finset.smul_sum]
  rw [Finset.sum_comm]
  simp [V, Matrix.vandermonde_apply]

variable {R : Type u} [CommRing R] [IsDomain R] [Infinite R] {M : Type v} [AddCommMonoid M]
  [Module R M] [Module.IsTorsionFree R M]

/-- *A power sum with vector coefficients that vanishes identically has zero coefficients.*
Let {lean}`R` be an infinite integral domain and {lean}`M` a torsion-free {lean}`R`-module. If
$`\sum_{m < d} c^m \cdot u(m) = 0` for every $`c : R`, then {lean}`u m = 0` for every $`m < d`. -/
theorem eq_zero_of_forall_sum_range_pow_smul_eq_zero {d : ℕ} {u : ℕ → M}
    (h : ∀ c : R, ∑ m ∈ Finset.range d, c ^ m • u m = 0) {m : ℕ} (hm : m < d) : u m = 0 := by
  -- Evaluating at `d` distinct points and applying Cramer's rule gives `det V • u m = 0` for
  -- their Vandermonde matrix `V`, and `det V ≠ 0` because the points are distinct.
  set x : Fin d → R := fun i ↦ Infinite.natEmbedding R i
  have hV : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    ((Infinite.natEmbedding R).injective.comp Fin.val_injective)
  rw [← smul_eq_zero_iff_right hV]
  simpa [x, h] using det_vandermonde_smul_eq_sum_adjugate_smul x u ⟨m, hm⟩

/-- *Two power sums with vector coefficients that agree at every point have the same coefficients.*
Let {lean}`R` be an infinite integral domain and {lean}`M` a torsion-free {lean}`R`-module. If
$`\sum_{m < d} c^m \cdot u(m) = \sum_{m < d} c^m \cdot v(m)` for every $`c : R`, then
{lean}`u m = v m` for every $`m < d`. -/
theorem eq_of_forall_sum_range_pow_smul_eq {d : ℕ} {u v : ℕ → M}
    (h : ∀ c : R, ∑ m ∈ Finset.range d, c ^ m • u m = ∑ m ∈ Finset.range d, c ^ m • v m)
    {m : ℕ} (hm : m < d) : u m = v m := by
  -- Cramer's rule at `d` distinct points expresses `det V • u m` and `det V • v m` through the
  -- same values, and `det V ≠ 0` because the points are distinct.
  set x : Fin d → R := fun i ↦ Infinite.natEmbedding R i
  have hV : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    ((Infinite.natEmbedding R).injective.comp Fin.val_injective)
  rw [← smul_right_inj hV, det_vandermonde_smul_eq_sum_adjugate_smul x u ⟨m, hm⟩,
    det_vandermonde_smul_eq_sum_adjugate_smul x v ⟨m, hm⟩]
  simp only [h]

/-- *The coefficients of a power sum lie in every subspace containing enough of its values.* Over a
field {lean}`K`, if the values $`\sum_{k < d} x(i)^k \cdot u(k)` of a power sum at {lean}`d`
distinct points $`x(i)` lie in a subspace {lean}`W`, then so does every coefficient {lean}`u m` with
$`m < d`. Unlike {name}`TauCeti.eq_zero_of_forall_sum_range_pow_smul_eq_zero`, only {lean}`d` values
are used, so this applies over a finite field with at least {lean}`d` elements. -/
theorem mem_of_forall_sum_range_pow_smul_mem {K : Type u} [Field K] {M : Type v}
    [AddCommGroup M] [Module K M] (W : Submodule K M) {d : ℕ} {x : Fin d → K}
    (hx : Function.Injective x) {u : ℕ → M}
    (h : ∀ i, ∑ k ∈ Finset.range d, x i ^ k • u k ∈ W) {m : ℕ} (hm : m < d) : u m ∈ W := by
  -- Cramer's rule writes `det V • u m` as a combination of the values, and `det V ≠ 0`.
  have hV : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [← W.smul_mem_iff hV, det_vandermonde_smul_eq_sum_adjugate_smul x u ⟨m, hm⟩]
  exact W.sum_mem fun i _ ↦ W.smul_mem _ (h i)

end Coefficients

end TauCeti

-- The leading explicit argument is a polynomial, so this lives in its namespace and is used
-- through dot notation.
namespace Polynomial

/-- If a polynomial {lean}`P` has degree less than {lean}`N`, and {lean}`N` points $`x(i)` have
pairwise differences that are units, then the values $`P(x(i))` generate the content ideal of
{lean}`P`, the ideal generated by its coefficients. -/
theorem span_eval_eq_contentIdeal_of_natDegree_lt {R : Type u} [CommRing R] (P : R[X]) {N : ℕ}
    (hP : P.natDegree < N) {x : Fin N → R} (hx : Pairwise fun i j ↦ IsUnit (x i - x j)) :
    Ideal.span (Set.range fun i ↦ P.eval (x i)) = P.contentIdeal := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · -- Each value is a combination of the coefficients.
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, eval_eq_sum_range' hP]
    exact Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (coeff_mem_contentIdeal P k)
  · -- Cramer's rule recovers each coefficient of `P` from its values, up to the Vandermonde
    -- determinant of the `xᵢ`, which is a unit.
    intro _ hc
    obtain ⟨k, hk, rfl⟩ := mem_coeffs_iff.mp hc
    have hV : IsUnit (Matrix.vandermonde x).det := by
      simp only [Matrix.det_vandermonde, IsUnit.prod_iff]
      exact fun i _ j hj ↦ hx (Finset.mem_Ioi.mp hj).ne'
    have key := TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul x P.coeff
      ⟨k, (le_natDegree_of_mem_supp k hk).trans_lt hP⟩
    simp only [smul_eq_mul, mul_comm (x _ ^ _), ← eval_eq_sum_range' hP] at key
    rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hV, key]
    exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Polynomial

/-! ## Producing the coefficients from polynomial matrix entries -/

-- The leading explicit argument is a `Module.Basis`, so this lives in its namespace and is used
-- through dot notation.
namespace Module.Basis

/-- *A family of linear maps whose matrix entries are polynomial in the parameter is a finite power
sum of fixed linear maps.* Let {lean}`K` be a commutative semiring, {lean}`b` and {lean}`b'` finite
bases of {lean}`V` and {lean}`W`, and {lean}`f : K → V →ₗ[K] W`. If the matrix of $`f(c)` against
{lean}`b` and {lean}`b'` has entries {name}`Polynomial.eval` of $`Q(a, a')` at $`c` for every
$`c : K`, then there are $`d : \mathbb{N}` and linear maps $`A(m)` in {lean}`V →ₗ[K] W` with
$`f(c) = \sum_{m < d} c^m \cdot A(m)` for every $`c : K`. -/
theorem exists_forall_eq_sum_pow_smul_of_toMatrix_eq_eval {K : Type u} [CommSemiring K]
    {V : Type v} {W : Type v'} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    {ι : Type w} {κ : Type w'} [Fintype ι] [Finite κ] [DecidableEq ι]
    (b : Module.Basis ι K V) (b' : Module.Basis κ K W) (f : K → V →ₗ[K] W)
    (Q : κ → ι → Polynomial K)
    (hQ : ∀ (c : K) (a : κ) (a' : ι), LinearMap.toMatrix b b' (f c) a a' = (Q a a').eval c) :
    ∃ (d : ℕ) (A : ℕ → V →ₗ[K] W), ∀ c : K, f c = ∑ m ∈ Finset.range d, c ^ m • A m := by
  have := Fintype.ofFinite κ
  refine ⟨(Finset.univ.sup fun q : κ × ι ↦ (Q q.1 q.2).natDegree) + 1,
    fun m ↦ (LinearMap.toMatrix b b').symm (.of fun a a' ↦ (Q a a').coeff m), fun c ↦ ?_⟩
  refine (LinearMap.toMatrix b b').injective ?_
  ext a a'
  have hdeg : (Q a a').natDegree < (Finset.univ.sup fun q : κ × ι ↦ (Q q.1 q.2).natDegree) + 1 :=
    Nat.lt_succ_of_le <| Finset.le_sup (f := fun q : κ × ι ↦ (Q q.1 q.2).natDegree)
      (Finset.mem_univ (a, a'))
  simp [hQ, Polynomial.eval_eq_sum_range' hdeg, Matrix.sum_apply, mul_comm]

end Module.Basis
