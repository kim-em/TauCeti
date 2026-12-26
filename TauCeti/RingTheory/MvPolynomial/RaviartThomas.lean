/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# The Raviart–Thomas space

For variables indexed by a type $`\sigma` ($`d = \operatorname{card} \sigma` of them) and
$`k : \mathbb{N}`, the *Raviart–Thomas space* {forward}`TauCeti.raviartThomas` applied to σ, R and k
is $`RT_k = P_k^d + x H_k`, the polynomial vector fields $`p + x q` with $`p \in P_k^d`, where
$`P_k^d` is {name}`TauCeti.polyFieldsTotalDegreeLE` of $`\sigma`, $`R` and $`k` (components of total
degree at most $`k`) and $`q \in H_k` homogeneous of degree $`k`, where $`x q`, given by
{name}`TauCeti.xMul` of $`q`, has components $`X(i) \cdot q` (Ern and Guermond, Definition 14.4, p.
163, for $`d \ge 2`; the definition and the results hold for $`d \ge 1`).

## Main results

* {forward}`TauCeti.exists_sum_mul_eval_eq_of_mem_raviartThomas`: over any commutative semiring, for
  $`v \in RT_k` and coefficients $`n`, $`c`, there is a polynomial $`r` of total degree at most $`k`
  with $`\sum_l n_l v_l(x) = r(x)` at every point $`x` with $`\sum_l n_l x_l = c`.
* {forward}`TauCeti.finrank_raviartThomas`: over a field and for $`d \ge 1`,
  $`\dim RT_k = d\, C(k + d, d) + C(k + d - 1, d - 1)` (Ern and Guermond, Lemma 14.6, p. 163, which
  writes it as $`(k + d + 1)\, C(k + d - 1, k)`).
* {forward}`TauCeti.map_polyDivergence_raviartThomas`: over a field of characteristic zero and for
  $`d \ge 1`, the divergence {name}`TauCeti.polyDivergence` maps $`RT_k` onto $`P_k`, and a
  divergence-free field of $`RT_k` lies in $`P_k^d` (Ern and Guermond, Lemma 14.9, p. 164).

Along the way: {forward}`TauCeti.mem_raviartThomas`, $`P_k^d \le RT_k \le P_{k+1}^d` and the
directness of the sum ({forward}`TauCeti.disjoint_polyFieldsTotalDegreeLE_map_xMul`).

## Implementation notes

The sum is direct because the components of $`x q` are homogeneous of degree $`k + 1`. Both
divergence statements use the Euler identity $`\operatorname{div}(x(q)) = (j + d)(q)` for $`q`
homogeneous of degree $`j` ({name}`MvPolynomial.IsHomogeneous.polyDivergence_xMul`): a polynomial
$`r \in P_k` is the divergence of $`\sum_{j \le k} x r_j / (j + d)`, with $`r_j` its homogeneous
components; and for $`v = p + x q` the degree-$`k` component of $`\operatorname{div}(v)` is
$`(k + d) q`, since $`\operatorname{div}(p)` has total degree below $`k`.

The surjectivity argument follows the source's lemma on the divergence of Raviart–Thomas fields in
[NASC/FiniteElements/SobolevAndPolynomialSpaces.lean](https://github.com/bjbraams/lean-NASC/blob/main/NASC/FiniteElements/SobolevAndPolynomialSpaces.lean)
of B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC)
({url}`https://github.com/bjbraams/lean-NASC`).

## References

* A. Ern and J.-L. Guermond, _Finite Elements I: Approximation and Interpolation_, Springer,
  2021, §14.1, pp. 162–164.
-/

public section

namespace TauCeti

open MvPolynomial

/-- The *Raviart–Thomas space* $`RT_k = P_k^d + x H_k` of polynomial vector fields: the sum of the
fields with components of total degree at most {lean}`k` and the fields $`x q` with $`q` homogeneous
of degree {lean}`k`. -/
noncomputable def raviartThomas (σ R : Type*) [CommSemiring R] (k : ℕ) :
    Submodule R (σ → MvPolynomial σ R) :=
  polyFieldsTotalDegreeLE σ R k ⊔ (homogeneousSubmodule σ R k).map xMul

variable {σ R : Type*} [CommSemiring R]

theorem raviartThomas_def (σ R : Type*) [CommSemiring R] (k : ℕ) :
    raviartThomas σ R k = polyFieldsTotalDegreeLE σ R k ⊔ (homogeneousSubmodule σ R k).map xMul :=
  (rfl)

/-- With finitely many variables, the Raviart–Thomas space is a finite module. -/
instance [Finite σ] (k : ℕ) : Module.Finite R (raviartThomas σ R k) := by
  rw [raviartThomas_def]
  exact Module.Finite.of_fg (Submodule.FG.sup .of_finite .of_finite)

/-- A field lies in $`RT_k` if and only if it is $`p + x q` with $`p \in P_k^d` and $`q` homogeneous
of degree {lean}`k`. -/
theorem mem_raviartThomas {k : ℕ} {v : σ → MvPolynomial σ R} :
    v ∈ raviartThomas σ R k ↔
      ∃ p ∈ polyFieldsTotalDegreeLE σ R k, ∃ q : MvPolynomial σ R, q.IsHomogeneous k ∧
        p + xMul q = v := by
  simp only [raviartThomas_def, Submodule.mem_sup, Submodule.mem_map, mem_homogeneousSubmodule]
  constructor
  · rintro ⟨p, hp, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, _, ⟨q, hq, rfl⟩, rfl⟩

theorem polyFieldsTotalDegreeLE_le_raviartThomas (k : ℕ) :
    polyFieldsTotalDegreeLE σ R k ≤ raviartThomas σ R k :=
  le_sup_left

theorem xMul_mem_raviartThomas {k : ℕ} {q : MvPolynomial σ R} (hq : q.IsHomogeneous k) :
    xMul q ∈ raviartThomas σ R k :=
  Submodule.mem_sup_right (Submodule.mem_map_of_mem ((mem_homogeneousSubmodule k q).2 hq))

/-- *Normal traces of Raviart–Thomas fields*, over any commutative semiring: for $`v \in RT_k` and
coefficients {lean}`n` and {lean}`c`, the combination $`\sum_l n_l v_l(x)` agrees with one
polynomial $`r` of total degree at most {lean}`k` at every point $`x` with $`\sum_l n_l x_l = c`. -/
theorem exists_sum_mul_eval_eq_of_mem_raviartThomas [Fintype σ]
    {k : ℕ} {v : σ → MvPolynomial σ R} (hv : v ∈ raviartThomas σ R k) (n : σ → R) (c : R) :
    ∃ r ∈ restrictTotalDegree σ R k, ∀ x : σ → R, ∑ l, n l * x l = c →
      ∑ l, n l * eval x (v l) = eval x r := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_raviartThomas.1 hv
  refine ⟨∑ l, n l • p l + c • q, add_mem (Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).2 (mem_polyFieldsTotalDegreeLE.1 hp l)))
    (Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).2 hq.totalDegree_le)), ?_⟩
  intro x hx
  simp only [Pi.add_apply, xMul_apply, map_add, map_mul, eval_X, map_sum, smul_eval, mul_add,
    Finset.sum_add_distrib]
  rw [← hx, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- $`RT_k \subseteq P_{k+1}^d`: the Raviart–Thomas space has total degree at most $`k + 1` (the
other inclusion $`P_k^d \subseteq RT_k` is
{name}`TauCeti.polyFieldsTotalDegreeLE_le_raviartThomas`). -/
theorem raviartThomas_le_polyFieldsTotalDegreeLE_succ (k : ℕ) :
    raviartThomas σ R k ≤ polyFieldsTotalDegreeLE σ R (k + 1) := by
  refine sup_le (polyFieldsTotalDegreeLE_mono k.le_succ) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact mem_polyFieldsTotalDegreeLE.2 fun i ↦
    ((mem_homogeneousSubmodule k q).1 hq).xMul i |>.totalDegree_le

/-- The sum $`P_k^d + x H_k` is direct: a field $`x q` with $`q` homogeneous of degree {lean}`k` has
components homogeneous of degree $`k + 1`, so it has total degree at most {lean}`k` only if it is
$`0`. -/
theorem disjoint_polyFieldsTotalDegreeLE_map_xMul (k : ℕ) :
    Disjoint (polyFieldsTotalDegreeLE σ R k) ((homogeneousSubmodule σ R k).map xMul) := by
  rw [Submodule.disjoint_def]
  rintro _ hp ⟨q, hq, rfl⟩
  funext i
  by_contra h
  have := (((mem_homogeneousSubmodule k q).1 hq).xMul i).totalDegree h
  have := mem_polyFieldsTotalDegreeLE.1 hp i
  omega

/-- *Dimension of the Raviart–Thomas space*: with $`d \ge 1` variables over a field,
$`\dim RT_k = d\, C(k + d, d) + C(k + d - 1, d - 1)`, the dimension of $`P_k^d` plus that of $`H_k`.
-/
theorem finrank_raviartThomas {K : Type*} [Field K] [Fintype σ] [Nonempty σ] (k : ℕ) :
    Module.finrank K (raviartThomas σ K k) = Fintype.card σ * (k + Fintype.card σ).choose
      (Fintype.card σ) + (k + Fintype.card σ - 1).choose (Fintype.card σ - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card σ = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have h₂ : Module.finrank K ((homogeneousSubmodule σ K k).map xMul) =
      (k + Fintype.card σ - 1).choose (Fintype.card σ - 1) := by
    rw [← (Submodule.equivMapOfInjective _ xMul_injective _).finrank_eq,
      finrank_homogeneousSubmodule_eq_multichoose, hd]
    simpa [Nat.multichoose_eq, add_comm k] using (Nat.choose_symm_add (a := d) (b := k)).symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq (polyFieldsTotalDegreeLE σ K k)
    ((homogeneousSubmodule σ K k).map xMul)
  rw [(disjoint_polyFieldsTotalDegreeLE_map_xMul k).eq_bot, finrank_bot, add_zero,
    finrank_polyFieldsTotalDegreeLE, h₂] at h
  rw [raviartThomas_def, h]

/-- The divergence maps $`RT_k` into $`P_k`. -/
theorem map_polyDivergence_raviartThomas_le [Fintype σ] (k : ℕ) :
    (raviartThomas σ R k).map polyDivergence ≤ restrictTotalDegree σ R k := by
  rw [Submodule.map_le_iff_le_comap, raviartThomas_def]
  refine sup_le (fun v hv ↦ Submodule.map_le_iff_le_comap.1
    (map_polyDivergence_polyFieldsTotalDegreeLE k) (polyFieldsTotalDegreeLE_mono k.le_succ hv)) ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [Submodule.mem_comap, ((mem_homogeneousSubmodule k q).1 hq).polyDivergence_xMul]
    exact Submodule.smul_of_tower_mem _ _
      ((mem_restrictTotalDegree σ k q).2 ((mem_homogeneousSubmodule k q).1 hq).totalDegree_le)

/-- Over a field of characteristic zero with $`d \ge 1` variables, every polynomial of total degree
at most {lean}`k` is the divergence of a field of $`RT_k`: its homogeneous component $`r_j` of
degree $`j \le k` is the divergence of $`x r_j / (j + d)`. -/
theorem restrictTotalDegree_le_map_polyDivergence_raviartThomas {K : Type*} [Field K]
    [CharZero K] [Fintype σ] [Nonempty σ] (k : ℕ) :
    restrictTotalDegree σ K k ≤ (raviartThomas σ K k).map polyDivergence := by
  intro r hr
  have hd (j : ℕ) : ((j + Fintype.card σ : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (by have := Fintype.card_pos (α := σ); omega)
  refine ⟨∑ j ∈ Finset.range (k + 1), ((j + Fintype.card σ : ℕ) : K)⁻¹ •
    xMul (homogeneousComponent j r), Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_, ?_⟩
  · rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).lt_or_eq with hjk | rfl
    · refine polyFieldsTotalDegreeLE_le_raviartThomas k (polyFieldsTotalDegreeLE_mono hjk ?_)
      exact map_xMul_restrictTotalDegree j (Submodule.mem_map_of_mem
        ((mem_restrictTotalDegree σ j _).2 (homogeneousComponent_isHomogeneous j r).totalDegree_le))
    · exact xMul_mem_raviartThomas (homogeneousComponent_isHomogeneous j r)
  rw [map_sum]
  simp only [map_smul, (homogeneousComponent_isHomogeneous _ r).polyDivergence_xMul,
    ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (hd _)]
  -- the components above the total degree of `r` vanish
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ
      ((mem_restrictTotalDegree σ k r).1 hr))) fun j _ hj ↦ homogeneousComponent_eq_zero j r
        (by simpa using hj), sum_homogeneousComponent]

/-- *The divergence on the Raviart–Thomas space.* Over a field of characteristic zero with
$`d \ge 1` variables, the divergence maps $`RT_k` onto $`P_k`, and a divergence-free field of
$`RT_k` lies in $`P_k^d`: for $`v = p + x q`, the degree-{lean}`k` component of
$`\operatorname{div}(v)` is $`(k + d) q`. -/
theorem map_polyDivergence_raviartThomas {K : Type*} [Field K] [CharZero K] [Fintype σ]
    [Nonempty σ] (k : ℕ) :
    (raviartThomas σ K k).map polyDivergence = restrictTotalDegree σ K k ∧
      ∀ v ∈ raviartThomas σ K k, polyDivergence v = 0 → v ∈ polyFieldsTotalDegreeLE σ K k := by
  refine ⟨le_antisymm (map_polyDivergence_raviartThomas_le k)
    (restrictTotalDegree_le_map_polyDivergence_raviartThomas k), fun v hv hdiv ↦ ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_raviartThomas.1 hv
  have h := congrArg (homogeneousComponent k) hdiv
  rw [map_add, map_add, homogeneousComponent_polyDivergence_eq_zero hp, zero_add,
    hq.polyDivergence_xMul, map_nsmul, homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule k q).2 hq), ite_eq_left rfl, map_zero, smul_eq_zero] at h
  rcases h with h | rfl
  · have := Fintype.card_pos (α := σ); omega
  · rwa [map_zero, add_zero]

end TauCeti
