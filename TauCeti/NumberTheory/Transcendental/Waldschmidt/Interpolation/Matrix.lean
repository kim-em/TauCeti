/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Data
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# The interpolation matrix of Waldschmidt's linear forms estimate

Waldschmidt's interpolation matrix has a row for each auxiliary function
$`F(z) \exp(t (z_0 + \lambda_1 z_1 + \cdots + \lambda_{m-1} z_{m-1}))`, with $`F` a polynomial of
total degree at most $`T_0` and $`|t| \le T_1`, and a column for each differential operator
$`P(\partial/\partial z_0)` and grid point $`s \cdot y`; its entries are the coefficient-field
factors {name}`TauCeti.waldschmidtOperatorEntry`. With the monomials $`z^{\tau}` as the polynomials
$`F` there are $`L_m = \binom{T_0 + m}{m} (2 T_1 + 1)` rows, the first factor being the dimension
{name}`TauCeti.finrank_restrictTotalDegree` of the polynomials of total degree at most $`T_0` in
$`m` variables.

In the rank argument of the proof, the grid points are confined to a subspace: one takes the columns
with $`s` in a subspace $`V \subseteq K^m` of dimension $`d` containing the coefficient vector
$`(\beta_1, \ldots, \beta_{m-1}, -1)` of the normalized linear form. The grid points $`s \cdot y`,
$`s \in V`, together with the direction $`e_0` of the derivatives then span a subspace $`W` of
dimension exactly $`d` ({name}`TauCeti.finrank_map_waldschmidtPointMap_sup`). The restriction to
$`W` of a polynomial of total degree at most $`T_0` is a polynomial of total degree at most $`T_0`
in $`d` coordinates, and $`\partial/\partial z_0` is a derivative along $`W`, so each row of the
matrix on these columns is determined by such a restricted polynomial and by $`t`. Hence these
columns span a space of dimension at most

$`L_d = \binom{T_0 + d}{d} (2 T_1 + 1)`

when $`|t| \le T_1`. This file proves only this upper bound on the rank, for arbitrary families of
rows and columns. That the bound $`L_d` is attained, for the monomial rows and under the additional
hypotheses of Waldschmidt's zero estimate, is a separate result not proved here.

## Main definitions

* $`\operatorname{waldschmidtInterpolationMatrix}(\alpha, b, F, t, P, s)`: the matrix of entries
  $`\operatorname{waldschmidtOperatorEntry}(\alpha, b, t(r), s(c), F(r), P(c))`.

## Main results

* {forward}`TauCeti.rank_waldschmidtInterpolationMatrix_le_of_mem`: if the grid points and $`e_0`
  lie in a subspace $`W`, the rank is at most $`\binom{T_0 + \dim W}{\dim W} \cdot \#\{t\}`.
* {forward}`TauCeti.rank_waldschmidtInterpolationMatrix_le`: if the column indices $`s` lie in a
  subspace $`V` containing the coefficient vector, the rank is at most
  $`\binom{T_0 + \dim V}{\dim V} \cdot \#\{t\}`, that is, at most $`L_d` with $`d = \dim V` when
  $`|t| \le T_1`.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §§9.2.1, 9.2.3.
-/

public section

open Finset Function MvPolynomial Module

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K]

/-- Waldschmidt's interpolation matrix: the row $`r` is the auxiliary function with polynomial
$`F(r)` and exponent $`t(r)`, the column $`c` is the differential operator
$`(P c)(\partial/\partial z_0)` at the grid point $`s c \cdot y`, and the entry is the
coefficient-field factor
$`\operatorname{waldschmidtOperatorEntry}(\alpha, b, t(r), s(c), F(r), P(c))`. -/
noncomputable def waldschmidtInterpolationMatrix {ι κ : Type*} (α b : Fin (n + 1) → K)
    (F : ι → MvPolynomial (Fin (n + 1)) K) (t : ι → ℤ) (P : κ → Polynomial K)
    (s : κ → Fin (n + 1) → ℤ) : Matrix ι κ K :=
  Matrix.of fun r c ↦ waldschmidtOperatorEntry α b (t r) (s c) (F r) (P c)

@[simp]
theorem waldschmidtInterpolationMatrix_apply {ι κ : Type*} (α b : Fin (n + 1) → K)
    (F : ι → MvPolynomial (Fin (n + 1)) K) (t : ι → ℤ) (P : κ → Polynomial K)
    (s : κ → Fin (n + 1) → ℤ) (r : ι) (c : κ) :
    waldschmidtInterpolationMatrix α b F t P s r c =
      waldschmidtOperatorEntry α b (t r) (s c) (F r) (P c) :=
  (rfl)

/-- On columns whose grid points lie in a subspace {lean}`W` containing $`e_0`, the row of the
interpolation matrix with polynomial {lean}`F` and exponent $`t'` is the image under a linear map
$`\Phi t'` of the restriction of {lean}`F` to {lean}`W`, a polynomial of total degree at most
{lean}`T₀` in $`\dim W` coordinates. -/
private theorem exists_row_waldschmidtInterpolationMatrix_mem_map {ι κ : Type*}
    (α b : Fin (n + 1) → K) {F : ι → MvPolynomial (Fin (n + 1)) K} (t : ι → ℤ)
    (P : κ → Polynomial K) {s : κ → Fin (n + 1) → ℤ} {T₀ : ℕ}
    (hF : ∀ r, F r ∈ restrictTotalDegree (Fin (n + 1)) K T₀)
    {W : Submodule K (Fin (n + 1) → K)} (hW : Pi.single 0 1 ∈ W)
    (hs : ∀ c, waldschmidtPoint b (s c) ∈ W) :
    ∃ Φ : ℤ → MvPolynomial (Fin (finrank K W)) K →ₗ[K] κ → K, ∀ r,
      (waldschmidtInterpolationMatrix α b F t P s).row r ∈
        (restrictTotalDegree (Fin (finrank K W)) K T₀).map (Φ (t r)) := by
  classical
  set d := finrank K W
  -- Coordinates on `W`: `ψ` is a basis of `W`, and substituting `f` restricts polynomials to `W`.
  let ψ := Module.finBasis K W
  let f : Fin (n + 1) → MvPolynomial (Fin d) K := fun i ↦ ∑ j, C ((ψ j : Fin (n + 1) → K) i) * X j
  have hf (i : Fin (n + 1)) : (f i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (by simp)
  have hrepr (w : W) (i : Fin (n + 1)) :
      ∑ j, ψ.repr w j * (ψ j : Fin (n + 1) → K) i = (w : Fin (n + 1) → K) i := by
    have h := congrArg (fun v : W ↦ (v : Fin (n + 1) → K) i) (ψ.sum_repr w)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  -- The derivative `∂/∂z₀` becomes the derivative `D` of `W` in the direction `e₀`.
  let a := ψ.repr ⟨Pi.single 0 1, hW⟩
  let D : Derivation K (MvPolynomial (Fin d) K) (MvPolynomial (Fin d) K) := ∑ j, a j • pderiv j
  have hD (G : MvPolynomial (Fin (n + 1)) K) : D (aeval f G) = aeval f (pderiv 0 G) := by
    have hfj (i : Fin (n + 1)) (j : Fin d) : pderiv j (f i) = C ((ψ j : Fin (n + 1) → K) i) := by
      simp [f, pderiv_X, Pi.single_apply]
    calc D (aeval f G) = ∑ i, aeval f (pderiv i G) * C (∑ j, a j * (ψ j : Fin (n + 1) → K) i) := by
          simp only [_root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, pderiv_aeval, hfj,
            smul_sum, map_sum, C_mul, mul_sum, D]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_eq_C_mul]
          ring
      _ = aeval f (pderiv 0 G) := by
          simp_rw [a, hrepr]
          simp [Pi.single_apply]
  have hDk (k : ℕ) (G : MvPolynomial (Fin (n + 1)) K) :
      (⇑D)^[k] (aeval f G) = aeval f ((pderiv 0)^[k] G) := by
    induction k generalizing G with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, hD, ih]
  -- Evaluation at the grid points factors through the restriction to `W`.
  let u : κ → Fin d → K := fun c ↦ ψ.repr ⟨_, hs c⟩
  have heval (c : κ) (G : MvPolynomial (Fin (n + 1)) K) :
      eval (u c) (aeval f G) = eval (waldschmidtPoint b (s c)) G := by
    have hpt : (fun i ↦ eval (u c) (f i)) = waldschmidtPoint b (s c) := by
      funext i
      simpa [f, u, mul_comm] using hrepr ⟨_, hs c⟩ i
    rw [← hpt]
    simpa only [aeval_eq_eval] using comp_aeval_apply (f := f) (aeval (u c)) G
  -- The rows with exponent `t'`, as a linear map of the restricted polynomial.
  refine ⟨fun t' ↦ LinearMap.pi fun c ↦ (∏ j, α j ^ (t' * s c j)) •
    ∑ k ∈ range ((P c).natDegree + 1), (Polynomial.hasseDeriv k (P c)).eval (t' : K) •
      ((aeval (u c)).toLinearMap ∘ₗ D.toLinearMap ^ k), fun r ↦ ?_⟩
  refine ⟨aeval f (F r), aeval_mem_restrictTotalDegree (F r) (fun i _ ↦ hf i) (hF r), ?_⟩
  ext c
  simp [waldschmidtOperatorEntry_eq_sum_hasseDeriv, pow_apply_eq_iterate, hDk, heval, mul_comm]

/-- *Rank of the interpolation matrix on a subspace.* Let the polynomials $`F(r)` have total degree
at most {lean}`T₀` and the exponents $`t(r)` lie in a finite set {lean}`T`. If the grid points
$`s c \cdot y` of the columns lie in a subspace $`W \subseteq K^m` containing the direction $`e_0`
of the derivatives, then the interpolation matrix has rank at most
$`\binom{T_0 + \dim W}{\dim W} \cdot \# T`: each row is determined by $`t(r)` and by the restriction
of $`F(r)` to {lean}`W`, a polynomial of total degree at most {lean}`T₀` in $`\dim W` coordinates.
-/
theorem rank_waldschmidtInterpolationMatrix_le_of_mem {ι κ : Type*} [Finite ι] [Finite κ]
    (α b : Fin (n + 1) → K) {F : ι → MvPolynomial (Fin (n + 1)) K} {t : ι → ℤ}
    (P : κ → Polynomial K) {s : κ → Fin (n + 1) → ℤ} {T₀ : ℕ} {T : Finset ℤ}
    (hF : ∀ r, F r ∈ restrictTotalDegree (Fin (n + 1)) K T₀) (ht : ∀ r, t r ∈ T)
    {W : Submodule K (Fin (n + 1) → K)} (hW : Pi.single 0 1 ∈ W)
    (hs : ∀ c, waldschmidtPoint b (s c) ∈ W) :
    (waldschmidtInterpolationMatrix α b F t P s).rank ≤
      (T₀ + finrank K W).choose (finrank K W) * #T := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨Φ, hΦ⟩ := exists_row_waldschmidtInterpolationMatrix_mem_map α b t P hF hW hs
  set U : ℤ → Submodule K (κ → K) := fun t' ↦ (restrictTotalDegree _ K T₀).map (Φ t')
  have hle : Submodule.span K (Set.range (waldschmidtInterpolationMatrix α b F t P s).row) ≤
      T.sup U := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact Finset.le_sup (f := U) (ht r) (hΦ r)
  -- Each `U t'` has dimension at most `(T₀ + dim W choose dim W)`, so their supremum over
  -- `t' ∈ T` has dimension at most `#T` times this.
  have hsup (T' : Finset ℤ) :
      finrank K ↥(T'.sup U) ≤ (T₀ + finrank K W).choose (finrank K W) * #T' := by
    induction T' using Finset.induction_on with
    | empty => simp
    | insert x T' hx ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hx]
      have hx' : finrank K (U x) ≤ (T₀ + finrank K W).choose (finrank K W) := by
        simpa using (Submodule.finrank_map_le (Φ x) _).trans
          (finrank_restrictTotalDegree (Fin (finrank K W)) K T₀).le
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      rw [mul_add_one]
      lia
  rw [← Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono hle).trans (hsup T)

/-- *Rank of the interpolation matrix on a residual subspace.* Let the polynomials $`F(r)` have
total degree at most {lean}`T₀` and the exponents $`t(r)` lie in a finite set {lean}`T`. If the
column indices $`s(c)` lie in a subspace $`V \subseteq K^m` containing the coefficient vector
$`(\beta_1, \ldots, \beta_{m-1}, -1)` of the normalized linear form, then the interpolation matrix
has rank at most $`\binom{T_0 + d}{d} \cdot \# T` with $`d = \dim V`; for $`T = [-T_1, T_1]` this is
$`L_d = \binom{T_0 + d}{d} (2 T_1 + 1)`. -/
theorem rank_waldschmidtInterpolationMatrix_le {ι κ : Type*} [Finite ι] [Finite κ]
    (α b : Fin (n + 1) → K) {F : ι → MvPolynomial (Fin (n + 1)) K} {t : ι → ℤ}
    (P : κ → Polynomial K) {s : κ → Fin (n + 1) → ℤ} {T₀ : ℕ} {T : Finset ℤ}
    (hF : ∀ r, F r ∈ restrictTotalDegree (Fin (n + 1)) K T₀) (ht : ∀ r, t r ∈ T)
    {V : Submodule K (Fin (n + 1) → K)} (hV : Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) ∈ V)
    (hs : ∀ c, (fun i ↦ (s c i : K)) ∈ V) :
    (waldschmidtInterpolationMatrix α b F t P s).rank ≤
      (T₀ + finrank K V).choose (finrank K V) * #T := by
  -- The grid points and `e₀` span `W = Y(V) + K e₀`, of dimension `dim V`.
  rw [← finrank_map_waldschmidtPointMap_sup b hV]
  refine rank_waldschmidtInterpolationMatrix_le_of_mem α b P hF ht
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) fun c ↦ ?_
  rw [← waldschmidtPointMap_intCast]
  exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (hs c))

end TauCeti
