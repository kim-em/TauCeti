/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Spline.BSpline.Marsden
import TauCeti.Order.Monotone.Basic
import TauCeti.RingTheory.Polynomial.DegreeLT
import scripts.DocRoles

set_option doc.verso true

/-!
# The de Boor–Fix dual functionals

For B-splines of degree $`k` on a nondecreasing knot sequence $`t`, the de Boor–Fix functional of
index $`i` at a point $`\xi` is

$`\lambda_i f = \frac{1}{k!} \sum_{\nu \le k} (-1)^\nu \psi_{i,k}^{(k-\nu)}(\xi) f^{(\nu)}(\xi)`,
where $`\psi_{i,k} = (X - t (i + 1)) \cdots (X - t (i + k))`.

If $`\xi \in (t i, t (i + k + 1))` is not a knot, then $`\lambda_i N_{j,k} = \delta_{ij}` for every
$`j`: the functionals $`\lambda_i` are dual to the B-splines. This duality is the standard route to
the linear independence of the B-splines and to the coefficients of a spline in the B-spline basis.

## Main definitions

* {forward_lean}`TauCeti.deBoorFix t k i ξ f`: the de Boor–Fix functional $`\lambda_i f` at $`\xi`.
* {forward_lean}`TauCeti.deBoorFixPoly t k i ξ`: the same functional on polynomials, as a linear map
  from $`\mathbb{R}[X]` to $`\mathbb{R}`, with {forward}`TauCeti.deBoorFix_eval`.

## Main results

* {forward}`Filter.EventuallyEq.deBoorFix_eq`, {forward}`TauCeti.deBoorFix_sum_mul`: the functional
  is local, and linear on functions that are $`C^k` at $`\xi`.
* {forward}`TauCeti.deBoorFix_shift_knots`: shifting the knots shifts the index of the functional.
* {forward}`TauCeti.deBoorFix_sub_pow`: the functional maps the power $`x \mapsto (y - x)^k` to
  $`\psi_{i,k}(y)`.
* {forward}`TauCeti.deBoorFix_bSpline`: the duality $`\lambda_i N_{j,k} = \delta_{ij}`.
* {forward}`TauCeti.deBoorFix_sum_mul_bSpline`: $`\lambda_i` extracts the coefficient of $`N_{i,k}`
  from a combination of B-splines.

## Implementation notes

On a polynomial $`q`, the functional is a pairing $`\langle\psi_{i,k}, q\rangle` of polynomials of
degree at most $`k`, and $`\langle\varphi, (y - X)^k\rangle = \varphi(y)` by Taylor's formula at
$`\xi`. Near $`\xi` the B-splines agree with their polynomial pieces on the knot interval
$`(t(l), t(l + 1))` containing $`\xi`, and Marsden's identity on that interval reads
$`(y - X)^k = \sum_a \psi_{l-k+a,k}(y) N_{l-k+a,k}`, $`a \le k`. Pairing it with a polynomial
$`\varphi` of degree at most $`k` expresses $`\varphi` in the $`k + 1` polynomials
$`\psi_{l-k+a,k}`, which therefore span the polynomials of degree at most $`k` and are linearly
independent; comparing coefficients gives the duality. When $`l < k`, the knot sequence is first
extended to the left by $`k` copies of $`t(0)`.

## References

* R. A. DeVore and G. G. Lorentz, _Constructive Approximation_, Springer, 1993, Chapter 5,
  (3.9), Theorem 3.2 and (3.10).
* C. de Boor and G. J. Fix, _Spline approximation by quasiinterpolants_, J. Approx. Theory 8
  (1973), 19–45.
-/

public section

noncomputable section

open Polynomial Set Filter Topology

namespace TauCeti

/-- The de Boor–Fix functional of index {lean}`i` for the B-splines of degree {lean}`k` on the knots
{lean}`t`, at the point {lean}`ξ`:
$`\lambda_i f = \frac{1}{k!} \sum_{\nu \le k} (-1)^\nu \psi_{i,k}^{(k-\nu)}(\xi) f^{(\nu)}(\xi)`,
where $`\psi_{i,k} = (X - t (i + 1)) \cdots (X - t (i + k))`. -/
def deBoorFix (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    (-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ *
      iteratedDeriv ν f ξ / k.factorial

/-- The defining formula of the de Boor–Fix functional. -/
theorem deBoorFix_def (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix t k i ξ f = ∑ ν ∈ Finset.range (k + 1),
      (-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ *
        iteratedDeriv ν f ξ / k.factorial :=
  (rfl)

/-- In degree $`0` the de Boor–Fix functional is evaluation at {lean}`ξ`. -/
@[simp] theorem deBoorFix_zero (t : ℕ → ℝ) (i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix t 0 i ξ f = f ξ := by
  simp [deBoorFix]

/-- Shifting the knot sequence by {lean}`s` shifts the index of the de Boor–Fix functional by
{lean}`s`. -/
theorem deBoorFix_shift_knots (t : ℕ → ℝ) (s k i : ℕ) (ξ : ℝ) (f : ℝ → ℝ) :
    deBoorFix (fun m => t (m + s)) k i ξ f = deBoorFix t k (i + s) ξ f := by
  simp only [deBoorFix_def, Nat.add_right_comm i _ s]

/-- The de Boor–Fix functional on polynomial functions, as a linear map. -/
def deBoorFixPoly (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    ((-1) ^ ν * (derivative^[k - ν] (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j))))).eval ξ /
      k.factorial) • (leval ξ ∘ₗ derivative ^ ν)

/-- On a polynomial function the de Boor–Fix functional is the linear map {name}`deBoorFixPoly`. -/
theorem deBoorFix_eval (t : ℕ → ℝ) (k i : ℕ) (ξ : ℝ) (p : ℝ[X]) :
    deBoorFix t k i ξ (fun x => p.eval x) = deBoorFixPoly t k i ξ p := by
  simp only [deBoorFix_def, deBoorFixPoly, Polynomial.iteratedDeriv, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, pow_apply_eq_iterate, leval_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- The bilinear pairing of polynomials of degree at most {lean}`k` behind the de Boor–Fix
functionals:
$`\langle\varphi, q\rangle = (1/k!) \sum_{\nu \le k} (-1)^{\nu} \varphi^{(k-\nu)}(\xi) q^{(\nu)}(\xi)`.
-/
private def pairing (k : ℕ) (ξ : ℝ) (φ q : ℝ[X]) : ℝ :=
  ∑ ν ∈ Finset.range (k + 1),
    (-1) ^ ν * (derivative^[k - ν] φ).eval ξ * (derivative^[ν] q).eval ξ / k.factorial

/-- The de Boor–Fix functional of a function that agrees with a polynomial {lean}`q` near {lean}`ξ`
is the pairing of $`\psi_{i,k}` with {lean}`q`. -/
private theorem deBoorFix_eq_pairing {t : ℕ → ℝ} {k i : ℕ} {ξ : ℝ} {f : ℝ → ℝ} {q : ℝ[X]}
    (hf : f =ᶠ[𝓝 ξ] fun x => q.eval x) :
    deBoorFix t k i ξ f = pairing k ξ (∏ j ∈ Finset.Icc 1 k, (X - C (t (i + j)))) q := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hf.iteratedDeriv_eq ν, Polynomial.iteratedDeriv]

/-- The de Boor–Fix functional is local: it only depends on the germ of {lean}`f` at {lean}`ξ`. -/
theorem _root_.Filter.EventuallyEq.deBoorFix_eq {f g : ℝ → ℝ} {ξ : ℝ} (hfg : f =ᶠ[𝓝 ξ] g)
    (t : ℕ → ℝ) (k i : ℕ) : deBoorFix t k i ξ f = deBoorFix t k i ξ g :=
  Finset.sum_congr rfl fun ν _ => by rw [hfg.iteratedDeriv_eq ν]

/-- The de Boor–Fix functional is linear on functions that are $`C^k` at {lean}`ξ`. -/
theorem deBoorFix_sum_mul {ι : Type*} (t : ℕ → ℝ) (k i : ℕ) {ξ : ℝ} (s : Finset ι) (c : ι → ℝ)
    {f : ι → ℝ → ℝ} (hf : ∀ j ∈ s, ContDiffAt ℝ k (f j) ξ) :
    deBoorFix t k i ξ (fun x => ∑ j ∈ s, c j * f j x) =
      ∑ j ∈ s, c j * deBoorFix t k i ξ (f j) := by
  simp only [deBoorFix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hνk : (ν : WithTop ℕ∞) ≤ k := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
  rw [iteratedDeriv_fun_sum fun j hj => contDiffAt_const.mul ((hf j hj).of_le hνk),
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field]
  ring

/-- The pairing is linear in its second argument. -/
private theorem pairing_sum {ι : Type*} (s : Finset ι) (k : ℕ) (ξ : ℝ) (φ : ℝ[X]) (c : ι → ℝ)
    (q : ι → ℝ[X]) :
    pairing k ξ φ (∑ a ∈ s, c a • q a) = ∑ a ∈ s, c a * pairing k ξ φ (q a) := by
  simp only [pairing, iterate_derivative_sum, iterate_derivative_smul, eval_finsetSum, eval_smul,
    smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The pairing with the power $`(y - X)^k` evaluates a polynomial of degree at most {lean}`k` at
{lean}`y`: this is Taylor's formula at {lean}`ξ`. -/
private theorem pairing_C_sub_X_pow {k : ℕ} (ξ y : ℝ) {φ : ℝ[X]} (hφ : φ.natDegree ≤ k) :
    pairing k ξ φ ((C y - X) ^ k) = φ.eval y := by
  have hterm (ν : ℕ) (hν : ν ∈ Finset.range (k + 1)) :
      (-1) ^ ν * (derivative^[k - ν] φ).eval ξ *
          (derivative^[ν] ((C y - X) ^ k)).eval ξ / k.factorial =
        (taylor ξ φ).coeff (k - ν) * (y - ξ) ^ (k - ν) := by
    have hνk : ν ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
    have hfact := Nat.factorial_mul_descFactorial hνk
    have hderiv :
        (derivative^[k - ν] φ).eval ξ = (k - ν).factorial * (taylor ξ φ).coeff (k - ν) := by
      rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
    have hpow : (C y - X) ^ k = C ((-1) ^ k) * (X - C y) ^ k := by
      rw [← neg_sub X (C y), neg_pow]
      simp
    rw [hderiv, hpow, iterate_derivative_C_mul, iterate_derivative_X_sub_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, nsmul_eq_mul, eval_natCast]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    -- The total sign `(-1) ^ (ν + k + (k - ν)) = (-1) ^ (2 * k)` is `1`.
    have hsign : (-1 : ℝ) ^ ν * (-1) ^ k * (ξ - y) ^ (k - ν) = (y - ξ) ^ (k - ν) := by
      rw [← neg_sub y ξ, neg_pow (y - ξ), ← mul_assoc, ← pow_add, ← pow_add,
        Even.neg_one_pow ⟨k, by omega⟩, one_mul]
    rw [div_eq_iff hk, ← hfact, Nat.cast_mul, ← hsign]
    ring
  have hreflect := Finset.sum_range_reflect (fun m => (taylor ξ φ).coeff m * (y - ξ) ^ m) (k + 1)
  simp only [Nat.add_sub_cancel] at hreflect
  rw [pairing, Finset.sum_congr rfl hterm, hreflect,
    ← eval_eq_sum_range' (by rw [natDegree_taylor]; omega), taylor_eval, sub_add_cancel]

/-- The de Boor–Fix functional $`\lambda_i` maps the power $`x \mapsto (y - x)^k` to
$`\psi_{i,k}(y) = (y - t (i + 1)) \cdots (y - t (i + k))`, for every point {lean}`ξ`. -/
theorem deBoorFix_sub_pow (t : ℕ → ℝ) (k i : ℕ) (ξ y : ℝ) :
    deBoorFix t k i ξ (fun x => (y - x) ^ k) = ∏ j ∈ Finset.Icc 1 k, (y - t (i + j)) := by
  rw [deBoorFix_eq_pairing (q := (C y - X) ^ k) (Eventually.of_forall fun x => by simp),
    pairing_C_sub_X_pow ξ y ((natDegree_prod_le _ _).trans (by simp))]
  simp [eval_prod]

/-- On a nonempty knot interval $`[t(l), t(l + 1))` with $`k \le l`, every polynomial of degree at
most {lean}`k` is a combination of the $`\psi_{l - k + a, k}`, with coefficients given by the
pairing with the polynomial pieces of the B-splines. -/
private theorem eq_sum_pairing_smul {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    (hl : t l < t (l + 1)) (ξ : ℝ) {φ : ℝ[X]} (hφ : φ.natDegree ≤ k) :
    φ = ∑ a : Fin (k + 1), pairing k ξ φ (bSplinePoly t k (l - k + a) l) •
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j))) := by
  refine Polynomial.funext fun y => ?_
  rw [← pairing_C_sub_X_pow ξ y hφ, marsden_identity_bSplinePoly ht hkl hl y, pairing_sum]
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_prod, eval_sub, eval_X, eval_C, mul_comm]

/-- On a nonempty knot interval $`[t(l), t(l + 1))` with $`k \le l`, the polynomials
$`\psi_{l - k + a, k}`, $`a \le k`, are linearly independent. -/
private theorem linearIndependent_window {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    (hl : t l < t (l + 1)) :
    LinearIndependent ℝ fun a : Fin (k + 1) =>
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j))) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  have hspan : Submodule.span ℝ (Set.range fun a : Fin (k + 1) =>
      ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + a + j)))) = degreeLE ℝ k := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)) fun φ hφ => ?_
    · rw [SetLike.mem_coe, mem_degreeLE, ← natDegree_le_iff_degree_le]
      exact (natDegree_prod_le _ _).trans (by simp)
    · rw [mem_degreeLE, ← natDegree_le_iff_degree_le] at hφ
      rw [eq_sum_pairing_smul ht hkl hl 0 hφ]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [Set.finrank, hspan, ← degreeLT_succ_eq_degreeLE, finrank_degreeLT]

/-- The de Boor–Fix duality when {lean}`ξ` lies in a knot interval {lean}`(t l, t (l + 1))` with
$`k \le l`. -/
private theorem deBoorFix_bSpline_of_le {t : ℕ → ℝ} (ht : Monotone t) {k l i : ℕ} (j : ℕ)
    (hkl : k ≤ l) {ξ : ℝ} (hξ : ξ ∈ Ioo (t l) (t (l + 1))) (hil : i ≤ l) (hli : l ≤ i + k) :
    deBoorFix t k i ξ (bSpline t k j) = if i = j then 1 else 0 := by
  have hl : t l < t (l + 1) := hξ.1.trans hξ.2
  rw [deBoorFix_eq_pairing (bSpline_eventuallyEq_eval_bSplinePoly ht k j l hξ)]
  set Ψ := fun a : Fin (k + 1) => ∏ m ∈ Finset.Icc 1 k, (X - C (t (l - k + a + m)))
  set a₀ : Fin (k + 1) := ⟨i - (l - k), by omega⟩
  have ha₀ : l - k + (a₀ : ℕ) = i := by simp only [a₀]; omega
  rw [show ∏ m ∈ Finset.Icc 1 k, (X - C (t (i + m))) = Ψ a₀ by simp only [Ψ, ha₀]]
  have hcoef (a : Fin (k + 1)) :
      pairing k ξ (Ψ a₀) (bSplinePoly t k (l - k + a) l) = if a₀ = a then 1 else 0 := by
    have hrep := eq_sum_pairing_smul ht hkl hl ξ (φ := Ψ a₀)
      ((natDegree_prod_le _ _).trans (by simp))
    have h := Fintype.linearIndependent_iff.1 (linearIndependent_window ht hkl hl)
      (fun a => pairing k ξ (Ψ a₀) (bSplinePoly t k (l - k + a) l) - if a₀ = a then 1 else 0)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← hrep, sub_self])
    exact sub_eq_zero.1 (h a)
  by_cases hj : l - k ≤ j ∧ j ≤ l
  · obtain ⟨b, rfl⟩ : ∃ b : Fin (k + 1), l - k + b = j :=
      ⟨⟨j - (l - k), by omega⟩, by simp only; omega⟩
    rw [hcoef b]
    have hiff : a₀ = b ↔ i = l - k + b := by rw [Fin.ext_iff]; simp only [a₀]; omega
    simp only [hiff]
  · rw [bSplinePoly_eq_zero t (by omega)]
    simp [pairing, show i ≠ j by omega]

/-- *de Boor–Fix duality*: at a point $`\xi \in (t i, t (i + k + 1))` that is not a knot, the
de Boor–Fix functional $`\lambda_i` is dual to the B-splines of degree {lean}`k`:
$`\lambda_i N_{j,k} = \delta_{ij}` for every {lean}`j`. -/
theorem deBoorFix_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i j : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t i) (t (i + k + 1))) (hξt : ∀ m, t m ≠ ξ) :
    deBoorFix t k i ξ (bSpline t k j) = if i = j then 1 else 0 := by
  -- `l` is the index of the knot interval `(t l, t (l + 1))` containing `ξ`.
  obtain ⟨l, hil, hli, hl0, hl1⟩ := ht.exists_mem_Ioo_of_mem_Ioo hξ hξt
  -- Prepending `k` copies of `t 0` to the knots makes the index of the knot interval at
  -- least `k`, so that all B-splines nonzero near `ξ` occur in Marsden's identity.
  set t' : ℕ → ℝ := fun m => t (m - k)
  have ht' : Monotone t' := fun a b h => ht (Nat.sub_le_sub_right h k)
  have hshift : (fun m => t' (m + k)) = t := funext fun m => by simp only [t', Nat.add_sub_cancel]
  have hN : bSpline t k j = bSpline t' k (j + k) :=
    funext fun x => by rw [← bSpline_comp_add_right, hshift]
  have hfun : deBoorFix t' k (i + k) ξ = deBoorFix t k i ξ := by
    funext f
    rw [← deBoorFix_shift_knots, hshift]
  have hξ' : ξ ∈ Ioo (t' (l + k)) (t' (l + k + 1)) := by
    simp only [t', Nat.add_sub_cancel, show l + k + 1 - k = l + 1 by omega]
    exact ⟨hl0, hl1⟩
  rw [hN, ← hfun, deBoorFix_bSpline_of_le ht' (j + k) (by omega) hξ' (by omega) (by omega)]
  simp only [Nat.add_right_cancel_iff]

/-- The de Boor–Fix functional $`\lambda_i` extracts the coefficient of $`N_{i,k}` from a
combination of B-splines: at a point $`\xi \in (t i, t (i + k + 1))` that is not a knot,
$`\lambda_i \left(\sum_{j \in s} c_j N_{j,k}\right) = c_i` if $`i \in s`, and $`0` otherwise. -/
theorem deBoorFix_sum_mul_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t i) (t (i + k + 1))) (hξt : ∀ m, t m ≠ ξ) (s : Finset ℕ) (c : ℕ → ℝ) :
    deBoorFix t k i ξ (fun x => ∑ j ∈ s, c j * bSpline t k j x) = if i ∈ s then c i else 0 := by
  obtain ⟨l, -, -, hl⟩ := ht.exists_mem_Ioo_of_mem_Ioo hξ hξt
  have hsmooth (j : ℕ) : ContDiffAt ℝ k (bSpline t k j) ξ := by
    refine ((contDiff_aeval (bSplinePoly t k j l) k).contDiffAt (x := ξ)).congr_of_eventuallyEq ?_
    simpa only [coe_aeval_eq_eval] using bSpline_eventuallyEq_eval_bSplinePoly ht k j l hl
  rw [deBoorFix_sum_mul t k i s c fun j _ => hsmooth j]
  simp only [deBoorFix_bSpline ht k i _ hξ hξt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

end TauCeti
