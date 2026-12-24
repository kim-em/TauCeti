/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.FHomotopic
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Comp.OneSubX
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.Operator
import TauCeti.RingTheory.Polynomial.Vieta
import scripts.DocRoles

set_option doc.verso true

/-!
# Heun polynomials: the polynomial criterion and the reality of the eigenvalues

The local Heun function $`\operatorname{Hl}(a, q; \alpha, \beta, \gamma, \delta; z) = \sum c_j z^j`
is a polynomial exactly when its Maclaurin coefficients vanish from some index on. For $`a \ne 0`
and $`\gamma \notin \{0, -1, -2, \ldots\}` this happens if and only if $`\alpha` or $`\beta` is a
nonpositive integer $`-n` and the accessory parameter $`q` is an eigenvalue of the
$`(n + 1) \times (n + 1)` tridiagonal matrix $`M_n` of DLMF 31.5.1, with diagonal
$`-Q_0, \ldots, -Q_n`, superdiagonal $`R_0, \ldots, R_{n-1}` and subdiagonal $`P_1, \ldots, P_n`.
The key identity is $`R_0 R_1 \cdots R_n c_{n+1} = \det(q - M_n)`: the expansion of the determinant
along its last row is the three-term recurrence of the coefficients, multiplied by
$`R_0 \cdots R_n`.

In general nothing can be said about the location of these eigenvalues. For real $`a < 0`,
$`\gamma > 0`, $`\beta > 0`, real $`\delta` and $`\alpha = -n`, the products $`R_{j-1} P_j` of
opposite off-diagonal entries of $`M_n` are positive, and the $`n + 1` eigenvalues are real and
simple. For real $`a > 1`, $`\delta > 0`, $`\beta > 0` and real $`\gamma` the same follows from the
case $`1 - a < 0`: $`M_n` is the matrix of Heun's operator on the polynomials of degree at most
$`n`, and the reflection $`z \mapsto 1 - z` carries the polynomial solutions with
$`(a, q; -n, \beta, \gamma, \delta)` to those with
$`(1 - a, \alpha\beta - q; -n, \beta, \delta, \gamma)`.

The same matrix governs every polynomial solution, not only $`\operatorname{Hl}`: Heun's equation
has a nonzero polynomial solution of degree $`n` only if $`\alpha = -n` or $`\beta = -n` (its
exponent $`-n` at $`\infty` is one of $`\alpha`, $`\beta`). It has a nonzero polynomial solution
exactly when, for some $`n` with $`\alpha = -n` or $`\beta = -n`, $`q` is moreover an eigenvalue of
$`M_n`, with no condition on $`a` or $`\gamma`; the eigenvalue condition only gives a solution of
degree at most $`n`, since for resonant parameters ($`\alpha` or $`\beta` also in
$`\{0, -1, \ldots, -(n - 1)\}`) the degree can be smaller. Multiplying by the powers
$`z^{1 - \gamma}`, $`(z - 1)^{1 - \delta}` and $`(z - a)^{1 - \varepsilon}` (the F-homotopic
transformations) gives Ronveaux's eight classes of solutions
$`z^{\sigma}_0 (z - 1)^{\sigma}_1 (z - a)^{\sigma}_a p(z)` with $`p` a polynomial: each class is the
polynomial problem for transformed parameters, and its solutions have exponent
$`-(\sigma_0 + \sigma_1 + \sigma_a + n)` at $`\infty`, which must be $`\alpha` or $`\beta`.

## Main definitions

* {forward_lean}`TauCeti.heunPolyMatrix a α β γ δ n`: the matrix $`M_n`, a Jacobi matrix
  {name}`TauCeti.jacobiMatrix`.

## Main results

* {forward}`TauCeti.heunPolyMatrix_apply`: the entries of $`M_n`.
* {forward}`TauCeti.charpoly_heunPolyMatrix`: the characteristic polynomial of $`M_n` is the monic
  polynomial of degree $`n + 1` of the three-term recurrence with coefficients $`-Q_j` and
  $`R_{j-1} P_j`.
* {forward}`TauCeti.prod_heunR_mul_heunLocalCoeff`: $`R_0 \cdots R_n c_{n+1} = \det(q - M_n)`.
* {forward}`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff`: $`\det(q - M_n) = 0` if and only if
  $`c_{n+1} = 0`.
* {forward}`TauCeti.heunLocalCoeff_eq_zero_of_le`: two consecutive vanishing coefficients force all
  later ones to vanish.
* {forward}`TauCeti.heunLocal_polynomial_iff`: the polynomial criterion.
* {forward}`TauCeti.heunLocalCoeff_eq_zero_of_lt`, {forward}`TauCeti.heunLocal_eq_sum_range`: if
  $`\alpha = -n` or $`\beta = -n` and $`\det(q - M_n) = 0`, then $`\operatorname{Hl}` is a
  polynomial of degree at most $`n`.
* {forward}`TauCeti.heunLocalCoeff_ne_zero_of_eval_charpoly_eq_zero`: if moreover neither $`\alpha`
  nor $`\beta` lies in $`\{0, -1, \ldots, -(n - 1)\}`, then $`c_n \ne 0`, so the degree is exactly
  $`n`.
* {forward}`TauCeti.ncard_setOf_eval_charpoly_heunPolyMatrix_eq_zero_le`: for each $`n` there are at
  most $`n + 1` such $`q`.
* {forward}`TauCeti.eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff`: for $`\alpha = -n` or
  $`\beta = -n`, $`q` is an eigenvalue of $`M_n(a; \gamma, \delta)` if and only if
  $`\alpha\beta - q` is one of $`M_n(1 - a; \delta, \gamma)`.
* {forward}`TauCeti.heunPolyMatrix_eigenvalues_real_of_neg`: for real $`a < 0`, $`\gamma > 0`,
  $`\beta > 0` and real $`\delta`, the characteristic polynomial of $`M_n` with $`\alpha = -n` has
  $`n + 1` real simple roots.
* {forward}`TauCeti.heunPolyMatrix_eigenvalues_real_of_one_lt`: the same for real $`a > 1`,
  $`\delta > 0`, $`\beta > 0` and real $`\gamma`.
* {forward}`TauCeti.IsHeunSolutionOn.eq_neg_natDegree_or_eq_neg_natDegree`: a nonzero polynomial
  solution of degree $`n` has $`\alpha = -n` or $`\beta = -n`.
* {forward}`TauCeti.exists_isHeunSolutionOn_eval_iff`: Heun's equation has a nonzero polynomial
  solution if and only if $`\alpha = -n` or $`\beta = -n` and $`\det(q - M_n) = 0` for some $`n`.
* {forward}`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn`: for
  $`\alpha = -n` or $`\beta = -n`, $`\det(q - M_n) = 0` if and only if there is a nonzero polynomial
  solution of degree at most $`n`.
* {forward}`TauCeti.isHeunSolutionOn_one_iff`: the constant $`1` is a solution if and only if
  $`q = 0` and $`\alpha\beta = 0`.
* {forward}`TauCeti.exists_isHeunSolutionOn_fHomotopicComp_eval_iff`: the eight classes, each the
  polynomial problem for the parameters of an F-homotopic transformation.
* {forward}`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn_fHomotopicComp`:
  the same for a given $`n`, with the degree bound.
* {forward}`TauCeti.IsHeunSolutionOn.eq_neg_or_eq_neg_of_fHomotopicComp`: the exponent
  $`-(\sigma_0 + \sigma_1 + \sigma_a + n)` at $`\infty` of a solution of class $`\sigma` is
  $`\alpha` or $`\beta` (Ronveaux's table (3.6.9)).

## References

* A. Ronveaux (ed.), _Heun's Differential Equations_, Oxford University Press, 1995, Part A,
  §3.3, (3.3.10)–(3.3.11), p. 36, and §3.6, (3.6.1)–(3.6.9), pp. 41–44.
* G. Kristensson, _Second Order Differential Equations_, Springer, 2010, (8.7) and §8.3, p. 146.
* _NIST Digital Library of Mathematical Functions_, 31.3.6, 31.5.1–31.5.2 and 31.10.4.

The determinant identity and the termination criterion are adapted from B. Braams,
[bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/Heun/PolynomialCriterion.lean (the
source's termination criterion, its determinant identity, its root criterion), with the continuant
expansion replaced by {name}`TauCeti.charpoly_jacobiMatrix`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace TauCeti

/-- The $`(n + 1) \times (n + 1)` tridiagonal matrix $`M_n` of DLMF 31.5.1, with diagonal
$`-Q_0, \ldots, -Q_n`, superdiagonal $`R_0, \ldots, R_{n-1}` and subdiagonal $`P_1, \ldots, P_n`,
where $`P_j`, $`Q_j`, $`R_j` are the coefficients of the three-term recurrence of the local Heun
function. It does not depend on the accessory parameter $`q`. -/
def heunPolyMatrix (a α β γ δ : ℂ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  jacobiMatrix (heunR a γ) (fun j ↦ -heunQ a α β γ δ j) (heunP α β) (n + 1)

variable {a q α β γ δ : ℂ}

/-- $`M_n` is the Jacobi matrix with superdiagonal $`R_j`, diagonal $`-Q_j` and subdiagonal $`P_j`.
-/
theorem heunPolyMatrix_def (a α β γ δ : ℂ) (n : ℕ) :
    heunPolyMatrix a α β γ δ n =
      jacobiMatrix (heunR a γ) (fun j ↦ -heunQ a α β γ δ j) (heunP α β) (n + 1) :=
  (rfl)

/-- The entries of $`M_n`: $`-Q_i` on the diagonal, $`R_i` at $`(i, i + 1)`, $`P_i` at
$`(i, i - 1)`, and $`0` elsewhere. -/
theorem heunPolyMatrix_apply (a α β γ δ : ℂ) {n : ℕ} (i j : Fin (n + 1)) :
    heunPolyMatrix a α β γ δ n i j =
      if (j : ℕ) = i then -heunQ a α β γ δ i
      else if (j : ℕ) = i + 1 then heunR a γ i
      else if (i : ℕ) = j + 1 then heunP α β i
      else 0 := by
  rw [heunPolyMatrix_def, jacobiMatrix_apply]

/-- The characteristic polynomial of $`M_n` is the monic recurrence polynomial of degree $`n + 1`
with coefficients $`-Q_j` and $`R_{j-1} P_j`: $`p_0 = 1`, $`p_1 = X + Q_0` and
$`p_{j+2} = (X + Q_{j+1}) p_{j+1} - R_j P_{j+1} p_j`. -/
theorem charpoly_heunPolyMatrix (a α β γ δ : ℂ) (n : ℕ) :
    (heunPolyMatrix a α β γ δ n).charpoly =
      monicThreeTerm (fun j ↦ -heunQ a α β γ δ j) (fun j ↦ heunR a γ (j - 1) * heunP α β j)
        (n + 1) :=
  charpoly_jacobiMatrix _ _ _ _

/-- The identity $`R_0 \cdots R_{n-1} c_n = p_n(q)` for the recurrence polynomials $`p_n` of
{name}`TauCeti.charpoly_heunPolyMatrix`, when $`R_0, \ldots, R_{n-1}` do not vanish. -/
private theorem prod_heunR_mul_heunLocalCoeff_eq_eval {n : ℕ}
    (hR : ∀ i < n, heunR a γ i ≠ 0) :
    (∏ i ∈ range n, heunR a γ i) * heunLocalCoeff a q α β γ δ n =
      (monicThreeTerm (fun j ↦ -heunQ a α β γ δ j) (fun j ↦ heunR a γ (j - 1) * heunP α β j)
        n).eval q := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h₀ : a * γ ≠ 0 := by simpa [heunR_def] using hR 0 one_pos
    simp only [range_one, prod_singleton, heunLocalCoeff_one, monicThreeTerm_one, eval_sub,
      eval_X, eval_C, heunR_def, heunQ_def, Nat.cast_zero, zero_add, mul_one, zero_mul, neg_zero,
      sub_zero]
    exact mul_div_cancel₀ q h₀
  | more n ih₀ ih₁ =>
    rw [prod_range_succ, mul_assoc, heunR_mul_heunLocalCoeff_add_two (hR _ (by omega)),
      eval_monicThreeTerm_add_two,
      ← ih₀ fun i hi ↦ hR i (by omega), ← ih₁ fun i hi ↦ hR i (by omega), prod_range_succ,
      Nat.add_sub_cancel]
    ring

/-- *The coefficients as determinants* (Ronveaux Part A, (3.6.5), p. 43): for $`a \ne 0` and
$`\gamma \notin \{0, -1, \ldots, -n\}`, $`R_0 R_1 \cdots R_n c_{n+1} = \det(q - M_n)`, the
characteristic polynomial of $`M_n` at {lean}`q`. -/
theorem prod_heunR_mul_heunLocalCoeff (ha : a ≠ 0) (n : ℕ) (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) :
    (∏ i ∈ range (n + 1), heunR a γ i) * heunLocalCoeff a q α β γ δ (n + 1) =
      (heunPolyMatrix a α β γ δ n).charpoly.eval q := by
  rw [charpoly_heunPolyMatrix]
  exact prod_heunR_mul_heunLocalCoeff_eq_eval fun i hi ↦ heunR_ne_zero ha (hγ i (by omega))

/-- For $`a \ne 0` and $`\gamma \notin \{0, -1, \ldots, -n\}`, {lean}`q` is an eigenvalue of $`M_n`
if and only if the coefficient $`c_{n+1}` of $`\operatorname{Hl}` vanishes. -/
theorem eval_charpoly_heunPolyMatrix_eq_zero_iff (ha : a ≠ 0) {n : ℕ}
    (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔ heunLocalCoeff a q α β γ δ (n + 1) = 0 := by
  rw [← prod_heunR_mul_heunLocalCoeff ha n hγ, mul_eq_zero,
    or_iff_right (prod_ne_zero_iff.2 fun i hi ↦ heunR_ne_zero ha (hγ i (by simpa using hi)))]

/-- If two consecutive coefficients $`c_m`, $`c_{m+1}` of $`\operatorname{Hl}` vanish, then so does
every later coefficient. This holds for all parameters, since the recurrence expresses $`c_{j+2}`
linearly in $`c_{j+1}` and $`c_j`. -/
theorem heunLocalCoeff_eq_zero_of_le {m j : ℕ} (h₀ : heunLocalCoeff a q α β γ δ m = 0)
    (h₁ : heunLocalCoeff a q α β γ δ (m + 1) = 0) (hj : m ≤ j) :
    heunLocalCoeff a q α β γ δ j = 0 := by
  have key (k : ℕ) :
      heunLocalCoeff a q α β γ δ (m + k) = 0 ∧ heunLocalCoeff a q α β γ δ (m + k + 1) = 0 := by
    induction k with
    | zero => exact ⟨h₀, h₁⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (k + 1) + 1 = m + k + 2 by omega, heunLocalCoeff_add_two, ih.1, ih.2]
      simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (key k).1

/-- *Termination* (DLMF 31.5.2): if $`\alpha = -n` or $`\beta = -n` and {lean}`q` is an eigenvalue
of $`M_n`, and $`\gamma \notin \{0, -1, \ldots, -n\}`, then the coefficients $`c_j` of
$`\operatorname{Hl}` with $`j > n` vanish. For $`a = 0` they vanish for every $`j \ge 1` by Lean's
convention $`x / 0 = 0`. -/
theorem heunLocalCoeff_eq_zero_of_lt {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ))
    (hαβ : α = -n ∨ β = -n) (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) {j : ℕ}
    (hj : n < j) : heunLocalCoeff a q α β γ δ j = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
    exact heunLocalCoeff_zero_left_succ _
  have h₁ := (eval_charpoly_heunPolyMatrix_eq_zero_iff ha hγ).1 hq
  have hP : heunP α β (n + 1) = 0 := (heunP_add_one_eq_zero_iff α β n).2 hαβ
  refine heunLocalCoeff_eq_zero_of_le h₁ ?_ hj
  rw [heunLocalCoeff_add_two, h₁, hP]
  simp

/-- *The Heun polynomial*: under the hypotheses of {name}`TauCeti.heunLocalCoeff_eq_zero_of_lt`,
$`\operatorname{Hl}(a, q; \alpha, \beta, \gamma, \delta; z) = \sum_{j \le n} c_j z^j` for every
$`z \in \mathbb{C}`, a polynomial of degree at most {lean}`n`. -/
theorem heunLocal_eq_sum_range {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) (hαβ : α = -n ∨ β = -n)
    (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) (z : ℂ) :
    heunLocal a q α β γ δ z = ∑ j ∈ range (n + 1), heunLocalCoeff a q α β γ δ j * z ^ j := by
  rw [heunLocal_def, tsum_eq_sum (s := range (n + 1)) fun j hj ↦ by
    rw [heunLocalCoeff_eq_zero_of_lt hγ hαβ hq (by simpa using hj), zero_mul]]

/-- *The polynomial criterion* (DLMF 31.5.1–31.5.2; Ronveaux Part A, §3.6, pp. 41–44; Kristensson
(8.7), p. 146). For $`a \ne 0` and $`\gamma \notin \{0, -1, -2, \ldots\}`, the coefficients of
$`\operatorname{Hl}` vanish from some index on if and only if {lean}`α` or {lean}`β` is a
nonpositive integer $`-n` and {lean}`q` is an eigenvalue of $`M_n`. -/
theorem heunLocal_polynomial_iff (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n) :
    (∃ N : ℕ, ∀ j, N ≤ j → heunLocalCoeff a q α β γ δ j = 0) ↔
      ∃ n : ℕ, (α = -n ∨ β = -n) ∧ (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨n, hαβ, hq⟩ ↦
    ⟨n + 1, fun j hj ↦ heunLocalCoeff_eq_zero_of_lt (fun j _ ↦ hγ j) hαβ hq hj⟩⟩
  have hex : ∃ n, ∀ j, n < j → heunLocalCoeff a q α β γ δ j = 0 :=
    h.imp fun N hN j hj ↦ hN j hj.le
  -- The last nonzero coefficient `cₙ`: `cₙ₊₁ = cₙ₊₂ = 0`, and the recurrence gives
  -- `Pₙ₊₁ cₙ = 0`, so `Pₙ₊₁ = (n + α)(n + β) = 0`.
  set n := Nat.find hex
  have hn : ∀ j, n < j → heunLocalCoeff a q α β γ δ j = 0 := Nat.find_spec hex
  have hcn : heunLocalCoeff a q α β γ δ n ≠ 0 := by
    intro h0
    rcases hn0 : n with _ | k
    · simp [hn0] at h0
    · refine Nat.find_min hex (show k < n by omega) fun j hj ↦ ?_
      rcases (show j = k + 1 ∨ n < j by omega) with rfl | hj
      · rwa [← hn0]
      · exact hn j hj
  have hP := (mul_eq_zero.1 (heunP_mul_heunLocalCoeff_eq_zero (heunR_ne_zero ha (hγ (n + 1)))
    (hn _ (by omega)) (hn _ (by omega)))).resolve_right hcn
  exact ⟨n, (heunP_add_one_eq_zero_iff α β n).1 hP,
    (eval_charpoly_heunPolyMatrix_eq_zero_iff ha fun j _ ↦ hγ j).2 (hn _ n.lt_succ_self)⟩

/-- Two consecutive coefficients $`c_m`, $`c_{m+1}` of $`\operatorname{Hl}` do not both vanish when
$`R_1, \ldots, R_m` and $`P_1, \ldots, P_m` do not vanish: otherwise the recurrence, run backwards,
gives $`c_0 = 0`. -/
private theorem heunLocalCoeff_ne_zero_or_ne_zero {m : ℕ}
    (hR : ∀ k < m, heunR a γ (k + 1) ≠ 0) (hP : ∀ k < m, heunP α β (k + 1) ≠ 0) :
    heunLocalCoeff a q α β γ δ m ≠ 0 ∨ heunLocalCoeff a q α β γ δ (m + 1) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine or_iff_not_imp_left.2 fun h₁ h₂ ↦ ?_
    have hc := (mul_eq_zero.1 (heunP_mul_heunLocalCoeff_eq_zero (hR m m.lt_succ_self)
      (not_not.1 h₁) h₂)).resolve_left (hP m m.lt_succ_self)
    exact (ih (fun k hk ↦ hR k (by omega)) (fun k hk ↦ hP k (by omega))).elim (· hc) h₁

/-- *Exact degree* (DLMF 31.5.2): for $`a \ne 0`, $`\gamma \notin \{0, -1, \ldots, -n\}`,
$`\alpha, \beta \notin \{0, -1, \ldots, -(n - 1)\}` and {lean}`q` an eigenvalue of $`M_n`, the
coefficient $`c_n` of $`\operatorname{Hl}` does not vanish. Together with
{name}`TauCeti.heunLocalCoeff_eq_zero_of_lt`, $`\operatorname{Hl}` is then a polynomial of degree
exactly {lean}`n` when $`\alpha = -n` or $`\beta = -n`. -/
theorem heunLocalCoeff_ne_zero_of_eval_charpoly_eq_zero (ha : a ≠ 0) {n : ℕ}
    (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) (hα : ∀ k < n, α ≠ -(k : ℂ)) (hβ : ∀ k < n, β ≠ -(k : ℂ))
    (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) :
    heunLocalCoeff a q α β γ δ n ≠ 0 := by
  refine (heunLocalCoeff_ne_zero_or_ne_zero (fun k hk ↦ heunR_ne_zero ha (hγ _ (by omega)))
    (fun k hk ↦ ?_)).resolve_right
    (not_not.2 ((eval_charpoly_heunPolyMatrix_eq_zero_iff ha hγ).1 hq))
  rw [heunP_add_one]
  exact mul_ne_zero (fun h ↦ hα k hk (eq_neg_of_add_eq_zero_right h))
    (fun h ↦ hβ k hk (eq_neg_of_add_eq_zero_right h))

/-- *At most $`n + 1` eigenvalues* (Ronveaux Part A, (3.6.5), p. 43): for each {lean}`n` the
accessory parameters $`q` with $`\det(q - M_n) = 0` are the roots of a polynomial of degree
$`n + 1`, so there are at most $`n + 1` of them
({name}`Matrix.ncard_setOf_eval_charpoly_eq_zero_le`). -/
theorem ncard_setOf_eval_charpoly_heunPolyMatrix_eq_zero_le (a α β γ δ : ℂ) (n : ℕ) :
    {q : ℂ | (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0}.ncard ≤ n + 1 := by
  simpa using Matrix.ncard_setOf_eval_charpoly_eq_zero_le (heunPolyMatrix a α β γ δ n)

/-! ### Heun's operator on polynomials and the reflection $`z \mapsto 1 - z` -/

/-- Heun's operator
$`D_z = z(z - 1)(z - a) \partial^2 + (\gamma(z - 1)(z - a) + \delta z(z - a) + \varepsilon z(z - 1)) \partial + \alpha\beta z`
(DLMF 31.10.4) acting on polynomials. On the coefficients of a polynomial of degree at most $`n` it
acts by $`M_n` when $`P_{n+1} = 0`
({forward}`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists`). -/
private noncomputable def heunPolyOp (a α β γ δ : ℂ) (p : ℂ[X]) : ℂ[X] :=
  X * (X - 1) * (X - C a) * derivative (derivative p) +
    (C γ * (X - 1) * (X - C a) + C δ * X * (X - C a) + C (heunEps α β γ δ) * X * (X - 1)) *
      derivative p + C (α * β) * X * p

/-- Heun's operator expanded in powers of {name}`X`, the form in which its coefficients are read
off. -/
private theorem heunPolyOp_eq (p : ℂ[X]) : heunPolyOp a α β γ δ p =
    X ^ 3 * derivative (derivative p) - C (1 + a) * (X ^ 2 * derivative (derivative p)) +
      C a * (X ^ 1 * derivative (derivative p)) +
      C (γ + δ + heunEps α β γ δ) * (X ^ 2 * derivative p) -
      C (γ * (1 + a) + a * δ + heunEps α β γ δ) * (X ^ 1 * derivative p) +
      C (γ * a) * derivative p + C (α * β) * (X ^ 1 * p) := by
  simp only [heunPolyOp, map_add, map_mul, map_one]
  ring

/-- The constant coefficient of $`D_z p` is $`R_0 p_1` ($`Q_0 = 0`). -/
private theorem coeff_heunPolyOp_zero (p : ℂ[X]) :
    (heunPolyOp a α β γ δ p).coeff 0 = heunR a γ 0 * p.coeff 1 := by
  simp only [heunPolyOp_eq, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
  simp [heunR_def, mul_comm]

/-- The coefficient of $`X^{i+1}` in $`D_z p` is $`P_{i+1} p_i - Q_{i+1} p_{i+1} + R_{i+1} p_{i+2}`:
Heun's operator is the three-term recurrence of the local Heun function. -/
private theorem coeff_heunPolyOp_succ (p : ℂ[X]) (i : ℕ) :
    (heunPolyOp a α β γ δ p).coeff (i + 1) = heunP α β (i + 1) * p.coeff i -
      heunQ a α β γ δ (i + 1) * p.coeff (i + 1) + heunR a γ (i + 1) * p.coeff (i + 2) := by
  simp only [heunPolyOp_eq, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative,
    heunR_def, heunP_def, heunQ_def, heunEps]
  rcases i with _ | _ | i
  · simp
    ring
  · simp
    ring
  · simp [show i + 1 + 1 + 1 - 3 = i by omega, show i + 1 + 1 + 1 - 2 = i + 1 by omega]
    ring

/-- *Heun's operator commutes with the reflection* $`z \mapsto 1 - z` up to the parameter change of
{name (scope := "TauCeti.Analysis.SpecialFunctions.Heun.Moebius")}`TauCeti.heun_moebius_one_sub`:
$`D_z(a; \gamma, \delta)(p(1 - z)) = (\alpha\beta p - D_z(1 - a; \delta, \gamma) p)(1 - z)`. -/
private theorem heunPolyOp_comp_one_sub (p : ℂ[X]) :
    heunPolyOp a α β γ δ (p.comp (1 - X)) =
      (C (α * β) * p - heunPolyOp (1 - a) α β δ γ p).comp (1 - X) := by
  simp only [heunPolyOp, derivative_comp_one_sub_X, derivative_neg, heunEps_swap, sub_comp,
    mul_comp, add_comp, C_comp, X_comp, one_comp, map_sub, map_one]
  ring

/-- When $`P_{n+1} = 0`, the eigenvalues of $`M_n` are the {lean}`q` for which $`D_z p = q p` has a
nonzero polynomial solution $`p` of degree at most {lean}`n`: $`M_n` is the matrix of Heun's
operator on the coefficients of a polynomial of degree at most {lean}`n`. -/
private theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists {n : ℕ}
    (hP : heunP α β (n + 1) = 0) (q : ℂ) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp a α β γ δ p = C q * p := by
  refine heunPolyMatrix_def a α β γ δ n ▸
    eval_charpoly_jacobiMatrix_eq_zero_iff_exists_polynomial (fun p ↦ ?_) (fun p i ↦ ?_) hP q
  · rw [coeff_heunPolyOp_zero]
    simp [heunQ_def]
  · rw [coeff_heunPolyOp_succ]
    ring

/-- The reflection $`z \mapsto 1 - z` carries a polynomial solution $`p` of degree at most {lean}`n`
of $`D_z(1 - a; \delta, \gamma) p = (\alpha\beta - q) p` to the polynomial solution $`p(1 - z)` of
$`D_z(a; \gamma, \delta) p = q p`. -/
private theorem exists_heunPolyOp_eq_of_one_sub {n : ℕ}
    (h : ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp (1 - a) α β δ γ p = C (α * β - q) * p) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp a α β γ δ p = C q * p := by
  obtain ⟨p, hp0, hpn, hL⟩ := h
  refine ⟨p.comp (1 - X), fun h ↦ hp0 (comp_one_sub_X_eq_zero_iff.1 h), ?_, ?_⟩
  · rwa [natDegree_comp_one_sub_X]
  · rw [heunPolyOp_comp_one_sub, hL, ← sub_mul, ← map_sub, sub_sub_cancel, mul_comp, C_comp]

/-- *The reflection $`z \mapsto 1 - z` on the polynomial eigenvalues*: for $`\alpha = -n` or
$`\beta = -n`, $`\alpha\beta - q` is an eigenvalue of $`M_n(1 - a; \delta, \gamma)` if and only if
{lean}`q` is an eigenvalue of $`M_n(a; \gamma, \delta)`. A polynomial solution $`p` of degree at
most {lean}`n` of Heun's equation with $`(a, q; \alpha, \beta, \gamma, \delta)` gives the polynomial
solution $`p(1 - z)` with $`(1 - a, \alpha\beta - q; \alpha, \beta, \delta, \gamma)` (DLMF 31.3.6).
-/
theorem eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff {n : ℕ} (hαβ : α = -n ∨ β = -n)
    (q : ℂ) : (heunPolyMatrix (1 - a) α β δ γ n).charpoly.eval (α * β - q) = 0 ↔
      (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  have hP : heunP α β (n + 1) = 0 := (heunP_add_one_eq_zero_iff α β n).2 hαβ
  rw [eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP,
    eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP]
  refine ⟨exists_heunPolyOp_eq_of_one_sub, fun h ↦ ?_⟩
  -- The converse is the same statement for `(1 - a, αβ - q; α, β, δ, γ)`.
  exact exists_heunPolyOp_eq_of_one_sub (a := 1 - a) (γ := δ) (δ := γ) (q := α * β - q)
    (by simpa only [sub_sub_cancel] using h)

/-! ### Reality and simplicity of the eigenvalues -/

/-- *Real simple eigenvalues for $`a < 0`*: for real $`a < 0`, $`\gamma > 0`, $`\beta > 0` and real
{lean}`δ`, the characteristic polynomial of $`M_n` with $`\alpha = -n` has $`n + 1` real simple
roots $`e_0 < \cdots < e_n`, and no other complex roots. The products of opposite off-diagonal
entries $`R_{j-1} P_j = a j (j - 1 + \gamma)(j - 1 - n)(j - 1 + \beta)`, $`1 \le j \le n`, are
positive, so {name}`Polynomial.exists_strictMono_monicThreeTerm_eq_prod` applies. -/
theorem heunPolyMatrix_eigenvalues_real_of_neg {a β γ : ℝ} (δ : ℝ) (ha : a < 0) (hγ : 0 < γ)
    (hβ : 0 < β) (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      (heunPolyMatrix a (-n) β γ δ n).charpoly = ∏ i, (X - C (e i : ℂ)) := by
  -- The recurrence coefficients `-Qⱼ` and `Rⱼ₋₁ Pⱼ` of `charpoly_heunPolyMatrix` are real.
  set A : ℕ → ℝ := fun j ↦ -(j * ((j - 1 + γ) * (1 + a) + a * δ + (-n + β + 1 - γ - δ)))
  set B : ℕ → ℝ := fun j ↦
    a * (((j - 1 : ℕ) : ℝ) + 1) * (((j - 1 : ℕ) : ℝ) + γ) * ((j - 1 + -n) * (j - 1 + β))
  have hB : ∀ j, 0 < j → j < n + 1 → 0 < B j := by
    intro j hj hjn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
    have hm : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
    have h := mul_pos (mul_pos (mul_pos (neg_pos.2 ha) (by positivity : (0 : ℝ) < m + 1))
      (by positivity : (0 : ℝ) < m + γ)) (mul_pos (sub_pos.2 hm) (by positivity : (0 : ℝ) < m + β))
    simp only [B]
    push_cast
    linarith
  obtain ⟨e, he, hp⟩ := exists_strictMono_monicThreeTerm_eq_prod A B hB
  refine ⟨e, he, ?_⟩
  have hA' : (fun j ↦ -heunQ a (-n) β γ δ j) = Complex.ofRealHom ∘ A := by
    ext j
    simp only [heunQ_def, heunEps, A, Function.comp_apply, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  have hB' : (fun j ↦ heunR a γ (j - 1) * heunP (-n) β j) = Complex.ofRealHom ∘ B := by
    ext j
    simp only [heunR_def, heunP_def, B, Function.comp_apply, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  rw [charpoly_heunPolyMatrix, hA', hB', ← map_monicThreeTerm, hp, Polynomial.map_prod]
  simp

/-- *Real simple eigenvalues for $`a > 1`*: for real $`a > 1`, $`\delta > 0`, $`\beta > 0` and real
{lean}`γ`, the characteristic polynomial of $`M_n` with $`\alpha = -n` has $`n + 1` real simple
roots $`e_0 < \cdots < e_n`, and no other complex roots. The reflection $`z \mapsto 1 - z`
({name}`TauCeti.eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff`) carries the eigenvalues $`e'_i`
of $`M_n(1 - a; \delta, \gamma)`, real and simple by
{name}`TauCeti.heunPolyMatrix_eigenvalues_real_of_neg` since $`1 - a < 0`, to the $`n + 1` distinct
eigenvalues $`\alpha\beta - e'_i` of $`M_n(a; \gamma, \delta)`. -/
theorem heunPolyMatrix_eigenvalues_real_of_one_lt {a β δ : ℝ} (γ : ℝ) (ha : 1 < a) (hδ : 0 < δ)
    (hβ : 0 < β) (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      (heunPolyMatrix a (-n) β γ δ n).charpoly = ∏ i, (X - C (e i : ℂ)) := by
  obtain ⟨e', he', hp'⟩ := heunPolyMatrix_eigenvalues_real_of_neg γ (sub_neg.2 ha) hδ hβ n
  push_cast at hp'
  set e : Fin (n + 1) → ℝ := fun i ↦ -n * β - e' i.rev with he
  have hmono : StrictMono e := fun i j hij ↦ by simpa [he] using he' (Fin.rev_lt_rev.2 hij)
  refine ⟨e, hmono, ?_⟩
  have hroot (i : Fin (n + 1)) : (heunPolyMatrix a (-n) β γ δ n).charpoly.IsRoot (e i) := by
    rw [IsRoot.def, ← eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff (Or.inl rfl),
      show -(n : ℂ) * β - (e i : ℂ) = e' i.rev by simp [he], hp', eval_prod,
      prod_eq_zero_iff]
    exact ⟨i.rev, mem_univ _, by simp⟩
  -- A monic polynomial of degree `n + 1` with the `n + 1` distinct roots `eᵢ` is `∏ (X - eᵢ)`.
  have hinj : Function.Injective fun i ↦ (e i : ℂ) := fun i j h ↦
    hmono.injective (Complex.ofReal_injective h)
  exact eq_prod_X_sub_C_of_monic_of_isRoot (s := univ) (Matrix.charpoly_monic _)
    (by simp [Matrix.charpoly_natDegree_eq_dim]) hinj.injOn fun i _ ↦ hroot i

/-! ### Polynomial solutions and the eight classes -/

/-- On a set avoiding $`0`, $`1` and {lean}`a`, a polynomial {lean}`p` solves Heun's equation
exactly where $`D_z p - q p` vanishes: Heun's equation multiplied by $`z(z - 1)(z - a)` is
$`D_z p = q p`. -/
private theorem isHeunSolutionOn_eval_iff_forall {p : ℂ[X]} {U : Set ℂ} (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (ha : a ∉ U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U ↔
      ∀ z ∈ U, (heunPolyOp a α β γ δ p - C q * p).eval z = 0 := by
  have hd : deriv (fun z ↦ p.eval z) = fun z ↦ p.derivative.eval z := funext fun _ ↦ p.deriv
  rw [isHeunSolutionOn_iff, and_iff_right p.differentiable.differentiableOn, hd]
  refine forall₂_congr fun z hz ↦ ?_
  have hz₀ : z ≠ 0 := ne_of_mem_of_not_mem hz h₀
  have hz₁ : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
  have hza : z - a ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha)
  have key : p.derivative.derivative.eval z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a))
      * p.derivative.eval z + (α * β * z - q) / (z * (z - 1) * (z - a)) * p.eval z =
      (heunPolyOp a α β γ δ p - C q * p).eval z / (z * (z - 1) * (z - a)) := by
    simp only [heunPolyOp, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one]
    field_simp
    ring
  rw [Polynomial.deriv, key, div_eq_zero_iff, or_iff_left (by simp [hz₀, hz₁, hza])]

/-- On an infinite set avoiding $`0`, $`1` and {lean}`a`, a polynomial {lean}`p` solves Heun's
equation if and only if $`D_z p = q p`. -/
private theorem isHeunSolutionOn_eval_iff {p : ℂ[X]} {U : Set ℂ} (hU : U.Infinite) (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (ha : a ∉ U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U ↔ heunPolyOp a α β γ δ p = C q * p := by
  rw [isHeunSolutionOn_eval_iff_forall h₀ h₁ ha, ← sub_eq_zero]
  exact ⟨fun h ↦ eq_zero_of_infinite_isRoot _ (hU.mono fun y hy ↦ h y hy),
    fun h z _ ↦ by rw [h, eval_zero]⟩

/-- If $`D_z p = q p` for a nonzero polynomial {lean}`p` of degree $`n`, then $`P_{n+1} = 0`: the
coefficient of $`X^{n+1}` in $`D_z p - q p` is $`P_{n+1}` times the leading coefficient of
{lean}`p`. -/
private theorem heunP_natDegree_add_one_eq_zero {p : ℂ[X]} (hp : p ≠ 0)
    (h : heunPolyOp a α β γ δ p = C q * p) : heunP α β (p.natDegree + 1) = 0 := by
  have hc := congrArg (fun r : ℂ[X] ↦ r.coeff (p.natDegree + 1)) h
  have h₂ : p.coeff (p.natDegree + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_heunPolyOp_succ, coeff_C_mul, coeff_natDegree_succ_eq_zero, h₂] at hc
  simpa [leadingCoeff_ne_zero.2 hp] using hc

/-- *The exponent at $`\infty` of a polynomial solution* (Ronveaux Part A, §3.6): if a nonzero
polynomial {lean}`p` of degree $`n` solves Heun's equation on an infinite set avoiding $`0`, $`1`
and {lean}`a`, then $`\alpha = -n` or $`\beta = -n`. Since $`p(z)` behaves like $`z^n = z^{-(-n)}`
at $`\infty`, this says that $`-n` is one of the exponents {lean}`α`, {lean}`β` there. -/
theorem IsHeunSolutionOn.eq_neg_natDegree_or_eq_neg_natDegree {p : ℂ[X]} {U : Set ℂ}
    (h : IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U) (hU : U.Infinite) (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (ha : a ∉ U) (hp : p ≠ 0) :
    α = -p.natDegree ∨ β = -p.natDegree :=
  (heunP_add_one_eq_zero_iff α β _).1
    (heunP_natDegree_add_one_eq_zero hp ((isHeunSolutionOn_eval_iff hU h₀ h₁ ha).1 h))

/-- *Polynomial solutions of degree at most {lean}`n`* (Ronveaux Part A, §3.6, (3.6.1)–(3.6.5)): if
$`\alpha = -n` or $`\beta = -n`, then {lean}`q` is an eigenvalue of $`M_n` if and only if Heun's
equation with $`(a, q; \alpha, \beta, \gamma, \delta)` has a nonzero polynomial solution of degree
at most {lean}`n` on an infinite set avoiding $`0`, $`1` and {lean}`a`. There is no hypothesis on
{lean}`a` or {lean}`γ`.
-/
theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn {n : ℕ} {U : Set ℂ}
    (hαβ : α = -n ∨ β = -n) (hU : U.Infinite) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U := by
  simp_rw [isHeunSolutionOn_eval_iff hU h₀ h₁ ha]
  exact eval_charpoly_heunPolyMatrix_eq_zero_iff_exists
    ((heunP_add_one_eq_zero_iff α β n).2 hαβ) q

/-- *Polynomial solutions of Heun's equation* (Ronveaux Part A, §3.6, (3.6.1)–(3.6.5)): on an
infinite set avoiding $`0`, $`1` and {lean}`a`, Heun's equation with
$`(a, q; \alpha, \beta, \gamma, \delta)` has a nonzero polynomial solution if and only if {lean}`α`
or {lean}`β` is a nonpositive integer $`-n` and {lean}`q` is an eigenvalue of $`M_n`. This
equivalence does not record the degree; for a given $`n`,
{name}`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn` gives a solution of
degree at most $`n` (not necessarily exactly $`n`). Unlike {name}`TauCeti.heunLocal_polynomial_iff`,
which is about the local solution $`\operatorname{Hl}` and needs $`a \ne 0` and
$`\gamma \notin \{0, -1, -2, \ldots\}`, there is no hypothesis on the parameters, and the polynomial
need not be normalized at $`0`. -/
theorem exists_isHeunSolutionOn_eval_iff {U : Set ℂ} (hU : U.Infinite) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U)
    (ha : a ∉ U) :
    (∃ p : ℂ[X], p ≠ 0 ∧ IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U) ↔
      ∃ n : ℕ, (α = -n ∨ β = -n) ∧ (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  simp_rw [isHeunSolutionOn_eval_iff hU h₀ h₁ ha]
  constructor
  · rintro ⟨p, hp, hL⟩
    have hP := heunP_natDegree_add_one_eq_zero hp hL
    exact ⟨p.natDegree, (heunP_add_one_eq_zero_iff α β _).1 hP,
      (eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP q).2 ⟨p, hp, le_rfl, hL⟩⟩
  · rintro ⟨n, hαβ, hq⟩
    obtain ⟨p, hp, -, hL⟩ := (eval_charpoly_heunPolyMatrix_eq_zero_iff_exists
      ((heunP_add_one_eq_zero_iff α β n).2 hαβ) q).1 hq
    exact ⟨p, hp, hL⟩

/-- The constant $`1` solves Heun's equation on an infinite set avoiding $`0`, $`1` and {lean}`a` if
and only if $`q = 0` and $`\alpha\beta = 0`: the case $`n = 0` of the polynomial problem, where
$`M_0 = (0)`.
-/
theorem isHeunSolutionOn_one_iff {U : Set ℂ} (hU : U.Infinite) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U)
    (ha : a ∉ U) :
    IsHeunSolutionOn a q α β γ δ (fun _ ↦ 1) U ↔ q = 0 ∧ α * β = 0 := by
  have h := isHeunSolutionOn_eval_iff (p := 1) (q := q) (α := α) (β := β) (γ := γ) (δ := δ) hU
    h₀ h₁ ha
  simp only [eval_one, heunPolyOp, derivative_one, derivative_zero, mul_zero, zero_add, add_zero,
    mul_one] at h
  rw [h]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hq, hαβ⟩ ↦ by simp [hq, hαβ]⟩
  · simpa using (congrArg (fun r : ℂ[X] ↦ r.coeff 0) h).symm
  · simpa using congrArg (fun r : ℂ[X] ↦ r.coeff 1) h

/-- *The eight classes of polynomial-type solutions* (Ronveaux Part A, §3.6, (3.6.2) and the table
(3.6.9)). Let {forward_lean}`(q', α', β', γ', δ') = TauCeti.heunFHomotopicComp a b (q, α, β, γ, δ)`
be the parameters of the F-homotopic transformation selected by $`b = (b_0, b_1, b_a)`, and let
{lean}`U` be a nonempty open set avoiding $`0`, $`1` and {lean}`a`, on which $`z` lies in the slit
plane if $`b_0`, $`z - 1` does if $`b_1` and $`z - a` does if $`b_a`. Heun's equation with
$`(a, q; \alpha, \beta, \gamma, \delta)` has a solution on {lean}`U` of the form
$`z^{\sigma}_0 (z - 1)^{\sigma}_1 (z - a)^{\sigma}_a p(z)` with $`p` a nonzero polynomial and the
exponent $`\sigma_0 = 1 - \gamma` if $`b_0` and $`\sigma_0 = 0` otherwise (likewise
$`\sigma_1 \in \{1 - \delta, 0\}`, $`\sigma_a \in \{1 - \varepsilon, 0\}`) if and only if $`\alpha'`
or $`\beta'` is a nonpositive integer $`-n` and $`q'` is an eigenvalue of
$`M_n(a; \alpha', \beta', \gamma', \delta')`: each class is the polynomial problem for the
transformed parameters. For a given $`n`, the degree bound $`\operatorname{natDegree}(p) \le n` is
{forward}`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn_fHomotopicComp`.
-/
theorem exists_isHeunSolutionOn_fHomotopicComp_eval_iff (b : Bool × Bool × Bool) {U : Set ℂ}
    (hU : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hs₀ : b.1 → U ⊆ Complex.slitPlane) (hs₁ : b.2.1 → ∀ z ∈ U, z - 1 ∈ Complex.slitPlane)
    (hsa : b.2.2 → ∀ z ∈ U, z - a ∈ Complex.slitPlane) :
    (∃ p : ℂ[X], p ≠ 0 ∧ IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
        * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
        * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * p.eval z) U) ↔
      ∃ n : ℕ, ((heunFHomotopicComp a b (q, α, β, γ, δ)).2.1 = -n ∨
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1 = -n) ∧
        (heunPolyMatrix a (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.1
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.2 n).charpoly.eval
          (heunFHomotopicComp a b (q, α, β, γ, δ)).1 = 0 := by
  simp_rw [isHeunSolutionOn_fHomotopicComp_iff (w := fun z ↦ eval z _) b hU h₀ h₁ ha hs₀ hs₁ hsa]
  exact exists_isHeunSolutionOn_eval_iff (infinite_of_mem_nhds _ (hU.mem_nhds hne.some_mem))
    h₀ h₁ ha

/-- *The eight classes, with a degree bound*: with $`(q', \alpha', \beta', \gamma', \delta')`,
{lean}`b` and {lean}`U` as in {name}`TauCeti.exists_isHeunSolutionOn_fHomotopicComp_eval_iff`, if
$`\alpha' = -n` or $`\beta' = -n`, then $`q'` is an eigenvalue of
$`M_n(a; \alpha', \beta', \gamma', \delta')` if and only if Heun's equation with
$`(a, q; \alpha, \beta, \gamma, \delta)` has a solution
$`z^{\sigma}_0 (z - 1)^{\sigma}_1 (z - a)^{\sigma}_a p(z)` on {lean}`U` with $`p` a nonzero
polynomial of degree at most {lean}`n`. -/
theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn_fHomotopicComp
    (b : Bool × Bool × Bool) {n : ℕ} {U : Set ℂ}
    (hαβ : (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1 = -n ∨
      (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1 = -n)
    (hU : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hs₀ : b.1 → U ⊆ Complex.slitPlane) (hs₁ : b.2.1 → ∀ z ∈ U, z - 1 ∈ Complex.slitPlane)
    (hsa : b.2.2 → ∀ z ∈ U, z - a ∈ Complex.slitPlane) :
    (heunPolyMatrix a (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.2 n).charpoly.eval
        (heunFHomotopicComp a b (q, α, β, γ, δ)).1 = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧
        IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
          * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
          * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * p.eval z) U := by
  simp_rw [isHeunSolutionOn_fHomotopicComp_iff (w := fun z ↦ eval z _) b hU h₀ h₁ ha hs₀ hs₁ hsa]
  exact eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn hαβ
    (infinite_of_mem_nhds _ (hU.mem_nhds hne.some_mem)) h₀ h₁ ha

/-- *The exponent at $`\infty` of a solution of polynomial type* (Ronveaux Part A, (3.6.2) and the
table (3.6.9)): if $`z^{\sigma}_0 (z - 1)^{\sigma}_1 (z - a)^{\sigma}_a p(z)`, with {lean}`p` a
nonzero polynomial of degree $`n` and each $`\sigma` one of the two exponents $`0` and
$`1 - \gamma`, $`1 - \delta`, $`1 - \varepsilon` at its singular point ($`\sigma` is the second
exponent, which may also be zero, if {lean}`b` selects that point), solves Heun's equation on a set
{lean}`U` as in {name}`TauCeti.exists_isHeunSolutionOn_fHomotopicComp_eval_iff`, then {lean}`α` or
{lean}`β` equals $`-(\sigma_0 + \sigma_1 + \sigma_a + n)`, the exponent of the solution at
$`\infty`. For instance a solution $`z^{1 - \gamma} p(z)` (class II) needs
$`\gamma - \alpha = n + 1` or $`\gamma - \beta = n + 1`. -/
theorem IsHeunSolutionOn.eq_neg_or_eq_neg_of_fHomotopicComp (b : Bool × Bool × Bool)
    {p : ℂ[X]} {U : Set ℂ}
    (h : IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
        * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
        * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * p.eval z) U)
    (hU : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hs₀ : b.1 → U ⊆ Complex.slitPlane) (hs₁ : b.2.1 → ∀ z ∈ U, z - 1 ∈ Complex.slitPlane)
    (hsa : b.2.2 → ∀ z ∈ U, z - a ∈ Complex.slitPlane) (hp : p ≠ 0) :
    α = -((if b.1 then 1 - γ else 0) + (if b.2.1 then 1 - δ else 0)
        + (if b.2.2 then 1 - heunEps α β γ δ else 0) + p.natDegree) ∨
      β = -((if b.1 then 1 - γ else 0) + (if b.2.1 then 1 - δ else 0)
        + (if b.2.2 then 1 - heunEps α β γ δ else 0) + p.natDegree) := by
  have h' := ((isHeunSolutionOn_fHomotopicComp_iff (w := fun z ↦ eval z p) b hU h₀ h₁ ha hs₀ hs₁
    hsa).1 h).eq_neg_natDegree_or_eq_neg_natDegree
      (infinite_of_mem_nhds _ (hU.mem_nhds hne.some_mem)) h₀ h₁ ha hp
  rw [heunFHomotopicComp_snd_fst, heunFHomotopicComp_snd_snd_fst] at h'
  exact h'.imp (fun h ↦ by linear_combination h) fun h ↦ by linear_combination h

end TauCeti
