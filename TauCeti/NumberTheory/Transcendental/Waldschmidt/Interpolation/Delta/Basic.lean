/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Denominator
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.Subring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The delta-polynomial rows of Waldschmidt's interpolation matrix

In the arithmetic estimate of Waldschmidt's interpolation determinant the monomial rows $`z^{\tau}`
are replaced by integer-valued polynomials, so that the entries of the matrix acquire small
denominators. For an integer $`q` and an exponent $`\tau \in \mathbb{N}^m` these are the products

$`\prod_i \Delta(q z_i; \tau_i)`,   $`\Delta(X; k) = (X + 1)(X + 2) \cdots (X + k) / k!`,

of Baker's binomial polynomials ($`\operatorname{waldschmidtDelta}(q, \tau)`). When the coordinates
$`q x_i` of a point $`x` are integers, the values $`\Delta(q x_i; \tau_i)` are integers, and the
divided derivatives $`\frac{1}{k!} \left(\frac{d}{dz_0}\right)^k \Delta(q z_0; \tau_0)` at $`x` have
denominators dividing $`L^k`, for any integer $`L` divisible by $`1, \ldots, \tau_0`, by Baker's
denominator bound
{name}`TauCeti.pow_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast`.
This applies to all grid points $`s \cdot y` as soon as $`q \beta_i` is an integer for every
coefficient $`\beta_i`; for instance in the homogeneous rational case $`\beta_0 = 0`,
$`\beta_j = -b_j / b_m` with $`b_j \in \mathbb{Z}`, with $`q = b_m`. For the iterated derivatives
$`\partial^\sigma/\partial z_0^\sigma` the only denominators of the entries are then $`L^{\tau}_0`
and the denominator of the exponential factor $`\alpha_1^{t s_1} \cdots \alpha_m^{t s_m}`: unlike
the monomial rows, whose values at the grid points have the denominator $`q^{|\tau|}`, the delta
rows involve no power of $`q`.

The rows $`\prod_i Q_i(z_i)` separate the variables, so the derivatives in $`z_0` only see the first
factor, and the entry of the operator $`P(\partial/\partial z_0)` is
({name}`TauCeti.waldschmidtOperatorEntry_prod_aeval_X`)

$`\gamma_P = \left(\sum_k P^{(k)}(t) Q_0^{[k]}(x_0)\right) Q_1(x_1) \cdots Q_{m-1}(x_{m-1}) \alpha_1^{t s_1} \cdots \alpha_m^{t s_m}`,
$`x = s \cdot y`,

with $`P^{(k)}` the $`k`-th derivative and $`Q_0^{[k]}` the $`k`-th Hasse derivative. For $`q \ne 0`
the polynomials $`\Delta(q X; k)` form a polynomial sequence, so the delta rows with $`\tau` of
degree at most $`T` span the same space of rows of the interpolation matrix as the monomial rows
({forward}`TauCeti.span_image_waldschmidtOperatorEntry_waldschmidtDelta`). Each of them has total
degree at most the degree of $`\tau`.

## Main definitions

* $`\operatorname{waldschmidtDelta}(q, \tau)`: the delta polynomial
  $`\prod_i \Delta(q z_i; \tau_i)`.

## Main results

* {forward}`TauCeti.map_waldschmidtDelta`: the delta polynomials are compatible with ring
  homomorphisms.
* {forward}`TauCeti.eval_waldschmidtDelta_mem_range_intCast`: the delta polynomials are
  integer-valued at the points $`x` with all $`q x_i` integral.
* {forward}`TauCeti.waldschmidtDelta_mem_restrictTotalDegree` and
  {forward}`TauCeti.span_image_waldschmidtOperatorEntry_waldschmidtDelta`: the delta rows have total
  degree at most $`|\tau|`, and they span the same rows as the monomials.
* {forward}`Subring.mul_waldschmidtOperatorEntry_waldschmidtDelta_mem`: if
  $`q \beta_i \in \mathbb{Z}` for all $`i`, then $`u L^{\tau}_0 e \gamma_P \in A` for the delta row
  $`\prod_i \Delta(q z_i; \tau_i)`, where $`u` clears the denominators of the derivatives of the
  operator at $`t` and $`e` that of the exponential factor.
* {forward}`Subring.mul_waldschmidtEntry_waldschmidtDelta_mem`: for the iterated derivatives
  $`\partial^\sigma/\partial z_0^\sigma`, $`L^{\tau}_0 e \gamma \in A`.
* {forward}`Subring.mul_waldschmidtInterpolationMatrix_waldschmidtDelta_mem`: a common denominator
  of all the entries of the interpolation matrix with delta rows.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §§9.2.1, 9.3.2.
* A. Baker, _A sharpening of the bounds for linear forms in logarithms_, Acta Arith. *21*
  (1972), 117–129.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The integer-valued delta polynomial $`\prod_i \Delta(q z_i; \tau_i)` on $`K^m`, for an integer
{lean}`q` and an exponent $`\tau \in \mathbb{N}^m`, where
$`\Delta(X; k) = (X + 1)(X + 2) \cdots (X + k) / k!` is Baker's binomial polynomial. It takes
integer values wherever all the coordinates $`q z_i` are integers. -/
noncomputable def waldschmidtDelta (q : ℤ) (τ : Fin (n + 1) →₀ ℕ) :
    MvPolynomial (Fin (n + 1)) K :=
  ∏ i, Polynomial.aeval (X i) (((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) (τ i)).comp
    (Polynomial.C (q : ℚ) * Polynomial.X)).map (algebraMap ℚ K))

/-- The defining formula of {lean}`waldschmidtDelta (K := K) q τ`. -/
theorem waldschmidtDelta_def (q : ℤ) (τ : Fin (n + 1) →₀ ℕ) :
    waldschmidtDelta (K := K) q τ =
      ∏ i, Polynomial.aeval (X i) (((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ)
        (τ i)).comp (Polynomial.C (q : ℚ) * Polynomial.X)).map (algebraMap ℚ K)) :=
  (rfl)

/-- *The values of the delta polynomials.* At a point {lean}`x`, $`\prod_i \Delta(q z_i; \tau_i)`
takes the value $`\prod_i \Delta(q x_i; \tau_i)`. -/
@[simp]
theorem eval_waldschmidtDelta (q : ℤ) (τ : Fin (n + 1) →₀ ℕ) (x : Fin (n + 1) → K) :
    eval x (waldschmidtDelta q τ) = ∏ i, (((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ)
      (τ i)).comp (Polynomial.C (q : ℚ) * Polynomial.X)).map (algebraMap ℚ K)).eval (x i) := by
  simp only [waldschmidtDelta_def, map_prod, eval_polynomial_aeval, eval_X]

/-- The delta polynomials are compatible with ring homomorphisms: the image of
$`\prod_i \Delta(q z_i; \tau_i)` over {lean}`K` is $`\prod_i \Delta(q z_i; \tau_i)` over {lean}`L`.
-/
@[simp]
theorem map_waldschmidtDelta {L : Type*} [Field L] [CharZero L] (f : K →+* L) (q : ℤ)
    (τ : Fin (n + 1) →₀ ℕ) :
    (waldschmidtDelta (K := K) q τ).map f = waldschmidtDelta q τ := by
  rw [waldschmidtDelta_def, waldschmidtDelta_def, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_aeval_eq_aeval_map (φ := f) (RingHom.ext fun _ ↦ (map_C f _).symm), map_X,
    Polynomial.map_map, RingHom.ext_rat (f.comp (algebraMap ℚ K)) (algebraMap ℚ L)]

/-- *The delta polynomials are integer-valued.* If $`q x_i` is an integer for every coordinate
of the point {lean}`x`, then $`\prod_i \Delta(q x_i; \tau_i)` is an integer. -/
theorem eval_waldschmidtDelta_mem_range_intCast {q : ℤ} {x : Fin (n + 1) → K}
    (hx : ∀ i, (q : K) * x i ∈ Set.range (Int.cast : ℤ → K)) (τ : Fin (n + 1) →₀ ℕ) :
    eval x (waldschmidtDelta q τ) ∈ Set.range (Int.cast : ℤ → K) := by
  rw [eval_waldschmidtDelta]
  exact Subring.mem_bot.1 (prod_mem fun i _ ↦ Subring.mem_bot.2
    (eval_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast (τ i) q (hx i)))

/-- The delta polynomial of the zero exponent is $`1`. -/
@[simp]
theorem waldschmidtDelta_zero (q : ℤ) : waldschmidtDelta (K := K) (n := n) q 0 = 1 := by
  simp [waldschmidtDelta_def]

/-- The delta polynomial $`\prod_i \Delta(q z_i; \tau_i)` has total degree at most the degree
$`\tau_0 + \cdots + \tau_{m-1}` of {lean}`τ`. -/
theorem waldschmidtDelta_mem_restrictTotalDegree (q : ℤ) {τ : Fin (n + 1) →₀ ℕ} {T : ℕ}
    (hτ : τ.degree ≤ T) :
    waldschmidtDelta (K := K) q τ ∈ restrictTotalDegree (Fin (n + 1)) K T := by
  rcases eq_or_ne q 0 with rfl | hq
  · -- For `q = 0` the delta polynomial is a constant.
    simp [waldschmidtDelta_def, mem_restrictTotalDegree, ← map_prod]
  have h := prod_aeval_X_bakerDeltaSequence_mem_restrictTotalDegree (F := K) hq τ
  simp only [bakerDeltaSequence_apply, mem_restrictTotalDegree] at h
  rw [Finsupp.degree_eq_sum] at hτ
  rw [waldschmidtDelta_def, mem_restrictTotalDegree]
  exact h.trans hτ

/-- *Change of basis to the delta polynomials.* Fix a family of columns, the $`c`-th built from the
operator $`P(c)` and the grid point $`s(c)`, an integer {lean}`t` and an integer $`q \ne 0`. The
rows of entries of the delta polynomials $`\prod_i \Delta(q z_i; \tau_i)` with $`\tau` of degree at
most {lean}`T` span the same space as the rows of entries of the monomials $`z^{\tau}` with $`\tau`
of degree at most {lean}`T`. -/
theorem span_image_waldschmidtOperatorEntry_waldschmidtDelta {κ : Type*}
    (α b : Fin (n + 1) → K) (P : κ → Polynomial K) (t : ℤ) (s : κ → Fin (n + 1) → ℤ) {q : ℤ}
    (hq : q ≠ 0) (T : ℕ) :
    Submodule.span K ((fun (τ : Fin (n + 1) →₀ ℕ) c ↦ waldschmidtOperatorEntry α b t (s c)
        (waldschmidtDelta q τ) (P c)) '' {τ | τ.degree ≤ T}) =
      Submodule.span K ((fun (τ : Fin (n + 1) →₀ ℕ) c ↦ waldschmidtOperatorEntry α b t (s c)
        (monomial τ 1) (P c)) '' {τ | τ.degree ≤ T}) := by
  simpa only [bakerDeltaSequence_apply, waldschmidtDelta_def] using
    span_image_waldschmidtOperatorEntry_prod_sequence α b P t s (bakerDeltaSequence K hq) T

end TauCeti

namespace Subring

open TauCeti

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] (A : Subring K)

/-- *Denominators of the delta-polynomial entries.* Let {lean}`q` be an integer with
$`q \beta_i \in \mathbb{Z}` for every coefficient $`\beta_i`, so that every grid point
$`x = s \cdot y` has integral coordinates $`q x_i`, and let {lean}`L` be an integer divisible by
each of $`1, \ldots, \tau_0`. If {lean}`u` clears the denominators of the derivatives of the
operator at {lean}`t`, $`u P^{(k)}(t) \in A` for $`k \le \tau_0`, and {lean}`e` clears the
denominator of the exponential factor $`\alpha_1^{t s_1} \cdots \alpha_m^{t s_m}`, then
$`u L^{\tau}_0 e \gamma_P \in A` for the entry $`\gamma_P` of the operator
$`P(\partial/\partial z_0)` on the delta row $`\prod_i \Delta(q z_i; \tau_i)`. -/
theorem mul_waldschmidtOperatorEntry_waldschmidtDelta_mem {α b : Fin (n + 1) → K} {t : ℤ}
    {s : Fin (n + 1) → ℤ} {P : Polynomial K} {q : ℤ} {τ : Fin (n + 1) →₀ ℕ} {L : ℤ} {u e : K}
    (hb : ∀ i, (q : K) * b i ∈ Set.range (Int.cast : ℤ → K))
    (hL : ∀ j ∈ Icc 1 (τ 0), (j : ℤ) ∣ L)
    (hP : ∀ k ≤ τ 0, u * (Polynomial.derivative^[k] P).eval (t : K) ∈ A)
    (he : e * ∏ j, α j ^ (t * s j) ∈ A) :
    u * (L : K) ^ τ 0 * e * waldschmidtOperatorEntry α b t s (waldschmidtDelta q τ) P ∈ A := by
  -- The coordinates `q xᵢ` of the grid point are integers.
  have hx (i : Fin (n + 1)) : (q : K) * waldschmidtPoint b s i ∈ Set.range (Int.cast : ℤ → K) :=
    mem_bot.1 (mul_waldschmidtPoint_mem ⊥ (intCast_mem ⊥ q) (fun i ↦ mem_bot.2 (hb i)) s i)
  have hdeg : (((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) (τ 0)).comp
      (Polynomial.C (q : ℚ) * Polynomial.X)).map (algebraMap ℚ K)).natDegree ≤ τ 0 :=
    Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_comp_C_mul_X_le _ _).trans
      (natDegree_multichoose_X_add_one _).le)
  have h := mul_waldschmidtOperatorEntry_prod_aeval_X_mem A (b := b) (d := fun _ ↦ 1)
    (Q := fun i ↦ ((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) (τ i)).comp
      (Polynomial.C (q : ℚ) * Polynomial.X)).map (algebraMap ℚ K))
    (c := (L : K) ^ τ 0) (fun k hk ↦ hP k (hk.trans hdeg)) (fun k hk ↦ ?_) (fun i ↦ ?_) he
  · simpa [waldschmidtDelta_def] using h
  · obtain ⟨z, hz⟩ :=
      pow_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast hL q (hx 0) k
    rw [← pow_sub_mul_pow (L : K) (hk.trans hdeg), mul_assoc, ← hz]
    exact mul_mem (pow_mem (intCast_mem A L) _) (intCast_mem A z)
  · obtain ⟨z, hz⟩ :=
      eval_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast (τ i.succ) q (hx i.succ)
    rw [one_mul, ← hz]
    exact intCast_mem A z

/-- *Denominators of the delta-polynomial derivative entries.* For the iterated derivatives
$`\partial^\sigma/\partial z_0^\sigma`, whose $`k`-th derivatives
$`\sigma (\sigma - 1) \cdots (\sigma - k + 1) t^{\sigma - k}` at {lean}`t` are integers (zero for
$`k > \sigma`), $`L^{\tau}_0 e \gamma \in A` under the hypotheses of
{name}`Subring.mul_waldschmidtOperatorEntry_waldschmidtDelta_mem` on {lean}`q`, {lean}`L` and
{lean}`e`. -/
theorem mul_waldschmidtEntry_waldschmidtDelta_mem {α b : Fin (n + 1) → K} {t : ℤ}
    {s : Fin (n + 1) → ℤ} {q : ℤ} {τ : Fin (n + 1) →₀ ℕ} {L : ℤ} {e : K}
    (hb : ∀ i, (q : K) * b i ∈ Set.range (Int.cast : ℤ → K))
    (hL : ∀ j ∈ Icc 1 (τ 0), (j : ℤ) ∣ L) (he : e * ∏ j, α j ^ (t * s j) ∈ A) (σ : ℕ) :
    (L : K) ^ τ 0 * e * waldschmidtEntry α b (waldschmidtDelta q τ) t σ s ∈ A := by
  have h := mul_waldschmidtOperatorEntry_waldschmidtDelta_mem A (u := 1)
    (P := Polynomial.X ^ σ) hb hL (fun k _ ↦ ?_) he
  · rwa [one_mul, waldschmidtOperatorEntry_X_pow] at h
  rw [Polynomial.iterate_derivative_X_pow_eq_smul, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, one_mul, smul_eq_mul]
  exact mul_mem (natCast_mem A _) (pow_mem (intCast_mem A t) _)

/-- *A common denominator of the interpolation matrix with delta rows.* Let the rows be the delta
polynomials $`\prod_i \Delta(q z_i; \tau_i)` with $`\tau_0 \le T` and exponents $`|t| \le T_1`, and
let the columns have grid points with $`|s_j| \le S_j`. Let $`q \beta_i \in \mathbb{Z}` for every
coefficient $`\beta_i`, let {lean}`L` be an integer divisible by each of $`1, \ldots, T`, let
{lean}`u` clear the denominators of the derivatives of the operators of all columns at all the
exponents of the rows, in the sense that $`u (P c)^{(k)}(t r) \in A` for $`k \le T`, and let
$`a_j \in A` be a common denominator of $`\alpha_j` and $`\alpha_j^{-1}`. Then
$`u L^T \prod_j a_j^{T_1 S_j}` times every entry of the interpolation matrix lies in {lean}`A`. -/
theorem mul_waldschmidtInterpolationMatrix_waldschmidtDelta_mem {ι κ : Type*}
    {α a b : Fin (n + 1) → K} {q : ℤ} {τ : ι → Fin (n + 1) →₀ ℕ} {t : ι → ℤ}
    {P : κ → Polynomial K} {s : κ → Fin (n + 1) → ℤ} {T T₁ : ℕ} {S : Fin (n + 1) → ℕ} {L : ℤ}
    {u : K} (hτ : ∀ r, τ r 0 ≤ T) (ht : ∀ r, (t r).natAbs ≤ T₁)
    (hs : ∀ c j, (s c j).natAbs ≤ S j) (hb : ∀ i, (q : K) * b i ∈ Set.range (Int.cast : ℤ → K))
    (hL : ∀ j ∈ Icc 1 T, (j : ℤ) ∣ L)
    (hP : ∀ r c, ∀ k ≤ T, u * (Polynomial.derivative^[k] (P c)).eval (t r : K) ∈ A)
    (ha : ∀ j, a j ∈ A) (hα : ∀ j, a j * α j ∈ A) (hα' : ∀ j, a j * (α j)⁻¹ ∈ A) (r : ι)
    (c : κ) :
    u * (L : K) ^ T * (∏ j, a j ^ (T₁ * S j)) *
      waldschmidtInterpolationMatrix α b (fun r ↦ waldschmidtDelta q (τ r)) t P s r c ∈ A := by
  have he : (∏ j, a j ^ (T₁ * S j)) * ∏ j, α j ^ (t r * s c j) ∈ A :=
    A.prod_pow_mul_prod_zpow_mem (fun j _ ↦ ha j) (fun j _ ↦ hα j) (fun j _ ↦ hα' j)
      fun j _ ↦ by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ht r) (hs c j)
  have h := mul_waldschmidtOperatorEntry_waldschmidtDelta_mem A hb
    (fun j hj ↦ hL j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans (hτ r)⟩))
    (fun k hk ↦ hP r c k (hk.trans (hτ r))) he
  rw [waldschmidtInterpolationMatrix_apply, ← pow_sub_mul_pow (L : K) (hτ r)]
  have e (x y z w : K) : u * (x * y) * z * w = x * (u * y * z * w) := by ring
  rw [e]
  exact mul_mem (pow_mem (intCast_mem A L) _) h

end Subring
