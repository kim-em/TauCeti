/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The Rodrigues formula for the Jacobi polynomials

The Jacobi polynomials $`P_n^{(\alpha,\beta)} = \operatorname{jacobi}(\alpha, \beta, n)`
({name}`Polynomial.jacobi`) with real parameters are given on the open interval $`(-1, 1)` by the
Rodrigues formula (DLMF 18.5.5 with Table 18.5.1)

$`P_n^{(\alpha,\beta)}(x) = \frac{(-1)^n}{2^n n!} (1 - x)^{-\alpha} (1 + x)^{-\beta} \frac{d^n}{dx^n}\left((1 - x)^{n + \alpha} (1 + x)^{n + \beta}\right)`.

For general real $`\alpha` and $`\beta` the function
$`(1 - x)^{n + \alpha} \cdot (1 + x)^{n + \beta}` is not a polynomial, so the formula is stated for
real functions, with {name}`Real.rpow` powers, on $`(-1, 1)`, where both bases are positive; it is
not an identity of polynomials.

The formula follows from a formula for every derivative of $`(1 - t)^a \cdot (1 + t)^b`: for all
real $`a`, $`b` and $`t \in (-1, 1)`,

$`\frac{d^j}{dt^j}\left((1 - t)^a (1 + t)^b\right) = (-2)^j j! \left((1 - t)^{a - j} (1 + t)^{b - j}\right) P_j^{(a - j, b - j)}(t)`.

It is proved by induction on $`j`; the inductive step is the raising relation
{name}`Polynomial.X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one`. Setting $`a = n + \alpha`,
$`b = n + \beta` and $`j = n` and cancelling the weight $`(1 - t)^{\alpha} \cdot (1 + t)^{\beta}`
gives the Rodrigues formula. The derivatives of order $`j < n` of
$`(1 - t)^{n + \alpha} \cdot (1 + t)^{n + \beta}` are the boundary terms of the integration by parts
behind the Jacobi orthogonality relation: for $`-1 < \alpha` and $`-1 < \beta` the formula shows
that each of them extends continuously to $`[-1, 1]`, with value $`0` at both endpoints.

## Main statements

* {forward}`Polynomial.iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi`: the $`j`-th
  derivative of $`(1 - t)^a \cdot (1 + t)^b` on $`(-1, 1)`.
* {forward}`Polynomial.hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow`: the derivative of
  that $`j`-th derivative, at every point of $`(-1, 1)`.
* {forward}`Polynomial.jacobi_rodrigues`: the Rodrigues formula on $`(-1, 1)`.
* {forward}`Polynomial.exists_continuousOn_iteratedDeriv_jacobiWeight`: for $`-1 < \alpha`,
  $`-1 < \beta` and $`j < n`, the $`j`-th derivative of
  $`(1 - t)^{n + \alpha} \cdot (1 + t)^{n + \beta}` agrees on $`(-1, 1)` with a function continuous
  on $`[-1, 1]` that vanishes at $`\pm1`.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, {url}`https://dlmf.nist.gov`, 18.5.5 with
  Table 18.5.1, and 18.9.16.
* G. Szegő, _Orthogonal Polynomials_, AMS Colloquium Publications 23, (4.3.1) and (4.10.1).
-/

public section

namespace Polynomial

open Real Set

/-- One step of the derivative formula: on $`(-1, 1)`, differentiating
$`(1 - t)^{\gamma + 1} \cdot (1 + t)^{\delta + 1} \cdot P_j^{(\gamma+1,\delta+1)}(t)` lowers both
parameters and raises the index. -/
private theorem hasDerivAt_one_sub_rpow_mul_one_add_rpow_mul_jacobi (γ δ : ℝ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt
      (fun s : ℝ => (1 - s) ^ (γ + 1) * (1 + s) ^ (δ + 1) * (jacobi (γ + 1) (δ + 1) j).eval s)
      (-(2 * (j + 1)) * ((1 - t) ^ γ * (1 + t) ^ δ) * (jacobi γ δ (j + 1)).eval t) t := by
  have h₁ : 0 < 1 - t := by linarith [ht.2]
  have h₂ : 0 < 1 + t := by linarith [ht.1]
  have hd₁ : HasDerivAt (fun s : ℝ => (1 - s) ^ (γ + 1)) (-(γ + 1) * (1 - t) ^ γ) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).rpow_const (p := γ + 1) (Or.inl h₁.ne')
  have hd₂ : HasDerivAt (fun s : ℝ => (1 + s) ^ (δ + 1)) ((δ + 1) * (1 + t) ^ δ) t := by
    simpa using ((hasDerivAt_id t).const_add 1).rpow_const (p := δ + 1) (Or.inl h₂.ne')
  have h := congrArg (eval t) (X_sub_one_mul_X_add_one_mul_derivative_jacobi_add_one γ δ j)
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_C, nsmul_eq_mul, eval_ofNat,
    eval_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
  refine ((hd₁.fun_mul hd₂).fun_mul ((jacobi (γ + 1) (δ + 1) j).hasDerivAt t)).congr_deriv ?_
  rw [rpow_add_one h₁.ne', rpow_add_one h₂.ne']
  linear_combination -((1 - t) ^ γ * (1 + t) ^ δ) * h

/-- The inductive step of the derivative formula: if the {lean}`j`-th derivative of
$`(1 - t)^a \cdot (1 + t)^b` is given by the formula on $`(-1, 1)`, then at every point of
$`(-1, 1)` it has the derivative given by the formula of order $`j + 1`. -/
private theorem hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow_of_eq (a b : ℝ) (j : ℕ)
    (hj : ∀ s ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv j (fun s : ℝ => (1 - s) ^ a * (1 + s) ^ b) s =
        (-2) ^ j * j.factorial * ((1 - s) ^ (a - j) * (1 + s) ^ (b - j)) *
          (jacobi (a - j) (b - j) j).eval s)
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt (iteratedDeriv j (fun s : ℝ => (1 - s) ^ a * (1 + s) ^ b))
      ((-2) ^ (j + 1) * (j + 1).factorial *
        ((1 - t) ^ (a - (j + 1 : ℕ)) * (1 + t) ^ (b - (j + 1 : ℕ))) *
          (jacobi (a - (j + 1 : ℕ)) (b - (j + 1 : ℕ)) (j + 1)).eval t) t := by
  have ha : a - j = a - (j + 1 : ℕ) + 1 := by push_cast; ring
  have hb : b - j = b - (j + 1 : ℕ) + 1 := by push_cast; ring
  have h : iteratedDeriv j (fun s : ℝ => (1 - s) ^ a * (1 + s) ^ b) =ᶠ[nhds t] fun s =>
      (-2) ^ j * j.factorial * ((1 - s) ^ (a - (j + 1 : ℕ) + 1) * (1 + s) ^ (b - (j + 1 : ℕ) + 1) *
        (jacobi (a - (j + 1 : ℕ) + 1) (b - (j + 1 : ℕ) + 1) j).eval s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [hj s hs, ha, hb, mul_assoc]
  refine (((hasDerivAt_one_sub_rpow_mul_one_add_rpow_mul_jacobi _ _ j ht).const_mul _)
    |>.congr_of_eventuallyEq h).congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- The derivatives of $`(1 - t)^a \cdot (1 + t)^b` on $`(-1, 1)`, for all real {lean}`a` and
{lean}`b`:
$`\frac{d^j}{dt^j}\left((1 - t)^a (1 + t)^b\right) = (-2)^j j! \left((1 - t)^{a - j} (1 + t)^{b - j}\right) P_j^{(a - j, b - j)}(t)`.
At $`a = n + \alpha`, $`b = n + \beta`, $`j = n` it rearranges to the Rodrigues formula
{forward}`Polynomial.jacobi_rodrigues`. -/
theorem iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi (a b : ℝ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    iteratedDeriv j (fun s : ℝ => (1 - s) ^ a * (1 + s) ^ b) t =
      (-2) ^ j * j.factorial * ((1 - t) ^ (a - j) * (1 + t) ^ (b - j)) *
        (jacobi (a - j) (b - j) j).eval t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,
      (hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow_of_eq a b j
        (fun _ hs => ih hs) ht).deriv]

/-- The derivative of the {lean}`j`-th derivative of $`(1 - t)^a \cdot (1 + t)^b`: at every
$`t \in (-1, 1)`, {lean}`iteratedDeriv j (fun s : ℝ => (1 - s) ^ a * (1 + s) ^ b)` has the
derivative
$`(-2)^{j+1} (j + 1)! \left((1 - t)^{a - (j + 1)} (1 + t)^{b - (j + 1)}\right) P_{j+1}^{(a - (j + 1), b - (j + 1))}(t)`.
-/
theorem hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow (a b : ℝ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt (iteratedDeriv j (fun s : ℝ => (1 - s) ^ a * (1 + s) ^ b))
      ((-2) ^ (j + 1) * (j + 1).factorial *
        ((1 - t) ^ (a - (j + 1 : ℕ)) * (1 + t) ^ (b - (j + 1 : ℕ))) *
          (jacobi (a - (j + 1 : ℕ)) (b - (j + 1 : ℕ)) (j + 1)).eval t) t :=
  hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow_of_eq a b j
    (fun _ hs => iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi a b j hs) ht

/-- The *Rodrigues formula* for the Jacobi polynomials (DLMF 18.5.5 with Table 18.5.1), as an
identity of real functions on $`(-1, 1)`:
$`P_n^{(\alpha,\beta)}(x) = \frac{(-1)^n}{2^n n!} (1 - x)^{-\alpha} (1 + x)^{-\beta} \frac{d^n}{dx^n}\left((1 - x)^{n + \alpha} (1 + x)^{n + \beta}\right)`.
-/
theorem jacobi_rodrigues (α β : ℝ) (n : ℕ) {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    (jacobi α β n).eval x =
      (-1) ^ n / (2 ^ n * n.factorial) * (1 - x) ^ (-α) * (1 + x) ^ (-β) *
        iteratedDeriv n (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x := by
  have h₁ : 0 < 1 - x := by linarith
  have h₂ : 0 < 1 + x := by linarith
  rw [iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi _ _ n ⟨hx₁, hx₂⟩,
    add_sub_cancel_left, add_sub_cancel_left, rpow_neg h₁.le, rpow_neg h₂.le]
  have h₃ : (1 - x) ^ α ≠ 0 := (rpow_pos_of_pos h₁ α).ne'
  have h₄ : (1 + x) ^ β ≠ 0 := (rpow_pos_of_pos h₂ β).ne'
  have h₅ : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h₆ : ((-1 : ℝ) ^ n) * (-2) ^ n = 2 ^ n := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination -(jacobi α β n).eval x * h₆

/-- The boundary terms of the Jacobi orthogonality relation: for $`-1 < \alpha`, $`-1 < \beta` and
$`j < n`, the {lean}`j`-th derivative of $`(1 - t)^{n + \alpha} \cdot (1 + t)^{n + \beta}` agrees on
$`(-1, 1)` with a function that is continuous on $`[-1, 1]` and vanishes at $`-1` and at $`1`. -/
theorem exists_continuousOn_iteratedDeriv_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {j n : ℕ} (hj : j < n) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) ∧ g (-1) = 0 ∧ g 1 = 0 ∧
      EqOn g (iteratedDeriv j
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β))) (Ioo (-1) 1) := by
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have ha : 0 < (n : ℝ) + α - j := by linarith
  have hb : 0 < (n : ℝ) + β - j := by linarith
  refine ⟨fun t => (-2) ^ j * j.factorial * ((1 - t) ^ ((n : ℝ) + α - j) *
    (1 + t) ^ ((n : ℝ) + β - j)) * (jacobi ((n : ℝ) + α - j) ((n : ℝ) + β - j) j).eval t,
    Continuous.continuousOn ?_, ?_, ?_, fun t ht =>
      (iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi _ _ j ht).symm⟩
  · exact (continuous_const.mul (((continuous_const.sub continuous_id).rpow_const
      fun _ => Or.inr ha.le).mul ((continuous_const.add continuous_id).rpow_const
        fun _ => Or.inr hb.le))).mul (Polynomial.continuous _)
  · simp [zero_rpow hb.ne']
  · simp [zero_rpow ha.ne']

end Polynomial
