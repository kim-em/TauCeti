/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Wronskian
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized Airy functions: the equation, the values at the origin and the Wronskian

Swanson and Headley's generalized Airy functions $`A_n` and $`B_n` are the entire solutions of
$`w'' = z^n w` given, with $`p = 1/(n + 2)` and Mathlib's regularized series
$`\mathbf{F}(b; x) = {}_0F_1(; b; x)/\Gamma(b)`, by
$`A_n(z) = p^{1-p} \mathbf{F}(1 - p; p^2 z^{n+2}) - p^{1+p} z \mathbf{F}(1 + p; p^2 z^{n+2})` and
$`B_n(z) = p^{1/2} (p^{-p} \mathbf{F}(1 - p; p^2 z^{n+2}) + p^{p} z \mathbf{F}(1 + p; p^2 z^{n+2}))`.
At $`n = 1` they are Airy's $`\operatorname{Ai}` and $`\operatorname{Bi}`.

## Main definitions

* {forward}`TauCeti.generalizedAiryOrder`: the order $`p = 1/(n + 2)` (DLMF 9.13.3).
* {forward}`TauCeti.generalizedAiryA`, {forward}`TauCeti.generalizedAiryB`: $`A_n` and $`B_n`.

## Main results

* {forward}`TauCeti.differentiable_generalizedAiryA`,
  {forward}`TauCeti.differentiable_generalizedAiryB`: $`A_n` and $`B_n` are entire.
* {forward}`TauCeti.generalizedAiryA_ode`, {forward}`TauCeti.generalizedAiryB_ode`: $`w'' = z^n w`
  (DLMF 9.13.1).
* {forward}`TauCeti.generalizedAiry_ode_comp_mul_left`: rotation symmetry for any solution.
* {forward}`TauCeti.generalizedAiryA_zero`, {forward}`TauCeti.generalizedAiryB_zero`,
  {forward}`TauCeti.deriv_generalizedAiryA_zero`, {forward}`TauCeti.deriv_generalizedAiryB_zero`,
  {forward}`TauCeti.generalizedAiryA_zero_eq_cpow_mul_generalizedAiryB_zero`,
  {forward}`TauCeti.neg_deriv_generalizedAiryA_zero_eq_cpow_mul_deriv_generalizedAiryB_zero`: the
  values and first derivatives at the origin (DLMF 9.13.5).
* {forward}`TauCeti.generalizedAiry_wronskian`:
  $`\mathcal{W}\{A_n, B_n\} = (2/\pi) p^{1/2} \sin(p\pi)` (DLMF 9.13.8).
* {forward}`TauCeti.generalizedAiryA_one`, {forward}`TauCeti.generalizedAiryB_one`:
  $`A_1 = \operatorname{Ai}` and $`B_1 = \operatorname{Bi}`.

All results hold for every $`n : \mathbb{N}`, including $`n = 0`, where $`w'' = w`.

## References

* C. A. Swanson and V. B. Headley, _An extension of Airy's equation_, SIAM J. Appl. Math. 15
  (1967), 1400–1412.
* NIST Digital Library of Mathematical Functions, §9.13(i), {url}`https://dlmf.nist.gov/9.13`.
* B. Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF), file
  DLMF/Airy/Generalized/Properties.lean, {url}`https://github.com/bjbraams/lean-DLMF`: the proofs
  here are adapted from the source's lemma that F solves the equation, the source's lemma that G
  solves the equation, the source's initial-values lemma,
  {forward (full := TauCeti.generalizedAiry_wronskian)}`generalizedAiry_wronskian`,
  {forward (full := TauCeti.generalizedAiryA_one)}`generalizedAiryA_one` and
  {forward (full := TauCeti.generalizedAiryB_one)}`generalizedAiryB_one` there.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- The order $`p = 1/(n + 2)` of the generalized Airy functions (DLMF 9.13.3). -/
def generalizedAiryOrder (n : ℕ) : ℝ := 1 / (n + 2)

/-- The defining formula of {name}`generalizedAiryOrder`. -/
theorem generalizedAiryOrder_def (n : ℕ) : generalizedAiryOrder n = 1 / (n + 2) := (rfl)

/-- The order $`p = 1/(n + 2)` is positive. -/
theorem generalizedAiryOrder_pos (n : ℕ) : 0 < generalizedAiryOrder n := by
  rw [generalizedAiryOrder_def]
  positivity

/-- The order $`p = 1/(n + 2)` is less than $`1`. -/
theorem generalizedAiryOrder_lt_one (n : ℕ) : generalizedAiryOrder n < 1 := by
  rw [generalizedAiryOrder_def, div_lt_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

/-- At $`n = 1` the order is $`1/3`. -/
@[simp]
theorem generalizedAiryOrder_one : generalizedAiryOrder 1 = 3⁻¹ := by
  rw [generalizedAiryOrder_def]
  norm_num

/-- Swanson and Headley's generalized Airy function
$`A_n(z) = p^{1-p} \mathbf{F}(1 - p; p^2 z^{n+2}) - p^{1+p} z \mathbf{F}(1 + p; p^2 z^{n+2})`, with
$`p = 1/(n + 2)` and principal complex powers of $`p > 0` (DLMF 9.13.4). -/
def generalizedAiryA (n : ℕ) (z : ℂ) : ℂ :=
  let p : ℂ := generalizedAiryOrder n
  p ^ (1 - p) * regularizedHGFun 0 {1 - p} (p ^ 2 * z ^ (n + 2)) -
    p ^ (1 + p) * z * regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2))

/-- Swanson and Headley's generalized Airy function
$`B_n(z) = p^{1/2} (p^{-p} \mathbf{F}(1 - p; p^2 z^{n+2}) + p^{p} z \mathbf{F}(1 + p; p^2 z^{n+2}))`,
with $`p = 1/(n + 2)` and principal complex powers of $`p > 0` (DLMF 9.13.4). -/
def generalizedAiryB (n : ℕ) (z : ℂ) : ℂ :=
  let p : ℂ := generalizedAiryOrder n
  p ^ (1 / 2 : ℂ) * (p ^ (-p) * regularizedHGFun 0 {1 - p} (p ^ 2 * z ^ (n + 2)) +
    p ^ p * z * regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2)))

/-- The defining series formula of {name}`generalizedAiryA`. -/
theorem generalizedAiryA_def (n : ℕ) (z : ℂ) :
    generalizedAiryA n z =
      (generalizedAiryOrder n : ℂ) ^ (1 - (generalizedAiryOrder n : ℂ)) *
          regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) -
        (generalizedAiryOrder n : ℂ) ^ (1 + (generalizedAiryOrder n : ℂ)) * z *
          regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) := (rfl)

/-- The defining series formula of {name}`generalizedAiryB`. -/
theorem generalizedAiryB_def (n : ℕ) (z : ℂ) :
    generalizedAiryB n z =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) *
        ((generalizedAiryOrder n : ℂ) ^ (-(generalizedAiryOrder n : ℂ)) *
            regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
              ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
          (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) * z *
            regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
              ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) := (rfl)

/-- $`p(n + 2) = 1` for the real order $`p`. -/
theorem generalizedAiryOrder_mul (n : ℕ) :
    generalizedAiryOrder n * ((n : ℝ) + 2) = 1 := by
  rw [generalizedAiryOrder_def]
  exact one_div_mul_cancel (by positivity)

/-- $`p(n + 2) = 1` for the complex order $`p`. -/
theorem ofReal_generalizedAiryOrder_mul (n : ℕ) :
    (generalizedAiryOrder n : ℂ) * ((n : ℂ) + 2) = 1 := by
  exact_mod_cast generalizedAiryOrder_mul n

/-- The complex order $`p` is nonzero. -/
private theorem generalizedAiryOrder_ne_zero (n : ℕ) : (generalizedAiryOrder n : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (generalizedAiryOrder_pos n).ne'

/-- The chain rule for $`z \mapsto \mathbf{F}(b; p^2 z^{n+2})` when $`p(n + 2) = 1`. -/
private theorem hasDerivAt_regularizedHGFun_sq_mul_pow {n : ℕ} {p : ℂ} (hp : p * (n + 2) = 1)
    {b c : ℂ} (hc : b + 1 = c) (z : ℂ) :
    HasDerivAt (fun z : ℂ => regularizedHGFun 0 {b} (p ^ 2 * z ^ (n + 2)))
      (p * z ^ (n + 1) * regularizedHGFun 0 {c} (p ^ 2 * z ^ (n + 2))) z := by
  subst hc
  refine ((hasDerivAt_regularizedHGFun_zero_singleton b _).comp z
    ((hasDerivAt_pow (n + 2) z).const_mul (p ^ 2))).congr_deriv ?_
  push_cast
  linear_combination
    (p * z ^ (n + 1) * regularizedHGFun 0 {b + 1} (p ^ 2 * z ^ (n + 2))) * hp

/-- For $`p(n + 2) = 1`, the combination
$`a \mathbf{F}(1 - p; p^2 z^{n+2}) + b z \mathbf{F}(1 + p; p^2 z^{n+2})` has the derivative
$`a p z^{n+1} \mathbf{F}(2 - p; \cdot) + b (\mathbf{F}(1 + p; \cdot) + p z^{n+2} \mathbf{F}(2 + p; \cdot))`,
and this derivative has derivative $`z^n` times the combination. -/
private theorem hasDerivAt_generalizedAiry_combination {n : ℕ} {p : ℂ} (hp : p * (n + 2) = 1)
    (a b z : ℂ) :
    HasDerivAt (fun z : ℂ => a * regularizedHGFun 0 {1 - p} (p ^ 2 * z ^ (n + 2)) +
        b * (z * regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2))))
      (a * (p * z ^ (n + 1) * regularizedHGFun 0 {2 - p} (p ^ 2 * z ^ (n + 2))) +
        b * (regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2)) +
          p * z ^ (n + 2) * regularizedHGFun 0 {2 + p} (p ^ 2 * z ^ (n + 2)))) z ∧
    HasDerivAt (fun z : ℂ =>
        a * (p * z ^ (n + 1) * regularizedHGFun 0 {2 - p} (p ^ 2 * z ^ (n + 2))) +
        b * (regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2)) +
          p * z ^ (n + 2) * regularizedHGFun 0 {2 + p} (p ^ 2 * z ^ (n + 2))))
      (z ^ n * (a * regularizedHGFun 0 {1 - p} (p ^ 2 * z ^ (n + 2)) +
        b * (z * regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2))))) z := by
  have e1 := hasDerivAt_regularizedHGFun_sq_mul_pow hp (b := 1 - p) (c := 2 - p) (by ring) z
  have e2 := hasDerivAt_regularizedHGFun_sq_mul_pow hp (b := 2 - p) (c := 3 - p) (by ring) z
  have o1 := hasDerivAt_regularizedHGFun_sq_mul_pow hp (b := 1 + p) (c := 2 + p) (by ring) z
  have o2 := hasDerivAt_regularizedHGFun_sq_mul_pow hp (b := 2 + p) (c := 3 + p) (by ring) z
  refine ⟨((e1.const_mul a).add (((hasDerivAt_id z).mul o1).const_mul b)).congr_deriv ?_,
    (((((hasDerivAt_pow (n + 1) z).const_mul p).mul e2).const_mul a).add
      ((o1.add (((hasDerivAt_pow (n + 2) z).const_mul p).mul o2)).const_mul b)).congr_deriv ?_⟩
  · simp only [id]
    ring
  · have he := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 - p) (p ^ 2 * z ^ (n + 2))
    have ho := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 + p) (p ^ 2 * z ^ (n + 2))
    rw [show 1 - p + 1 = 2 - p by ring, show 1 - p + 2 = 3 - p by ring] at he
    rw [show 1 + p + 1 = 2 + p by ring, show 1 + p + 2 = 3 + p by ring] at ho
    push_cast
    linear_combination -(z ^ n * a) * he - (z ^ (n + 1) * b) * ho +
      (z ^ n * (a * regularizedHGFun 0 {2 - p} (p ^ 2 * z ^ (n + 2)) +
        b * z * regularizedHGFun 0 {2 + p} (p ^ 2 * z ^ (n + 2)))) * hp

/-- An entire function equal to a combination as in {name}`hasDerivAt_generalizedAiry_combination`
has the derivative given there, and that derivative has derivative $`z^n f(z)`. -/
private theorem deriv_eq_and_hasDerivAt_deriv_of_eq_combination {n : ℕ} {f : ℂ → ℂ}
    {a b : ℂ} (hf : f = fun z : ℂ =>
      a * regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
        b * (z * regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)))) :
    Differentiable ℂ f ∧
      (∀ z, deriv f z = a * ((generalizedAiryOrder n : ℂ) * z ^ (n + 1) *
          regularizedHGFun 0 {2 - (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) +
        b * (regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
          (generalizedAiryOrder n : ℂ) * z ^ (n + 2) *
            regularizedHGFun 0 {2 + (generalizedAiryOrder n : ℂ)}
              ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)))) ∧
      ∀ z, HasDerivAt (deriv f) (z ^ n * f z) z := by
  have h := hasDerivAt_generalizedAiry_combination (ofReal_generalizedAiryOrder_mul n) a b
  subst hf
  refine ⟨fun z => (h z).1.differentiableAt, fun z => (h z).1.deriv, fun z => ?_⟩
  rw [funext fun z => (h z).1.deriv]
  exact (h z).2

/-- $`A_n` as a combination of the two fundamental solutions. -/
private theorem generalizedAiryA_eq_combination (n : ℕ) :
    generalizedAiryA n = fun z : ℂ =>
      (generalizedAiryOrder n : ℂ) ^ (1 - (generalizedAiryOrder n : ℂ)) *
          regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
        -(generalizedAiryOrder n : ℂ) ^ (1 + (generalizedAiryOrder n : ℂ)) *
          (z * regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) := by
  funext z
  rw [generalizedAiryA_def]
  ring

/-- $`B_n` as a combination of the two fundamental solutions. -/
private theorem generalizedAiryB_eq_combination (n : ℕ) :
    generalizedAiryB n = fun z : ℂ =>
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) *
          (generalizedAiryOrder n : ℂ) ^ (-(generalizedAiryOrder n : ℂ)) *
          regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
        (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) *
          (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) *
          (z * regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
            ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) := by
  funext z
  rw [generalizedAiryB_def]
  ring

/-- $`A_n` is entire. -/
theorem differentiable_generalizedAiryA (n : ℕ) : Differentiable ℂ (generalizedAiryA n) :=
  (deriv_eq_and_hasDerivAt_deriv_of_eq_combination (generalizedAiryA_eq_combination n)).1

/-- $`B_n` is entire. -/
theorem differentiable_generalizedAiryB (n : ℕ) : Differentiable ℂ (generalizedAiryB n) :=
  (deriv_eq_and_hasDerivAt_deriv_of_eq_combination (generalizedAiryB_eq_combination n)).1

/-- The derivative $`A_n'` has derivative $`z^n A_n(z)` (DLMF 9.13.1). -/
theorem hasDerivAt_deriv_generalizedAiryA (n : ℕ) (z : ℂ) :
    HasDerivAt (deriv (generalizedAiryA n)) (z ^ n * generalizedAiryA n z) z :=
  (deriv_eq_and_hasDerivAt_deriv_of_eq_combination (generalizedAiryA_eq_combination n)).2.2 z

/-- The derivative $`B_n'` has derivative $`z^n B_n(z)` (DLMF 9.13.1). -/
theorem hasDerivAt_deriv_generalizedAiryB (n : ℕ) (z : ℂ) :
    HasDerivAt (deriv (generalizedAiryB n)) (z ^ n * generalizedAiryB n z) z :=
  (deriv_eq_and_hasDerivAt_deriv_of_eq_combination (generalizedAiryB_eq_combination n)).2.2 z

/-- *The generalized Airy equation* $`A_n'' = z^n A_n` (DLMF 9.13.1). -/
theorem generalizedAiryA_ode (n : ℕ) (z : ℂ) :
    deriv^[2] (generalizedAiryA n) z = z ^ n * generalizedAiryA n z := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_generalizedAiryA n z).deriv

/-- *The generalized Airy equation* $`B_n'' = z^n B_n` (DLMF 9.13.1). -/
theorem generalizedAiryB_ode (n : ℕ) (z : ℂ) :
    deriv^[2] (generalizedAiryB n) z = z ^ n * generalizedAiryB n z := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_generalizedAiryB n z).deriv

/-- *Rotation symmetry* of the generalized Airy equation: if $`w'' = z^n w` and
$`\varepsilon^{n+2} = 1`, then $`z \mapsto w(\varepsilon z)` solves the same equation. -/
theorem generalizedAiry_ode_comp_mul_left {n : ℕ} {w : ℂ → ℂ}
    (hode : ∀ z, deriv^[2] w z = z ^ n * w z) {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => w (ε * z)) z = z ^ n * w (ε * z) := by
  simp only [← iteratedDeriv_eq_iterate, iteratedDeriv_comp_mul_left, smul_eq_mul]
  rw [iteratedDeriv_eq_iterate, hode, mul_pow]
  linear_combination z ^ n * w (ε * z) * hε

/-- DLMF 9.13.5: $`A_n(0) = p^{1-p}/\Gamma(1 - p)`. -/
@[simp]
theorem generalizedAiryA_zero (n : ℕ) :
    generalizedAiryA n 0 = (generalizedAiryOrder n : ℂ) ^ (1 - (generalizedAiryOrder n : ℂ)) /
      Gamma (1 - (generalizedAiryOrder n : ℂ)) := by
  simp [generalizedAiryA_def, div_eq_mul_inv]

/-- DLMF 9.13.5: $`B_n(0) = p^{1/2 - p}/\Gamma(1 - p)`. -/
@[simp]
theorem generalizedAiryB_zero (n : ℕ) :
    generalizedAiryB n 0 = (generalizedAiryOrder n : ℂ) ^ (2⁻¹ - (generalizedAiryOrder n : ℂ)) /
      Gamma (1 - (generalizedAiryOrder n : ℂ)) := by
  rw [sub_eq_add_neg, cpow_add _ _ (generalizedAiryOrder_ne_zero n)]
  simp [generalizedAiryB_def, div_eq_mul_inv, mul_assoc]

/-- DLMF 9.13.5: $`A_n'(0) = -p^p/\Gamma(p)`. -/
@[simp]
theorem deriv_generalizedAiryA_zero (n : ℕ) :
    deriv (generalizedAiryA n) 0 =
      -((generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) /
        Gamma (generalizedAiryOrder n)) := by
  have hp := generalizedAiryOrder_ne_zero n
  have key : (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) /
      Gamma (generalizedAiryOrder n) = (generalizedAiryOrder n : ℂ) ^
        (1 + (generalizedAiryOrder n : ℂ)) * (Gamma (1 + (generalizedAiryOrder n : ℂ)))⁻¹ := by
    rw [add_comm (1 : ℂ), Gamma_add_one _ hp, cpow_add _ _ hp, cpow_one]
    field_simp
  rw [(deriv_eq_and_hasDerivAt_deriv_of_eq_combination
    (generalizedAiryA_eq_combination n)).2.1 0, key]
  simp

/-- DLMF 9.13.5: $`B_n'(0) = p^{p - 1/2}/\Gamma(p)`. -/
@[simp]
theorem deriv_generalizedAiryB_zero (n : ℕ) :
    deriv (generalizedAiryB n) 0 =
      (generalizedAiryOrder n : ℂ) ^ ((generalizedAiryOrder n : ℂ) - 2⁻¹) /
        Gamma (generalizedAiryOrder n) := by
  have hp := generalizedAiryOrder_ne_zero n
  have key : (generalizedAiryOrder n : ℂ) ^ ((generalizedAiryOrder n : ℂ) - 2⁻¹) /
      Gamma (generalizedAiryOrder n) = (generalizedAiryOrder n : ℂ) ^ (2⁻¹ : ℂ) *
        (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) *
          (Gamma (1 + (generalizedAiryOrder n : ℂ)))⁻¹ := by
    rw [show (generalizedAiryOrder n : ℂ) - 2⁻¹ = 2⁻¹ + generalizedAiryOrder n - 1 by ring,
      cpow_sub _ _ hp, cpow_add _ _ hp, cpow_one, add_comm (1 : ℂ), Gamma_add_one _ hp]
    field_simp
  rw [(deriv_eq_and_hasDerivAt_deriv_of_eq_combination
    (generalizedAiryB_eq_combination n)).2.1 0, key]
  simp

/-- DLMF 9.13.5: $`A_n(0) = p^{1/2} B_n(0)`. -/
theorem generalizedAiryA_zero_eq_cpow_mul_generalizedAiryB_zero (n : ℕ) :
    generalizedAiryA n 0 = (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n 0 := by
  rw [generalizedAiryA_zero, generalizedAiryB_zero, ← mul_div_assoc,
    ← cpow_add _ _ (generalizedAiryOrder_ne_zero n)]
  ring_nf

/-- DLMF 9.13.5: $`-A_n'(0) = p^{1/2} B_n'(0)`. -/
theorem neg_deriv_generalizedAiryA_zero_eq_cpow_mul_deriv_generalizedAiryB_zero (n : ℕ) :
    -deriv (generalizedAiryA n) 0 =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * deriv (generalizedAiryB n) 0 := by
  rw [deriv_generalizedAiryA_zero, deriv_generalizedAiryB_zero, neg_neg, ← mul_div_assoc,
    ← cpow_add _ _ (generalizedAiryOrder_ne_zero n)]
  ring_nf

/-- The Wronskian of $`A_n` and $`B_n` at the origin, from the values there and the reflection
formula $`\Gamma(p) \Gamma(1 - p) \sin(p\pi) = \pi`. -/
private theorem generalizedAiry_wronskian_zero (n : ℕ) :
    generalizedAiryA n 0 * deriv (generalizedAiryB n) 0 -
        generalizedAiryB n 0 * deriv (generalizedAiryA n) 0 =
      ((2 / π * √(generalizedAiryOrder n) * Real.sin (generalizedAiryOrder n * π) : ℝ) : ℂ) := by
  have hp0 := generalizedAiryOrder_pos n
  have hp := generalizedAiryOrder_ne_zero n
  rw [generalizedAiryA_zero, generalizedAiryB_zero, deriv_generalizedAiryA_zero,
    deriv_generalizedAiryB_zero]
  set p := generalizedAiryOrder n
  have hsin : 0 < Real.sin (p * π) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [generalizedAiryOrder_lt_one n, Real.pi_pos])
  have hs : sin (p * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.2 hsin.ne'
  have hrefl : Gamma (p : ℂ) * Gamma (1 - p) * sin (p * π) = π := by
    rw [Gamma_mul_Gamma_one_sub, mul_comm (π : ℂ), div_mul_cancel₀ _ hs]
  have e1 : (p : ℂ) ^ (1 - (p : ℂ)) * (p : ℂ) ^ ((p : ℂ) - 2⁻¹) = (p : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hp]
    ring_nf
  have e2 : (p : ℂ) ^ (p : ℂ) * (p : ℂ) ^ (2⁻¹ - (p : ℂ)) = (p : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hp]
    ring_nf
  have hΓ : Gamma (p : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hp0)
  have hΓ' : Gamma (1 - (p : ℂ)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_mul] at hrefl
    exact ofReal_ne_zero.2 Real.pi_ne_zero hrefl.symm
  push_cast
  rw [ofReal_sqrt_eq_cpow hp0.le]
  calc _ = ((p : ℂ) ^ (1 - (p : ℂ)) * (p : ℂ) ^ ((p : ℂ) - 2⁻¹) +
        (p : ℂ) ^ (p : ℂ) * (p : ℂ) ^ (2⁻¹ - (p : ℂ))) / (Gamma (p : ℂ) * Gamma (1 - p)) := by
        ring
    _ = _ := by
        rw [e1, e2]
        field_simp
        linear_combination (-2 * (p : ℂ) ^ (1 / 2 : ℂ)) * hrefl

/-- *The Wronskian* $`\mathcal{W}\{A_n, B_n\} = (2/\pi) p^{1/2} \sin(p\pi)` (DLMF 9.13.8). -/
theorem generalizedAiry_wronskian (n : ℕ) (z : ℂ) :
    generalizedAiryA n z * deriv (generalizedAiryB n) z -
        deriv (generalizedAiryA n) z * generalizedAiryB n z =
      ((2 / π * √(generalizedAiryOrder n) * Real.sin (generalizedAiryOrder n * π) : ℝ) : ℂ) := by
  have h := wronskian_eq_of_hasDerivAt (q := fun t => t ^ n) isOpen_univ isPreconnected_univ
    (fun t _ => (differentiable_generalizedAiryB n t).hasDerivAt)
    (fun t _ => hasDerivAt_deriv_generalizedAiryB n t)
    (fun t _ => (differentiable_generalizedAiryA n t).hasDerivAt)
    (fun t _ => hasDerivAt_deriv_generalizedAiryA n t) (Set.mem_univ z) (Set.mem_univ 0)
  linear_combination h + generalizedAiry_wronskian_zero n

/-- The powers of the order $`p = 1/3` of $`A_1` and $`B_1` are powers of $`3`: $`(1/3)^a = 3^{-a}`.
-/
private theorem ofReal_inv_three_cpow (a : ℂ) :
    ((3⁻¹ : ℝ) : ℂ) ^ a = (3 : ℂ) ^ (-a) := by
  have h3 : arg 3 ≠ π := by simpa using Real.pi_ne_zero.symm
  rw [ofReal_inv, ofReal_ofNat, inv_cpow _ _ h3, ← cpow_neg]

/-- The parameters and the argument of the series in $`A_1` and $`B_1` are those of
$`\operatorname{Ai}` and $`\operatorname{Bi}`.
-/
private theorem generalizedAiry_one_args (z : ℂ) :
    1 - ((3⁻¹ : ℝ) : ℂ) = 2 / 3 ∧ 1 + ((3⁻¹ : ℝ) : ℂ) = 4 / 3 ∧
      ((3⁻¹ : ℝ) : ℂ) ^ 2 * z ^ (1 + 2) = z ^ 3 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- At $`n = 1`, $`A_1 = \operatorname{Ai}`. -/
@[simp]
theorem generalizedAiryA_one : generalizedAiryA 1 = airyAi := by
  funext z
  obtain ⟨hb, hc, hx⟩ := generalizedAiry_one_args z
  rw [generalizedAiryA_def, airyAi_def, generalizedAiryOrder_one, hb, hc, hx,
    ofReal_inv_three_cpow, ofReal_inv_three_cpow, neg_div, neg_div]

/-- At $`n = 1`, $`B_1 = \operatorname{Bi}`. -/
@[simp]
theorem generalizedAiryB_one : generalizedAiryB 1 = airyBi := by
  funext z
  obtain ⟨hb, hc, hx⟩ := generalizedAiry_one_args z
  have hp : ((3⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num
  have e1 : ((3⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((3⁻¹ : ℝ) : ℂ) ^ (-((3⁻¹ : ℝ) : ℂ)) =
      (3 : ℂ) ^ (-1 / 6 : ℂ) := by
    rw [← cpow_add _ _ hp, ofReal_inv_three_cpow]
    congr 1
    push_cast
    ring
  have e2 : ((3⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((3⁻¹ : ℝ) : ℂ) ^ ((3⁻¹ : ℝ) : ℂ) =
      (3 : ℂ) ^ (-5 / 6 : ℂ) := by
    rw [← cpow_add _ _ hp, ofReal_inv_three_cpow]
    congr 1
    push_cast
    ring
  rw [generalizedAiryB_def, airyBi_def, generalizedAiryOrder_one, hb, hc, hx]
  linear_combination regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9) * e1 +
    z * regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9) * e2

end TauCeti
