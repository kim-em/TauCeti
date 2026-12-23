/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Wronskian
-- Proof-only: the quotient rule.
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.Polynomial.Taylor
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated derivatives of polynomial functions and Taylor polynomials of rational functions

The $`n`-th derivative of the function $`x \mapsto p(x)` is the function of the $`n`-th formal
derivative of $`p`. Where $`Q` does not vanish, the derivative of the rational function $`P / Q` is
$`W(Q, P) / Q^2`, for $`W(Q, P) = Q P' - Q' P` the Wronskian.

If $`Q a \ne 0`, the rational function $`P / Q` is smooth near $`a`. Its Taylor polynomial $`T` of
order $`m` at $`a` is characterized algebraically by $`T \cdot Q \equiv P` modulo $`(X - a)^m`. This
congruence is how analytic Taylor coefficients enter polynomial identities, for example the
partial-fraction expansion of a rational function with a pole of order $`m` at $`a`.

## Main results

* {forward}`Polynomial.iteratedDeriv`: the iterated derivative of a polynomial function.
* {forward}`Polynomial.iteratedDerivWithin`: the same within a set with unique derivatives.
* {forward}`TauCeti.derivWithin_eq_eval_derivative_of_eqOn`: a function agreeing with a polynomial
  on a set with unique derivatives has the polynomial derivative there, including at the endpoints
  of an interval.
* {forward}`Polynomial.hasDerivAt_eval_div_eval`: the quotient rule $`(P / Q)' = W(Q, P) / Q^2`.
* {forward}`Polynomial.natDegree_le_of_hasDerivAt_coeff`,
  {forward}`Polynomial.hasDerivAt_eval_of_hasDerivAt_coeff`: a family of polynomials of bounded
  degree whose coefficients are differentiable in a parameter has differentiable values, with the
  derivative of the coefficients as derivative.
* {forward}`Polynomial.differentiableOn_eval_div_eval`: a polynomial quotient $`p / q` is
  differentiable on any set where $`q` does not vanish.

* {forward}`Polynomial.iteratedDeriv_eval_zero`: its value at $`0` is $`n!` times the coefficient of
  degree $`n`.
* {forward}`Polynomial.iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq`: the Taylor
  coefficients at $`0` of a function agreeing near $`0` with a polynomial are its coefficients.
* {forward}`Polynomial.X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul`: $`(X - a)^m` divides
  $`P - T \cdot Q`, where $`T` is the order-$`m` Taylor polynomial of $`P / Q` at $`a`.
-/

public section

open Finset Nat
open scoped Topology

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The {lean}`n`-th derivative of a polynomial function is the function of the {lean}`n`-th formal
derivative. -/
@[simp]
protected theorem iteratedDeriv (p : 𝕜[X]) (n : ℕ) :
    iteratedDeriv n (fun x ↦ p.eval x) = fun x ↦ (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]
    exact congrArg _ (funext fun x ↦ p.deriv)

/-- On a set with unique derivatives, the {lean}`n`-th derivative within the set of a polynomial
function is the function of the {lean}`n`-th formal derivative. -/
protected theorem iteratedDerivWithin (p : 𝕜[X]) (n : ℕ) {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s)
    {x : 𝕜} (hx : x ∈ s) :
    iteratedDerivWithin n (fun x ↦ p.eval x) s x = (derivative^[n] p).eval x := by
  have hp : ContDiff 𝕜 n fun x ↦ p.eval x := by simpa using p.contDiff_aeval (𝕜 := 𝕜) n
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hp.contDiffAt hx, Polynomial.iteratedDeriv]

/-- The {lean}`n`-th derivative of a polynomial function at {lean}`x` is {lean}`n !` times the Hasse
derivative of order {lean}`n` at {lean}`x`. -/
theorem iteratedDeriv_eq_factorial_mul_eval_hasseDeriv (p : 𝕜[X]) (n : ℕ) (x : 𝕜) :
    iteratedDeriv n (fun x ↦ p.eval x) x = n ! * (hasseDeriv n p).eval x := by
  rw [Polynomial.iteratedDeriv, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

/-- *The quotient rule for a rational function*: where $`Q a \ne 0`, the function $`P / Q` has
derivative $`W(Q, P) / Q^2` at {lean}`a`, for $`W(Q, P) = Q P' - Q' P` the Wronskian. -/
theorem hasDerivAt_eval_div_eval {P Q : 𝕜[X]} {a : 𝕜} (hQ : Q.eval a ≠ 0) :
    HasDerivAt (fun x ↦ P.eval x / Q.eval x) ((wronskian Q P).eval a / Q.eval a ^ 2) a := by
  convert (P.hasDerivAt a).div (Q.hasDerivAt a) hQ using 1
  rw [wronskian]
  simp only [eval_sub, eval_mul]
  ring

/-- If the polynomials $`p(s)` have degree at most {lean}`n` for $`s` near {lean}`t`, and each
coefficient $`s \mapsto \operatorname{coeff}(p(s), i)` has derivative $`\operatorname{coeff}(p', i)`
at {lean}`t`, then {lean}`p'` has degree at most {lean}`n`. -/
theorem natDegree_le_of_hasDerivAt_coeff {p : 𝕜 → 𝕜[X]} {p' : 𝕜[X]} {t : 𝕜} {n : ℕ}
    (hn : ∀ᶠ s in 𝓝 t, (p s).natDegree ≤ n)
    (hp : ∀ i, HasDerivAt (fun s ↦ (p s).coeff i) (p'.coeff i) t) : p'.natDegree ≤ n :=
  -- The coefficients of `p'` above `n` are derivatives of functions vanishing near `t`.
  natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦
    (hp i).unique <| (hasDerivAt_const t (0 : 𝕜)).congr_of_eventuallyEq <|
      hn.mono fun _ hs ↦ coeff_eq_zero_of_natDegree_lt (hs.trans_lt hi)

/-- *Derivative in a parameter of a polynomial family.* If the polynomials $`p(s)` have degree at
most {lean}`n` for $`s` near {lean}`t`, and each coefficient
$`s \mapsto \operatorname{coeff}(p(s), i)` has derivative $`\operatorname{coeff}(p', i)` at
{lean}`t`, then for every {lean}`z` the value {lean}`fun s ↦ (p s).eval z` has derivative
{lean}`p'.eval z` at {lean}`t`. -/
theorem hasDerivAt_eval_of_hasDerivAt_coeff {p : 𝕜 → 𝕜[X]} {p' : 𝕜[X]} {t : 𝕜} {n : ℕ}
    (hn : ∀ᶠ s in 𝓝 t, (p s).natDegree ≤ n)
    (hp : ∀ i, HasDerivAt (fun s ↦ (p s).coeff i) (p'.coeff i) t) (z : 𝕜) :
    HasDerivAt (fun s ↦ (p s).eval z) (p'.eval z) t := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_hasDerivAt_coeff hn hp))]
  exact (HasDerivAt.fun_sum fun i _ ↦ (hp i).mul_const (z ^ i)).congr_of_eventuallyEq <|
    hn.mono fun s hs ↦ eval_eq_sum_range' (Nat.lt_succ_of_le hs) z

/-- A rational function $`p / q` of polynomials is differentiable on any set where {lean}`q` does
not vanish. -/
theorem differentiableOn_eval_div_eval {p q : 𝕜[X]} {s : Set 𝕜}
    (hq : ∀ z ∈ s, q.eval z ≠ 0) :
    DifferentiableOn 𝕜 (fun z ↦ p.eval z / q.eval z) s :=
  p.differentiable.differentiableOn.div q.differentiable.differentiableOn hq

/-- The {lean}`n`-th derivative of a polynomial function at $`0` is {lean}`n !` times the
coefficient of degree {lean}`n`. -/
theorem iteratedDeriv_eval_zero (p : 𝕜[X]) (n : ℕ) :
    iteratedDeriv n (fun x ↦ p.eval x) 0 = n ! * p.coeff n := by
  rw [iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

variable [CharZero 𝕜]

/-- If {lean}`f` agrees near $`0` with the polynomial function of {lean}`p`, then the {lean}`n`-th
Taylor coefficient $`f^{(n)}(0) / n!` of {lean}`f` at $`0` is the coefficient of degree {lean}`n` of
{lean}`p`. -/
theorem iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq {f : 𝕜 → 𝕜} {p : 𝕜[X]}
    (h : f =ᶠ[nhds 0] fun x ↦ p.eval x) (n : ℕ) :
    iteratedDeriv n f 0 / n ! = p.coeff n := by
  rw [h.iteratedDeriv_eq, iteratedDeriv_eval_zero,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Let {lean}`Q` not vanish at {lean}`a`, and let $`T` be the Taylor polynomial of order {lean}`m`
of the rational function $`P / Q` at {lean}`a`. Then $`T \cdot Q` agrees with {lean}`P` to order
{lean}`m` at {lean}`a`. -/
theorem X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul {P Q : 𝕜[X]} {a : 𝕜} (hQ : Q.eval a ≠ 0)
    (m : ℕ) :
    (X - C a) ^ m ∣ P - (∑ j ∈ range m,
      C (iteratedDeriv j (fun x ↦ P.eval x / Q.eval x) a / j !) * (X - C a) ^ j) * Q := by
  set g : 𝕜 → 𝕜 := fun x ↦ P.eval x / Q.eval x
  have hT (i : ℕ) (hi : i < m) :
      (hasseDeriv i (∑ j ∈ range m, C (iteratedDeriv j g a / j !) * (X - C a) ^ j)).eval a =
        iteratedDeriv i g a / i ! := by
    simp [← smul_eq_C_mul, eval_finsetSum, hi]
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro k hk
  rw [taylor_coeff, map_sub, hasseDeriv_mul, eval_sub, eval_finsetSum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sub_eq_zero]
  -- Leibniz's rule for `g * Q = P` near `a`, divided by `k !`.
  have hgQ : (g * fun x ↦ Q.eval x) =ᶠ[nhds a] fun x ↦ P.eval x := by
    filter_upwards [Q.differentiable.continuous.continuousAt.eventually_ne hQ] with x hx
    simp [g, div_mul_cancel₀ _ hx]
  have hP : ContDiff 𝕜 k fun x ↦ P.eval x := by simpa using P.contDiff_aeval (𝕜 := 𝕜) k
  have hQ' : ContDiff 𝕜 k fun x ↦ Q.eval x := by simpa using Q.contDiff_aeval (𝕜 := 𝕜) k
  have hg : ContDiffAt 𝕜 k g a := hP.contDiffAt.div hQ'.contDiffAt hQ
  have hL := hgQ.iteratedDeriv_eq k
  rw [← iteratedDerivWithin_univ, iteratedDerivWithin_mul (Set.mem_univ a) uniqueDiffOn_univ
    hg.contDiffWithinAt hQ'.contDiffAt.contDiffWithinAt,
    iteratedDeriv_eq_factorial_mul_eval_hasseDeriv] at hL
  simp only [iteratedDerivWithin_univ, iteratedDeriv_eq_factorial_mul_eval_hasseDeriv] at hL
  rw [← mul_right_inj' (Nat.cast_ne_zero.2 k.factorial_ne_zero : (k ! : 𝕜) ≠ 0), ← hL,
    mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [eval_mul, hT i (by omega), ← Nat.choose_mul_factorial_mul_factorial hik]
  have : (i ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  push_cast
  field_simp

end Polynomial

namespace TauCeti

open Polynomial Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- If {lean}`g` is differentiable within {lean}`t` at {lean}`y` and agrees with a polynomial
{lean}`P` on a set $`u \subseteq t` containing {lean}`y` at which {lean}`u` has unique derivatives,
then its derivative within {lean}`t` at {lean}`y` is $`P'(y)`. -/
theorem derivWithin_eq_eval_derivative_of_eqOn {u t : Set 𝕜} {y : 𝕜} {g : 𝕜 → 𝕜} {P : 𝕜[X]}
    (hsub : u ⊆ t) (hu : UniqueDiffWithinAt 𝕜 u y) (hy : y ∈ u)
    (hg : DifferentiableWithinAt 𝕜 g t y) (hgP : EqOn g (fun z => P.eval z) u) :
    derivWithin g t y = P.derivative.eval y := by
  rw [← derivWithin_subset hsub hu hg, derivWithin_congr hgP (hgP hy),
    P.differentiableAt.derivWithin hu, Polynomial.deriv]

end TauCeti
