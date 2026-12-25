/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.L1Norm

import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Values of Thue's auxiliary polynomials near $`\alpha`

Let $`P` and $`Q` be polynomials of degree at most $`\delta r` with coefficient lengths at most
$`C_1^r`, where $`r > 0`, and suppose that $`D^k P - \alpha D^k Q = V (X - \alpha)^m` for a Hasse
derivative $`D^k` and some $`m`. Then on the closed unit ball around $`\alpha` both $`V` and
$`D^k Q` are bounded by $`C_2^r`, where $`C_2 = 2^{\delta} (1 + \|\alpha\|)^{1 + \delta} C_1`.

For Thue's auxiliary polynomials
({name (scope := "TauCeti.NumberTheory.DiophantineApproximation.Thue.Auxiliary")}`TauCeti.exists_thue_auxiliary_polynomials`),
mapped from $`\mathbb{Z}[X]` to $`\mathbb{C}[X]` (which preserves coefficient length by
{name}`Polynomial.l1Norm_map`), one takes $`\delta = (1 / 2 + \varepsilon) d`, where $`d` is the
degree of $`\alpha`, and $`m = r - k`. In Thue's gap principle the bound is applied at a good
rational approximation $`\xi_1` of $`\alpha`: there
$`D^k P (\xi_1) - \xi_2 D^k Q (\xi_1) = V (\xi_1) (\xi_1 - \alpha)^{r - k} + (\alpha - \xi_2) D^k Q (\xi_1)`.
The factors $`V (\xi_1)` and $`D^k Q (\xi_1)` are at most $`C_2^r`, while $`\xi_1 - \alpha` and
$`\alpha - \xi_2` are small.

If $`(X - \alpha)^r` divides $`P - \alpha Q`, the two bounds combine to
$`\|D^k P (z) - w D^k Q (z)\| \le C_2^r (\|z - \alpha\|^{r - k} + \|w - \alpha\|)` for
$`\|z - \alpha\| \le 1` and every $`w`.

The derivative bound holds over any seminormed ring, and the quotient bound over any seminormed
commutative ring, as in the motivating example $`\mathbb{C}`.

## Main results

* {forward}`TauCeti.norm_eval_hasseDeriv_le_pow_of_norm_sub_le_one`: the bound for $`D^k Q`.
* {forward}`TauCeti.norm_eval_le_pow_of_hasseDeriv_sub_eq_mul`: the bound for $`V`.
* {forward}`TauCeti.norm_eval_hasseDeriv_sub_mul_le`: the bound for $`D^k P (z) - w D^k Q (z)`.

## References

* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), ch. 6, Lemma 6.13.
-/

public section

open Polynomial

namespace TauCeti

section SeminormedRing

variable {R : Type*} [SeminormedRing R]

/-- *Values of Hasse derivatives near {lean}`α`* (Evertse, Lemma 6.13). Let {lean}`Q` have degree at
most $`\delta r` and coefficient length at most $`C_1^r`. Then every Hasse derivative $`D^k Q` is
bounded by $`C_2^r` on the closed unit ball around {lean}`α`, where
$`C_2 = 2^{\delta} (1 + \|\alpha\|)^{1 + \delta} C_1`. -/
theorem norm_eval_hasseDeriv_le_pow_of_norm_sub_le_one {Q : R[X]} {α z : R} {k r : ℕ}
    {δ C₁ : ℝ} (hQ : (Q.natDegree : ℝ) ≤ δ * r) (hQC : Q.l1Norm ≤ C₁ ^ r)
    (hz : ‖z - α‖ ≤ 1) :
    ‖(hasseDeriv k Q).eval z‖ ≤ (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r := by
  have hα : 1 ≤ 1 + ‖α‖ := le_add_of_nonneg_right (norm_nonneg α)
  have hC₁ : 0 ≤ C₁ ^ r := Q.l1Norm_nonneg.trans hQC
  -- On the ball, `max 1 ‖z‖ ≤ 1 + ‖α‖`.
  have hzα : max 1 ‖z‖ ≤ 1 + ‖α‖ :=
    max_le hα <| (norm_le_norm_add_norm_sub' z α).trans (by rw [add_comm]; gcongr)
  calc
    ‖(hasseDeriv k Q).eval z‖ ≤
        (hasseDeriv k Q).l1Norm * max 1 ‖z‖ ^ (hasseDeriv k Q).natDegree :=
      norm_eval_le_l1Norm_mul _ _
    _ ≤ (2 ^ δ) ^ r * C₁ ^ r * (1 + ‖α‖) ^ Q.natDegree :=
      mul_le_mul (l1Norm_hasseDeriv_le_pow hQ hQC)
        ((pow_le_pow_left₀ (by positivity) hzα _).trans
          (pow_le_pow_right₀ hα ((natDegree_hasseDeriv_le Q k).trans tsub_le_self)))
        (by positivity) (by positivity)
    _ ≤ (2 ^ δ) ^ r * C₁ ^ r * ((1 + ‖α‖) ^ (1 + δ)) ^ r := by
      gcongr
      exact (Real.pow_le_rpow_pow_of_le_mul hα hQ).trans <| by
        gcongr
        linarith
    _ = (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r := by ring

end SeminormedRing

section SeminormedCommRing

variable {R : Type*} [SeminormedCommRing R]

/-- *Values of Thue's quotient polynomial near {lean}`α`* (Evertse, Lemma 6.13). Let $`r > 0`, let
{lean}`P` and {lean}`Q` have degree at most $`\delta r` and coefficient length at most $`C_1^r`, and
suppose that $`D^k P - \alpha D^k Q = V (X - \alpha)^m`. Then {lean}`V` is bounded by $`C_2^r` on
the closed unit ball around {lean}`α`, where $`C_2 = 2^{\delta} (1 + \|\alpha\|)^{1 + \delta} C_1`.
-/
theorem norm_eval_le_pow_of_hasseDeriv_sub_eq_mul {P Q V : R[X]} {α z : R} {k m r : ℕ}
    {δ C₁ : ℝ} (hr : 0 < r) (hP : (P.natDegree : ℝ) ≤ δ * r) (hQ : (Q.natDegree : ℝ) ≤ δ * r)
    (hPC : P.l1Norm ≤ C₁ ^ r) (hQC : Q.l1Norm ≤ C₁ ^ r)
    (hV : hasseDeriv k P - C α * hasseDeriv k Q = V * (X - C α) ^ m) (hz : ‖z - α‖ ≤ 1) :
    ‖V.eval z‖ ≤ (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r := by
  set W := hasseDeriv k P - C α * hasseDeriv k Q
  have hα : 1 ≤ 1 + ‖α‖ := le_add_of_nonneg_right (norm_nonneg α)
  have hC₁ : 0 ≤ C₁ ^ r := P.l1Norm_nonneg.trans hPC
  have hW : W.l1Norm ≤ (2 ^ δ) ^ r * C₁ ^ r * (1 + ‖α‖) :=
    calc
      W.l1Norm ≤ (hasseDeriv k P).l1Norm + ‖α‖ * (hasseDeriv k Q).l1Norm := by
        refine (l1Norm_sub_le _ _).trans ?_
        grw [l1Norm_mul_le, l1Norm_C]
      _ ≤ (2 ^ δ) ^ r * C₁ ^ r + ‖α‖ * ((2 ^ δ) ^ r * C₁ ^ r) := by
        grw [l1Norm_hasseDeriv_le_pow hP hPC, l1Norm_hasseDeriv_le_pow hQ hQC]
      _ = (2 ^ δ) ^ r * C₁ ^ r * (1 + ‖α‖) := by ring
  have hWdeg : (W.natDegree : ℝ) ≤ δ * r := by
    refine le_trans ?_ (max_le hP hQ)
    have := (natDegree_sub_le _ _).trans <| max_le_max
      ((natDegree_hasseDeriv_le P k).trans tsub_le_self)
      ((natDegree_C_mul_le α _).trans ((natDegree_hasseDeriv_le Q k).trans tsub_le_self))
    exact_mod_cast this
  calc
    ‖V.eval z‖ ≤ W.l1Norm * (1 + ‖α‖) ^ W.natDegree :=
      norm_eval_le_l1Norm_mul_of_mul_X_sub_C_pow_eq hV.symm hz
    _ ≤ (2 ^ δ) ^ r * C₁ ^ r * (1 + ‖α‖) * ((1 + ‖α‖) ^ δ) ^ r := by
      gcongr
      exact Real.pow_le_rpow_pow_of_le_mul hα hWdeg
    _ ≤ (2 ^ δ) ^ r * C₁ ^ r * (1 + ‖α‖) ^ r * ((1 + ‖α‖) ^ δ) ^ r := by
      gcongr
      exact le_self_pow₀ hα hr.ne'
    _ = (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_pow, mul_pow, mul_pow]
      ring

/-- *Values of Thue's auxiliary polynomials at two points near {lean}`α`* (Evertse, proof of Theorem
6.14). Let $`r > 0`, let {lean}`P` and {lean}`Q` have degree at most $`\delta r` and coefficient
length at most $`C_1^r`, and suppose that $`(X - \alpha)^r` divides $`P - \alpha Q`. If
$`\|z - \alpha\| \le 1`, then for every {lean}`k` and {lean}`w`,
$`\|D^k P (z) - w D^k Q (z)\| \le C_2^r (\|z - \alpha\|^{r - k} + \|w - \alpha\|)`, where
$`C_2 = 2^{\delta} (1 + \|\alpha\|)^{1 + \delta} C_1`. -/
theorem norm_eval_hasseDeriv_sub_mul_le {P Q : R[X]} {α z : R} (w : R) (k : ℕ) {r : ℕ}
    {δ C₁ : ℝ} (hr : 0 < r) (hP : (P.natDegree : ℝ) ≤ δ * r) (hQ : (Q.natDegree : ℝ) ≤ δ * r)
    (hPC : P.l1Norm ≤ C₁ ^ r) (hQC : Q.l1Norm ≤ C₁ ^ r) (hdvd : (X - C α) ^ r ∣ P - C α * Q)
    (hz : ‖z - α‖ ≤ 1) :
    ‖(hasseDeriv k P).eval z - w * (hasseDeriv k Q).eval z‖ ≤
      (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r * (‖z - α‖ ^ (r - k) + ‖w - α‖) := by
  obtain ⟨V, hV⟩ := pow_sub_dvd_hasseDeriv_of_pow_dvd k hdvd
  rw [map_sub, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, mul_comm _ V] at hV
  have hVz := norm_eval_le_pow_of_hasseDeriv_sub_eq_mul hr hP hQ hPC hQC hV hz
  have hQz := norm_eval_hasseDeriv_le_pow_of_norm_sub_le_one (k := k) hQ hQC hz
  -- Evaluating `Dᵏ P - α Dᵏ Q = V (X - α) ^ (r - k)` at `z` splits the value in two terms.
  have hsplit : (hasseDeriv k P).eval z - w * (hasseDeriv k Q).eval z =
      V.eval z * (z - α) ^ (r - k) + (α - w) * (hasseDeriv k Q).eval z := by
    have := congrArg (eval z) hV
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
    linear_combination this
  rw [hsplit, norm_sub_rev w α]
  calc
    _ ≤ ‖V.eval z‖ * ‖z - α‖ ^ (r - k) + ‖α - w‖ * ‖(hasseDeriv k Q).eval z‖ := by
      have hpow : ‖V.eval z * (z - α) ^ (r - k)‖ ≤ ‖V.eval z‖ * ‖z - α‖ ^ (r - k) := by
        rcases eq_or_ne (r - k) 0 with h0 | h0
        · simp [h0]
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le' _ (Nat.pos_of_ne_zero h0))
      grw [norm_add_le, hpow, norm_mul_le]
    _ ≤ (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r * ‖z - α‖ ^ (r - k) +
          ‖α - w‖ * (2 ^ δ * (1 + ‖α‖) ^ (1 + δ) * C₁) ^ r := by
      grw [hVz, hQz]
    _ = _ := by ring

end SeminormedCommRing

end TauCeti
