/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option doc.verso true

/-!
# Checks for the stiff error bound of the implicit Euler method

These examples test {name}`TauCeti.implicitEuler_error_le_of_dissipative` on the Prothero–Robinson
equation $`y' = \kappa (y - t^2) + 2 t` on $`\mathbb{R}`, whose solution through $`y(0) = 0` is
$`y = t^2` for every $`\kappa`. The derivative of the solution is $`2`-Lipschitz, and the field is
dissipative for $`\kappa \le 0`.

* For every $`\kappa \le 0` and every mesh from $`0` with steps at most $`\operatorname{hmax}`, the
  implicit Euler iterates from $`Y(0) = 0` have error at most $`\operatorname{hmax}(t_n)` at the
  node $`t_n`. The bound does not depend on $`\kappa`, while the Lipschitz constant $`|\kappa|` of
  the field in the state is arbitrarily large.
* For $`\kappa = 0` and the uniform mesh with step $`\eta \ge 0`, the iterates are
  $`Y n = \eta^2 n (n + 1)` and the error at $`t_n = n \eta` is exactly $`\eta t_n`: the bound is
  attained.
-/

public section

namespace TauCeti.Examples.ImplicitEuler

open TauCeti Set
open scoped InnerProductSpace

/-- The Prothero–Robinson field $`f r u = \kappa (u - r^2) + 2 r` on $`\mathbb{R}`. -/
def protheroRobinson (κ : ℝ) (r u : ℝ) : ℝ := κ * (u - r ^ 2) + 2 * r

/-- The curve $`t \mapsto t^2` solves the Prothero–Robinson equation on every interval. -/
theorem isIntegralCurveOn_sq (κ : ℝ) (s : Set ℝ) :
    IsIntegralCurveOn (fun r ↦ r ^ 2) (protheroRobinson κ) s := fun r _ ↦ by
  simpa [protheroRobinson] using (hasDerivAt_pow 2 r).hasDerivWithinAt

/-- Along $`t \mapsto t^2` the Prothero–Robinson field is $`r \mapsto 2 r`, which is $`2`-Lipschitz.
-/
theorem lipschitzOnWith_protheroRobinson_sq (κ : ℝ) (s : Set ℝ) :
    LipschitzOnWith 2 (fun r ↦ protheroRobinson κ r (r ^ 2)) s := by
  refine (LipschitzWith.of_dist_le_mul fun x z ↦ ?_).lipschitzOnWith
  simp [protheroRobinson, Real.dist_eq]

/-- For $`\kappa \le 0` the Prothero–Robinson field is dissipative:
$`\langle f(r, u) - f(r, v), u - v \rangle = \kappa (u - v)^2 \le 0`. -/
theorem inner_protheroRobinson_sub_nonpos {κ : ℝ} (hκ : κ ≤ 0) (r u v : ℝ) :
    ⟪protheroRobinson κ r u - protheroRobinson κ r v, u - v⟫_ℝ ≤ 0 := by
  have h : protheroRobinson κ r u - protheroRobinson κ r v = κ * (u - v) := by
    simp only [protheroRobinson]
    ring
  rw [h, Real.inner_apply]
  nlinarith [mul_self_nonneg (u - v)]

/-- *The error is uniform in the stiffness.* For $`\kappa \le 0`, steps in {lean}`[0, hmax]` and
implicit Euler iterates from {lean}`Y 0 = 0` for the Prothero–Robinson equation, the error at the
node $`t_n` is at most $`\operatorname{hmax}(t_n)`, independently of {lean}`κ`. -/
theorem abs_meshNode_sq_sub_le {κ : ℝ} (hκ : κ ≤ 0) {hmax : ℝ} {h : ℕ → ℝ} {Y : ℕ → ℝ}
    {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hY₀ : Y 0 = 0)
    (hY : ∀ k < N,
      Y (k + 1) = Y k + h k • protheroRobinson κ (meshNode 0 h (k + 1)) (Y (k + 1)))
    (hn : n ≤ N) :
    |meshNode 0 h n ^ 2 - Y n| ≤ hmax * meshNode 0 h n := by
  have herr := implicitEuler_error_le_of_dissipative (M := 2) (isIntegralCurveOn_sq κ _)
    (lipschitzOnWith_protheroRobinson_sq κ _)
    (fun r _ u v ↦ inner_protheroRobinson_sub_nonpos hκ r u v) hh le_rfl hY hn
  rw [hY₀, NNReal.coe_ofNat] at herr
  simp only [Real.norm_eq_abs, sub_zero, zero_pow two_ne_zero, abs_zero, zero_add] at herr
  linarith

/-- *The bound is attained.* For $`\kappa = 0` and the uniform mesh with step {lean}`η`, the
sequence $`Y n = \eta^2 n (n + 1)` satisfies the implicit Euler equations, and its error at
$`t_n = n \eta` is $`\eta t_n`, the bound of {name}`abs_meshNode_sq_sub_le` with
$`\operatorname{hmax} = \eta`. -/
theorem protheroRobinson_zero_error_eq {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    (η ^ 2 * (n + 1) * (n + 2) =
        η ^ 2 * n * (n + 1) +
          η • protheroRobinson 0 (meshNode 0 (fun _ ↦ η) (n + 1)) (η ^ 2 * (n + 1) * (n + 2))) ∧
      |meshNode 0 (fun _ ↦ η) n ^ 2 - η ^ 2 * n * (n + 1)| = η * meshNode 0 (fun _ ↦ η) n := by
  simp only [meshNode_const, zero_add, protheroRobinson, zero_mul, smul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  refine ⟨by ring, ?_⟩
  rw [show (n * η) ^ 2 - η ^ 2 * n * (n + 1) = -(η * (n * η)) by ring, abs_neg,
    abs_of_nonneg (by positivity)]

end TauCeti.Examples.ImplicitEuler
