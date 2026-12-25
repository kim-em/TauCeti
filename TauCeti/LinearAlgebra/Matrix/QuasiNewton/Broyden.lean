/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Broyden's class and exact line searches on a quadratic

Broyden's class of inverse quasi-Newton updates interpolates between DFP and BFGS: with a parameter
$`\varphi`,
$`\operatorname{broydenInvUpdate}(\varphi, H, s, y) = (1 - \varphi) \operatorname{dfpInvUpdate}(H, s, y) + \varphi \operatorname{bfgsInvUpdate}(H, s, y)`,
so that $`\varphi = 0` is DFP and $`\varphi = 1` is BFGS. If $`s^T y \ne 0` and $`y^T H y \ne 0`,
every member satisfies the inverse secant equation $`H_+ y = s`, and every member keeps $`H`
symmetric.

$`\operatorname{quadraticStep}(A, b, \varphi, (x, H))` is one step of the quasi-Newton method with
exact line searches on the quadratic $`q x = x^T A x / 2 - b^T x`: with $`g = A x - b`, $`d = H g`
and $`s = -((g^T d) / (d^T A d)) d`, it returns
$`(x + s, \operatorname{broydenInvUpdate}(\varphi, H, s, A(s)))`.
$`\operatorname{quadraticSeq}(A, b, \varphi, x_0, H_0)` iterates it from $`(x_0, H_0)` with the
parameter $`\varphi k` at step $`k`. The definitions are stated over any field $`\mathbb{k}`. For
symmetric positive definite $`A` over $`\mathbb{R}`, $`g` is the gradient of $`q` at $`x`, $`s` is
the step along $`d` that minimizes $`q` on that line, $`A s` is the change of the gradient, and
$`A^{-1} b` is the minimizer of $`q`. When $`H g = 0`, in particular at $`x = A^{-1} b`, the step
and the gradient change are $`0` and the pair does not move, since all reciprocals of zero are zero.

## Main definitions

* {forward}`Matrix.broydenInvUpdate`, applied to $`\varphi, H, s, y`: the inverse update of
  Broyden's class with parameter $`\varphi`.
* {forward}`Matrix.quadraticStep`, applied to $`A, b, \varphi`: one step of the method with exact
  line search on the quadratic $`x^T A x / 2 - b^T x`.
* {forward}`Matrix.quadraticSeq`, applied to $`A, b, \varphi, x_0, H_0`: the sequence of pairs
  $`(x_k, H_k)` from $`(x_0, H_0)`.

## Main results

* {forward}`Matrix.broydenInvUpdate_zero_left`, {forward}`Matrix.broydenInvUpdate_one_left`: the
  parameters $`0` and $`1` give the DFP and the BFGS inverse updates.
* {forward}`Matrix.broydenInvUpdate_mulVec`: the inverse secant equation $`H_+ y = s`, for
  $`s^T y \ne 0` and $`y^T H y \ne 0`.
* {forward}`Matrix.IsSymm.broydenInvUpdate`: the update of a symmetric matrix is symmetric.
* {forward}`Matrix.quadraticStep_def`: the step through $`g`, $`d` and $`s`.
* {forward}`Matrix.quadraticSeq_eq_of_mulVec_eq_zero`: if $`H_0 (A x_0 - b) = 0`, in particular if
  $`A x_0 = b`, the sequence is constant.

## References

* J. E. Dennis and J. J. Moré, _Quasi-Newton methods, motivation and theory_, SIAM Review 19
  (1977), 46-89: the exact step (8.4) and Broyden's class (8.6).
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-! ### Broyden's class -/

/-- The inverse update of Broyden's class with parameter {lean}`φ`:
{lean}`(1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y`. -/
def broydenInvUpdate (φ : 𝕜) (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  (1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y

/-- The defining formula of {name}`broydenInvUpdate`. -/
theorem broydenInvUpdate_def (φ : 𝕜) (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    broydenInvUpdate φ H s y = (1 - φ) • dfpInvUpdate H s y + φ • bfgsInvUpdate H s y := (rfl)

/-- The parameter $`0` gives the DFP inverse update. -/
@[simp]
theorem broydenInvUpdate_zero_left (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    broydenInvUpdate 0 H s y = dfpInvUpdate H s y := by
  simp [broydenInvUpdate_def]

/-- The parameter $`1` gives the BFGS inverse update. -/
@[simp]
theorem broydenInvUpdate_one_left (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    broydenInvUpdate 1 H s y = bfgsInvUpdate H s y := by
  simp [broydenInvUpdate_def]

/-- With the gradient change $`y = 0` every update of Broyden's class returns {lean}`H`. -/
@[simp]
theorem broydenInvUpdate_zero (φ : 𝕜) (H : Matrix ι ι 𝕜) (s : ι → 𝕜) :
    broydenInvUpdate φ H s 0 = H := by
  rw [broydenInvUpdate_def, dfpInvUpdate_zero, bfgsInvUpdate_zero]
  exact Convex.combo_self (sub_add_cancel 1 φ) H

/-- The inverse secant equation for Broyden's class: if $`s^T y \ne 0` and $`y^T H y \ne 0`, then
{lean}`broydenInvUpdate φ H s y` sends {lean}`y` to {lean}`s`. -/
@[simp]
theorem broydenInvUpdate_mulVec (φ : 𝕜) (H : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hyHy : y ⬝ᵥ (H *ᵥ y) ≠ 0) : broydenInvUpdate φ H s y *ᵥ y = s := by
  rw [broydenInvUpdate_def, add_mulVec, smul_mulVec, smul_mulVec]
  rw [dfpInvUpdate_mulVec H hsy hyHy, bfgsInvUpdate_mulVec H hsy]
  exact Convex.combo_self (sub_add_cancel 1 φ) s

/-- An update of Broyden's class of a symmetric matrix is symmetric. -/
theorem IsSymm.broydenInvUpdate {H : Matrix ι ι 𝕜} (hH : H.IsSymm) (φ : 𝕜) (s y : ι → 𝕜) :
    (H.broydenInvUpdate φ s y).IsSymm := by
  rw [broydenInvUpdate_def]
  exact ((hH.dfpInvUpdate s y).smul _).add ((hH.bfgsInvUpdate s y).smul _)

/-! ### Exact line searches on a quadratic -/

/-- One step on the quadratic $`x \mapsto x^T A x / 2 - b^T x` from the pair $`(x, H)`: with
$`g = A x - b`, $`d = H g` and $`s = -((g^T d) / (d^T A d)) d`, the new pair is
$`(x + s, \operatorname{broydenInvUpdate}(\varphi, H, s, A(s)))`. For symmetric positive definite
{lean}`A` over $`\mathbb{R}`, $`g` is the gradient at $`x` and $`s` is the exact line-search step
along $`d`. -/
def quadraticStep (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : 𝕜) (p : (ι → 𝕜) × Matrix ι ι 𝕜) :
    (ι → 𝕜) × Matrix ι ι 𝕜 :=
  let g := A *ᵥ p.1 - b
  let d := p.2 *ᵥ g
  let s := -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d
  (p.1 + s, broydenInvUpdate φ p.2 s (A *ᵥ s))

/-- The step through $`g = A x - b`, $`d = H g` and $`s = -((g^T d) / (d^T A d)) d`. -/
theorem quadraticStep_def (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : 𝕜) (p : (ι → 𝕜) × Matrix ι ι 𝕜)
    {g d s : ι → 𝕜} (hg : g = A *ᵥ p.1 - b) (hd : d = p.2 *ᵥ g)
    (hs : s = -((g ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • d) :
    quadraticStep A b φ p = (p.1 + s, broydenInvUpdate φ p.2 s (A *ᵥ s)) := by
  subst hg hd hs
  rfl

/-- If $`H (A x - b) = 0`, in particular if $`A x = b`, the step does not move the pair
$`p = (x, H)`. -/
theorem quadraticStep_eq_self_of_mulVec_eq_zero {A : Matrix ι ι 𝕜} {b : ι → 𝕜} (φ : 𝕜)
    {p : (ι → 𝕜) × Matrix ι ι 𝕜} (hp : p.2 *ᵥ (A *ᵥ p.1 - b) = 0) :
    quadraticStep A b φ p = p := by
  rw [quadraticStep_def A b φ p rfl hp.symm rfl]
  simp

/-- The sequence of pairs $`(x_k, H_k)` started at $`(x_0, H_0)`, with parameter $`\varphi k` at
step $`k`. -/
def quadraticSeq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : ℕ → 𝕜) (x₀ : ι → 𝕜) (H₀ : Matrix ι ι 𝕜) :
    ℕ → (ι → 𝕜) × Matrix ι ι 𝕜
  | 0 => (x₀, H₀)
  | k + 1 => quadraticStep A b (φ k) (quadraticSeq A b φ x₀ H₀ k)

/-- The sequence starts at $`(x_0, H_0)`. -/
@[simp]
theorem quadraticSeq_zero (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : ℕ → 𝕜) (x₀ : ι → 𝕜)
    (H₀ : Matrix ι ι 𝕜) : quadraticSeq A b φ x₀ H₀ 0 = (x₀, H₀) := (rfl)

/-- Step $`k + 1` of the sequence is {name}`quadraticStep` with the parameter {lean}`φ k`. -/
theorem quadraticSeq_succ (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (φ : ℕ → 𝕜) (x₀ : ι → 𝕜)
    (H₀ : Matrix ι ι 𝕜) (k : ℕ) :
    quadraticSeq A b φ x₀ H₀ (k + 1) = quadraticStep A b (φ k) (quadraticSeq A b φ x₀ H₀ k) :=
  (rfl)

/-- If $`H_0 (A x_0 - b) = 0`, in particular if $`A x_0 = b`, the sequence is constant. -/
theorem quadraticSeq_eq_of_mulVec_eq_zero {A : Matrix ι ι 𝕜} {b : ι → 𝕜} (φ : ℕ → 𝕜)
    {x₀ : ι → 𝕜} {H₀ : Matrix ι ι 𝕜} (h₀ : H₀ *ᵥ (A *ᵥ x₀ - b) = 0) (k : ℕ) :
    quadraticSeq A b φ x₀ H₀ k = (x₀, H₀) := by
  induction k with
  | zero => exact quadraticSeq_zero A b φ x₀ H₀
  | succ k ih => rw [quadraticSeq_succ, ih, quadraticStep_eq_self_of_mulVec_eq_zero _ h₀]

end Matrix
