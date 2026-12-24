/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThueSiegel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples and sharpness of Thue–Siegel's lemma

Concrete instances and boundary counterexamples for {module}`TauCeti.NumberTheory.ThueSiegel`:

* For the single rational linear form $`\xi_0 + \xi_1` in two variables with $`U = 2`, $`X = 1`, and
  $`\mathcal{l} = 3` ($`3^1 < (1 + 1)^2`),
  {name (full := TauCeti.ThueSiegel.exists_ne_zero_int_vec_abs_le_of_pow_lt)}`exists_ne_zero_int_vec_abs_le_of_pow_lt`
  produces a nonzero $`\xi` of type {lean}`Fin 2 → ℤ` with $`|\xi_0|, |\xi_1| \le 1` and
  $`|\xi_0 + \xi_1| \le 2 / 3`, forcing $`\xi_0 + \xi_1 = 0`.
* In
  {name (full := TauCeti.ThueSiegel.exists_ne_zero_int_vec_abs_le_of_pow_lt)}`exists_ne_zero_int_vec_abs_le_of_pow_lt`,
  the strict counting inequality $`\ell^{|\kappa|} < (X + 1)^{|\iota|}` cannot be weakened to
  $`\le`: for one variable and one form $`u = 1` with $`U = 1`, $`X = 1`, and $`\mathcal{l} = 2`,
  equality $`2^1 = (1 + 1)^1` holds while every nonzero $`\xi` with $`|\xi_0| \le 1` has
  $`|\xi_0| = 1 > 1 / 2`.
* In
  {name (full := TauCeti.ThueSiegel.exists_ne_zero_int_vec_norm_le_of_pow_le)}`exists_ne_zero_int_vec_norm_le_of_pow_le`,
  the non-strict counting inequality
  $`(\sqrt{2} \cdot X \cdot \exp(U + V) + 1)^{2|\kappa|} \le (X + 1)^{|\iota|}` is genuine even at
  the integer boundary $`\sqrt{2} \cdot X \cdot \exp (U + V) = 3` ($`X = 3`, $`|\kappa| = 1`,
  $`|\iota| = 2`, where $`4^2 = 4^2`), whereas $`0 < X` and {forward_lean}`[Nonempty ι]` are needed
  when $`\kappa` is empty.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Lemmas 4.11 and 4.12 (pp. 132–134).
-/

public section

namespace TauCeti.ThueSiegelExample

open TauCeti.ThueSiegel

/-- Applying {name}`exists_ne_zero_int_vec_abs_le_of_pow_lt` over $`\mathbb{Q}` to the single linear
form $`\xi 0 + \xi 1` in two variables with $`U = 2`, $`X = 1`, and $`\mathcal{l} = 3` ($`3 < 4`)
yields a nonzero integer vector $`\xi` in $`[-1, 1]^2` with $`|\xi 0 + \xi 1| \le 2 / 3`, and hence
$`\xi 0 + \xi 1 = 0`. -/
theorem exists_ne_zero_int_vec_sum_eq_zero :
    ∃ ξ : Fin 2 → ℤ, ξ ≠ 0 ∧ (∀ i, |ξ i| ≤ 1) ∧ ξ 0 + ξ 1 = 0 := by
  obtain ⟨ξ, hξ0, hξX, hξu⟩ := exists_ne_zero_int_vec_abs_le_of_pow_lt
    (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℚ)) (U := 2) (X := 1) (ℓ := 3)
    (fun _ ↦ by norm_num [Fin.sum_univ_two]) (by decide) (by decide)
  refine ⟨ξ, hξ0, hξX, ?_⟩
  have hle : |((ξ 0 + ξ 1 : ℤ) : ℚ)| ≤ 2 / 3 := by
    simpa [Fin.sum_univ_two] using hξu 0
  have hlt : |ξ 0 + ξ 1| < 1 := by
    exact_mod_cast hle.trans_lt (by norm_num : (2 / 3 : ℚ) < 1)
  exact Int.abs_lt_one_iff.1 hlt

/-- The strict inequality $`\ell^{|\kappa|} < (X + 1)^{|\iota|}` in
{name}`exists_ne_zero_int_vec_abs_le_of_pow_lt` is sharp: at $`|\iota| = |\kappa| = 1`, $`u = 1`,
$`U = 1`, $`X = 1`, and $`\mathcal{l} = 2`, equality $`\ell^{|\kappa|} = (X + 1)^{|\iota|}` holds,
yet no nonzero $`\xi` of type {lean}`Fin 1 → ℤ` with $`|\xi 0| \le 1` satisfies
$`\left|\sum_i u(i, 0) \cdot \xi(i)\right| \le U \cdot X / \ell`. -/
theorem not_exists_ne_zero_int_vec_abs_le_of_pow_eq :
    (2 : ℕ) ^ Fintype.card (Fin 1) = (1 + 1) ^ Fintype.card (Fin 1) ∧
      ¬ ∃ ξ : Fin 1 → ℤ, ξ ≠ 0 ∧ (∀ i, |ξ i| ≤ 1) ∧
        ∀ _ : Fin 1, |∑ i : Fin 1, (1 : ℝ) * ξ i| ≤ (1 : ℝ) * (1 : ℕ) / (2 : ℕ) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ξ, hξ0, -, hξu⟩
  have h0 : ξ 0 ≠ 0 := fun h ↦ hξ0 (funext fun i ↦ Subsingleton.elim i 0 ▸ h)
  have h1 : (1 : ℝ) ≤ |(ξ 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have h2 : |(ξ 0 : ℝ)| ≤ 1 / 2 := by simpa using hξu 0
  linarith

/-- In {name}`exists_ne_zero_int_vec_norm_le_of_pow_le`, the hypothesis $`0 < X` cannot be dropped:
when {forward_lean}`κ = Empty` and $`X = 0`, the counting inequality holds ($`1 \le 1`), yet every
$`\xi` with $`|\xi i| \le 0` is zero. -/
theorem not_exists_ne_zero_int_vec_of_X_eq_zero (U V : ℝ) :
    (Real.sqrt 2 * (0 : ℕ) * Real.exp (U + V) + 1) ^ (2 * Fintype.card Empty) ≤
        (((0 : ℕ) : ℝ) + 1) ^ Fintype.card (Fin 1) ∧
      ¬ ∃ ξ : Fin 1 → ℤ, ξ ≠ 0 ∧ ∀ i, |ξ i| ≤ (0 : ℤ) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨ξ, hξ0, hξX⟩
  exact hξ0 (funext fun i ↦ abs_nonpos_iff.1 (hξX i))

/-- In {name}`exists_ne_zero_int_vec_norm_le_of_pow_le`, {forward_lean}`[Nonempty ι]` cannot be
dropped: when {forward_lean}`ι = Empty` and {forward_lean}`κ = Empty`, the counting inequality holds
($`1 \le 1`) for every {lean}`X`, yet the only vector {lean}`Empty → ℤ` is zero. -/
theorem not_exists_ne_zero_int_vec_of_isEmpty (U V : ℝ) (X : ℕ) :
    (Real.sqrt 2 * X * Real.exp (U + V) + 1) ^ (2 * Fintype.card Empty) ≤
        ((X : ℝ) + 1) ^ Fintype.card Empty ∧
      ¬ ∃ ξ : Empty → ℤ, ξ ≠ 0 := by
  refine ⟨by simp, ?_⟩
  rintro ⟨ξ, hξ0⟩
  exact hξ0 (Subsingleton.elim ξ 0)

/-- Boundary equality instance of {name}`exists_ne_zero_int_vec_norm_le_of_pow_le`: for two
variables, one complex form with {lean}`∑ i, ‖u i 0‖ ≤ 1`, $`X = 3`, $`U = 0`, and
$`V = -\log \sqrt{2}` so that $`\sqrt{2} \cdot X \cdot \exp (U + V) = 3` is an integer and
$`(\sqrt{2} \cdot X \cdot \exp (U + V) + 1)^2 = (X + 1)^2 = 16` holds with equality, a nonzero
$`\xi` of type {lean}`Fin 2 → ℤ` with $`|\xi i| \le 3` and
$`\|u(0, 0) \cdot \xi(0) + u(1, 0) \cdot \xi(1)\| \le \sqrt{2}` still exists. -/
theorem exists_ne_zero_int_vec_norm_le_at_integer_boundary (u : Fin 2 → Fin 1 → ℂ)
    (hu : ‖u 0 0‖ + ‖u 1 0‖ ≤ 1) :
    ∃ ξ : Fin 2 → ℤ, ξ ≠ 0 ∧ (∀ i, |ξ i| ≤ 3) ∧
      ‖u 0 0 * (ξ 0 : ℂ) + u 1 0 * (ξ 1 : ℂ)‖ ≤ Real.sqrt 2 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  obtain ⟨ξ, hξ0, hξX, hξu⟩ := exists_ne_zero_int_vec_norm_le_of_pow_le u
    (U := 0) (V := -Real.log (Real.sqrt 2)) (X := 3)
    (fun j ↦ by simpa [Fin.sum_univ_two, Subsingleton.elim j 0] using hu)
    (by decide)
    (by
      rw [zero_add, Real.exp_neg, Real.exp_log hsqrt]
      have hmul : Real.sqrt 2 * ((3 : ℕ) : ℝ) * (Real.sqrt 2)⁻¹ = 3 := by
        push_cast
        field_simp [hsqrt.ne']
      rw [hmul]
      norm_num)
  refine ⟨ξ, hξ0, hξX, ?_⟩
  simpa [Fin.sum_univ_two, Real.exp_log hsqrt] using hξu 0

end TauCeti.ThueSiegelExample
