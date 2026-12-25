/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.RCLike.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Householder reflectors introduce zeros

The Householder reflector in a vector $`v` over $`\mathbb{R}` or $`\mathbb{C}` is the identity-Gram
case of {name}`Matrix.unitaryGroupOf.reflection`: its underlying matrix is
$`I - 2 v v^{H} / (v^{H} v)`, including $`I` when $`v = 0`. Its formula, action, and involution laws
are supplied by the existing reflection API in
{module}`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection`.

For every vector $`x` and index $`i_0`, let $`r = \|x\|_2`, and let $`\omega` be a phase,
$`|\omega| = 1`, with $`\overline{\omega} \cdot x(i_0) = |x(i_0)|` (any phase when $`x i_0 = 0`).
The reflector in $`v = x + \omega r e_{i_0}` sends $`x` to $`-\omega r e_{i_0}`, a multiple
$`\gamma` of the coordinate vector with $`|\gamma| = \|x\|_2`. The phase makes
$`v^{H} x = r^2 + r |x(i_0)|` real, which a real choice of the multiple does not achieve over
$`\mathbb{C}`.

## Main results

* {forward}`Matrix.unitaryGroupOf.reflection_add_smul_single_mulVec`: the reflector in
  $`x + \omega \|x\|_2 e_{i_0}` sends $`x` to $`-\omega \|x\|_2 e_{i_0}`.
* {forward}`Matrix.unitaryGroupOf.exists_reflection_mulVec_eq_single`: some reflector maps $`x` to a
  multiple $`\gamma` of the $`i_0`-th coordinate vector, with $`|\gamma|^2 = \|x\|_2^2`.

## References

* G. H. Golub, C. F. Van Loan, _Matrix Computations_, 4th ed., §5.1.2.
* L. N. Trefethen, D. Bau, _Numerical Linear Algebra_, Lecture 10.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix.unitaryGroupOf

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- *Householder reflectors introduce zeros.* Let $`r = \|x\|_2` and let {lean}`ω` be a phase with
$`\overline{\omega} \cdot x(i_0) = |x(i_0)|`. The reflector in $`x + \omega r e_{i_0}` sends
{lean}`x` to $`-\omega r e_{i_0}`. -/
theorem reflection_add_smul_single_mulVec {x : n → 𝕜} {i₀ : n} {ω : 𝕜}
    (hω : star ω * ω = 1) (hωx : star ω * x i₀ = ‖x i₀‖) :
    ((reflection (isHermitian_one (α := 𝕜))
      (x + (ω * Real.sqrt (∑ i, ‖x i‖ ^ 2)) • Pi.single i₀ 1) : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x =
      Pi.single i₀ (-(ω * Real.sqrt (∑ i, ‖x i‖ ^ 2))) := by
  set r := Real.sqrt (∑ i, ‖x i‖ ^ 2) with hr
  have hS : star x ⬝ᵥ x = (r : 𝕜) ^ 2 := by
    rw [hr, ← RCLike.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
    simp [dotProduct, RCLike.conj_mul]
  rcases eq_or_ne r 0 with h0 | h0
  · have hx : x = 0 := dotProduct_star_self_eq_zero.1 (by rw [hS, h0]; simp)
    simp [hx, h0]
  have hωx' : ω * star (x i₀) = ‖x i₀‖ := by
    simpa using congrArg star hωx
  have hω' : ω * star ω = 1 := by rw [mul_comm, hω]
  rw [RCLike.star_def] at hωx hωx' hω'
  have hD : ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (by positivity)
  set v := x + (ω * r) • Pi.single i₀ (1 : 𝕜) with hv
  have hvx : star v ⬝ᵥ x = ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
    simp only [v, star_add, star_smul, Pi.star_single, star_one, add_dotProduct,
      smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, hS, star_mul',
      RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    linear_combination (r : 𝕜) * hωx
  have hvv : star v ⬝ᵥ v = 2 * ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
    calc
      star v ⬝ᵥ v = star v ⬝ᵥ (x + (ω * r) • Pi.single i₀ 1) :=
        congrArg (dotProduct (star v)) hv
      _ = star v ⬝ᵥ x + (ω * r) * star v i₀ := by
        simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
      _ = 2 * ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
        rw [hvx]
        simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, star_add, star_mul', RCLike.star_def, RCLike.conj_ofReal]
        push_cast
        linear_combination (r : 𝕜) * hωx' + (r : 𝕜) ^ 2 * hω'
  have hne : star v ⬝ᵥ (1 : Matrix n n 𝕜) *ᵥ v ≠ 0 := by
    simpa only [one_mulVec, hvv] using mul_ne_zero (two_ne_zero : (2 : 𝕜) ≠ 0) hD
  rw [reflection_mulVec_eq_sub _ hne (by simp only [one_mulVec, hvv, hvx])]
  simp [hv, ← Pi.single_smul', Pi.single_neg]

/-- *Householder reflectors introduce zeros.* For every vector {lean}`x` and index {lean}`i₀`, some
Householder reflector maps {lean}`x` to a multiple $`\gamma` of the {lean}`i₀`-th coordinate vector,
with $`|\gamma|^2 = \|x\|_2^2`. -/
theorem exists_reflection_mulVec_eq_single (x : n → 𝕜) (i₀ : n) :
    ∃ (v : n → 𝕜) (γ : 𝕜),
      ((reflection (isHermitian_one (α := 𝕜)) v : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x = Pi.single i₀ γ ∧
        ‖γ‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨c, hc, hcx⟩ := RCLike.exists_norm_eq_mul_self (x i₀)
  have hω : star (star c) * star c = 1 := by
    simpa only [star_star] using
      Unitary.mul_star_self_of_mem (TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 hc)
  refine ⟨_, _, reflection_add_smul_single_mulVec hω (by simpa using hcx.symm), ?_⟩
  rw [norm_neg, norm_mul, norm_star, hc, one_mul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]

end Matrix.unitaryGroupOf
