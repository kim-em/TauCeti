/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Analysis.PositiveDefinite.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Differences of bounded positive-definite functions

On an involutive commutative additive monoid $`M`, a _bounded_ positive-definite function $`F`
dominates each of its translates by a self-adjoint element: if $`\operatorname{star}(s) = s`, then

$`x \mapsto F x - F (x + s)`

is again positive definite. This is the function-level form of
{name}`TauCeti.posSemidef_sub_comp_shift`; self-adjointness of $`s` is exactly what makes
translation by $`s` a symmetric shift of the kernel $`(a, b) \mapsto F(a + \operatorname{star}(b))`.

That difference is the negative of Mathlib's forward difference $`\Delta_s F`, so iterating gives
that the alternating iterated differences $`(-1)^n \Delta_s^n F` are positive definite too, in
operator form and in the explicit binomial form

$`x \mapsto \sum_{k \le n} (-1)^k \binom{n}{k} F(x + k \cdot s)`.

Positive definiteness is a statement about quadratic forms, not a pointwise sign; the values
themselves are nonnegative at the "norm points" $`a + \operatorname{star}(a)`.

Boundedness is only ever assumed at the "norm points" $`a + \operatorname{star}(a)`, the diagonal of
the kernel: Cauchy--Schwarz propagates a bound there to every point of the form
$`p + \operatorname{star}(q)`. It is essential and is not a technical artefact: $`t \mapsto \exp t`
is positive definite on the involutive monoid $`(\mathbb{R}\ge0, +)` with the trivial involution,
and it _increases_. The statement is proved by a purely numerical moment-problem estimate on the
finite quadratic forms; no topology, measurability, or representing measure is assumed or produced
here.

The zero-spatial time axis $`t \mapsto F (t, 0)` of a bounded Berg--Christensen--Ressel
positive-definite function on $`\mathbb{R}\ge0 \times V` is positive definite for the trivial
involution on $`\mathbb{R}\ge0`. The results below give its complete monotonicity in the
finite-difference sense;
{module -checked}`TauCeti.Analysis.PositiveDefinite.SemigroupGroup.Time.Axis` develops this
application.

## Main declarations

* {forward}`TauCeti.IsPositiveDefinite.sub_shift`: the difference of a bounded positive-definite
  function and its translate by a self-adjoint element is positive definite.
* {forward}`TauCeti.IsPositiveDefinite.neg_one_pow_mul_fwdDiff_iter` and
  {forward}`TauCeti.IsPositiveDefinite.alternating_sum`: the alternating iterated differences are
  positive definite, in forward-difference and in binomial form.
* {forward}`TauCeti.IsPositiveDefinite.sub_shift_add_star_self_nonneg`,
  {forward}`TauCeti.IsPositiveDefinite.neg_one_pow_mul_fwdDiff_iter_add_star_self_nonneg` and
  {forward}`TauCeti.IsPositiveDefinite.alternating_sum_add_star_self_nonneg`: the resulting
  nonnegativity at the "norm points" $`a + \operatorname{star}(a)`.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, _Harmonic Analysis on Semigroups_ (GTM 100, 1984),
  Chapter 4.
-/

public section

open scoped ComplexOrder fwdDiff

namespace TauCeti

namespace IsPositiveDefinite

variable {M : Type*} [AddCommMonoid M] [StarAddMonoid M] {F : M → ℂ} {C : ℝ} {s : M}

/-- *A bounded positive-definite function dominates its translate by a self-adjoint element.*
Translation by {lean}`s` with {lean}`star s = s` is a symmetric shift of the kernel
$`(a, b) \mapsto F(a + \operatorname{star}(b))`, so the bounded-kernel estimate
{name}`TauCeti.posSemidef_sub_comp_shift` applies; only the diagonal of that kernel, the values at
the "norm points" $`a + \operatorname{star}(a)`, has to be bounded. Boundedness cannot be dropped:
$`t \mapsto \exp t` is positive definite on $`\mathbb{R}\ge0` with the trivial involution and
increases. -/
theorem sub_shift (hF : IsPositiveDefinite F) (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C)
    (hs : star s = s) : IsPositiveDefinite fun x => F x - F (x + s) := by
  apply IsPositiveDefinite.of_posSemidef
  simpa only [add_right_comm] using
    posSemidef_sub_comp_shift (K := fun a b : M => F (a + star b))
      (σ := fun a : M => a + s) hF.posSemidef
      (fun p q => by simp [star_add, hs, add_assoc, add_comm, add_left_comm]) hbdd

/-- The difference of a bounded positive-definite function and its translate by a self-adjoint
element is nonnegative at every "norm point" {lean}`a + star a`. -/
theorem sub_shift_add_star_self_nonneg (hF : IsPositiveDefinite F)
    (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C) (hs : star s = s) (a : M) :
    0 ≤ F (a + star a) - F (a + star a + s) :=
  (hF.sub_shift hbdd hs).add_star_self_nonneg a

/-- If {lean}`F` is bounded by {lean}`C` at the "norm points", so is its translate by {lean}`s`;
hence the difference is bounded there by $`2 \cdot C`. Only used to propagate the bound through the
induction in {forward}`neg_one_pow_mul_fwdDiff_iter`. -/
private theorem norm_sub_shift_add_star_self_le (hF : IsPositiveDefinite F)
    (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C) (a : M) :
    ‖F (a + star a) - F (a + star a + s)‖ ≤ 2 * C := by
  refine (norm_sub_le _ _).trans ?_
  simpa only [add_right_comm, two_mul] using
    add_le_add (hbdd a) (hF.norm_apply_add_star_le hbdd (a + s) a)

/-- *The alternating iterated differences of a bounded positive-definite function are positive
definite.* This is the iterate of {name}`IsPositiveDefinite.sub_shift`: each differencing step
doubles the admissible bound, which is harmless because only the existence of _some_ bound is used.
-/
theorem neg_one_pow_mul_fwdDiff_iter (n : ℕ) (hF : IsPositiveDefinite F)
    (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C) (hs : star s = s) :
    IsPositiveDefinite fun x : M => (-1 : ℂ) ^ n * Δ_[s]^[n] F x := by
  induction n generalizing F C with
  | zero => simpa using hF
  | succ n ih =>
      have hG := ih (hF.sub_shift hbdd hs) (norm_sub_shift_add_star_self_le hF hbdd)
      have hneg : (fun x => F x - F (x + s)) = -Δ_[s] F := by
        funext x
        simp [fwdDiff]
      rwa [hneg, neg_one_pow_mul_fwdDiff_iter_succ] at hG

/-- The alternating iterated difference of a bounded positive-definite function is nonnegative at
every "norm point" {lean}`a + star a`. -/
theorem neg_one_pow_mul_fwdDiff_iter_add_star_self_nonneg (n : ℕ) (hF : IsPositiveDefinite F)
    (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C) (hs : star s = s) (a : M) :
    0 ≤ (-1 : ℂ) ^ n * Δ_[s]^[n] F (a + star a) :=
  (hF.neg_one_pow_mul_fwdDiff_iter n hbdd hs).add_star_self_nonneg a

/-- *The alternating iterated differences, expanded as binomial sums, are positive definite.*
This is {name}`IsPositiveDefinite.neg_one_pow_mul_fwdDiff_iter` with the forward-difference operator
resolved into the explicit alternating sum over an arithmetic progression of translates. -/
theorem alternating_sum (n : ℕ) (hF : IsPositiveDefinite F) (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C)
    (hs : star s = s) :
    IsPositiveDefinite fun x : M =>
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k) * F (x + k • s) := by
  simpa only [neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum] using
    hF.neg_one_pow_mul_fwdDiff_iter n hbdd hs

/-- The alternating binomial sums of a bounded positive-definite function are nonnegative at every
"norm point" {lean}`a + star a`: complete monotonicity in the finite-difference sense, along the
arithmetic progression starting there. -/
theorem alternating_sum_add_star_self_nonneg (n : ℕ) (hF : IsPositiveDefinite F)
    (hbdd : ∀ a, ‖F (a + star a)‖ ≤ C) (hs : star s = s) (a : M) :
    0 ≤ ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k) * F (a + star a + k • s) :=
  (hF.alternating_sum n hbdd hs).add_star_self_nonneg a

end IsPositiveDefinite

end TauCeti
