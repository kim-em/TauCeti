/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical points along one-parameter groups

Let $`A` be a complete real normed algebra, $`f : A \to \mathbb{R}` a function with derivative $`f'`
at $`u`, and $`S` a subset of $`A` on which $`f` is maximal at $`u`. If the one-parameter group
$`\exp (s \cdot D)`, $`s \in \mathbb{R}`, moves $`u` inside $`S` by left multiplication, then $`u`
is a critical point of $`f` along it: the function $`s \mapsto f(\exp(s \cdot D) \cdot u)` has a
maximum at $`s = 0`, where its derivative is $`f'(D \cdot u)`. So $`f'(D \cdot u) = 0`.

This is the first-order step of the nearest-point arguments on orbits of compact groups. For
example, with $`A` the operators on a real inner product space, $`S` a compact group of unitary
operators, $`D` a skew-adjoint operator whose one-parameter group lies in $`S`, and
$`f(T) = \langle H, T(Y) \rangle`, a maximizer $`u` of $`f` on $`S` moves $`Y` to a point of the
orbit $`S(Y)` closest to $`H`, and the conclusion $`\langle H, D(u(Y)) \rangle = 0` says that the
orbit is orthogonal to $`H` there. This is how one shows that the maximal abelian subspaces of the
$`-1`-eigenspace of a Cartan involution are conjugate.

## Main results

* {forward}`IsMaxOn.hasFDerivAt_apply_mul_eq_zero`: a maximizer $`u` of $`f` on $`S` with
  $`\exp (s \cdot D) \cdot u \in S` for every $`s \in \mathbb{R}` satisfies $`f'(D \cdot u) = 0`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, proof of Theorem 6.51.
-/

public section

open NormedSpace

/-- *A maximizer is critical along one-parameter groups that stay in the set.* If {lean}`f` has
derivative {lean}`f'` at a maximizer {lean}`u` of {lean}`f` on a subset {lean}`S` of a complete real
normed algebra, and $`\exp (s \cdot D) \cdot u \in S` for every $`s \in \mathbb{R}`, then
{lean}`f' (D * u) = 0`. -/
theorem IsMaxOn.hasFDerivAt_apply_mul_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {f : A → ℝ} {f' : A →L[ℝ] ℝ} {S : Set A} {u D : A} (hu : IsMaxOn f S u)
    (hf : HasFDerivAt f f' u) (hD : ∀ s : ℝ, exp (s • D) * u ∈ S) : f' (D * u) = 0 := by
  -- `s ↦ f (exp (s • D) * u)` has derivative `f' (D * u)` at `0`, where it is maximal.
  have hderiv : HasDerivAt (fun s : ℝ ↦ f (exp (s • D) * u)) (f' (D * u)) 0 := by
    have h := hf.comp_hasDerivAt_of_eq 0 ((hasDerivAt_exp_smul_const D (0 : ℝ)).mul_const u)
      (by rw [zero_smul, exp_zero, one_mul])
    rwa [zero_smul, exp_zero, one_mul] at h
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s ↦ ?_) hderiv
  simpa only [zero_smul, exp_zero, one_mul] using isMaxOn_iff.mp hu _ (hD s)
