/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Birkhoff sums of iterates, scalar multiples and coboundaries

The Birkhoff sums of $`\operatorname{birkhoffSum}(f, g, k)` along the iterate $`f^k` are the
Birkhoff sums of $`g` along $`f` at the times $`k \cdot n`, Birkhoff sums commute with scalar
multiplication of the observable, and the Birkhoff sums of a coboundary $`\psi \circ T - \psi`
telescope: at time $`n` and point $`x` they equal $`\psi (T^n x) - \psi x`.

## Main results

* {forward}`TauCeti.birkhoffSum_mono` preserves the pointwise order of the summands.
* {forward}`TauCeti.birkhoffSum_iterate_birkhoffSum`:
  $`\operatorname{birkhoffSum}(f^k, \operatorname{birkhoffSum}(f, g, k), n, x) = \operatorname{birkhoffSum}(f, g, k \cdot n, x)`.
* {forward}`TauCeti.birkhoffSum_smul_apply` and {forward}`TauCeti.birkhoffSum_smul`:
  $`\operatorname{birkhoffSum}(f, c \cdot g) = c \cdot \operatorname{birkhoffSum}(f, g)`.
* {forward}`TauCeti.birkhoffSum_comp_sub_self_apply`:
  $`\operatorname{birkhoffSum}(T, \psi \circ T - \psi, n, x) = \psi(T^{n}(x)) - \psi(x)`.
* {forward}`TauCeti.sum_Ico_iterate_eq_birkhoffSum`:
  $`\sum_{s \in [a, b)} g(f^{s}(x)) = \operatorname{birkhoffSum}(f, g, b - a, f^{a}(x))`.
-/

public section

namespace TauCeti

variable {α M : Type*} [AddCommMonoid M]

/-- Pointwise order of the observables gives the same order of their Birkhoff sums. -/
@[gcongr] theorem birkhoffSum_mono {T : α → α} [PartialOrder M]
    [IsOrderedAddMonoid M] {g f : α → M} (h : g ≤ f) (n : ℕ) (x : α) :
    birkhoffSum T g n x ≤ birkhoffSum T f n x := by
  unfold birkhoffSum
  exact Finset.sum_le_sum fun i _ ↦ h (T^[i] x)

/-- The Birkhoff sums of {lean}`birkhoffSum f g k` along $`f^k` at time {lean}`n` are the Birkhoff
sums of {lean}`g` along {lean}`f` at time $`k \cdot n`. -/
@[simp]
theorem birkhoffSum_iterate_birkhoffSum (f : α → α) (g : α → M) (k n : ℕ) (x : α) :
    birkhoffSum (f^[k]) (birkhoffSum f g k) n x = birkhoffSum f g (k * n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih, ← Function.iterate_mul, Nat.mul_succ,
      birkhoffSum_add_right_apply]

/-- The Birkhoff sums of a scalar multiple $`c \cdot g` are the scalar multiples of the Birkhoff
sums of {lean}`g`. -/
theorem birkhoffSum_smul_apply {R : Type*} [DistribSMul R M] (f : α → α) (c : R) (g : α → M)
    (n : ℕ) (x : α) : birkhoffSum f (c • g) n x = c • birkhoffSum f g n x := by
  simp [birkhoffSum, Finset.smul_sum]

/-- The Birkhoff sums of a scalar multiple $`c \cdot g` are the scalar multiples of the Birkhoff
sums of {lean}`g`. -/
theorem birkhoffSum_smul {R : Type*} [DistribSMul R M] (f : α → α) (c : R) (g : α → M) :
    birkhoffSum f (c • g) = c • birkhoffSum f g :=
  funext₂ <| birkhoffSum_smul_apply f c g

/-- The Birkhoff sums of a coboundary $`\psi \circ T - \psi` telescope: at time {lean}`n` they equal
{lean}`ψ (T^[n] x) - ψ x`. -/
@[simp]
theorem birkhoffSum_comp_sub_self_apply {X G : Type*} [AddCommGroup G] (T : X → X) (ψ : X → G)
    (n : ℕ) (x : X) :
    birkhoffSum T (ψ ∘ T - ψ) n x = ψ (T^[n] x) - ψ x := by
  rw [birkhoffSum_sub_apply, birkhoffSum_comp_apply, birkhoffSum_apply_sub_birkhoffSum]

/-- A sum of $`g (f^s x)` over $`s \in [a, b)` equals the Birkhoff sum of length $`b - a`
starting at $`f^a x`. -/
theorem sum_Ico_iterate_eq_birkhoffSum (f : α → α) (g : α → M) (a b : ℕ) (x : α) :
    ∑ s ∈ Finset.Ico a b, g (f^[s] x) = birkhoffSum f g (b - a) (f^[a] x) := by
  rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm a i, Function.iterate_add_apply]

end TauCeti
