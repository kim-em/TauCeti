/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.Pi.Sum
public import TauCeti.Topology.Homeomorph.Pi

set_option doc.verso true

/-!
# Products over a finite subset of a sum type, as continuous linear equivalences

For a family of topological modules $`M(i)` indexed by $`\iota \oplus \iota'` and a finite set
$`s \subseteq \iota \oplus \iota'`, a family on $`s` is the pair of its restrictions to the sets
$`l` and $`r` of left and right indices of $`s`, such as {name}`Finset.toLeft` of $`s` and
{name}`Finset.toRight` of $`s`. This file records this splitting {name}`Equiv.piFinsetSum` as a
continuous linear equivalence {forward}`ContinuousLinearEquiv.piFinsetSum` applied to $`R`, $`M`,
$`s`, $`l` and $`r`, the finite-set analogue of
{name (scope := "Mathlib.Topology.Algebra.Module.Equiv.Pi")}`ContinuousLinearEquiv.sumPiEquivProdPi`.
Its underlying linear equivalence is {name}`LinearEquiv.piFinsetSum` and its underlying
homeomorphism is {name}`Homeomorph.piFinsetSum`.
-/

public section

namespace ContinuousLinearEquiv

variable (R : Type*) [Semiring R] {ι ι' : Type*} (M : ι ⊕ ι' → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  (s : Finset (ι ⊕ ι')) (l : Finset ι) (r : Finset ι')

/-- A product of topological modules over a finite $`s \subseteq \iota \oplus \iota'` is
continuously linearly equivalent to the pair of the products over its sets {lean}`l` and {lean}`r`
of left and right indices, such as {lean}`s.toLeft` and {lean}`s.toRight`. This is
{name}`LinearEquiv.piFinsetSum` ({name}`Equiv.piFinsetSum` as a linear equivalence) as a continuous
linear equivalence; its underlying homeomorphism is {name}`Homeomorph.piFinsetSum`. The membership
conditions are discharged by {tactic}`simp` when omitted. -/
def piFinsetSum (hl : ∀ a, .inl a ∈ s ↔ a ∈ l := by simp)
    (hr : ∀ b, .inr b ∈ s ↔ b ∈ r := by simp) :
    (∀ i : s, M i) ≃L[R] (∀ a : l, M (.inl a)) × ∀ b : r, M (.inr b) where
  toLinearEquiv := LinearEquiv.piFinsetSum R M s l r hl hr
  continuous_toFun := by
    simpa using (Homeomorph.piFinsetSum M s l r hl hr).continuous
  continuous_invFun := by
    simpa using (Homeomorph.piFinsetSum M s l r hl hr).symm.continuous

variable (hl : ∀ a, .inl a ∈ s ↔ a ∈ l) (hr : ∀ b, .inr b ∈ s ↔ b ∈ r)

/-- The underlying linear equivalence of {name}`ContinuousLinearEquiv.piFinsetSum` is
{name}`LinearEquiv.piFinsetSum`. -/
@[simp]
theorem toLinearEquiv_piFinsetSum :
    (piFinsetSum R M s l r hl hr).toLinearEquiv = LinearEquiv.piFinsetSum R M s l r hl hr :=
  (rfl)

/-- {name}`ContinuousLinearEquiv.piFinsetSum` acts as {name}`Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum : ⇑(piFinsetSum R M s l r hl hr) = Equiv.piFinsetSum M s l r hl hr :=
  LinearEquiv.coe_piFinsetSum R M s l r hl hr

/-- The inverse of {name}`ContinuousLinearEquiv.piFinsetSum` acts as the inverse of
{name}`Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum_symm :
    ⇑(piFinsetSum R M s l r hl hr).symm = (Equiv.piFinsetSum M s l r hl hr).symm :=
  LinearEquiv.coe_piFinsetSum_symm R M s l r hl hr

/-- The underlying homeomorphism of {name}`ContinuousLinearEquiv.piFinsetSum` is
{name}`Homeomorph.piFinsetSum`. -/
@[simp]
theorem toHomeomorph_piFinsetSum :
    (piFinsetSum R M s l r hl hr).toHomeomorph = Homeomorph.piFinsetSum M s l r hl hr :=
  Homeomorph.ext fun x ↦ by simp

end ContinuousLinearEquiv
