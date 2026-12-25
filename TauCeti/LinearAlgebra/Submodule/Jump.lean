/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Jumps of vectors in submodule filtrations

For an integer-indexed family of submodules, {forward}`Submodule.hasJump_iff` characterizes a jump
by membership at one index and non-membership at the next. If the family is antitone,
{forward}`Submodule.HasJump.unique` shows that the jump index is unique. This is a filtration degree
of a vector, not a dimension as in the Hodge–Tate weight-space notion
{name (scope := "TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump")}`PadicComplex.hodgeTateJump`.

## References

* I. Gleason, D. G. Lim, Y. Xu, _The connected components of affine Deligne–Lusztig varieties_,
  Invent. Math. (2026). Section and equation numbering refer to
  [arXiv:2208.07195v3](https://arxiv.org/abs/2208.07195v3).
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A vector {lean}`x` has jump {lean}`d` for {lean}`F` if it belongs to {lean}`F d` but not to
{lean}`F (d + 1)`. For decreasing filtrations, this is the jump of Gleason–Lim–Xu, §5.1, equation
(5.2). -/
def HasJump (F : ℤ → Submodule R M) (x : M) (d : ℤ) : Prop :=
  x ∈ F d ∧ x ∉ F (d + 1)

variable {F : ℤ → Submodule R M} {x : M} {d e : ℤ}

/-- A jump of {lean}`x` at {lean}`d` is membership in {lean}`F d` and non-membership in
{lean}`F (d + 1)`. -/
@[simp]
theorem hasJump_iff : HasJump F x d ↔ x ∈ F d ∧ x ∉ F (d + 1) :=
  Iff.rfl

/-- If {lean}`x` has jump {lean}`d`, then it belongs to {lean}`F d`. -/
theorem HasJump.mem (hd : HasJump F x d) : x ∈ F d :=
  hd.1

/-- If {lean}`x` has jump {lean}`d`, then it does not belong to {lean}`F (d + 1)`. -/
theorem HasJump.notMem_add_one (hd : HasJump F x d) : x ∉ F (d + 1) :=
  hd.2

/-- A vector {lean}`x` has at most one jump for a decreasing filtration {lean}`F`. -/
theorem HasJump.unique (hd : HasJump F x d) (he : HasJump F x e) (hF : Antitone F) : d = e := by
  have le_of_jumps {i j : ℤ} (hi : HasJump F x i) (hj : HasJump F x j) : i ≤ j := by
    by_contra! hji
    have hsucc : j + 1 ≤ i := Int.add_one_le_iff.mpr hji
    have hx : x ∈ F (j + 1) := hF hsucc hi.mem
    exact hj.notMem_add_one hx
  exact le_antisymm (le_of_jumps hd he) (le_of_jumps he hd)

end Submodule
