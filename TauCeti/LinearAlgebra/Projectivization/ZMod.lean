/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral representatives of points of projective space over {forward_lean}`ZMod p`

A point of the projective space $`\mathbb{P}(\mathbb{F}_p^{\iota})` is often given as the class of
the reduction modulo $`p` of an integral vector $`v : \iota \to \mathbb{Z}`. This file compares two
such representatives.

## Main results

* {forward}`Projectivization.exists_dvd_sub_mul_of_mk_eq_mk`: integral vectors whose reductions
  modulo $`p` span the same line are congruent modulo $`p` up to an integer multiple.
-/

public section

namespace Projectivization

/-- If the reductions modulo a prime {lean}`p` of two integral vectors {lean}`v` and {lean}`w` span
the same line, then $`v \equiv m(w, \operatorname{mod}(p))` for some integer $`m`. -/
theorem exists_dvd_sub_mul_of_mk_eq_mk {ι : Type*} {p : ℕ} [Fact p.Prime] {v w : ι → ℤ}
    (hv : (Int.cast ∘ v : ι → ZMod p) ≠ 0) (hw : (Int.cast ∘ w : ι → ZMod p) ≠ 0)
    (h : mk (ZMod p) _ hv = mk (ZMod p) _ hw) : ∃ m : ℤ, ∀ j, (p : ℤ) ∣ v j - m * w j := by
  obtain ⟨l, hl⟩ := (mk_eq_mk_iff' _ _ _ hv hw).1 h
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective l
  refine ⟨m, fun j ↦ ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := congr_fun hl j
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
  push_cast
  rw [← this, sub_self]

end Projectivization
