/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo
import TauCeti.RingTheory.Finite.ArtinSchreier
import scripts.DocRoles

set_option doc.verso true

/-!
# Anisotropic binary forms over a finite field of characteristic two

Let $`k` be a finite field of characteristic two, viewed as an algebra over {lean}`ZMod 2`. The
binary form $`[1, c]`, that is $`x^2 + x \cdot y + c \cdot y^2`, is isotropic exactly when
$`c = t^2 + t` for some $`t : k`, and over a finite field these $`c` are the elements of absolute
trace zero. For $`a \ne 0` the plane $`[a, b]` is isometric to the scalar multiple
$`a \cdot [1, a \cdot b]`, and for $`a = 0` it is isotropic.

## Main statements

* {forward}`TauCeti.anisotropic_binaryQuadraticForm_iff_trace_mul_ne_zero`: the plane $`[a, b]` is
  anisotropic exactly when $`\operatorname{Tr} (a \cdot b) \ne 0`.

## References

* R. Elman, N. Karpenko, and A. Merkurjev, _The Algebraic and Geometric Theory of Quadratic Forms_,
  Example 7.6.
-/

public section

attribute [local instance] TauCeti.charP_two_of_algebra_zmod_two

namespace TauCeti

/-- Over a finite field {lean}`k` of characteristic two, the plane $`[a, b]`, that is
$`a \cdot x^2 + x \cdot y + b \cdot y^2`, is anisotropic exactly when the absolute trace of
$`a \cdot b` is nonzero. -/
@[simp low]
theorem anisotropic_binaryQuadraticForm_iff_trace_mul_ne_zero {k : Type*} [Field k] [Finite k]
    [Algebra (ZMod 2) k] (a b : k) :
    (binaryQuadraticForm k a b).Anisotropic ↔ Algebra.trace (ZMod 2) k (a * b) ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, map_zero, ne_eq, not_true_eq_false, iff_false]
    exact fun h ↦ not_anisotropic_binaryQuadraticForm_zero
      ((QuadraticMap.Equivalent.anisotropic_iff ⟨isometryEquivBinaryQuadraticFormRight b⟩).mp h)
  have he := equivalent_binaryQuadraticForm_smul_one (Units.mk0 a ha) b
  rw [Units.val_mk0] at he
  rw [he.anisotropic_iff, QuadraticMap.anisotropic_smul_iff (IsUnit.mk0 a ha)]
  exact (not_anisotropic_binaryQuadraticForm_one_iff (a * b)).not_right.trans
    exists_sq_add_self_eq_iff_trace_eq_zero.not

end TauCeti
