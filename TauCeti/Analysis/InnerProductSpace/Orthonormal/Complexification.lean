/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal bases of a Hilbert-space complexification

An orthonormal basis of a real inner product space $`X` is, under the inclusion
$`x \mapsto x + i 0`, a complex orthonormal basis of the Hilbert-space complexification
{forward_lean}`WithLp 2 (TauCeti.Complexification X)`. The coordinates of a complex vector $`z` in
this basis are its components $`\langle b_i, z \rangle` along the real basis vectors, so vectors of
the complexification can be compared, and their inner products expanded, using real basis vectors.

## Main declarations

* {forward}`OrthonormalBasis.complexifyL2`: the orthonormal basis of the complexification given by a
  real orthonormal basis.
* {forward}`OrthonormalBasis.inner_toLp_ofReal_eq_sum`: the inner product of a real vector $`x` with
  a complex vector $`z` is $`\sum_i \langle x, b_i \rangle \langle b_i, z \rangle`.
-/

public section

noncomputable section

open TauCeti WithLp
open scoped InnerProductSpace

namespace OrthonormalBasis

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A real orthonormal basis is orthonormal in the complexification. -/
private theorem orthonormal_toLp_ofReal (b : OrthonormalBasis ι ℝ X) :
    Orthonormal ℂ fun i ↦ toLp 2 (Complexification.ofReal (b i)) := by
  classical
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  rw [complexification_inner_toLp_ofReal, b.inner_eq_ite]
  split_ifs <;> simp

/-- A real orthonormal basis of {lean}`X`, as a complex orthonormal basis of the Hilbert-space
complexification of {lean}`X`. -/
def complexifyL2 (b : OrthonormalBasis ι ℝ X) :
    OrthonormalBasis ι ℂ (WithLp 2 (Complexification X)) :=
  .mk b.orthonormal_toLp_ofReal <| by
    have : FiniteDimensional ℝ X := .of_basis b.toBasis
    exact (b.orthonormal_toLp_ofReal.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [Module.finrank_eq_card_basis b.toBasis])).ge

@[simp]
theorem complexifyL2_apply (b : OrthonormalBasis ι ℝ X) (i : ι) :
    b.complexifyL2 i = toLp 2 (Complexification.ofReal (b i)) := by
  simp [complexifyL2]

/-- The inner product of a real vector {lean}`x` with a complex vector {lean}`z`, expanded in a real
orthonormal basis: $`\langle x, z \rangle = \sum_i \langle x, b_i \rangle \langle b_i, z \rangle`.
-/
theorem inner_toLp_ofReal_eq_sum (b : OrthonormalBasis ι ℝ X) (x : X)
    (z : WithLp 2 (Complexification X)) :
    ⟪toLp 2 (Complexification.ofReal x), z⟫_ℂ =
      ∑ i, (⟪x, b i⟫_ℝ : ℂ) * ⟪toLp 2 (Complexification.ofReal (b i)), z⟫_ℂ := by
  simp [← b.complexifyL2.sum_inner_mul_inner (toLp 2 (Complexification.ofReal x)) z]

end OrthonormalBasis
