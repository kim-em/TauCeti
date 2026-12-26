/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.NilpotentPairing

set_option doc.verso true

/-!
# The pairing of the halves of a quantized enveloping algebra

For a Cartan datum and $`q \ne 0`, the positive half $`U^+` is Lusztig's half for the braiding
$`\chi(\alpha_i, \alpha_j) = q^{d_ia_{ij}}` and the negative half $`U^-` is the half for the
braiding at $`q^{-1}`, its pointwise inverse. The pairing $`p` of $`U^+` with $`U^-` is the form of
the half at $`q^{-1}` with norms $`c_i = (q_i - q_i^{-1})^{-1}`, so that
$`p(E_i, F_j) = \delta_{ij} c_i` and $`p(E_i^2, F_i^2) = (1 + q_i^{-2}) c_i^2`. It is Lusztig's form
(§1.2) with this choice of norms, which differs from Lusztig's norm $`(1 - q_i^{-2})^{-1}` by the
factor $`q_i^{-1}`; this normalization is that of Heckenberger (Remark 4.4). Its Hopf-pairing
identities for the two braided coproducts are {name}`TauCeti.halfNilpotentPairing_mul_left` and
{name}`TauCeti.halfNilpotentPairing_mul_right`, with the Cartan bicharacters at $`q` and $`q^{-1}`.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
* K. McGerty, _Hall algebras and quantum Frobenius_, Duke Math. J. 154 (2010), §2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Proposition 4.3 and Remark 4.4.
-/

public section

noncomputable section

namespace TauCeti

namespace CartanDatum

variable {K I X Y : Type*} [Field K] [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]
  (D : CartanDatum I X Y) {q : K}

/-- *The pairing of the positive and negative halves.* The pairing of the half at {lean}`q` with the
half at $`q^{-1}` given by the form of the latter (after Lusztig §1.2) with norms
$`c_i = (q_i - q_i^{-1})^{-1}`, which differ from Lusztig's norms $`(1 - q_i^{-2})^{-1}` by the
factor $`q_i^{-1}`. -/
def nilpotentPairing (hq : q ≠ 0) :
    Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₗ[K]
      Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) →ₗ[K] K :=
  halfNilpotentPairing (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
    (cartanBraiding_inv_mul_cancel D hq)
    fun i => (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹

/-- The pairing is the nilpotent pairing of the halves with norms $`(q_i - q_i^{-1})^{-1}`. -/
theorem nilpotentPairing_def (hq : q ≠ 0) : D.nilpotentPairing hq =
    halfNilpotentPairing (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
      (cartanBraiding_inv_mul_cancel D hq)
      fun i => (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ :=
  (rfl)

/-- $`p(E_i, F_j) = \delta_{ij} (q_i - q_i^{-1})^{-1}`. -/
@[simp]
theorem nilpotentPairing_generator_generator (hq : q ≠ 0) (i j : I) :
    D.nilpotentPairing hq (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) j) =
      if i = j then (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ else 0 := by
  rw [nilpotentPairing_def, halfNilpotentPairing_generator_generator]

/-- $`p(E_i^2, F_i^2) = (1 + q_i^{-2}) c_i^2`: the negative half is braided by the inverse braiding.
-/
theorem nilpotentPairing_generator_sq (hq : q ≠ 0) (i : I) :
    D.nilpotentPairing hq (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i ^ 2)
      (halfGenerator (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) i ^ 2) =
      (1 + ((q ^ D.symmetrizer i) ^ 2)⁻¹) *
        ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹) ^ 2 := by
  rw [nilpotentPairing_def, halfNilpotentPairing_generator_sq, cartanBraiding_self, inv_pow,
    inv_pow]

/-- The pairing is nondegenerate when no $`q_i^2` is one. -/
theorem nilpotentPairing_nondegenerate (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) :
    (D.nilpotentPairing hq).Nondegenerate := by
  refine halfNilpotentPairing_nondegenerate _ _ _ _ fun i => (inv_ne_zero ?_).isUnit
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  exact sub_ne_zero.mpr fun h => hq2 i (by rw [sq]; exact (mul_eq_one_iff_eq_inv₀ hqi).mpr h)

end CartanDatum

end TauCeti
