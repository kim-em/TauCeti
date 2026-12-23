/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import Mathlib.LinearAlgebra.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# Contracting the tensor square of an inner product space against an orthonormal basis

An orthonormal basis $`e` of an inner product space $`V` identifies $`V` with its dual, through
{name}`Module.Basis.toDualEquiv` of the underlying basis: the dual vector of $`v` is
$`u \mapsto \sum_i v_i u_i` in the coordinates of $`e`. That pairing is the *bilinear* form
$`\langle J(v), u \rangle`, for $`J` the coordinatewise conjugation of
{module}`TauCeti.Analysis.InnerProductSpace.Conjugation`, because the conjugate-linearity of $`J`
cancels the conjugate-linearity of the first argument of the inner product
({forward}`OrthonormalBasis.toBasis_toDual_apply`).

Feeding that identification into Mathlib's contraction {name}`dualTensorHomEquivOfBasis`, which
turns $`\operatorname{Dual}_{\Bbbk}(V) \otimes_{\Bbbk} V` into the endomorphisms of
$`V`, contracts the tensor square:

$`v \otimes w \mapsto (u \mapsto \langle J(v), u \rangle \cdot w)`.

The composite is a *linear equivalence*
$`V \otimes_{\Bbbk} V \simeq_{\Bbbk} \operatorname{End}_{\Bbbk}(V)` whose inverse spreads an
endomorphism over the basis, $`A \mapsto \sum_i e(i) \otimes A(e(i))`; only the finiteness of the
index type is needed, no completeness and no {name}`FiniteDimensional` instance beyond it.

The equivalence depends on the basis, exactly as the conjugation describing it does, and that is the
point: $`V` has no canonical bilinear form, so a choice has to enter. Its consumer is
{module -checked}`TauCeti.RepresentationTheory.Continuous.Square.Invariants`, where an invariant
tensor of a unitary representation is turned into an intertwiner and Schur's lemma bounds how many
there can be.

## Main definitions

* {forward}`OrthonormalBasis.tensorSquareEquivEnd`: the contraction
  $`V \otimes_{\Bbbk} V \simeq_{\Bbbk} \operatorname{End}_{\Bbbk}(V)`.

## Main statements

* {forward}`OrthonormalBasis.toBasis_toDual_apply`: the dual vector that an orthonormal basis
  attaches to $`v` pairs against $`u` as $`\langle J(v), u \rangle`. This is the bridge between
  Mathlib's contraction and the conjugation.
* {forward}`OrthonormalBasis.tensorSquareEquivEnd_tmul_apply` and
  {forward}`OrthonormalBasis.tensorSquareEquivEnd_symm_apply`: the two directions on generators.
  Everything downstream goes through these rather than through the definition.
-/

public section

open scoped InnerProductSpace TensorProduct

namespace OrthonormalBasis

variable {𝕜 ι V : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (e : OrthonormalBasis ι 𝕜 V)

/-- *The dual vector of an orthonormal basis is pairing against the conjugate.* In the coordinates
of {lean}`e` the dual vector {name}`Module.Basis.toDual` attaches to {lean}`v` is
$`u \mapsto \sum_i v_i u_i`, which is $`\langle J(v), u \rangle`: the inner product is
conjugate-linear in its first argument and $`J` is conjugate-linear, so the two conjugations cancel
and the pairing is {lean}`𝕜`-bilinear. -/
@[simp]
theorem toBasis_toDual_apply (v u : V) : e.toBasis.toDual v u = ⟪e.conjugation v, u⟫_𝕜 := by
  have hb : ∀ i : ι, e.toBasis.toDual v (e i) = ⟪e.conjugation v, e i⟫_𝕜 := fun i ↦ by
    have h := Module.Basis.toDual_apply_left e.toBasis v i
    rw [OrthonormalBasis.coe_toBasis] at h
    rw [h, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      inner_conjugation_left_basis]
  conv_lhs => rw [← e.sum_repr' u]
  conv_rhs => rw [← e.sum_repr' u]
  rw [map_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, inner_smul_right, hb i]

/-- *The tensor square of an inner product space is its endomorphism space*, contracted along the
dual vectors of an orthonormal basis: $`v \otimes w` becomes
$`u \mapsto \langle J(v), u \rangle \cdot w`, and an endomorphism $`A` becomes
$`\sum_i e(i) \otimes A(e(i))`. It is Mathlib's contraction {name}`dualTensorHomEquivOfBasis` of
{lean}`Module.Dual 𝕜 V ⊗[𝕜] V`, precomposed with the identification of {lean}`V` with its dual. -/
noncomputable def tensorSquareEquivEnd : V ⊗[𝕜] V ≃ₗ[𝕜] (V →ₗ[𝕜] V) :=
  (TensorProduct.congr e.toBasis.toDualEquiv (LinearEquiv.refl 𝕜 V)).trans
    (dualTensorHomEquivOfBasis e.toBasis)

/-- *The contraction of a pure tensor.* $`v \otimes w` becomes the rank-one endomorphism that pairs
its argument against {lean}`v` through the bilinear form $`\langle J(v), - \rangle` of the basis and
scales {lean}`w` by the result. -/
@[simp]
theorem tensorSquareEquivEnd_tmul_apply (v w u : V) :
    e.tensorSquareEquivEnd (v ⊗ₜ[𝕜] w) u = ⟪e.conjugation v, u⟫_𝕜 • w := by
  rw [tensorSquareEquivEnd, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, dualTensorHomEquivOfBasis_apply, dualTensorHom_apply,
    Module.Basis.toDualEquiv_apply, toBasis_toDual_apply]

/-- *The inverse of the contraction spreads an endomorphism over the basis*, as the sum
$`\sum_i e(i) \otimes A(e(i))` of the pure tensors recording where {lean}`A` sends each basis
vector. -/
@[simp]
theorem tensorSquareEquivEnd_symm_apply (A : V →ₗ[𝕜] V) :
    e.tensorSquareEquivEnd.symm A = ∑ i, e i ⊗ₜ[𝕜] A (e i) := by
  rw [LinearEquiv.symm_apply_eq, map_sum]
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearMap.sum_apply]
  calc A u = A (∑ i, ⟪e i, u⟫_𝕜 • e i) := by rw [e.sum_repr' u]
    _ = ∑ i, e.tensorSquareEquivEnd (e i ⊗ₜ[𝕜] A (e i)) u := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [tensorSquareEquivEnd_tmul_apply, conjugation_basis, map_smul]

end OrthonormalBasis
