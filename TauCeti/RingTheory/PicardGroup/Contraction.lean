/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cancelling an invertible module against its dual

An invertible module $`M` cancels against its dual: the contraction
$`\mathcal{l} \otimes \xi \mapsto \xi \mathcal{l}` is an isomorphism $`M \otimes M^* \simeq R`
({name}`Module.Invertible.linearEquiv`). Tensoring on the left with $`M \otimes M^*` therefore gives
the isomorphism $`M \otimes (M^* \otimes P) \simeq P`
({forward}`Module.Invertible.leftCancelDualEquiv`), the special case of Mathlib's
{name}`Module.Invertible.leftCancelEquiv` for the dual of $`M`.

When $`P = N^*` is itself a dual, the isomorphism is evaluation of the tensor product of
functionals: $`M^* \otimes N^* \simeq (M \otimes N)^*` by {name}`TensorProduct.dualDistribEquiv`,
and the image of $`\mathcal{l} \otimes t` takes the value $`t (\mathcal{l} \otimes x)` at $`x`
({forward}`Module.Invertible.leftCancelDualEquiv_tmul_apply`). This is how determinant lines of
exact sequences cancel a common factor $`\det E \otimes (\det E)^*`.

A free module of rank one, in particular a line over a field, is invertible
({forward}`Module.Invertible.of_finrank_eq_one`). In an invertible module every functional $`\xi`
satisfies $`\xi x \cdot y = \xi y \cdot x`, so a vector $`x` and a functional $`\xi` with
$`\xi x = 1` are dual bases of $`M` and of its dual: every vector $`y` is $`\xi y \cdot x` and every
functional $`\eta` is $`\eta x \cdot \xi`. Consequently every element of $`M \otimes N` is a pure
tensor $`x \otimes n`, and an element of $`W \otimes M^*` is the pure tensor of its evaluation at
$`x` with $`\xi`. This is how an identity of determinant lines stated by evaluating a dual factor is
turned into an identity of pure tensors.

Since the contraction $`M^* \otimes M \to R` is surjective, there are finitely many pairs
$`(\xi_i, x_i)` with $`\sum_i \xi_i x_i = 1`
({forward}`Module.Invertible.exists_finset_sum_apply_eq_one`). Together with the identity
$`\xi x \cdot y = \xi y \cdot x` ({forward}`Module.Invertible.apply_smul_comm`) they control the
tensor powers of $`M`, as used for the action of Frobenius on Picard groups.

## Main declarations

* {forward}`Module.Invertible.of_finrank_eq_one`: a free module of rank one is invertible.
* {forward}`Module.Invertible.linearEquiv_tmul`: the value
  $`\xi \otimes \mathcal{l} \mapsto \xi \mathcal{l}` of the contraction.
* {forward}`Module.Invertible.toLinearMap_linearEquiv`: the contraction is Mathlib's
  {name}`contractLeft`.
* {forward}`Module.Invertible.leftCancelDualEquiv`: the isomorphism
  $`M \otimes (M^* \otimes P) \simeq P`.
* {forward}`Module.Invertible.leftCancelDualEquiv_tmul_tmul`: its value
  $`\mathcal{l} \otimes (\xi \otimes p) \mapsto \xi \mathcal{l} \cdot p`.
* {forward}`Module.Invertible.leftCancelDualEquiv_tmul_apply`: its value on duals.
* {forward}`Module.Invertible.apply_smul_comm`: the rank-one identity
  $`\xi x \cdot y = \xi y \cdot x`.
* {forward}`Module.Invertible.injective_of_ne_zero`: over a domain, a nonzero functional on an
  invertible module is injective.
* {forward}`Module.Invertible.exists_finset_sum_apply_eq_one`: pairs $`(\xi_i, x_i)` with
  $`\sum_i \xi_i x_i = 1`.
* {forward}`Module.Invertible.nontrivial`: an invertible module over a nontrivial ring is
  nontrivial.
* {forward}`Module.Invertible.apply_smul_eq_self`,
  {forward}`Module.Invertible.dual_apply_smul_eq_self`: the expansions $`\xi y \cdot x = y` and
  $`\eta x \cdot \xi = \eta` for $`\xi x = 1`.
* {forward}`Module.Invertible.exists_eq_tmul_of_apply_eq_one`: every element of $`M \otimes N` is a
  pure tensor $`x \otimes n`.
* {forward}`Module.Invertible.rid_lTensor_eval_tmul_eq_self`: an element of $`W \otimes M^*` is the
  pure tensor of its evaluation at $`x` with $`\xi`.
-/

public section

noncomputable section

open Module TensorProduct

namespace Module.Invertible

/-- *A free module of rank one is invertible.* In particular, for a line $`V` over a field $`k`
the contraction $`V^* \otimes V \to k`, $`f \otimes v \mapsto f v`, is an isomorphism. -/
theorem of_finrank_eq_one {R M : Type*} [CommSemiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] (h : finrank R M = 1) :
    Module.Invertible R M :=
  haveI := Module.finite_of_finrank_eq_succ h
  .congr (LinearEquiv.ofFinrankEq R M (by rw [finrank_self, h]))

variable (R : Type*) [CommSemiring R] (M P : Type*) [AddCommMonoid M] [Module R M]
  [Module.Invertible R M] [AddCommMonoid P] [Module R P]

/-- Cancel an invertible module {lean}`M` against its dual in {lean}`M ⊗[R] (Dual R M ⊗[R] P)`, by
the contraction $`\mathcal{l} \otimes \xi \mapsto \xi \mathcal{l}`. This is
{name}`Module.Invertible.leftCancelEquiv` for the pairing of {lean}`M` with its dual. -/
def leftCancelDualEquiv : M ⊗[R] (Dual R M ⊗[R] P) ≃ₗ[R] P :=
  leftCancelEquiv P (TensorProduct.comm R M (Dual R M) ≪≫ₗ linearEquiv R M)

variable {R M P}

/-- {name}`Module.Invertible.linearEquiv` is the contraction
$`\xi \otimes \mathcal{l} \mapsto \xi \mathcal{l}`. -/
@[simp]
theorem linearEquiv_tmul (ξ : Dual R M) (ℓ : M) : linearEquiv R M (ξ ⊗ₜ ℓ) = ξ ℓ := by
  simp [linearEquiv]

/-- The underlying linear map of {name}`Module.Invertible.linearEquiv` is Mathlib's contraction
{lean}`contractLeft R M`. -/
@[simp]
theorem toLinearMap_linearEquiv :
    (linearEquiv R M : Dual R M ⊗[R] M →ₗ[R] R) = contractLeft R M :=
  TensorProduct.ext' fun ξ ℓ ↦ by simp

/-- {name}`Module.Invertible.leftCancelDualEquiv` sends $`\mathcal{l} \otimes (\xi \otimes p)` to
{lean}`ξ ℓ • p`. -/
@[simp]
theorem leftCancelDualEquiv_tmul_tmul (ℓ : M) (ξ : Dual R M) (p : P) :
    leftCancelDualEquiv R M P (ℓ ⊗ₜ (ξ ⊗ₜ p)) = ξ ℓ • p := by
  simp [leftCancelDualEquiv]

/-- On a dual $`P = N^*`, {name}`Module.Invertible.leftCancelDualEquiv` evaluates the tensor product
of functionals: the image of $`\mathcal{l} \otimes t` takes the value $`t (\mathcal{l} \otimes x)`
at {lean}`x`, with {lean}`t` read as a functional on $`M \otimes N` through
{name}`TensorProduct.dualDistribEquiv`. -/
theorem leftCancelDualEquiv_tmul_apply {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Finite R N] [Projective R N] (ℓ : M) (t : Dual R M ⊗[R] Dual R N) (x : N) :
    leftCancelDualEquiv R M (Dual R N) (ℓ ⊗ₜ t) x = dualDistribEquiv R M N t (ℓ ⊗ₜ x) := by
  induction t using TensorProduct.inductionOn with
  | tmul ξ η => simp [mul_comm]
  | add t₁ t₂ h₁ h₂ =>
    rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂, map_add,
      LinearMap.add_apply]

/-- In an invertible module, a functional {lean}`ξ` and vectors {lean}`x`, {lean}`y` satisfy
{lean}`ξ x • y = ξ y • x`: an invertible module has rank one, so its vectors are proportional
locally. -/
theorem apply_smul_comm (ξ : Dual R M) (x y : M) : ξ x • y = ξ y • x := by
  simpa using congr(TensorProduct.lid R M (ξ.rTensor M $(tmul_comm (R := R) (m₁ := x) (m₂ := y))))

/-- Over a domain, a nonzero linear functional on an invertible module is injective. -/
theorem injective_of_ne_zero [IsDomain R] {g : M →ₗ[R] R} (hg : g ≠ 0) :
    Function.Injective g := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact hg (LinearMap.ext h)
  refine fun y z hyz ↦ smul_right_injective M hx ?_
  simp only [apply_smul_comm g x, hyz]

/-- An invertible module has finitely many vectors $`x_i` and functionals $`\xi_i` with
$`\sum_i \xi_i x_i = 1`, since the contraction $`M^* \otimes M \to R` is surjective. -/
theorem exists_finset_sum_apply_eq_one :
    ∃ s : Finset (Dual R M × M), ∑ q ∈ s, q.1 q.2 = 1 := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((linearEquiv R M).symm 1)
  refine ⟨s, ?_⟩
  simpa using congr(linearEquiv R M $hs).symm

variable (R M) in
/-- An invertible module over a nontrivial ring is nontrivial. -/
theorem nontrivial [Nontrivial R] : Nontrivial M := by
  by_contra hM
  rw [not_nontrivial_iff_subsingleton] at hM
  exact not_subsingleton R (linearEquiv R M).symm.toEquiv.subsingleton

section DualPair

variable {x : M} {ξ : Dual R M} (hξ : ξ x = 1)
include hξ

/-- In an invertible module, a vector {lean}`x` and a functional {lean}`ξ` with {lean}`ξ x = 1` are
dual bases: every vector {lean}`y` is {lean}`ξ y • x`. -/
theorem apply_smul_eq_self (y : M) : ξ y • x = y := by
  rw [← apply_smul_comm, hξ, one_smul]

/-- In an invertible module, a vector {lean}`x` and a functional {lean}`ξ` with {lean}`ξ x = 1` are
dual bases: every functional {lean}`η` is {lean}`η x • ξ`. -/
theorem dual_apply_smul_eq_self (η : Dual R M) : η x • ξ = η := by
  ext y
  conv_rhs => rw [← apply_smul_eq_self hξ y]
  simp [mul_comm]

/-- In $`M \otimes N` for an invertible module {lean}`M`, with {lean}`ξ x = 1`, every element is a
pure tensor $`x \otimes n`: $`y \otimes n = x \otimes \xi y \cdot n`. -/
theorem exists_eq_tmul_of_apply_eq_one {N : Type*} [AddCommMonoid N] [Module R N]
    (X : M ⊗[R] N) : ∃ n, X = x ⊗ₜ n := by
  have hs : Submodule.span R {x} = ⊤ := Submodule.eq_top_iff'.2 fun y ↦
    Submodule.mem_span_singleton.2 ⟨ξ y, apply_smul_eq_self hξ y⟩
  obtain ⟨n, h⟩ := TensorProduct.exists_eq_tmul_of_span_singleton_eq_top hs
    (TensorProduct.comm R M N X)
  exact ⟨n, (TensorProduct.comm R M N).injective (by simpa using h)⟩

/-- In $`W \otimes M^*` for an invertible module {lean}`M`, with {lean}`ξ x = 1`, every element
{lean}`X` is the pure tensor of its evaluation at {lean}`x` with {lean}`ξ`. -/
theorem rid_lTensor_eval_tmul_eq_self {W : Type*} [AddCommMonoid W] [Module R W]
    (X : W ⊗[R] Dual R M) :
    TensorProduct.rid R W ((Dual.eval R M x).lTensor W X) ⊗ₜ ξ = X := by
  induction X using TensorProduct.inductionOn with
  | tmul w η =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Dual.eval_apply,
      TensorProduct.smul_tmul, dual_apply_smul_eq_self hξ]
  | add X Y hX hY => rw [map_add, map_add, TensorProduct.add_tmul, hX, hY]

end DualPair

end Module.Invertible
