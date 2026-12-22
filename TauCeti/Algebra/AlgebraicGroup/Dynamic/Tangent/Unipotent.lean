/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Zero
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint weights detect the dynamic unipotent subgroup

Let $`G` be an affine group of finite type over a field $`k` of any characteristic, and let
$`\lambda : \mathbb{G}_m \to G` be a cocharacter, with dynamic unipotent subgroup $`U(\lambda)`.
This file proves that

* $`U(\lambda)` is trivial exactly when $`\lambda` has no positive adjoint weights.

The Lie algebra of $`U(\lambda)` is the sum of the positive weight spaces of $`\lambda`, the
subgroup $`U(\lambda)` is geometrically connected, and a geometrically connected closed subgroup of
finite type with zero Lie algebra is trivial. Unlike the criteria for the dynamic parabolic
$`P(\lambda)` and the dynamic Levi subgroup $`Z(\lambda)`, this needs neither smoothness nor
connectedness of $`G`.

When $`\lambda` is the cocharacter of a homomorphism $`\psi` through a diagonalizable subgroup
$`D(X) \to G`, for instance a split maximal torus, the criterion reads: $`U(\lambda)` is trivial
exactly when $`\langle\chi, \psi\rangle \le 0` for every nontrivial adjoint weight $`\chi` of
$`D(X)`.

For a smooth geometrically connected group, comparing with the criteria for $`P(\lambda)` and
$`Z(\lambda)` gives $`U(\lambda^{-1}) = 1` exactly when $`P(\lambda) = G`, and $`\lambda` is central
exactly when both $`U(\lambda)` and $`U(\lambda^{-1})` are trivial.

## Main declarations

* {forward}`BialgHom.unipotentDefiningHopfIdeal_eq_augmentation_iff_forall_pos_adjointWeightSpace_eq_bot`:
  $`U(\lambda)` is trivial if and only if $`\lambda` has no positive adjoint weights.
* {forward}`BialgHom.unipotentDefiningHopfIdeal_cocharacter_eq_augmentation_iff`: the same criterion
  for a cocharacter of a diagonalizable subgroup, in terms of the pairing with its adjoint weights.
* {forward}`BialgHom.unipotentDefiningHopfIdeal_oppositeCocharacter_eq_augmentation_iff`: in a
  smooth geometrically connected group, $`U(\lambda^{-1})` is trivial if and only if
  $`P(\lambda) = G`.
* {forward}`BialgHom.leviDefiningHopfIdeal_eq_bot_iff_unipotentDefiningHopfIdeal_eq_augmentation`:
  in a smooth geometrically connected group, $`Z(\lambda) = G` if and only if $`U(\lambda)` and
  $`U(\lambda^{-1})` are trivial.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 13.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

section FiniteType

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- *The dynamic unipotent subgroup of a cocharacter of an affine group of finite type over a
field is trivial exactly when the cocharacter has no positive adjoint weights.* The group need not
be smooth or connected, and the field and its characteristic are arbitrary. -/
theorem unipotentDefiningHopfIdeal_eq_augmentation_iff_forall_pos_adjointWeightSpace_eq_bot
    (l : H →ₐc[k] LaurentPolynomial k) :
    l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔ ∀ n : ℤ, 0 < n →
      Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  rw [← lieSubalgebra_unipotentDefiningHopfIdeal_eq_bot_iff]
  exact (HopfIdeal.lieSubalgebra_eq_bot_iff_of_geometricallyConnected
    (K := _root_.CommHopfAlgCat.of k H) _
    (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)).symm

variable {X : Type w} [CommGroup X]

/-- The dynamic unipotent subgroup of a cocharacter {lean}`ψ` of a diagonalizable subgroup $`D(X)`
of an affine group of finite type over a field is trivial exactly when {lean}`ψ` pairs nonpositively
with every nontrivial adjoint weight of $`D(X)`. -/
theorem unipotentDefiningHopfIdeal_cocharacter_eq_augmentation_iff
    (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≤ 0 := by
  rw [unipotentDefiningHopfIdeal_eq_augmentation_iff_forall_pos_adjointWeightSpace_eq_bot]
  refine ⟨fun h χ hχ ↦ not_lt.mp fun hlt ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hlt.ne').mp (h _ hlt) χ hχ rfl
  · exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hn.ne').mpr
      fun χ hχ hpair ↦ (hpair ▸ h χ hχ).not_gt hn

end FiniteType

section Smooth

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H]

/-- *In a smooth geometrically connected affine group of finite type over a field, the dynamic
unipotent subgroup of the opposite cocharacter is trivial exactly when the dynamic parabolic is the
whole group.* Both conditions say that the cocharacter has no negative adjoint weights. -/
theorem unipotentDefiningHopfIdeal_oppositeCocharacter_eq_augmentation_iff
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    l.oppositeCocharacter.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔
      parabolicDefiningHopfIdeal l = ⊥ := by
  rw [unipotentDefiningHopfIdeal_eq_augmentation_iff_forall_pos_adjointWeightSpace_eq_bot,
    parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot hH]
  simp only [adjointWeightSpace_oppositeCocharacter]
  exact ⟨fun h n hn ↦ by simpa only [neg_neg] using h (-n) (neg_pos.mpr hn),
    fun h n hn ↦ h (-n) (neg_neg_of_pos hn)⟩

/-- *A cocharacter of a smooth geometrically connected affine group of finite type over a field
is central exactly when its two dynamic unipotent subgroups are trivial*: its dynamic Levi
subgroup is the whole group if and only if the dynamic unipotent subgroups of the cocharacter and
of its opposite are both trivial. -/
theorem leviDefiningHopfIdeal_eq_bot_iff_unipotentDefiningHopfIdeal_eq_augmentation
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    leviDefiningHopfIdeal l = ⊥ ↔
      l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ∧
        l.oppositeCocharacter.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H := by
  rw [leviDefiningHopfIdeal_def, sup_eq_bot_iff,
    unipotentDefiningHopfIdeal_oppositeCocharacter_eq_augmentation_iff hH,
    ← l.oppositeCocharacter.unipotentDefiningHopfIdeal_oppositeCocharacter_eq_augmentation_iff hH,
    oppositeCocharacter_oppositeCocharacter, and_comm]

end Smooth

end BialgHom
