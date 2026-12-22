/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dynamic subgroups of reductive groups

Let $`\lambda : \mathbb{G}_m \to G` be a cocharacter of an affine group, with dynamic parabolic
$`P(\lambda)`, dynamic unipotent subgroup $`U(\lambda)` and dynamic Levi subgroup $`Z(\lambda)`.
This file proves that for a reductive group $`G` over a field, $`P(\lambda) = G` holds exactly when
$`\lambda` is central, that is, when $`Z(\lambda) = G`.

The argument is the standard one. Multiplication identifies $`P(\lambda)` with
$`U(\lambda) \times Z(\lambda)` as a scheme, so both factors are retracts of $`P(\lambda)` and
inherit formal smoothness from it. When $`P(\lambda) = G`, the subgroup $`U(\lambda)` is normalized
by every point of $`G`; it is geometrically connected and its geometric points are unipotent. If
$`G` is moreover smooth, $`U(\lambda)` is therefore a connected normal smooth unipotent closed
subgroup, and reductivity forces it to be trivial. Hence $`Z(\lambda) = P(\lambda) = G`.

On Lie algebras, $`\operatorname{Lie} P(\lambda)` is the sum of the nonnegative weight spaces of
$`\lambda` and $`\operatorname{Lie} Z(\lambda)` is the zero weight space. Both subgroups are smooth,
and a smooth closed subgroup of a geometrically connected group with the full Lie algebra is the
whole group. So, over any field, $`P(\lambda) = G` exactly when $`\lambda` has no negative adjoint
weights, and $`Z(\lambda) = G` exactly when $`\lambda` has no nontrivial adjoint weights. For a
reductive group the two conditions on the subgroups agree, and so do the two conditions on the
weights: the adjoint weights of a cocharacter of a reductive group are never all of one sign.
Replacing $`\lambda` by its opposite gives the same statement for the positive weights.

The subgroup $`U(\lambda)` is trivial exactly when $`\lambda` has no positive adjoint weights, for
every affine group $`G` of finite type over a field. So for a reductive group the triviality of
$`U(\lambda)` is a third equivalent condition: $`U(\lambda)` is trivial exactly when
$`P(\lambda) = G`, and exactly when $`\lambda` is central.

Applied to a reductive closed subgroup $`L` of an arbitrary affine group $`G` of finite type through
which $`\lambda` factors, this says that $`L` meets $`U_G(\lambda)` trivially exactly when
$`L \subseteq Z_G(\lambda)`. When $`U_G(\lambda)` is the unipotent radical of the dynamic parabolic
$`P_G(\lambda)`, a Levi subgroup of $`P_G(\lambda)` is a reductive complement of $`U_G(\lambda)`, so
every Levi subgroup of $`P_G(\lambda)` through which $`\lambda` factors is contained in the dynamic
Levi subgroup $`Z_G(\lambda)`. This containment is the step behind the uniqueness of the Levi
subgroup of a parabolic through a given maximal torus (Conrad–Feng, Proposition 12.3.1).

For a cocharacter $`\psi` of a diagonalizable subgroup $`D(X) \to G`, for instance a split maximal
torus, this reads: if $`\langle\chi, \psi\rangle \ge 0` for every nontrivial adjoint weight $`\chi`
of $`D(X)`, then $`\langle\chi, \psi\rangle = 0` for all of them. Thus no cocharacter is positive on
some root without being negative on another, and $`U(\lambda)` is trivial exactly when
$`\langle\chi, \psi\rangle = 0` for every nontrivial adjoint weight $`\chi`.

## Main declarations

* {forward}`BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal`: in a smooth group, if
  $`P(\lambda) = G` then $`U(\lambda)` is a connected normal smooth unipotent closed subgroup.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.unipotentDefiningHopfIdeal_eq_augmentation`: in a
  reductive group, if $`P(\lambda) = G` then $`U(\lambda)` is trivial.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.leviDefiningHopfIdeal_eq_bot_iff`: in a reductive
  group, $`Z(\lambda) = G` if and only if $`P(\lambda) = G`.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.nontrivialAdjointWeights_eq_empty_iff`: in a
  reductive group, $`\lambda` has no nontrivial adjoint weights if and only if $`P(\lambda) = G`.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.nontrivialAdjointWeights_eq_empty_iff_forall_neg`
  and
  {forward}`TauCeti.reductiveCommHopfAlgProperty.nontrivialAdjointWeights_eq_empty_iff_forall_pos`:
  a cocharacter of a reductive group has no nontrivial adjoint weights if and only if it has no
  negative ones, and if and only if it has no positive ones.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.unipotentDefiningHopfIdeal_eq_augmentation_iff`: in
  a reductive group, $`U(\lambda)` is trivial if and only if $`P(\lambda) = G`.
* {forward (full := TauCeti.reductiveCommHopfAlgProperty.unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_eq_bot)}`unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_eq_bot`,
  in the same namespace: in a reductive group, $`U(\lambda)` is trivial if and only if
  $`Z(\lambda) = G`.
* {forward (full := TauCeti.reductiveCommHopfAlgProperty.sup_unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_le)}`sup_unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_le`,
  in the same namespace: a reductive closed subgroup $`L` through which $`\lambda` factors has
  $`L \cap U_G(\lambda)` trivial if and only if $`L \subseteq Z_G(\lambda)`.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.unipotentDefiningHopfIdeal_cocharacter_eq_augmentation_iff`:
  for a cocharacter $`\psi` of a diagonalizable subgroup of a reductive group, $`U(\lambda)` is
  trivial if and only if $`\psi` pairs to zero with every nontrivial adjoint weight of that
  subgroup.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.exists_neg_adjointWeightSpace_ne_bot_iff_exists_pos`:
  a cocharacter of a reductive group has a negative adjoint weight if and only if it has a positive
  one.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.forall_pairing_nonneg_iff_forall_pairing_eq_zero`
  and {forward}`TauCeti.reductiveCommHopfAlgProperty.exists_pairing_neg_iff_exists_pairing_pos`: the
  same statements for a cocharacter of a diagonalizable subgroup, in terms of its pairing with the
  adjoint weights of that subgroup.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* B. Conrad, T. Feng, _Reductive Groups over Fields_, Proposition 12.3.1.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 13.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- In a smooth affine group of finite type over a field, the dynamic unipotent subgroup of a
cocharacter whose dynamic parabolic is the whole group is a connected normal smooth unipotent
closed subgroup. -/
theorem isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) (hl : parabolicDefiningHopfIdeal l = ⊥) :
    HopfIdeal.IsUnipotentRadicalCandidate H l.unipotentDefiningHopfIdeal :=
  .mk (isNormal_unipotentDefiningHopfIdeal_of_parabolicDefiningHopfIdeal_eq_bot l hl)
    (Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)
    (smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)

end BialgHom

namespace TauCeti.reductiveCommHopfAlgProperty

universe u w

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *A cocharacter of a reductive group whose dynamic parabolic is the whole group has trivial
dynamic unipotent subgroup.* -/
theorem unipotentDefiningHopfIdeal_eq_augmentation (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) (hl : parabolicDefiningHopfIdeal l = ⊥) :
    l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H := by
  have := hH.smooth
  refine le_antisymm (HopfIdeal.le_augmentation k H _) ?_
  rw [← hH.unipotentRadicalDefiningIdeal_eq_augmentation]
  exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le H _
    (l.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal hl)

/-- If the dynamic parabolic of a cocharacter of a reductive group is the whole group, then its
dynamic unipotent subgroup has only the identity point over every value algebra. -/
theorem unipotent_eq_bot (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) (hl : parabolicDefiningHopfIdeal l = ⊥)
    (A : Type w) [CommRing A] [Algebra k A] :
    unipotent A l = ⊥ := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    hH.unipotentDefiningHopfIdeal_eq_augmentation l hl, eq_bot_iff]
  intro g hg
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff
    (_root_.CommHopfAlgCat.of k H) (CommAlgCat.of k A) g).mp hg

/-- If the dynamic parabolic of a cocharacter of a reductive group is the whole group, then every
point is centralized by the cocharacter. -/
theorem levi_eq_top (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) (hl : parabolicDefiningHopfIdeal l = ⊥)
    (A : Type w) [CommRing A] [Algebra k A] :
    levi A l = ⊤ := by
  rw [← l.parabolic_eq_top_of_parabolicDefiningHopfIdeal_eq_bot hl A, ← unipotent_sup_levi,
    hH.unipotent_eq_bot l hl A, bot_sup_eq]

/-- *A cocharacter of a reductive group has the whole group as its dynamic parabolic exactly
when it is central*, that is, when its dynamic Levi subgroup is the whole group. -/
theorem leviDefiningHopfIdeal_eq_bot_iff (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) :
    leviDefiningHopfIdeal l = ⊥ ↔ parabolicDefiningHopfIdeal l = ⊥ := by
  refine ⟨fun h ↦ ?_, fun hl ↦ ?_⟩
  · exact eq_bot_mono (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l) h
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := _root_.CommHopfAlgCat.of k H)
  rintro ⟨A⟩
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal, CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact hH.levi_eq_top l hl A

section Lie

/-- *A cocharacter of a reductive group acts trivially on the Lie algebra exactly when its
dynamic parabolic is the whole group*: it has no nontrivial adjoint weights if and only if
$`P(\lambda) = G`. -/
theorem nontrivialAdjointWeights_eq_empty_iff (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) :
    Derivation.nontrivialAdjointWeights
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) = ∅ ↔
      parabolicDefiningHopfIdeal l = ⊥ := by
  have := hH.smooth
  rw [← hH.leviDefiningHopfIdeal_eq_bot_iff,
    l.leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
      hH.geometricallyConnected]

/-- A cocharacter of a reductive group has no nontrivial adjoint weights exactly when it has no
negative adjoint weights. -/
theorem nontrivialAdjointWeights_eq_empty_iff_forall_neg (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) :
    Derivation.nontrivialAdjointWeights
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) = ∅ ↔
      ∀ n : ℤ, n < 0 → Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  have := hH.smooth
  rw [hH.nontrivialAdjointWeights_eq_empty_iff,
    l.parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot
      hH.geometricallyConnected]

/-- A cocharacter of a reductive group has no nontrivial adjoint weights exactly when it has no
positive adjoint weights. -/
theorem nontrivialAdjointWeights_eq_empty_iff_forall_pos (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) :
    Derivation.nontrivialAdjointWeights
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) = ∅ ↔
      ∀ n : ℤ, 0 < n → Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  have := hH.smooth
  -- The opposite cocharacter has the same Levi subgroup and the opposite weights.
  rw [← l.leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
      hH.geometricallyConnected, ← leviDefiningHopfIdeal_oppositeCocharacter,
    l.oppositeCocharacter.leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
      hH.geometricallyConnected, hH.nontrivialAdjointWeights_eq_empty_iff_forall_neg]
  simp only [BialgHom.adjointWeightSpace_oppositeCocharacter]
  exact ⟨fun h n hn ↦ by simpa only [neg_neg] using h (-n) (neg_neg_of_pos hn),
    fun h n hn ↦ h (-n) (neg_pos.mpr hn)⟩

/-- *A cocharacter of a reductive group has trivial dynamic unipotent subgroup exactly when its
dynamic parabolic is the whole group.* The implication from the parabolic to the unipotent subgroup
is {name}`unipotentDefiningHopfIdeal_eq_augmentation`; the converse holds because a cocharacter with
no positive adjoint weights has no nontrivial ones. -/
theorem unipotentDefiningHopfIdeal_eq_augmentation_iff (hH : reductiveCommHopfAlgProperty k H)
    (l : H →ₐc[k] LaurentPolynomial k) :
    l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔
      parabolicDefiningHopfIdeal l = ⊥ := by
  rw [l.unipotentDefiningHopfIdeal_eq_augmentation_iff_forall_pos_adjointWeightSpace_eq_bot,
    ← hH.nontrivialAdjointWeights_eq_empty_iff_forall_pos,
    hH.nontrivialAdjointWeights_eq_empty_iff]

/-- *A cocharacter of a reductive group is central exactly when its dynamic unipotent subgroup is
trivial*: $`U(\lambda)` is trivial if and only if the dynamic Levi subgroup $`Z(\lambda)` is the
whole group. -/
theorem unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_eq_bot
    (hH : reductiveCommHopfAlgProperty k H) (l : H →ₐc[k] LaurentPolynomial k) :
    l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔ leviDefiningHopfIdeal l = ⊥ :=
  (hH.unipotentDefiningHopfIdeal_eq_augmentation_iff l).trans
    (hH.leviDefiningHopfIdeal_eq_bot_iff l).symm

/-- *A reductive closed subgroup through which a cocharacter factors meets the dynamic unipotent
subgroup trivially exactly when it centralizes the cocharacter.* Let $`L` be the closed subgroup of
$`G` cut out by {lean}`I`, and let $`\lambda` be a cocharacter of $`G` that factors through $`L`. If
$`L` is reductive, then $`L \cap U_G(\lambda)` is trivial if and only if
$`L \subseteq Z_G(\lambda)`. In particular, a reductive complement of $`U_G(\lambda)` in the dynamic
parabolic $`P_G(\lambda)` through which $`\lambda` factors is contained in $`Z_G(\lambda)`. The
ambient group $`G` need not be reductive or smooth. -/
theorem sup_unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_le
    {I : HopfIdeal k H}
    (hI : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    {l : H →ₐc[k] LaurentPolynomial k} (hl : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    I ⊔ l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔
      leviDefiningHopfIdeal l ≤ I := by
  rw [← BialgHom.comapOfSurjective_unipotentDefiningHopfIdeal_liftBialgHom I l hl,
    ← HopfIdeal.comapOfSurjective_augmentation (Bialgebra.Quotient.mkBialgHom I.toIdeal)
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal),
    HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff,
    hI.unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_eq_bot,
    BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective _
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal),
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom,
    HopfIdeal.map_eq_bot_iff_le_ker _ _ (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal),
    HopfIdeal.kerOfSurjective_mkBialgHom]

/-- *The adjoint weights of a cocharacter of a reductive group are never all of one sign*: it
has a negative adjoint weight exactly when it has a positive one. -/
theorem exists_neg_adjointWeightSpace_ne_bot_iff_exists_pos
    (hH : reductiveCommHopfAlgProperty k H) (l : H →ₐc[k] LaurentPolynomial k) :
    (∃ n : ℤ, n < 0 ∧ Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) ≠ ⊥) ↔
      ∃ n : ℤ, 0 < n ∧ Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) ≠ ⊥ := by
  have h := not_congr ((hH.nontrivialAdjointWeights_eq_empty_iff_forall_neg l).symm.trans
    (hH.nontrivialAdjointWeights_eq_empty_iff_forall_pos l))
  push Not at h
  exact h

variable {X : Type w} [CommGroup X]

/-- *In a reductive group, a cocharacter of a diagonalizable subgroup $`D(X)` that pairs
nonnegatively with every nontrivial adjoint weight of $`D(X)` pairs to zero with all of them.* For
a split maximal torus this says that the roots do not lie in a half-space unless they lie in its
boundary hyperplane. -/
theorem forall_pairing_nonneg_iff_forall_pairing_eq_zero (hH : reductiveCommHopfAlgProperty k H)
    (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    (∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 := by
  have := hH.smooth
  rw [← BialgHom.parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff hH.geometricallyConnected,
    ← BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff hH.geometricallyConnected,
    hH.leviDefiningHopfIdeal_eq_bot_iff]

/-- *In a reductive group, the dynamic unipotent subgroup of a cocharacter of a diagonalizable
subgroup $`D(X)` is trivial exactly when the cocharacter pairs to zero with every nontrivial adjoint
weight of $`D(X)`.* For a split maximal torus this says that $`U(\lambda)` is trivial exactly when
$`\lambda` is orthogonal to every root. -/
theorem unipotentDefiningHopfIdeal_cocharacter_eq_augmentation_iff
    (hH : reductiveCommHopfAlgProperty k H) (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 := by
  have := hH.smooth
  rw [hH.unipotentDefiningHopfIdeal_eq_augmentation_iff_leviDefiningHopfIdeal_eq_bot,
    BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff hH.geometricallyConnected]

/-- *In a reductive group, a cocharacter of a diagonalizable subgroup $`D(X)` is negative on some
nontrivial adjoint weight of $`D(X)` exactly when it is positive on some nontrivial adjoint
weight.* For a split maximal torus this says that a cocharacter is negative on some root exactly
when it is positive on some root. -/
theorem exists_pairing_neg_iff_exists_pairing_pos (hH : reductiveCommHopfAlgProperty k H)
    (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    (∃ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ < 0) ↔
      ∃ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < DiagonalizableGroup.pairing χ ψ := by
  have h₁ := hH.forall_pairing_nonneg_iff_forall_pairing_eq_zero π ψ
  have h₂ := hH.forall_pairing_nonneg_iff_forall_pairing_eq_zero π ψ⁻¹
  simp only [DiagonalizableGroup.pairing_inv_right, neg_nonneg, neg_eq_zero] at h₂
  have h := not_congr (h₁.trans h₂.symm)
  push Not at h
  exact h

end Lie

end TauCeti.reductiveCommHopfAlgProperty
