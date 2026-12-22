/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
public import TauCeti.Algebra.TensorProduct.Galois
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois-fixed characters are defined over the ground field

Let $`L / k` be a Galois extension, possibly of infinite degree, and $`A` a bialgebra over $`k`. The
group $`L \simeq_{k\text{-alg}} L` acts on the group-like elements of the scalar extension
$`L \otimes_{k} A` through the scalar factor. A group-like element of $`A` extends to the group-like
element $`1 \otimes g`, which is fixed by this action. Conversely, a fixed group-like element of
$`L \otimes_{k} A` is a fixed tensor, so it is $`1 \otimes a` for some $`a \in A`
({name}`TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq`), and $`a` is
group-like because being group-like descends along the faithfully flat extension $`k \to L`
({name}`TauCeti.isGroupLikeElem_one_tmul_iff`).

For the coordinate Hopf algebra $`A` of an affine group $`G` over $`k`, the group-like elements are
the characters of $`G` defined over $`k`. So the characters of $`G` over $`k` are exactly the
characters over $`L` fixed by $`\operatorname{Gal}(L / k)`. No finiteness, smoothness or
commutativity hypothesis on $`A` is needed for this. Over a perfect field the algebraic closure is a
Galois extension, which gives the description of rational characters as Galois-fixed geometric
characters in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Rational`.

## Main declarations

* {forward}`TauCeti.exists_groupLikeBaseChange_eq_iff_forall_smul_eq`: a group-like element of
  $`L \otimes_{k} A` is the scalar extension of one of $`A` exactly when it is fixed by
  $`L \simeq_{k\text{-alg}} L`.
* {forward}`TauCeti.groupLikeEquivFixedPoints`: for a Hopf algebra $`A`, the group-like elements
  of $`A` are multiplicatively equivalent, by scalar extension, to the fixed group-like elements of
  $`L \otimes_{k} A`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Appendix A.64 (Galois descent of vector spaces) and §12.c.
* A. Borel, _Linear Algebraic Groups_, 2nd ed. (1991), §AG.14 and §8.12.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]

/-- *Galois-fixed characters are defined over the ground field.* For a Galois extension $`L / k`, a
group-like element of $`L \otimes_{k} A` is the scalar extension $`1 \otimes g` of a group-like
element $`g` of {lean}`A` if and only if it is fixed by every automorphism of {lean}`L` over
{lean}`k`. -/
theorem exists_groupLikeBaseChange_eq_iff_forall_smul_eq [Ring A] [Bialgebra k A]
    (χ : GroupLike L (L ⊗[k] A)) :
    (∃ g : GroupLike k A, groupLikeBaseChange g = χ) ↔ ∀ σ : L ≃ₐ[k] L, σ • χ = χ := by
  constructor
  · rintro ⟨g, rfl⟩ σ
    apply GroupLike.val_injective
    rw [ScalarAut.val_smul, val_groupLikeBaseChange, ScalarAut.smul_tmul, map_one]
  · intro hχ
    obtain ⟨a, ha⟩ :=
      (GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq χ.val).mp fun σ ↦ by
        rw [ScalarAut.tensorProductMap_eq_smul, ← ScalarAut.val_smul, hχ σ]
    have hga : IsGroupLikeElem k a :=
      (isGroupLikeElem_one_tmul_iff (K := L) a).mp (ha ▸ χ.isGroupLikeElem_val)
    exact ⟨⟨a, hga⟩, GroupLike.val_injective ((val_groupLikeBaseChange _).trans ha)⟩

variable (L) in
/-- For a Galois extension $`L / k` and a Hopf algebra {lean}`A` over {lean}`k`, scalar extension
identifies the group-like elements of {lean}`A` with the group-like elements of $`L \otimes_{k} A`
fixed by {lean}`L ≃ₐ[k] L`. -/
noncomputable def groupLikeEquivFixedPoints [Ring A] [HopfAlgebra k A] :
    GroupLike k A ≃* FixedPoints.subgroup (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] A)) :=
  MulEquiv.ofBijective
    ((groupLikeBaseChange (R := k) (K := L) (A := A)).codRestrict _ fun g ↦
      (FixedPoints.mem_subgroup _ _ _).mpr <|
        (exists_groupLikeBaseChange_eq_iff_forall_smul_eq _).mp ⟨g, rfl⟩)
    ⟨fun _ _ h ↦ groupLikeBaseChange_injective (congrArg Subtype.val h), fun χ ↦
      let ⟨g, hg⟩ := (exists_groupLikeBaseChange_eq_iff_forall_smul_eq χ.val).mpr
        ((FixedPoints.mem_subgroup _ _ _).mp χ.property)
      ⟨g, Subtype.ext hg⟩⟩

/-- The identification of group-like elements with fixed group-like elements of the scalar
extension is scalar extension. -/
@[simp]
theorem coe_groupLikeEquivFixedPoints_apply [Ring A] [HopfAlgebra k A] (g : GroupLike k A) :
    (groupLikeEquivFixedPoints L g : GroupLike L (L ⊗[k] A)) = groupLikeBaseChange g :=
  (rfl)

/-- The inverse of {name}`TauCeti.groupLikeEquivFixedPoints` descends a fixed group-like element of
the scalar extension to the group-like element whose scalar extension it is. -/
@[simp]
theorem groupLikeBaseChange_groupLikeEquivFixedPoints_symm [Ring A] [HopfAlgebra k A]
    (χ : FixedPoints.subgroup (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] A))) :
    groupLikeBaseChange ((groupLikeEquivFixedPoints L).symm χ) =
      (χ : GroupLike L (L ⊗[k] A)) := by
  rw [← coe_groupLikeEquivFixedPoints_apply, MulEquiv.apply_symm_apply]

end TauCeti
