/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Abelianization
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction and corestriction in Tate degree $`-2` on the abelianization

For a finite group $`G` and trivial coefficients $`A`, degree $`-2` Tate cohomology is
$`H_{\mathrm{Tate}}^{-2}(G, A) \simeq G^{\mathrm{ab}} \otimes A`
({name}`TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial`). This file identifies the two
change-of-group maps in this degree under that identification:

* restriction to a subgroup $`S \le G`,
  $`H_{\mathrm{Tate}}^{-2}(G, A) \to H_{\mathrm{Tate}}^{-2}(S, A)`, is the group-theoretic transfer
  (Verlagerung) $`G^{\mathrm{ab}} \to S^{\mathrm{ab}}`, tensored with $`A`;
* corestriction along a homomorphism $`f : H \to G`,
  $`H_{\mathrm{Tate}}^{-2}(H, A) \to H_{\mathrm{Tate}}^{-2}(G, A)`, is
  {name}`Group.Abelianization.map` applied to $`f`, tensored with $`A`.

Together they make the identification
$`H_{\mathrm{Tate}}^{-2}(G, A) \simeq G^{\mathrm{ab}} \otimes A` natural in the group: a statement
about restriction or corestriction in Tate degree $`-2` can be transported to the corresponding
statement about the Verlagerung or {name}`Group.Abelianization.map`. For $`A = \mathbb{Z}`, these
are the compatibilities of the identification
$`H_{\mathrm{Tate}}^{-2}(G, \mathbb{Z}) \simeq G^{\mathrm{ab}}` with restriction and corestriction
that the reciprocity isomorphism $`G^{\mathrm{ab}} \simeq H_{\mathrm{Tate}}^{0}(G, C)` inherits.

## Main results

* {forward}`TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial_HNegTwoRes`: restriction in
  degree $`-2` is the Verlagerung.
* {forward}`TauCeti.TateCohomology.HNegTwoAddEquivTensorOfIsTrivial_HNegTwoCor`: corestriction in
  degree $`-2` is the map induced on abelianizations.
* {forward}`TauCeti.TateCohomology.HNegTwoAddEquivAbelianization_map`: with integral coefficients,
  Tate cohomology along an isomorphism of finite groups is, in degree $`-2`, the induced isomorphism
  of abelianizations.

## References

* J.-P. Serre, _Local Fields_, Chapter VII, §8 and Chapter XI, §3.
* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §§4–5.
-/

public noncomputable section

universe u

open CategoryTheory Rep Finsupp
open scoped TensorProduct

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

section Restriction

variable (S : Subgroup G) (A : Rep k G)

attribute [local instance] Subgroup.fintypeOfFinite

/-- *Restriction in Tate degree $`-2` is the Verlagerung.* For a subgroup {lean}`S` of a finite
group {lean}`G` and trivial coefficients {lean}`A`, restriction
$`H_{\mathrm{Tate}}^{-2}(G, A) \to H_{\mathrm{Tate}}^{-2}(S, A)` becomes
$`V \otimes id : G^{\mathrm{ab}} \otimes A \to S^{\mathrm{ab}} \otimes A` under the identifications
$`H_{\mathrm{Tate}}^{-2} \simeq (-)^{\mathrm{ab}} \otimes A`, where {name}`V` is
{lean}`Group.Abelianization.transfer S`.
-/
@[simp]
theorem HNegTwoAddEquivTensorOfIsTrivial_HNegTwoRes [A.IsTrivial] (x : tateCohomology A (-2)) :
    HNegTwoAddEquivTensorOfIsTrivial (res S.subtype A) (HNegTwoRes A S x) =
      LinearMap.rTensor A (AddMonoidHom.toIntLinearMap
        (Group.Abelianization.transfer S).toAdditive)
        (HNegTwoAddEquivTensorOfIsTrivial A x) := by
  rw [HNegTwoAddEquivTensorOfIsTrivial_apply,
    HNegTwoAddEquivTensorOfIsTrivial_apply,
    HNegTwoRes_comp_isoGroupHomology_hom_apply]
  convert TauCeti.groupHomology.H1AddEquivOfIsTrivial_transfer S A
    ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).hom.app A x) using 1

end Restriction

/-- *Corestriction in Tate degree $`-2` is the map induced on abelianizations.* For a homomorphism
{lean}`f : H →* G` of finite groups and trivial coefficients {lean}`A`, corestriction
$`H_{\mathrm{Tate}}^{-2}(H, A) \to H_{\mathrm{Tate}}^{-2}(G, A)` becomes
{name}`Group.Abelianization.map` of $`f` tensored with the identity,
$`H^{\mathrm{ab}} \otimes A \to G^{\mathrm{ab}} \otimes A`, under the identifications
$`H_{\mathrm{Tate}}^{-2} \simeq (-)^{\mathrm{ab}} \otimes A`. -/
@[simp]
theorem HNegTwoAddEquivTensorOfIsTrivial_HNegTwoCor {H : Type u} [Group H] [Fintype H]
    (A : Rep k G) [A.IsTrivial] (f : H →* G) (y : tateCohomology (res f A) (-2)) :
    HNegTwoAddEquivTensorOfIsTrivial A (HNegTwoCor A f y) =
      LinearMap.rTensor A (AddMonoidHom.toIntLinearMap (Group.Abelianization.map f).toAdditive)
        (HNegTwoAddEquivTensorOfIsTrivial (res f A) y) := by
  rw [HNegTwoAddEquivTensorOfIsTrivial_apply,
    HNegTwoAddEquivTensorOfIsTrivial_apply,
    HNegTwoCor_comp_isoGroupHomology_hom_apply]
  convert TauCeti.groupHomology.H1AddEquivOfIsTrivial_map f (𝟙 (Rep.res f A))
    ((_root_.TateCohomology.isoGroupHomology (-2) 1 rfl).hom.app (res f A) y) using 1
  rw [LinearMap.rTensor_def, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id]
  congr 1

section TrivialInt

variable {G : Type} [Group G] [Fintype G]

attribute [local instance] Subgroup.fintypeOfFinite

/-- Under the integral degree-$`-2` identification, restriction to a subgroup is the
group-theoretic transfer. -/
@[simp]
theorem HNegTwoAddEquivAbelianization_HNegTwoRes (S : Subgroup G)
    (x : tateCohomology (Rep.trivial ℤ G ℤ) (-2)) :
    TensorProduct.rid ℤ (Additive (Group.Abelianization S))
        (HNegTwoAddEquivTensorOfIsTrivial
          (Rep.res S.subtype (Rep.trivial ℤ G ℤ))
          (HNegTwoRes (Rep.trivial ℤ G ℤ) S x)) =
      (Group.Abelianization.transfer S).toAdditive
        (HNegTwoAddEquivAbelianization x) := by
  rw [HNegTwoAddEquivTensorOfIsTrivial_HNegTwoRes,
    LinearMap.rid_rTensor_apply, HNegTwoAddEquivAbelianization_apply,
    AddMonoidHom.coe_toIntLinearMap]

/-- Under the integral degree-$`-2` identification, corestriction along a homomorphism is the
map that it induces on abelianizations. -/
@[simp]
theorem HNegTwoAddEquivAbelianization_HNegTwoCor {H : Type} [Group H] [Fintype H]
    (f : H →* G)
    (y : tateCohomology (Rep.res f (Rep.trivial ℤ G ℤ)) (-2)) :
    HNegTwoAddEquivAbelianization
        (HNegTwoCor (Rep.trivial ℤ G ℤ) f y) =
      (Group.Abelianization.map f).toAdditive
        (TensorProduct.rid ℤ (Additive (Group.Abelianization H))
          (HNegTwoAddEquivTensorOfIsTrivial
            (Rep.res f (Rep.trivial ℤ G ℤ)) y)) := by
  rw [HNegTwoAddEquivAbelianization_apply,
    HNegTwoAddEquivTensorOfIsTrivial_HNegTwoCor,
    LinearMap.rid_rTensor_apply, AddMonoidHom.coe_toIntLinearMap]

/-- *The integral degree-$`-2` identification is natural along isomorphisms of groups*: Tate
cohomology along an isomorphism {lean}`e : G ≃* H` of finite groups, with integral coefficients, is
the isomorphism $`G^{\mathrm{ab}} \simeq H^{\mathrm{ab}}` induced by {lean}`e` in degree $`-2`. -/
@[simp]
theorem HNegTwoAddEquivAbelianization_map {H : Type} [Group H] [Fintype H] (e : G ≃* H)
    (x : tateCohomology (Rep.trivial ℤ G ℤ) (-2)) :
    HNegTwoAddEquivAbelianization
        (TateCohomology.map _ (Rep.isIntertwiningMap_trivial ℤ (e : G →* H)).toRes (-2) x) =
      e.abelianizationCongr.toAdditive (HNegTwoAddEquivAbelianization x) := by
  have hφ : Representation.IsIntertwiningMap.toRes
      (Rep.isIntertwiningMap_trivial ℤ (e : G →* H)) =
        𝟙 (Rep.res (e : G →* H) (Rep.trivial ℤ H ℤ)) := by
    ext
    simp only [Representation.IsIntertwiningMap.toRes_hom_toLinearMap]
    rfl
  have hm : TateCohomology.map _ (Rep.isIntertwiningMap_trivial ℤ (e : G →* H)).toRes (-2) =
      HNegTwoCor (Rep.trivial ℤ H ℤ) (e : G →* H) := by
    -- The sources agree definitionally, but rewriting cannot unfold the restricted trivial
    -- representation inside `tateCohomologyFunctor`; compose the comparison squares as terms.
    exact (cancel_mono (negSuccIso (Rep.trivial ℤ H ℤ) 1).hom).1 <|
      (map_comp_negSuccIso_hom (Rep.isIntertwiningMap_trivial ℤ (e : G →* H)).toRes 1).trans
        (by
          rw [hφ]
          simpa only [HNegTwoCor_eq_negSuccCor, Rep.res, Rep.resFunctor, Rep.trivial,
            Representation.trivial, MonoidHom.one_comp] using
            (negSuccCor_comp_negSuccIso_hom (Rep.trivial ℤ H ℤ) (e : G →* H) 1).symm)
  exact (congrArg (fun f : tateCohomology (Rep.trivial ℤ G ℤ) (-2) ⟶
    tateCohomology (Rep.trivial ℤ H ℤ) (-2) ↦ HNegTwoAddEquivAbelianization (f x)) hm).trans
      (by
        convert HNegTwoAddEquivAbelianization_HNegTwoCor (e : G →* H) x using 1
        rw [HNegTwoAddEquivAbelianization_apply]
        simp only [Rep.res, Rep.trivial, Representation.trivial, MonoidHom.one_comp]
        rfl)

end TrivialInt

end TauCeti.TateCohomology
