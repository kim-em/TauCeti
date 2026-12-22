/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.ClosedImmersion
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.WeaklyFiniteType
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.LocallyClosed
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Chart
public import TauCeti.RingTheory.Huber.TensorProduct.Multiplication
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal of an adic space over affinoid charts

Let $`(A, A^+) \to (B, B^+)` be an adic morphism of complete Hausdorff sheafy Huber pairs whose
completed tensor square $`(B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+)` is sheafy, so that
$`\operatorname{Spa}` of it is the fibre product
$`\operatorname{Spa}(B, B^+) \times_{\operatorname{Spa}(A, A^+)} \operatorname{Spa}(B, B^+)`
({name}`TauCeti.AdicSpace.affinoid_isPullback`). The diagonal of
$`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` is $`\operatorname{Spa}` of
the multiplication morphism $`(B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+) \to (B, B^+)`
({name}`TauCeti.Huber.Pair.completedTensor.mul`), a quotient mapping of Huber pairs with closed
kernel. Hence the diagonal is a closed immersion
({name}`TauCeti.AdicSpace.isClosedImmersion_comapOfPair_of_isQuotientMapping`).

The same holds over affinoid charts of an arbitrary morphism. If $`f : X \longrightarrow S` is given
on charts $`U \cong \operatorname{Spa}(B, B^+)` of $`X` and $`W \cong \operatorname{Spa}(A, A^+)` of
$`S` by an adic morphism of Huber pairs with sheafy completed tensor square, and
{name}`CategoryTheory.IsPullback` $`p, q, f, f` is any fibre product square, then the diagonal
$`X \longrightarrow Z` restricts to a closed immersion
$`U \longrightarrow p^{-1}(U) \cap q^{-1}(U)`: the open $`p^{-1}(U) \cap q^{-1}(U)` of $`Z` is
$`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+))`
({name}`TauCeti.AdicSpace.restrictInfIsoCompletedTensor`), and the restricted diagonal is
$`\operatorname{Spa}` of the multiplication morphism.

Globally, let $`f : X \longrightarrow S` be locally of weakly finite type with $`X` locally stably
sheafy. Every point of $`X` lies in a chart $`U \cong \operatorname{Spa}(B, B^+)` of $`f` with $`B`
stably sheafy
({name}`TauCeti.AdicSpace.LocallyOfWeaklyFiniteType.exists_completeAffinoidOpen_isStablySheafyRing`),
and then $`(B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+)` is sheafy because it is topologically of
finite type over $`B`. So the diagonal is a closed immersion into the open union of the chart
products $`p^{-1}(U) \cap q^{-1}(U)`, that is, a locally closed immersion
({name}`TauCeti.PreAdicSpace.IsLocallyClosedImmersion`). It need not be a closed immersion into all
of $`Z`, for instance for two closed discs glued along their open unit subdiscs.

## Main results

* {forward}`TauCeti.AdicSpace.affinoid_isPullback_lift_id_id`: the diagonal of
  $`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` into
  $`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+))` is $`\operatorname{Spa}` of
  the multiplication morphism.
* {forward}`TauCeti.AdicSpace.isClosedImmersion_diagonal_comapOfPair`: the diagonal of
  $`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` is a closed immersion.
* {forward}`TauCeti.AdicSpace.isClosedImmersion_liftRestrict_lift_id_id`: for any fibre product
  square of $`f` with itself, the diagonal restricted over an affinoid chart of $`f` is a closed
  immersion into the corresponding chart product.
* {forward}`TauCeti.AdicSpace.isLocallyClosedImmersion_lift_id_id`,
  {forward}`TauCeti.AdicSpace.isLocallyClosedImmersion_diagonal`: the diagonal of a morphism locally
  of weakly finite type out of a locally stably sheafy adic space is a locally closed immersion.

## References

* R. Huber, _Étale cohomology of rigid analytic varieties and adic spaces_, Aspects of
  Mathematics E30 (1996), §1.2, Proposition 1.2.2, and (1.4.1).
* B. Zavyalov, _Quotients of admissible formal schemes and adic spaces by finite groups_,
  arXiv:2102.02762v2,
  Appendix B.7, Lemma B.7.3 and its proof.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AdicSpace

open Huber

universe u

section Multiplication

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  [Algebra A B] [IsAdicHom (algebraMap A B)] {T : Pair B}

/-- $`\operatorname{Spa}` of the multiplication morphism is a section of $`\operatorname{Spa}` of
the left coprojection
$`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+)) \longrightarrow \operatorname{Spa}(B, B^+)`.
-/
@[reassoc (attr := simp)]
theorem comapOfPair_mul_comp_inl (hT : IsSheafyForEveryPresentation T.plus)
    (hTT : IsSheafyForEveryPresentation (T.completedTensor A T).plus) :
    comapOfPair hTT hT (Pair.completedTensor.mul A T) ≫
        comapOfPair hT hTT (Pair.completedTensor.inl A T T) = 𝟙 _ := by
  rw [← comapOfPair_comp, Pair.completedTensor.mul_comp_inl, comapOfPair_id]

/-- $`\operatorname{Spa}` of the multiplication morphism is a section of $`\operatorname{Spa}` of
the right coprojection
$`\operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+)) \longrightarrow \operatorname{Spa}(B, B^+)`.
-/
@[reassoc (attr := simp)]
theorem comapOfPair_mul_comp_inr (hT : IsSheafyForEveryPresentation T.plus)
    (hTT : IsSheafyForEveryPresentation (T.completedTensor A T).plus) :
    comapOfPair hTT hT (Pair.completedTensor.mul A T) ≫
        comapOfPair hT hTT (Pair.completedTensor.inr A T T) = 𝟙 _ := by
  rw [← comapOfPair_comp, Pair.completedTensor.mul_comp_inr, comapOfPair_id]

/-- $`\operatorname{Spa}` of the multiplication morphism
$`(B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+) \to (B, B^+)` is a closed immersion
$`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+))`.
-/
theorem isClosedImmersion_comapOfPair_mul (hT : IsSheafyForEveryPresentation T.plus)
    (hTT : IsSheafyForEveryPresentation (T.completedTensor A T).plus) :
    PreAdicSpace.IsClosedImmersion (comapOfPair hTT hT (Pair.completedTensor.mul A T)).hom :=
  isClosedImmersion_comapOfPair_of_isQuotientMapping hTT hT
    (Pair.completedTensor.isQuotientMapping_mul A T) (Pair.completedTensor.isClosed_ker_mul A T)

end Multiplication

section Diagonal

variable {A B : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  [Algebra A B] [IsAdicHom (algebraMap A B)]
  {S : Pair A} {T : Pair B}

/-- *The affinoid diagonal is $`\operatorname{Spa}` of multiplication.* For an adic morphism
$`f : (A, A^+) \to (B, B^+)` of sheafy complete Hausdorff Huber pairs with sheafy completed tensor
square, the diagonal
$`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}((B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+))`
of the fibre product square of {name}`affinoid_isPullback` is $`\operatorname{Spa}` of the
multiplication morphism. -/
theorem affinoid_isPullback_lift_id_id (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus)
    (hTT : IsSheafyForEveryPresentation (T.completedTensor A T).plus) (f : Pair.Hom S T)
    (hf : f.toRingHom = algebraMap A B) :
    (affinoid_isPullback hS hT hT hTT f f hf hf).lift (𝟙 _) (𝟙 _) rfl =
      comapOfPair hTT hT (Pair.completedTensor.mul A T) :=
  (affinoid_isPullback hS hT hT hTT f f hf hf).hom_ext (by simp) (by simp)

/-- *The diagonal of an affinoid adic morphism is a closed immersion.* For an adic morphism
$`f : (A, A^+) \to (B, B^+)` of sheafy complete Hausdorff Huber pairs whose completed tensor square
$`(B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+)` is sheafy, the diagonal of
$`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)` is a closed immersion. -/
theorem isClosedImmersion_diagonal_comapOfPair (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus)
    (hTT : IsSheafyForEveryPresentation (T.completedTensor A T).plus) (f : Pair.Hom S T)
    (hf : f.toRingHom = algebraMap A B) [HasPullback (comapOfPair hS hT f) (comapOfPair hS hT f)] :
    PreAdicSpace.IsClosedImmersion (pullback.diagonal (comapOfPair hS hT f)).hom := by
  have hpull := affinoid_isPullback hS hT hT hTT f f hf hf
  -- the diagonal is `Spa` of multiplication followed by the comparison with `pullback`
  have hdiag : pullback.diagonal (comapOfPair hS hT f) =
      comapOfPair hTT hT (Pair.completedTensor.mul A T) ≫ hpull.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  rw [hdiag, ObjectProperty.FullSubcategory.comp_hom,
    MorphismProperty.cancel_right_of_respectsIso (@PreAdicSpace.IsClosedImmersion.{u})]
  exact isClosedImmersion_comapOfPair_mul hT hTT

end Diagonal

section Chart

variable {A B : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  [Algebra A B] [IsAdicHom (algebraMap A B)]
  {Z X S : AdicSpace.{u}} {SA : Pair A} {TB : Pair B}
  {hSA : IsSheafyForEveryPresentation SA.plus} {hTB : IsSheafyForEveryPresentation TB.plus}
  {φ : Pair.Hom SA TB} {W : Opens S.obj} {U : Opens X.obj}
  {eW : S.restrict W ≅ ofPair SA hSA} {eU : X.restrict U ≅ ofPair TB hTB}
  {p q : Z ⟶ X} {f : X ⟶ S}

/-- The diagonal $`X \longrightarrow Z` of a fibre product square {lean}`IsPullback p q f f` maps an
open {lean}`U` of {lean}`X` into $`p^{-1}(U) \cap q^{-1}(U)`. -/
theorem le_map_lift_id_id (hs : IsPullback p q f f) (U : Opens X.obj) :
    U ≤ (Opens.map (hs.lift (𝟙 X) (𝟙 X) rfl).hom.base).obj
      ((Opens.map p.hom.base).obj U ⊓ (Opens.map q.hom.base).obj U) := by
  intro x hx
  have hp : p.hom.base ((hs.lift (𝟙 X) (𝟙 X) rfl).hom.base x) = x := by
    simp [← comp_hom_base_apply]
  have hq : q.hom.base ((hs.lift (𝟙 X) (𝟙 X) rfl).hom.base x) = x := by
    simp [← comp_hom_base_apply]
  exact Opens.mem_map.mpr ⟨Opens.mem_map.mpr (by rwa [hp]), Opens.mem_map.mpr (by rwa [hq])⟩

/-- *The diagonal over an affinoid chart is $`\operatorname{Spa}` of multiplication.* Let
{lean}`IsPullback p q f f` be a fibre product square, and let {lean}`f` be given on charts
$`U \cong \operatorname{Spa}(B, B^+)` of {lean}`X` and $`W \cong \operatorname{Spa}(A, A^+)` of
{lean}`S` by an adic morphism of Huber pairs {lean}`φ` with sheafy completed tensor square. Then the
diagonal $`X \longrightarrow Z`, restricted to $`U \longrightarrow p^{-1}(U) \cap q^{-1}(U)` and
read through {name}`restrictInfIsoCompletedTensor`, is $`\operatorname{Spa}` of the multiplication
morphism. -/
theorem liftRestrict_lift_id_id_comp_restrictInfIsoCompletedTensor_hom (hs : IsPullback p q f f)
    (hTT : IsSheafyForEveryPresentation (TB.completedTensor A TB).plus)
    (hφ : φ.toRingHom = algebraMap A B)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W) :
    liftRestrict (hs.lift (𝟙 X) (𝟙 X) rfl) (le_map_lift_id_id hs U) ≫
        (restrictInfIsoCompletedTensor hs hTT hφ hφ hf hf).hom =
      eU.hom ≫ comapOfPair hTT hTB (Pair.completedTensor.mul A TB) := by
  -- both sides are morphisms into the chart fibre product, compared on the two projections
  have hpull := isPullback_comapOfPair_completedTensor_of_iso hTT hφ hφ hf hf
  -- the restricted diagonal is a section of both restricted projections
  apply hpull.hom_ext
  · rw [Category.assoc, restrictInfIsoCompletedTensor_hom_inl,
      liftRestrict_comp_liftRestrict_eq_id _ _ (hs.lift_fst _ _ _), Category.assoc,
      comapOfPair_mul_comp_inl_assoc, Iso.hom_inv_id]
  · rw [Category.assoc, restrictInfIsoCompletedTensor_hom_inr,
      liftRestrict_comp_liftRestrict_eq_id _ _ (hs.lift_snd _ _ _), Category.assoc,
      comapOfPair_mul_comp_inr_assoc, Iso.hom_inv_id]

/-- *The diagonal is a closed immersion over affinoid charts.* Let {lean}`IsPullback p q f f` be a
fibre product square in {name}`AdicSpace`, and let {lean}`f` be given on charts
$`U \cong \operatorname{Spa}(B, B^+)` of {lean}`X` and $`W \cong \operatorname{Spa}(A, A^+)` of
{lean}`S` by an adic morphism of Huber pairs with sheafy completed tensor square
$`(B, B^+) \mathbin{\widehat{\otimes}}_A (B, B^+)`. Then the diagonal $`X \longrightarrow Z`
restricts to a closed immersion $`U \longrightarrow p^{-1}(U) \cap q^{-1}(U)`. -/
theorem isClosedImmersion_liftRestrict_lift_id_id (hs : IsPullback p q f f)
    (hTT : IsSheafyForEveryPresentation (TB.completedTensor A TB).plus)
    (hφ : φ.toRingHom = algebraMap A B)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W) :
    PreAdicSpace.IsClosedImmersion
      (liftRestrict (hs.lift (𝟙 X) (𝟙 X) rfl) (le_map_lift_id_id hs U)).hom := by
  have h := congrArg InducedCategory.Hom.hom
    (liftRestrict_lift_id_id_comp_restrictInfIsoCompletedTensor_hom hs hTT hφ hf)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at h
  rw [← MorphismProperty.cancel_right_of_respectsIso (@PreAdicSpace.IsClosedImmersion.{u}) _
    (restrictInfIsoCompletedTensor hs hTT hφ hφ hf hf).hom.hom, h,
    MorphismProperty.cancel_left_of_respectsIso (@PreAdicSpace.IsClosedImmersion.{u})]
  exact isClosedImmersion_comapOfPair_mul hTB hTT

end Chart

section LocallyClosed

variable {Z X S : AdicSpace.{u}} {p q : Z ⟶ X} {f : X ⟶ S}

/-- The diagonal $`\Delta : X \longrightarrow Z` of a fibre product square restricts over
$`p^{-1}(U) \cap q^{-1}(U)` to its restriction $`U \longrightarrow p^{-1}(U) \cap q^{-1}(U)`,
because $`\Delta^{-1}(p^{-1}(U) \cap q^{-1}(U)) = U`. -/
private theorem isClosedImmersion_restrictPreimage_lift_id_id_iff (hs : IsPullback p q f f)
    (U : Opens X.obj) :
    PreAdicSpace.IsClosedImmersion ((hs.lift (𝟙 X) (𝟙 X) rfl).hom.restrictPreimage
        ((Opens.map p.hom.base).obj U ⊓ (Opens.map q.hom.base).obj U)) ↔
      PreAdicSpace.IsClosedImmersion
        (liftRestrict (hs.lift (𝟙 X) (𝟙 X) rfl) (le_map_lift_id_id hs U)).hom := by
  let Δ := hs.lift (𝟙 X) (𝟙 X) rfl
  have hp (y : X.obj) : p.hom.base (Δ.hom.base y) = y := by simp [Δ, ← comp_hom_base_apply]
  have hq (y : X.obj) : q.hom.base (Δ.hom.base y) = y := by simp [Δ, ← comp_hom_base_apply]
  refine PreAdicSpace.Hom.prop_restrictPreimage_iff_of_isOpenImmersion Δ.hom _
    (@PreAdicSpace.IsClosedImmersion.{u}) _ (X.ofRestrict U).hom (Z.ofRestrict _).hom
    (range_ofRestrict Z _) ?_ (congrArg InducedCategory.Hom.hom (liftRestrict_ofRestrict Δ _))
  rw [range_ofRestrict]
  ext y
  exact ⟨fun hy ↦ ⟨Opens.mem_map.mpr ((hp y).symm ▸ hy), Opens.mem_map.mpr ((hq y).symm ▸ hy)⟩,
    fun hy ↦ hp y ▸ Opens.mem_map.mp hy.1⟩

/-- Over a complete affinoid chart $`U \cong \operatorname{Spa}(B, B^+)` of {lean}`f` with $`B`
stably sheafy, on which {lean}`f` is induced by a morphism of Huber pairs topologically of finite
type, the diagonal restricts to a closed immersion $`U \longrightarrow p^{-1}(U) \cap q^{-1}(U)`:
the completed tensor square of $`(B, B^+)` is then sheafy, so
{name}`isClosedImmersion_liftRestrict_lift_id_id` applies.
-/
private theorem isClosedImmersion_liftRestrict_lift_id_id_of_completeAffinoidOpen
    (hs : IsPullback p q f f) (CX : PreAdicSpace.CompleteAffinoidOpen X.obj)
    (CS : PreAdicSpace.CompleteAffinoidOpen S.obj) (φ : Pair.Hom CS.pair CX.pair)
    (hφ : IsTopologicallyFiniteType φ.toRingHom) (hB : IsStablySheafyRing.{u, u} CX.Ring)
    (hsq : CS.pairComap CX φ ≫ CS.hom = CX.hom ≫ f.hom) :
    PreAdicSpace.IsClosedImmersion (liftRestrict (hs.lift (𝟙 X) (𝟙 X) rfl)
      (le_map_lift_id_id hs ⟨Set.range CX.hom.base, CX.hom.isOpenEmbedding.isOpen_range⟩)).hom := by
  let : Algebra CS.Ring CX.Ring := φ.toRingHom.toAlgebra
  have hφA : φ.toRingHom = algebraMap CS.Ring CX.Ring := (RingHom.algebraMap_toAlgebra _).symm
  have : IsAdicHom (algebraMap CS.Ring CX.Ring) := hφA ▸ hφ.isAdicHom
  have hTT : IsSheafyForEveryPresentation (CX.pair.completedTensor CS.Ring CX.pair).plus :=
    isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_right CX.pair CX.pair hB
      (hφA ▸ hφ)
  obtain ⟨eU, heU⟩ := exists_restrict_iso_ofPair CX
  obtain ⟨eW, heW⟩ := exists_restrict_iso_ofPair CS
  refine isClosedImmersion_liftRestrict_lift_id_id (eU := eU) (eW := eW) hs hTT hφA ?_
  rw [reassoc_of% heU, heW, ← ofPairIsoOfPresentation_hom_comapOfPresentation_assoc
    CS.isSheafyForEveryPresentation CX.isSheafyForEveryPresentation
    CS.pairOfDefinition CS.le_plus CX.pairOfDefinition CX.le_plus φ]
  congr 1
  ext1
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    comapOfPresentation_hom] using hsq.symm

/-- *The diagonal of a morphism locally of weakly finite type is a locally closed immersion*
(Zavyalov, Lemma B.7.3). Let {lean}`IsPullback p q f f` be a fibre product square of a morphism
$`f : X \longrightarrow S` of adic spaces locally of weakly finite type, with {lean}`X` locally
stably sheafy. Then the diagonal $`X \longrightarrow Z` is a locally closed immersion, that is, a
closed immersion into some open subspace of {lean}`Z`. -/
theorem isLocallyClosedImmersion_lift_id_id (hs : IsPullback p q f f)
    (hf : LocallyOfWeaklyFiniteType f) (hX : X.IsLocallyStablySheafy) :
    PreAdicSpace.IsLocallyClosedImmersion (hs.lift (𝟙 X) (𝟙 X) rfl).hom := by
  -- the open is the union of the chart products `p⁻¹(U) ∩ q⁻¹(U)` over charts `U ≅ Spa(B, B⁺)`
  -- of `f` with `B` stably sheafy
  refine PreAdicSpace.isLocallyClosedImmersion_of_forall_exists_restrictPreimage fun x ↦ ?_
  obtain ⟨CX, CS, φ, hx, hφ, hB, hsq⟩ := hf.exists_completeAffinoidOpen_isStablySheafyRing hX x
  exact ⟨_, le_map_lift_id_id hs _ hx, (isClosedImmersion_restrictPreimage_lift_id_id_iff hs _).mpr
    (isClosedImmersion_liftRestrict_lift_id_id_of_completeAffinoidOpen hs CX CS φ hφ hB hsq)⟩

/-- *The diagonal of a morphism locally of weakly finite type is a locally closed immersion*
(Zavyalov, Lemma B.7.3), for the chosen fibre product $`X \times_S X`. Such a fibre product exists
when {lean}`X` is locally stably sheafy
({name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType")}`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`).
-/
theorem isLocallyClosedImmersion_diagonal (f : X ⟶ S) [HasPullback f f]
    (hf : LocallyOfWeaklyFiniteType f) (hX : X.IsLocallyStablySheafy) :
    PreAdicSpace.IsLocallyClosedImmersion (pullback.diagonal f).hom := by
  have hd : pullback.diagonal f = (IsPullback.of_hasPullback f f).lift (𝟙 X) (𝟙 X) rfl := by
    apply pullback.hom_ext <;> simp
  rw [hd]
  exact isLocallyClosedImmersion_lift_id_id _ hf hX

end LocallyClosed

end TauCeti.AdicSpace
