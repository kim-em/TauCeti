/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion

import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import scripts.DocRoles

set_option doc.verso true

/-!
# Affinoid charts of a fibre product of adic spaces

Let $`\operatorname{IsPullback}(p, q, f, g)` be a pullback square in
{forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace` with vertex $`Z`, and let
$`W \cong \operatorname{Spa}(A, A^+)`, $`U \cong \operatorname{Spa}(B, B^+)` and
$`V \cong \operatorname{Spa}(C, C^+)` be open subspaces of $`S`, $`X` and $`Y`, on which $`f` and
$`g` are given by adic morphisms of Huber pairs $`A \to B` and $`A \to C`. If the completed tensor
product $`(B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+)` is sheafy, the open subspace
$`p^{-1}(U) \cap q^{-1}(V)` of $`Z` is canonically
$`\operatorname{Spa}((B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+))`, compatibly with the projections:
both are pullbacks of $`U \longrightarrow S \longleftarrow V`
({name}`TauCeti.AdicSpace.isPullback_restrict_inf_of_isPullback` and
{name}`TauCeti.AdicSpace.affinoid_isPullback`). The identification uses only the square and the
three charts, so it does not depend on how $`Z` was glued from affinoid charts.

## Main declarations

* {forward}`TauCeti.AdicSpace.isPullback_comapOfPair_completedTensor_of_iso`: the completed tensor
  product of the charts is a pullback of $`U \longrightarrow S \longleftarrow V`.
* {forward}`TauCeti.AdicSpace.restrictInfIsoCompletedTensor`: the isomorphism
  $`Z|_{p^{-1}(U) \cap q^{-1}(V)} \cong \operatorname{Spa}((B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+))`.
* {forward}`TauCeti.AdicSpace.restrictInfIsoCompletedTensor_hom_inl`,
  {forward}`TauCeti.AdicSpace.restrictInfIsoCompletedTensor_hom_inr`,
  {forward}`TauCeti.AdicSpace.restrictInfIsoCompletedTensor_inv_inl`,
  {forward}`TauCeti.AdicSpace.restrictInfIsoCompletedTensor_inv_inr`: its compatibility with the
  projections.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Theorem 8.56, the affinoid
  fibre product used here through {name}`TauCeti.AdicSpace.affinoid_isPullback`.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AdicSpace

open Huber

universe u

variable {A B C : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [CompleteSpace C] [T0Space C] [IsHuberRing C]
  [Algebra A B] [Algebra A C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
  {Z X Y S : AdicSpace.{u}}
  {SA : Pair A} {TB : Pair B} {UC : Pair C}
  {hSA : IsSheafyForEveryPresentation SA.plus} {hTB : IsSheafyForEveryPresentation TB.plus}
  {hUC : IsSheafyForEveryPresentation UC.plus}
  {φ : Pair.Hom SA TB} {ψ : Pair.Hom SA UC}
  {W : Opens S.obj} {U : Opens X.obj} {V : Opens Y.obj}
  {eW : S.restrict W ≅ ofPair SA hSA} {eU : X.restrict U ≅ ofPair TB hTB}
  {eV : Y.restrict V ≅ ofPair UC hUC}

/-- *The completed tensor product of affinoid charts is a fibre product of the charts over
{lean}`S`*: if $`f : X \longrightarrow S` and $`g : Y \longrightarrow S` are given on charts
$`U \cong \operatorname{Spa}(B, B^+)`, $`V \cong \operatorname{Spa}(C, C^+)` over a chart
$`W \cong \operatorname{Spa}(A, A^+)` by adic morphisms of Huber pairs, and
$`(B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+)` is sheafy, then
$`\operatorname{Spa}((B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+))` is a pullback of
$`U \longrightarrow S` and $`V \longrightarrow S`. -/
theorem isPullback_comapOfPair_completedTensor_of_iso {f : X ⟶ S} {g : Y ⟶ S}
    (hTU : IsSheafyForEveryPresentation (TB.completedTensor A UC).plus)
    (hφ : φ.toRingHom = algebraMap A B) (hψ : ψ.toRingHom = algebraMap A C)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W)
    (hg : eV.inv ≫ Y.ofRestrict V ≫ g = comapOfPair hSA hUC ψ ≫ eW.inv ≫ S.ofRestrict W) :
    IsPullback (comapOfPair hTB hTU (Pair.completedTensor.inl A TB UC) ≫ eU.inv)
      (comapOfPair hUC hTU (Pair.completedTensor.inr A TB UC) ≫ eV.inv)
      (X.ofRestrict U ≫ f) (Y.ofRestrict V ≫ g) := by
  have hpull : IsPullback (comapOfPair hTB hTU (Pair.completedTensor.inl A TB UC) ≫ eU.inv)
      (comapOfPair hUC hTU (Pair.completedTensor.inr A TB UC) ≫ eV.inv)
      (eU.hom ≫ comapOfPair hSA hTB φ ≫ eW.inv) (eV.hom ≫ comapOfPair hSA hUC ψ ≫ eW.inv) :=
    (affinoid_isPullback hSA hTB hUC hTU φ ψ hφ hψ).of_iso' (Iso.refl _) eU eV eW
      (by simp) (by simp) (by simp) (by simp)
  simpa only [Category.assoc, ← hf, ← hg, Iso.hom_inv_id_assoc] using
    hpull.comp_mono (S.ofRestrict W)

variable {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- *Affinoid chart of a fibre product*: for a pullback square {lean}`IsPullback p q f g` and charts
$`W \cong \operatorname{Spa}(A, A^+)` of {lean}`S`, $`U \cong \operatorname{Spa}(B, B^+)` of
{lean}`X` and $`V \cong \operatorname{Spa}(C, C^+)` of {lean}`Y` on which {lean}`f` and {lean}`g`
are given by adic morphisms of Huber pairs, with $`(B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+)`
sheafy, the open subspace $`p^{-1}(U) \cap q^{-1}(V)` of {lean}`Z` is
$`\operatorname{Spa}((B, B^+) \mathbin{\hat{\otimes}_A} (C, C^+))`. -/
noncomputable def restrictInfIsoCompletedTensor (hs : IsPullback p q f g)
    (hTU : IsSheafyForEveryPresentation (TB.completedTensor A UC).plus)
    (hφ : φ.toRingHom = algebraMap A B) (hψ : ψ.toRingHom = algebraMap A C)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W)
    (hg : eV.inv ≫ Y.ofRestrict V ≫ g = comapOfPair hSA hUC ψ ≫ eW.inv ≫ S.ofRestrict W) :
    Z.restrict ((Opens.map p.hom.base).obj U ⊓ (Opens.map q.hom.base).obj V) ≅
      ofPair (TB.completedTensor A UC) hTU :=
  (isPullback_restrict_inf_of_isPullback hs U V).isoIsPullback _ _
    (isPullback_comapOfPair_completedTensor_of_iso hTU hφ hψ hf hg)

/-- The isomorphism {name}`restrictInfIsoCompletedTensor` is compatible with the first projections:
it carries the restriction of {lean}`p` to $`\operatorname{Spa}` of
{name}`Pair.completedTensor.inl`. -/
@[reassoc (attr := simp)]
theorem restrictInfIsoCompletedTensor_hom_inl (hs : IsPullback p q f g)
    (hTU : IsSheafyForEveryPresentation (TB.completedTensor A UC).plus)
    (hφ : φ.toRingHom = algebraMap A B) (hψ : ψ.toRingHom = algebraMap A C)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W)
    (hg : eV.inv ≫ Y.ofRestrict V ≫ g = comapOfPair hSA hUC ψ ≫ eW.inv ≫ S.ofRestrict W) :
    (restrictInfIsoCompletedTensor hs hTU hφ hψ hf hg).hom ≫
        comapOfPair hTB hTU (Pair.completedTensor.inl A TB UC) ≫ eU.inv =
      liftRestrict p inf_le_left :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The isomorphism {name}`restrictInfIsoCompletedTensor` is compatible with the second projections:
it carries the restriction of {lean}`q` to $`\operatorname{Spa}` of
{name}`Pair.completedTensor.inr`. -/
@[reassoc (attr := simp)]
theorem restrictInfIsoCompletedTensor_hom_inr (hs : IsPullback p q f g)
    (hTU : IsSheafyForEveryPresentation (TB.completedTensor A UC).plus)
    (hφ : φ.toRingHom = algebraMap A B) (hψ : ψ.toRingHom = algebraMap A C)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W)
    (hg : eV.inv ≫ Y.ofRestrict V ≫ g = comapOfPair hSA hUC ψ ≫ eW.inv ≫ S.ofRestrict W) :
    (restrictInfIsoCompletedTensor hs hTU hφ hψ hf hg).hom ≫
        comapOfPair hUC hTU (Pair.completedTensor.inr A TB UC) ≫ eV.inv =
      liftRestrict q inf_le_right :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The inverse of {name}`restrictInfIsoCompletedTensor` is compatible with the first projections:
it carries $`\operatorname{Spa}` of {name}`Pair.completedTensor.inl` to the restriction of
{lean}`p`. -/
@[reassoc (attr := simp)]
theorem restrictInfIsoCompletedTensor_inv_inl (hs : IsPullback p q f g)
    (hTU : IsSheafyForEveryPresentation (TB.completedTensor A UC).plus)
    (hφ : φ.toRingHom = algebraMap A B) (hψ : ψ.toRingHom = algebraMap A C)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W)
    (hg : eV.inv ≫ Y.ofRestrict V ≫ g = comapOfPair hSA hUC ψ ≫ eW.inv ≫ S.ofRestrict W) :
    (restrictInfIsoCompletedTensor hs hTU hφ hψ hf hg).inv ≫ liftRestrict p inf_le_left =
      comapOfPair hTB hTU (Pair.completedTensor.inl A TB UC) ≫ eU.inv :=
  IsPullback.isoIsPullback_inv_fst _ _ _ _

/-- The inverse of {name}`restrictInfIsoCompletedTensor` is compatible with the second projections:
it carries $`\operatorname{Spa}` of {name}`Pair.completedTensor.inr` to the restriction of
{lean}`q`. -/
@[reassoc (attr := simp)]
theorem restrictInfIsoCompletedTensor_inv_inr (hs : IsPullback p q f g)
    (hTU : IsSheafyForEveryPresentation (TB.completedTensor A UC).plus)
    (hφ : φ.toRingHom = algebraMap A B) (hψ : ψ.toRingHom = algebraMap A C)
    (hf : eU.inv ≫ X.ofRestrict U ≫ f = comapOfPair hSA hTB φ ≫ eW.inv ≫ S.ofRestrict W)
    (hg : eV.inv ≫ Y.ofRestrict V ≫ g = comapOfPair hSA hUC ψ ≫ eW.inv ≫ S.ofRestrict W) :
    (restrictInfIsoCompletedTensor hs hTU hφ hψ hf hg).inv ≫ liftRestrict q inf_le_right =
      comapOfPair hUC hTU (Pair.completedTensor.inr A TB UC) ≫ eV.inv :=
  IsPullback.isoIsPullback_inv_snd _ _ _ _

end TauCeti.AdicSpace
