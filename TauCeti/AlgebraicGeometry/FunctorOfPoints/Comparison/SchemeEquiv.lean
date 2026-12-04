/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.SchemeFunctor
public import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability

/-!
# LRS-schemes and FOP schemes are equivalent

Every FOP scheme over `R` is the points functor of an LRS-scheme over `Spec R`, so the fully
faithful functor `TauCeti.CommAlgCat.schemeFunctor` from LRS-schemes over `Spec R` to FOP schemes
over `R` is an equivalence. This is a comparison: the native theory does not use it.

Given a FOP scheme `F`, transport it along the inverse of `zariskiSheafEquiv` to a Zariski sheaf
`G` on LRS-schemes over `Spec R`. The open subfunctors of `F` represented by `R`-algebras `Aᵢ`
give charts `Spec Aᵢ ⟶ G`. On affine test schemes `Spec B` these charts are injective, their
preimages are the opens `D(I)` complementary to zero loci, and they are Zariski-jointly
surjective, which is all the open-chart criterion
`AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable_of_isSheaf_over_of_isAffine`
needs ([Stacks Lemma 26.15.4, 01JJ](https://stacks.math.columbia.edu/tag/01JJ)). The scheme
representing `G` has points functor `F`.

## Main declarations

* `TauCeti.CommAlgCat.isRepresentable_of_isSheaf_over_algSpec`: the open-chart criterion for
  Zariski sheaves on LRS-schemes over `Spec R`, with every hypothesis stated on relative spectra
  of `R`-algebras.
* `TauCeti.CommAlgCat.exists_pointsFunctor_iso`: every FOP scheme is the points functor of an
  LRS-scheme.
* `TauCeti.FunctorOfPoints.schemeEquiv`: LRS-schemes over `Spec R` are equivalent to FOP schemes
  over `R`.
* `TauCeti.FunctorOfPoints.isLocallyRepresentable_iff`: a functor on the affine site is a FOP
  scheme iff it is the points functor of an LRS-scheme.

## References

* [The Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.4.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open TauCeti.FunctorOfPoints _root_.CommAlgCat

variable {R : Type u} [CommRing R]

/-- The relative spectrum of `φ : A ⟶ B` lands in the complement of the zero locus of an ideal
`I` of `A` iff `I` generates the unit ideal of `B`. -/
theorem range_algSpec_map_subset_zeroLocusComplOpens_iff {A B : CommAlgCat.{u} R} (I : Ideal A)
    (φ : A ⟶ B) :
    Set.range ((algSpec (CommRingCat.of R)).map φ.op).left ⊆ zeroLocusComplOpens A I ↔
      I.map φ.hom = ⊤ := by
  rw [← mem_openSubfunctor_iff, openSubfunctor_eq_preimage_openPoints, Subfunctor.preimage_obj,
    Set.mem_preimage, pointsFunctorAlgSpecIso_inv_app_app_apply]
  exact Iff.rfl

section Criterion

variable {P : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type u}

/-- Morphisms between relative spectra come from algebra maps. -/
private lemma exists_eq_algSpec_map {B Y : (CommAlgCat.{u} R)ᵒᵖ}
    (a : (algSpec (CommRingCat.of R)).obj B ⟶ (algSpec (CommRingCat.of R)).obj Y) :
    ∃ φ : Y.unop ⟶ B.unop, (algSpec (CommRingCat.of R)).map φ.op = a :=
  ⟨((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage a).unop,
    (algSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage _⟩

/-- Restricting along an isomorphism `e : W' ≅ W` does not change whether a section restricts to
a section pulled back from a chart. -/
private lemma exists_map_eq_iff_of_iso {W W' X T : Over (Spec (CommRingCat.of R))} (e : W' ≅ W)
    (a : W ⟶ T) (x : P.obj (op T)) (ξ : P.obj (op X)) :
    (∃ b : W ⟶ X, P.map a.op x = P.map b.op ξ) ↔
      ∃ b : W' ⟶ X, P.map (e.hom ≫ a).op x = P.map b.op ξ := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨e.hom ≫ b, by rw [op_comp, op_comp, Functor.map_comp_apply,
      Functor.map_comp_apply, hb]⟩
  · rintro ⟨b, hb⟩
    refine ⟨e.inv ≫ b, ?_⟩
    rw [op_comp, Functor.map_comp_apply, ← hb, ← Functor.map_comp_apply, ← op_comp,
      Iso.inv_hom_id_assoc]

/-- The range of `e.hom ≫ a` is the range of `a` for an isomorphism `e`. -/
private lemma range_iso_hom_comp_left {W W' T : Over (Spec (CommRingCat.of R))} (e : W' ≅ W)
    (a : W ⟶ T) : Set.range (e.hom ≫ a).left = Set.range a.left := by
  refine subset_antisymm (by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  refine ⟨e.inv.left w, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.inv_hom_id_assoc]

variable (R) in
/-- **Open-chart criterion on relative spectra.** A Zariski sheaf `P` on LRS-schemes over `Spec R`
is representable if it has sections `ξ i` over relative spectra `Spec Aᵢ` such that, on relative
spectra `Spec B`: restriction of `ξ i` along algebra maps is injective; for each section `x` over
`Spec B` there is an ideal `I` of `B` such that the restriction of `x` along `B ⟶ C` comes from
`ξ i` exactly when `I` generates the unit ideal of `C`; and every prime of `B` lies in a basic open
`D(f)` over which `x` comes from some `ξ i`. -/
theorem isRepresentable_of_isSheaf_over_algSpec
    (hP : Presheaf.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) P)
    {ι : Type u} (A : ι → CommAlgCat.{u} R)
    (ξ : ∀ i, P.obj (op ((algSpec (CommRingCat.of R)).obj (op (A i)))))
    (hinj : ∀ i {B : CommAlgCat.{u} R} (φ ψ : A i ⟶ B),
      P.map ((algSpec (CommRingCat.of R)).map φ.op).op (ξ i) =
        P.map ((algSpec (CommRingCat.of R)).map ψ.op).op (ξ i) → φ = ψ)
    (hopen : ∀ i (B : CommAlgCat.{u} R) (x : P.obj (op ((algSpec (CommRingCat.of R)).obj (op B)))),
      ∃ I : Ideal B, ∀ (C : CommAlgCat.{u} R) (φ : B ⟶ C),
        (∃ ψ : A i ⟶ C, P.map ((algSpec (CommRingCat.of R)).map φ.op).op x =
          P.map ((algSpec (CommRingCat.of R)).map ψ.op).op (ξ i)) ↔ I.map φ.hom = ⊤)
    (hcov : ∀ (B : CommAlgCat.{u} R) (x : P.obj (op ((algSpec (CommRingCat.of R)).obj (op B))))
      (p : PrimeSpectrum B), ∃ (i : ι) (f : B) (ψ : A i ⟶ of R (Localization.Away f)),
        f ∉ p.asIdeal ∧
          P.map ((algSpec (CommRingCat.of R)).map (principalLocalizationMap B f).op).op x =
            P.map ((algSpec (CommRingCat.of R)).map ψ.op).op (ξ i)) :
    P.IsRepresentable := by
  refine Scheme.LocalRepresentability.isRepresentable_of_isSheaf_over_of_isAffine P hP
    (fun i ↦ (algSpec (CommRingCat.of R)).obj (op (A i))) ξ (fun i T _ a b h ↦ ?_)
    (fun i T _ x ↦ ?_) (fun T _ x t ↦ ?_)
  · obtain ⟨B, ⟨e⟩⟩ := essImage_algSpec.2 ‹IsAffine T.left›
    obtain ⟨φ, hφ⟩ := exists_eq_algSpec_map (e.hom ≫ a)
    obtain ⟨ψ, hψ⟩ := exists_eq_algSpec_map (e.hom ≫ b)
    refine (cancel_epi e.hom).1 ?_
    rw [← hφ, ← hψ, hinj i φ ψ (by rw [hφ, hψ, op_comp, op_comp, Functor.map_comp_apply,
      Functor.map_comp_apply, h])]
  · obtain ⟨B, ⟨e⟩⟩ := essImage_algSpec.2 ‹IsAffine T.left›
    obtain ⟨I, hI⟩ := hopen i B.unop (P.map e.hom.op x)
    refine ⟨e.inv.left ⁻¹ᵁ zeroLocusComplOpens B.unop I, fun W _ a ↦ ?_⟩
    obtain ⟨C, ⟨e'⟩⟩ := essImage_algSpec.2 ‹IsAffine W.left›
    obtain ⟨φ, hφ⟩ := exists_eq_algSpec_map (e'.hom ≫ a ≫ e.inv)
    have hx : P.map ((algSpec (CommRingCat.of R)).map φ.op).op (P.map e.hom.op x) =
        P.map (e'.hom ≫ a).op x := by
      rw [← Functor.map_comp_apply, ← op_comp, hφ, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have hr : Set.range (e'.hom ≫ a).left ⊆ e.inv.left ⁻¹ᵁ zeroLocusComplOpens B.unop I ↔
        Set.range ((algSpec (CommRingCat.of R)).map φ.op).left ⊆
          zeroLocusComplOpens B.unop I := by
      rw [hφ, Set.range_subset_iff, Set.range_subset_iff]
      simp
    rw [exists_map_eq_iff_of_iso e', ← hx, ← range_iso_hom_comp_left e', hr,
      range_algSpec_map_subset_zeroLocusComplOpens_iff, ← hI]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ⟨_, hψ⟩⟩
    obtain ⟨ψ, hψ⟩ := exists_eq_algSpec_map b
    exact ⟨ψ, by rw [hb, hψ]⟩
  · obtain ⟨B, ⟨e⟩⟩ := essImage_algSpec.2 ‹IsAffine T.left›
    obtain ⟨i, f, ψ, hf, h⟩ := hcov B.unop (P.map e.hom.op x) (e.inv.left t)
    refine ⟨i, _, (algSpec (CommRingCat.of R)).map (principalLocalizationMap B.unop f).op ≫ e.hom,
      (algSpec (CommRingCat.of R)).map ψ.op, ?_, ?_⟩
    · have key (p : PrimeSpectrum B.unop) (hp : f ∉ p.asIdeal) :
          ∃ q, PrimeSpectrum.comap (algebraMap B.unop (Localization.Away f)) q = p := by
        rw [← Set.mem_range, PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
        exact hp
      obtain ⟨q, hq⟩ := key (e.inv.left t) hf
      have hq' : ((algSpec (CommRingCat.of R)).map
          (principalLocalizationMap B.unop f).op).left q = e.inv.left t := by
        rw [algSpec_map_principalLocalizationMap_op_left]
        exact hq
      refine ⟨q, (congrArg e.hom.left hq').trans ?_⟩
      change (e.inv ≫ e.hom).left t = t
      rw [e.inv_hom_id]
      rfl
    · rw [op_comp, Functor.map_comp_apply, h]

end Criterion

/-- **Locally representable restrictions are representable.** A Zariski sheaf `G` on LRS-schemes
over `Spec R` whose restriction to relative spectra is a FOP scheme is representable: the
representable open subfunctors of the restriction give charts satisfying the open-chart
criterion `isRepresentable_of_isSheaf_over_algSpec`. -/
theorem isRepresentable_of_isLocallyRepresentable
    (G : Sheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) (Type u))
    (hG : IsLocallyRepresentable ((algSpec (CommRingCat.of R)).op ⋙ G.obj)) :
    G.obj.IsRepresentable := by
  obtain ⟨ι, U, hopen, hrep, hcov⟩ := hG.exists_cover
  -- The universal point of the representable open subfunctor `U i`.
  let ξ (i : ι) : ((algSpec (CommRingCat.of R)).op ⋙ G.obj).obj (op (U i).toFunctor.reprX) :=
    (U i).ι.app (op (U i).toFunctor.reprX) (U i).toFunctor.reprx
  have hξ (i : ι) {B : CommAlgCat.{u} R} (φ : (U i).toFunctor.reprX.unop ⟶ B) :
      G.obj.map ((algSpec (CommRingCat.of R)).map φ.op).op (ξ i) =
        (U i).ι.app _ ((U i).toFunctor.reprW.hom.app (op (op B)) φ.op) := by
    rw [Functor.reprW_hom_app]
    exact (NatTrans.naturality_apply (U i).ι φ.op.op _).symm
  have hU (i : ι) {B : CommAlgCat.{u} R}
      (y : G.obj.obj (op ((algSpec (CommRingCat.of R)).obj (op B)))) :
      y ∈ (U i).obj (op (op B)) ↔
        ∃ ψ : (U i).toFunctor.reprX.unop ⟶ B,
          y = G.obj.map ((algSpec (CommRingCat.of R)).map ψ.op).op (ξ i) := by
    refine ⟨fun hy ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
    · obtain ⟨ψ, hψ⟩ := ((U i).toFunctor.reprW.app (op (op B))).toEquiv.surjective ⟨y, hy⟩
      exact ⟨ψ.unop, by rw [hξ]; exact (congrArg Subtype.val hψ).symm⟩
    · rw [hψ, hξ]
      exact Subtype.property _
  refine isRepresentable_of_isSheaf_over_algSpec R G.property (fun i ↦ (U i).toFunctor.reprX.unop)
    ξ (fun i B φ ψ h ↦ ?_) (fun i B x ↦ ?_) (fun B x p ↦ ?_)
  · rw [hξ, hξ] at h
    exact Quiver.Hom.op_inj (((U i).toFunctor.reprW.app (op (op B))).toEquiv.injective
      (Subtype.val_injective h))
  · obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff _).1 (hopen i) B x
    exact ⟨I, fun C φ ↦ by
      rw [← hI C φ, hU]
      exact Iff.rfl⟩
  · obtain ⟨n, f, hspan, hk⟩ := (jointlySurjectiveZariski_iff U).1 hcov B x
    obtain ⟨k, hk'⟩ : ∃ k, f k ∉ p.asIdeal := by
      by_contra! h
      exact p.isPrime.ne_top (top_le_iff.1 (hspan ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)))
    obtain ⟨i, hi⟩ := hk k
    obtain ⟨ψ, hψ⟩ := (hU i _).1 hi
    exact ⟨i, f k, ψ, hk', hψ⟩

/-- **Every FOP scheme comes from an LRS-scheme.** A FOP scheme `F` over `R` is isomorphic to the
points functor of an LRS-scheme over `Spec R`: the Zariski sheaf on LRS-schemes corresponding to
`F` under `zariskiSheafEquiv` is representable. -/
theorem exists_pointsFunctor_iso (F : LocallyRepresentable R) :
    ∃ X : Over (Spec (CommRingCat.of R)), Nonempty ((pointsFunctor R).obj X ≅ F.obj.obj) := by
  let G := (zariskiSheafEquiv R).inverse.obj F.obj
  -- The restriction of `G` to relative spectra, which is `F` up to the counit.
  let c : (algSpec (CommRingCat.of R)).op ⋙ G.obj ≅ F.obj.obj :=
    ((algSpec (CommRingCat.of R)).sheafPushforwardContinuousCompSheafToPresheafIso (Type u)
      (zariskiTopology R) (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))).symm.app G ≪≫
      (sheafToPresheaf _ _).mapIso ((zariskiSheafEquiv R).counitIso.app F.obj)
  have := isRepresentable_of_isLocallyRepresentable G (F.property.of_iso c.symm)
  have e : (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj G.obj.reprX ≅
      G := (fullyFaithfulSheafToPresheaf _ _).preimageIso G.obj.reprW
  exact ⟨G.obj.reprX, ⟨(sheafToPresheaf _ _).mapIso ((zariskiSheafEquiv R).functor.mapIso e) ≪≫
    (sheafToPresheaf _ _).mapIso ((zariskiSheafEquiv R).counitIso.app F.obj)⟩⟩

instance : (schemeFunctor R).EssSurj where
  mem_essImage F := by
    obtain ⟨X, ⟨e⟩⟩ := exists_pointsFunctor_iso F
    exact ⟨X, ⟨(LocallyRepresentable.fullyFaithfulToPresheaf R).preimageIso
      ((schemeFunctorCompToPresheafIso R).app X ≪≫ e)⟩⟩

instance : (schemeFunctor R).IsEquivalence where

end TauCeti.CommAlgCat

namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

variable (R) in
/-- **LRS-schemes and FOP schemes are equivalent.** The functor sends an LRS-scheme `X` over
`Spec R` to its points functor; the inverse assigns to a FOP scheme a representing LRS-scheme. -/
@[expose] noncomputable def schemeEquiv : Over (Spec (CommRingCat.of R)) ≌ LocallyRepresentable R :=
  (schemeFunctor R).asEquivalence

/-- The functor of `schemeEquiv` is `schemeFunctor`. -/
@[simp]
theorem schemeEquiv_functor : (schemeEquiv R).functor = schemeFunctor R :=
  (rfl)

/-- The FOP scheme of an LRS-scheme `X` has underlying presheaf the points functor of `X`. -/
theorem schemeEquiv_functor_obj (X : Over (Spec (CommRingCat.of R))) :
    ((schemeEquiv R).functor.obj X).obj.obj = (pointsFunctor R).obj X :=
  schemeFunctor_obj_obj_obj X

/-- The LRS-scheme assigned to a FOP scheme `F` has points functor `F`. -/
noncomputable def schemeEquivInverseObjIso (F : LocallyRepresentable R) :
    (pointsFunctor R).obj ((schemeEquiv R).inverse.obj F) ≅ F.obj.obj :=
  (schemeFunctorCompToPresheafIso R).symm.app _ ≪≫
    (LocallyRepresentable.toPresheaf R).mapIso ((schemeEquiv R).counitIso.app F)

/-- **FOP schemes are the points functors of LRS-schemes.** A functor on the affine site is a FOP
scheme iff it is isomorphic to the points functor of an LRS-scheme over `Spec R`. -/
theorem isLocallyRepresentable_iff (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    IsLocallyRepresentable F ↔
      ∃ X : Over (Spec (CommRingCat.of R)), Nonempty ((pointsFunctor R).obj X ≅ F) :=
  ⟨fun hF ↦ ⟨_, ⟨schemeEquivInverseObjIso (LocallyRepresentable.mk F hF) ≪≫
      eqToIso (LocallyRepresentable.mk_obj_obj F hF)⟩⟩,
    fun ⟨X, ⟨e⟩⟩ ↦ (pointsFunctor_isLocallyRepresentable X).of_iso e⟩

end TauCeti.FunctorOfPoints
