/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedComposition
public import TauCeti.CategoryTheory.Subfunctor.Iso
public import TauCeti.CategoryTheory.Yoneda.IsPullback

/-!
# Fibre products of FOP schemes

FOP schemes over `R` are closed under fibre products in the category of presheaves on the affine
site (`isLocallyRepresentable_pullback`). The proof uses affine charts: an open subfunctor of a
FOP scheme is covered by affine opens `D(f)` of its charts
(`IsLocallyRepresentable.exists_cover_of_isOpenSubfunctor`), and a fibre product of affine
functors is affine, since the Yoneda embedding preserves pullbacks
(`Functor.isRepresentable_of_isPullback`). The covering arguments compose Zariski covering sieves
(`sieveOfSection_iSup_mem_of_forall`).
-/

@[expose] public section

open CategoryTheory Opposite Limits _root_.CommAlgCat TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

section Covers

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

private lemma mem_iSup_obj_iff {ι : Type*} (U : ι → Subfunctor F) {X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    (x : F.obj X) : x ∈ (⨆ i, U i).obj X ↔ ∃ i, x ∈ (U i).obj X := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]

/-- Transitivity of Zariski covers of a point: if `x ∈ T(A)` lies Zariski-locally in the union of
the `U i`, and every point of some `U i ⊓ T` lies Zariski-locally in the union of the `V j`, then
`x` lies Zariski-locally in the union of the `V j`. -/
theorem sieveOfSection_iSup_mem_of_forall {ι κ : Type*} {U : ι → Subfunctor F}
    {V : κ → Subfunctor F} (T : Subfunctor F) {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    (hxT : x ∈ T.obj (op (op A))) (hx : (⨆ i, U i).sieveOfSection x ∈ zariskiTopology R (op A))
    (h : ∀ i (B : CommAlgCat.{u} R) (y : F.obj (op (op B))), y ∈ (U i).obj (op (op B)) →
      y ∈ T.obj (op (op B)) → (⨆ j, V j).sieveOfSection y ∈ zariskiTopology R (op B)) :
    (⨆ j, V j).sieveOfSection x ∈ zariskiTopology R (op A) := by
  refine (zariskiTopology R).transitive hx _ fun Y g hg ↦ ?_
  induction Y using Opposite.rec with | op B => ?_
  obtain ⟨i, hi⟩ := (mem_iSup_obj_iff U _).1 hg
  refine (zariskiTopology R).superset_covering (fun Z k hk ↦ ?_) (h i B _ hi (T.map g.op hxT))
  change F.map (k ≫ g).op x ∈ _
  rw [op_comp, Functor.map_comp_apply]
  exact hk

/-- A cover of a point can be pulled back along a morphism of presheaves: if `π x` lies
Zariski-locally in the union of the `V j`, and every restriction of `x` whose image lies in some
`V j` lies in some `U i`, then `x` lies Zariski-locally in the union of the `U i`. -/
theorem sieveOfSection_iSup_mem_of_map {F' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (π : F ⟶ F')
    {ι κ : Type*} {U : ι → Subfunctor F} {V : κ → Subfunctor F'} {A : CommAlgCat.{u} R}
    {x : F.obj (op (op A))}
    (hx : (⨆ j, V j).sieveOfSection (π.app _ x) ∈ zariskiTopology R (op A))
    (h : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (g : Y ⟶ op A),
      (∃ j, π.app _ (F.map g.op x) ∈ (V j).obj (op Y)) → ∃ i, F.map g.op x ∈ (U i).obj (op Y)) :
    (⨆ i, U i).sieveOfSection x ∈ zariskiTopology R (op A) := by
  refine (zariskiTopology R).superset_covering (fun Y g hg ↦ ?_) hx
  refine (mem_iSup_obj_iff U _).2 (h g ?_)
  rw [NatTrans.naturality_apply]
  exact (mem_iSup_obj_iff V _).1 hg

end Covers

section OpenCover

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- An open subfunctor of `h_A` is `D(I)` for an ideal `I` of `A`. -/
lemma exists_eq_openSubfunctor {A : CommAlgCat.{u} R} {G : Subfunctor (yoneda.obj (op A))}
    (hG : IsOpenSubfunctor G) : ∃ I : Ideal A, G = openSubfunctor A I := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A (𝟙 (op A))
  refine ⟨I, Subfunctor.eq_iff_forall_op_mem.2 fun B φ ↦ ?_⟩
  rw [mem_openSubfunctor_iff, ← hI B φ]
  simp

/-- A principal open `D(f)` of an affine chart `e : h_A ≅ U` of an open subfunctor `U ⊆ F`,
regarded as a subfunctor of `F`. -/
def chartOpen (U : Subfunctor F) {A : CommAlgCat.{u} R} (e : yoneda.obj (op A) ≅ U.toFunctor)
    (f : A) : Subfunctor F :=
  ((openSubfunctor A (Ideal.span {f})).preimage e.inv).image U.ι

/-- A principal open of an affine chart of an open subfunctor is open. -/
lemma isOpenSubfunctor_chartOpen {U : Subfunctor F} (hU : IsOpenSubfunctor U)
    {A : CommAlgCat.{u} R} (e : yoneda.obj (op A) ≅ U.toFunctor) (f : A) :
    IsOpenSubfunctor (chartOpen U e f) :=
  hU.image_ι ((isOpenSubfunctor_openSubfunctor A _).preimage e.inv)

/-- A principal open `D(f)` of an affine chart `h_A` is represented by `A[1/f]`. -/
lemma isRepresentable_chartOpen (U : Subfunctor F) {A : CommAlgCat.{u} R}
    (e : yoneda.obj (op A) ≅ U.toFunctor) (f : A) :
    (chartOpen U e f).toFunctor.IsRepresentable := by
  let p := (openSubfunctorAwayIso f).hom ≫ (openSubfunctor A (Ideal.span {f})).ι ≫ e.hom ≫ U.ι
  have hp : Subfunctor.range p = chartOpen U e f := by
    rw [chartOpen, ← Subfunctor.image_hom_eq_preimage_inv]
    simp only [p, Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top,
      Subfunctor.range_ι, Subfunctor.image_comp]
  exact isRepresentable_of_natIso _ (Subfunctor.isoOfRangeEq p hp)

/-- A principal open of a chart lies in `W` when it does so in the chart. -/
lemma chartOpen_le {U : Subfunctor F} {A : CommAlgCat.{u} R}
    (e : yoneda.obj (op A) ≅ U.toFunctor) {W : Subfunctor F} {f : A}
    (hf : openSubfunctor A (Ideal.span {f}) ≤ W.preimage (e.hom ≫ U.ι)) :
    chartOpen U e f ≤ W := by
  rintro X _ ⟨z, hz, rfl⟩
  have := hf X hz
  simpa using this

/-- A point of a chart `e : h_A ≅ U`, restricted along the principal localization at `φ f`, lies
in the principal open `D(f)`. -/
lemma map_mem_chartOpen (U : Subfunctor F) {A : CommAlgCat.{u} R}
    (e : yoneda.obj (op A) ≅ U.toFunctor) (f : A) {B : CommAlgCat.{u} R} (y : U.toFunctor.obj
      (op (op B))) :
    F.map (principalLocalizationMap B ((e.inv.app _ y).unop.hom f)).op.op y.val ∈
      (chartOpen U e f).obj (op (op (CommAlgCat.of R
        (Localization.Away ((e.inv.app _ y).unop.hom f))))) := by
  refine ⟨U.toFunctor.map (principalLocalizationMap B ((e.inv.app _ y).unop.hom f)).op.op y, ?_,
    rfl⟩
  rw [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.naturality_apply]
  exact comp_principalLocalizationMap_mem_openSubfunctor (e.inv.app _ y).unop

/-- An open subfunctor `W` of a FOP scheme `F` is covered by affine opens of `F` contained in
`W`: the principal opens `D(f)` of the affine charts of `F` that lie in `W`. -/
theorem IsLocallyRepresentable.exists_cover_of_isOpenSubfunctor (hF : IsLocallyRepresentable F)
    {W : Subfunctor F} (hW : IsOpenSubfunctor W) :
    ∃ (ι : Type u) (V : ι → Subfunctor F), (∀ i, IsOpenSubfunctor (V i)) ∧
      (∀ i, (V i).toFunctor.IsRepresentable) ∧ (∀ i, V i ≤ W) ∧
      ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), x ∈ W.obj (op (op A)) →
        (⨆ i, V i).sieveOfSection x ∈ zariskiTopology R (op A) := by
  obtain ⟨κ, U, hUo, hUr, hUc⟩ := hF.exists_cover
  -- The affine chart `e k : h_{A k} ≅ U k` and the ideal `I k` cutting out `W` in it.
  let A (k : κ) : CommAlgCat.{u} R := ((U k).toFunctor.reprX).unop
  let e (k : κ) : yoneda.obj (op (A k)) ≅ (U k).toFunctor := (U k).toFunctor.reprW
  choose I hI using fun k ↦ exists_eq_openSubfunctor (hW.preimage ((e k).hom ≫ (U k).ι))
  refine ⟨Σ k, I k, fun p ↦ chartOpen (U p.1) (e p.1) p.2.val,
    fun p ↦ isOpenSubfunctor_chartOpen (hUo _) _ _, fun p ↦ isRepresentable_chartOpen _ _ _,
    fun p ↦ chartOpen_le _ (by rw [hI]; exact openSubfunctor_span_singleton_le p.2.prop), ?_⟩
  intro B x hx
  refine sieveOfSection_iSup_mem_of_forall W hx
    ((jointlySurjectiveZariski_iff_sieveOfSection U).1 hUc B x) fun k C y hyU hyW ↦ ?_
  let y' : (U k).toFunctor.obj (op (op C)) := ⟨y, hyU⟩
  let φ : A k ⟶ C := ((e k).inv.app _ y').unop
  have hφ : φ.op ∈ (openSubfunctor (A k) (I k)).obj (op (op C)) := by
    rw [← hI k]
    simpa [φ, y'] using hyW
  obtain ⟨s, hsI, hspan⟩ := exists_finset_of_mem_openSubfunctor hφ
  rw [mem_zariskiTopology_iff]
  refine ⟨s.card, fun i ↦ φ.hom (s.equivFin.symm i), ?_, fun i ↦ ?_⟩
  · convert hspan using 2
    ext b
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (s.equivFin.symm i).property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩
  · exact (mem_iSup_obj_iff _ _).2
      ⟨⟨k, ⟨_, hsI (s.equivFin.symm i).property⟩⟩, map_mem_chartOpen (U k) (e k) _ y'⟩

end OpenCover

section Pullback

variable {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {α : F ⟶ H} {β : G ⟶ H}

/-- For subfunctors `U ⊆ F`, `V ⊆ G` and `W ⊆ H` with `α(U) ⊆ W` and `β(V) ⊆ W`, the subfunctor of
`F ×_H G` of points whose components lie in `U` and `V` is the fibre product `U ×_W V`. -/
lemma isPullback_inf_preimage {U : Subfunctor F} {V : Subfunctor G} {W : Subfunctor H}
    (hU : U ≤ W.preimage α) (hV : V ≤ W.preimage β) :
    IsPullback
      (Subfunctor.lift (G := U)
        ((U.preimage (pullback.fst α β) ⊓ V.preimage (pullback.snd α β)).ι ≫ pullback.fst α β)
        (by rintro X _ ⟨x, rfl⟩; exact x.prop.1))
      (Subfunctor.lift (G := V)
        ((U.preimage (pullback.fst α β) ⊓ V.preimage (pullback.snd α β)).ι ≫ pullback.snd α β)
        (by rintro X _ ⟨x, rfl⟩; exact x.prop.2))
      (Subfunctor.lift (G := W) (U.ι ≫ α) (by rintro X _ ⟨x, rfl⟩; exact hU X x.prop))
      (Subfunctor.lift (G := W) (V.ι ≫ β) (by rintro X _ ⟨x, rfl⟩; exact hV X x.prop)) := by
  refine IsPullback.of_forall_isPullback_app fun X ↦ ?_
  have hP := (IsPullback.of_hasPullback α β).app X
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y ⟨h₁, h₂⟩ ↦ Subtype.ext ?_, fun u v huv ↦ ?_⟩
  · ext x
    apply Subtype.ext
    simpa using ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := α) (g := β)) X) x.val
  · exact Types.ext_of_isPullback hP (congr_arg Subtype.val h₁) (congr_arg Subtype.val h₂)
  · obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback hP u.val v.val (congr_arg Subtype.val huv)
    refine ⟨⟨p, ?_, ?_⟩, Subtype.ext hp₁, Subtype.ext hp₂⟩
    · change (pullback.fst α β).app X p ∈ U.obj X
      rw [hp₁]
      exact u.property
    · change (pullback.snd α β).app X p ∈ V.obj X
      rw [hp₂]
      exact v.property

/-- FOP schemes are closed under fibre products in the category of presheaves on the affine
site. -/
theorem isLocallyRepresentable_pullback (α : F ⟶ H) (β : G ⟶ H) (hF : IsLocallyRepresentable F)
    (hG : IsLocallyRepresentable G) (hH : IsLocallyRepresentable H) :
    IsLocallyRepresentable (pullback α β) where
  isSheaf := by
    let α' := (fullyFaithfulSheafToPresheaf (zariskiTopology R) (Type u)).preimage
      (X := ⟨F, hF.isSheaf⟩) (Y := ⟨H, hH.isSheaf⟩) α
    let β' := (fullyFaithfulSheafToPresheaf (zariskiTopology R) (Type u)).preimage
      (X := ⟨G, hG.isSheaf⟩) (Y := ⟨H, hH.isSheaf⟩) β
    exact (Presheaf.isSheaf_of_iso_iff (PreservesPullback.iso (sheafToPresheaf _ _) α' β' ≪≫
      pullback.congrHom (by simp [α']) (by simp [β']))).1 (pullback α' β').property
  exists_cover := by
    obtain ⟨κ, W, hWo, hWr, hWc⟩ := hH.exists_cover
    choose ι₁ U hUo hUr hUle hUc using
      fun k ↦ hF.exists_cover_of_isOpenSubfunctor ((hWo k).preimage α)
    choose ι₂ V hVo hVr hVle hVc using
      fun k ↦ hG.exists_cover_of_isOpenSubfunctor ((hWo k).preimage β)
    let Q (p : Σ k, ι₁ k × ι₂ k) : Subfunctor (pullback α β) :=
      (U p.1 p.2.1).preimage (pullback.fst α β) ⊓ (V p.1 p.2.2).preimage (pullback.snd α β)
    refine ⟨Σ k, ι₁ k × ι₂ k, Q, fun p ↦ ((hUo _ _).preimage _).inf ((hVo _ _).preimage _),
      fun p ↦ Functor.isRepresentable_of_isPullback (isPullback_inf_preimage (W := W p.1)
        (hUle p.1 p.2.1) (hVle p.1 p.2.2)), ?_⟩
    rw [jointlySurjectiveZariski_iff_sieveOfSection]
    intro A p
    let q := pullback.fst α β ≫ α
    -- Locally, `p` maps into some chart `W k` of `H`.
    have h₁ : (⨆ k, (W k).preimage q).sieveOfSection p ∈ zariskiTopology R (op A) :=
      sieveOfSection_iSup_mem_of_map q
        ((jointlySurjectiveZariski_iff_sieveOfSection W).1 hWc A (q.app _ p))
        fun _ _ ⟨k, hk⟩ ↦ ⟨k, hk⟩
    refine sieveOfSection_iSup_mem_of_forall ⊤ trivial h₁ fun k B y hy _ ↦ ?_
    -- Then its first component lies locally in some chart `U k m` of `α⁻¹(W k)`.
    have h₂ : (⨆ m, (U k m).preimage (pullback.fst α β)).sieveOfSection y ∈
        zariskiTopology R (op B) :=
      sieveOfSection_iSup_mem_of_map (pullback.fst α β) (hUc k B _ (by simpa [q] using hy))
        fun _ _ ⟨m, hm⟩ ↦ ⟨m, hm⟩
    refine sieveOfSection_iSup_mem_of_forall ((W k).preimage q) hy h₂ fun m C z hz hzW ↦ ?_
    -- Finally its second component lies locally in some chart `V k n` of `β⁻¹(W k)`.
    have hsnd : (pullback.snd α β).app _ z ∈ ((W k).preimage β).obj (op (op C)) := by
      have := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := α) (g := β)) (op (op C))) z
      simp only [NatTrans.comp_app_apply] at this
      rw [Subfunctor.preimage_obj, Set.mem_preimage, ← this]
      simpa [q] using hzW
    refine sieveOfSection_iSup_mem_of_map (pullback.snd α β) (hVc k C _ hsnd)
      fun _ g ⟨n, hn⟩ ↦ ⟨⟨k, (m, n)⟩, ?_, hn⟩
    rw [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.naturality_apply]
    exact (U k m).map _ hz

end Pullback

end TauCeti.FunctorOfPoints
