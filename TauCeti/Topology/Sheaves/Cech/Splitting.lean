/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality
import TauCeti.Topology.Sets.OpenCover
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback isomorphisms of Čech cohomology from splittings

Let $`f : X \longrightarrow Y` be a continuous map and $`\alpha : P \longrightarrow f_* Q` a
morphism from a presheaf on $`Y` to the pushforward of a presheaf on $`X`. Pullback along $`f`
({name}`TopCat.Hom.cechCohomologyPullback`) maps the Čech cohomology $`H^n(Y, P)` to $`H^n(X, Q)`.
To show that it is an isomorphism, one wants to compute the Čech cohomology of $`X` with covers
coming from $`Y`. In general the inverse image $`f^{-1} U` of a cover of $`Y` does not compute it,
but often a suitable refinement {forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` of
$`f^{-1} U` does: the composite of the pullback
$`\check{C}(U, P) \longrightarrow \check{C}(f^{-1} U, Q)` with the refinement map
$`\check{C}(f^{-1} U, Q) \longrightarrow \check{C}(W, Q)` is an isomorphism of Čech complexes.

A _splitting_ refining a family $`T` of opens of $`X` ({forward}`TopCat.Hom.CechPullbackSplitting`)
is an open cover {forward (full := TopCat.Hom.CechPullbackSplitting.U)}`U` of $`Y` with such a
refinement {forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` of $`f^{-1} U`, where
{forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` covers $`X` and refines $`T`. This file
proves that if every open cover of $`X` and every point-neighborhood cover of $`Y` admit a
splitting, refining the first and with cover refining the second, then pullback is an isomorphism in
every degree ({forward}`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_exists_splitting`).

The inverse is built as in the Stacks Project: on the cohomology of $`\check{C}(T, Q)` for a cover
$`T` of $`X`, refine to the family {forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` of a
splitting, invert the comparison isomorphism, and map to the Čech cohomology of $`Y`. Any two
splittings have a common refinement, the splitting of the pairwise intersections, and refinement
maps agree on cohomology, so this does not depend on the splitting; the maps are glued over the
point-neighborhood covers of $`X` by {name}`TauCeti.CategoryTheory.cechCohomologyDesc`.

Pullback along a closed map with finite fibres, for sheaves, is an isomorphism by this criterion,
with {forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` splitting each $`f^{-1} U` into
disjoint pieces ({module -checked}`TauCeti.Topology.Sheaves.Cech.FiniteFibers`); so is pullback
along an open embedding, for coefficients supported in a closed subset of its range, with
{forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` discarding the members outside the range
({module -checked}`TauCeti.Topology.Sheaves.Cech.Excision`), and pullback along an inducing map with
closed range, for an isomorphism of coefficients, with
{forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` the inverse image $`f^{-1} U` itself
({module -checked}`TauCeti.Topology.Sheaves.Cech.ClosedEmbedding`).

## Main definitions

* {forward}`TopCat.Hom.CechPullbackSplitting`: a splitting of the pullback along $`f`, refining a
  family $`T` of opens of $`X`.

## Main results

* {forward}`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_exists_splitting`: if splittings
  refining every open cover of $`X`, with covers refining every point-neighborhood cover of $`Y`,
  exist, then pullback $`H^n(Y, P) \longrightarrow H^n(X, Q)` is an isomorphism.

## References

* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), for refinement maps of Čech
  complexes.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] {X Y : TopCat.{u}}

namespace TopCat.Hom

variable {f : X ⟶ Y} {P : Y.Presheaf A} {Q : X.Presheaf A}

/-- A *splitting* of the pullback along {lean}`f` for the coefficient morphism
$`\alpha : P \longrightarrow f_* Q`, refining a family {lean}`T` of opens of {lean}`X`: an open
cover {forward (full := TopCat.Hom.CechPullbackSplitting.U)}`U` of {lean}`Y` and an open cover
{forward (full := TopCat.Hom.CechPullbackSplitting.W)}`W` of {lean}`X` refining {lean}`T` and the
inverse image $`f^{-1} U`, such that pulling back from $`\check{C}(U, P)` to
$`\check{C}(f^{-1} U, Q)` and refining to $`\check{C}(W, Q)` is an isomorphism of Čech complexes. -/
structure CechPullbackSplitting (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {τ : Type u}
    (T : τ → Opens X) where
  /-- The index type of the cover of {lean}`Y`. -/
  I : Type u
  /-- The cover of {lean}`Y`. -/
  U : I → Opens Y
  isOpenCover : IsOpenCover U
  /-- The index type of the refinement. -/
  K : Type u
  /-- The refinement of the inverse image of the cover of {lean}`Y`. -/
  W : K → Opens X
  isOpenCover_W : IsOpenCover W
  /-- The refinement refines {lean}`T`. -/
  toFamily : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ T
  /-- The refinement refines the inverse image of the cover of {lean}`Y`. -/
  split : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i)
  isIso_comparison : IsIso (cechComplexPullback f U α ≫ cechComplexMap Q split)

namespace CechPullbackSplitting

variable {α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q} {τ τ' : Type u} {T : τ → Opens X}
  {T' : τ' → Opens X}

/-- A splitting refining {lean}`T` refines every family that {lean}`T` refines. -/
private def comp (D : CechPullbackSplitting α T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') : CechPullbackSplitting α T' where
  __ := D
  toFamily := D.toFamily ≫ g

private theorem comp_toFamily (D : CechPullbackSplitting α T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') :
    (D.comp g).toFamily = D.toFamily ≫ g :=
  (rfl)

/-- The comparison map $`\check{C}(U, P) \longrightarrow \check{C}(W, Q)` of a splitting: pullback
to $`f^{-1} U`, followed by the refinement to {name}`W`. -/
private abbrev comparison (D : CechPullbackSplitting α T) :
    (cechComplexFunctor D.U).obj P ⟶ (cechComplexFunctor D.W).obj Q :=
  cechComplexPullback f D.U α ≫ cechComplexMap Q D.split

/-- If splittings exist for all covers, then any two splittings refining {lean}`T` have a common
refinement refining {lean}`T`: a splitting refining the pairwise intersections of their families,
with cover refining the pairwise intersections of their covers. -/
private theorem exists_common_refinement
    (h : ∀ {σ : Type u} (S : σ → Opens X), IsOpenCover S → ∀ U₀ : PointOpenCover Y,
      ∃ D : CechPullbackSplitting α S, Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct))
    (D₁ D₂ : CechPullbackSplitting α T) :
    ∃ D : CechPullbackSplitting α T,
      Nonempty (FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ D₁.U) ∧
      Nonempty (FormalCoproduct.mk _ D.W ⟶ FormalCoproduct.mk _ D₁.W) ∧
      Nonempty (FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ D₂.U) ∧
      Nonempty (FormalCoproduct.mk _ D.W ⟶ FormalCoproduct.mk _ D₂.W) := by
  -- the pairwise intersections of the two refinements, and of the two covers of `Y`
  let S : D₁.K × D₂.K → Opens X := fun k ↦ D₁.W k.1 ⊓ D₂.W k.2
  have hS : IsOpenCover S := D₁.isOpenCover_W.inf D₂.isOpenCover_W
  let R : D₁.I × D₂.I → Opens Y := fun i ↦ D₁.U i.1 ⊓ D₂.U i.2
  have hR : IsOpenCover R := D₁.isOpenCover.inf D₂.isOpenCover
  obtain ⟨U₀, ⟨ρ⟩⟩ := PointOpenCover.exists_refinement R hR
  obtain ⟨D, ⟨r⟩⟩ := h S hS U₀
  let s₁ : FormalCoproduct.mk _ S ⟶ FormalCoproduct.mk _ D₁.W :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let s₂ : FormalCoproduct.mk _ S ⟶ FormalCoproduct.mk _ D₂.W :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let r₁ : FormalCoproduct.mk _ R ⟶ FormalCoproduct.mk _ D₁.U :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let r₂ : FormalCoproduct.mk _ R ⟶ FormalCoproduct.mk _ D₂.U :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  exact ⟨D.comp (s₁ ≫ D₁.toFamily), ⟨r ≫ ρ ≫ r₁⟩, ⟨D.toFamily ≫ s₁⟩, ⟨r ≫ ρ ≫ r₂⟩,
    ⟨D.toFamily ≫ s₂⟩⟩

variable [CategoryWithHomology A] (n : ℕ) [HasColimitsOfShape (PointOpenCover Y) A]

/-- The map from the cohomology of $`\check{C}(T, Q)` to the Čech cohomology of {lean}`P` given by a
splitting: refine to the splitting, invert its comparison map, and map to the Čech cohomology of
{lean}`Y`. -/
private def leg (D : CechPullbackSplitting α T) :
    ((cechComplexFunctor T).obj Q).homology n ⟶ (TauCeti.Topology.cechCohomology Y A n).obj P :=
  haveI := D.isIso_comparison
  HomologicalComplex.homologyMap (cechComplexMap Q D.toFamily) n ≫
    inv (HomologicalComplex.homologyMap D.comparison n) ≫
      (TauCeti.Topology.toCechCohomology A n D.U D.isOpenCover).app P

/-- Refining before {name}`leg` is {name}`leg` of the composite splitting. -/
private theorem homologyMap_cechComplexMap_comp_leg (D : CechPullbackSplitting α T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') :
    HomologicalComplex.homologyMap (cechComplexMap Q g) n ≫ D.leg n = (D.comp g).leg n := by
  rw [leg, leg, ← HomologicalComplex.homologyMap_comp_assoc, ← cechComplexMap_comp, comp_toFamily]
  -- the remaining data of `D.comp g` (the covers, `split` and hence the comparison map) are
  -- those of `D` by definition
  rfl

/-- {name}`leg` does not change when passing to a splitting refining both the cover of {lean}`Y` and
the family of {lean}`X`; no compatibility of the refinement maps is needed. -/
private theorem leg_eq_of_hom (D D' : CechPullbackSplitting α T)
    (r : FormalCoproduct.mk _ D'.U ⟶ FormalCoproduct.mk _ D.U)
    (t : FormalCoproduct.mk _ D'.W ⟶ FormalCoproduct.mk _ D.W) :
    D.leg n = D'.leg n := by
  have := D.isIso_comparison
  have := D'.isIso_comparison
  -- the comparison maps commute with the refinements, up to the homotopy between the two
  -- refinements of `f⁻¹ U` by the family `W'`
  have key : HomologicalComplex.homologyMap D.comparison n ≫
      HomologicalComplex.homologyMap (cechComplexMap Q t) n =
      HomologicalComplex.homologyMap (cechComplexMap P r) n ≫
        HomologicalComplex.homologyMap D'.comparison n := by
    simp only [comparison, ← HomologicalComplex.homologyMap_comp, Category.assoc,
      ← cechComplexMap_comp]
    exact homologyMap_cechComplexPullback_comp_cechComplexMap f n α r (t ≫ D.split) D'.split
  have key' : inv (HomologicalComplex.homologyMap D.comparison n) ≫
      HomologicalComplex.homologyMap (cechComplexMap P r) n =
      HomologicalComplex.homologyMap (cechComplexMap Q t) n ≫
        inv (HomologicalComplex.homologyMap D'.comparison n) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, key]
  rw [leg, leg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r D.isOpenCover
      D'.isOpenCover P, reassoc_of% key', ← HomologicalComplex.homologyMap_comp_assoc,
    ← cechComplexMap_comp, (cechComplexMapHomotopy Q (t ≫ D.toFamily) D'.toFamily).homologyMap_eq n]

/-- Pulling back after {name}`leg` recovers the structure map of the cover {lean}`T`. -/
private theorem leg_comp_cechCohomologyPullback [HasColimitsOfShape (PointOpenCover X) A]
    (D : CechPullbackSplitting α T) (hT : IsOpenCover T) :
    D.leg n ≫ cechCohomologyPullback f n α =
      (TauCeti.Topology.toCechCohomology A n T hT).app Q := by
  have := D.isIso_comparison
  rw [leg, Category.assoc, Category.assoc, toCechCohomology_app_comp_cechCohomologyPullback,
    ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n D.split
      (D.isOpenCover.comap f.hom) D.isOpenCover_W Q, ← HomologicalComplex.homologyMap_comp_assoc,
    ← comparison, IsIso.inv_hom_id_assoc, homologyMap_cechComplexMap_comp_toCechCohomology_app]

/-- {name}`leg` after pulling back a class of a cover {lean}`U'` of {lean}`Y` refined by the
splitting, through a refinement of $`f^{-1} U'` by {lean}`T`, recovers the structure map of
{lean}`U'`. -/
private theorem homologyMap_cechComplexPullback_comp_leg (D : CechPullbackSplitting α T)
    {ν : Type u} {U' : ν → Opens Y} (hU' : IsOpenCover U')
    (r : FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ U')
    (ψ : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U' i)) :
    HomologicalComplex.homologyMap (cechComplexPullback f U' α) n ≫
        HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫ D.leg n =
      (TauCeti.Topology.toCechCohomology A n U' hU').app P := by
  have := D.isIso_comparison
  have key : HomologicalComplex.homologyMap (cechComplexPullback f U' α) n ≫
      HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫
        HomologicalComplex.homologyMap (cechComplexMap Q D.toFamily) n =
      HomologicalComplex.homologyMap (cechComplexMap P r) n ≫
        HomologicalComplex.homologyMap D.comparison n := by
    simp only [comparison, ← HomologicalComplex.homologyMap_comp, ← cechComplexMap_comp]
    exact homologyMap_cechComplexPullback_comp_cechComplexMap f n α r (D.toFamily ≫ ψ) D.split
  rw [leg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r hU' D.isOpenCover P,
    reassoc_of% key, IsIso.hom_inv_id_assoc]

end CechPullbackSplitting

variable [CategoryWithHomology A] (n : ℕ) {α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q}
  [HasColimitsOfShape (PointOpenCover Y) A]
  (h : ∀ {τ : Type u} (T : τ → Opens X), IsOpenCover T → ∀ U₀ : PointOpenCover Y,
    ∃ D : CechPullbackSplitting α T, Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct))

/-- The candidate inverse of the pullback on the cohomology of a point-neighborhood cover {lean}`V`
of {lean}`X`: {name (full := TopCat.Hom.CechPullbackSplitting.leg)}`leg` of a chosen splitting
refining {lean}`V`. -/
private def splittingLeg (V : PointOpenCover X) :
    ((cechComplexFunctor V.opens).obj Q).homology n ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  (h V.opens V.isOpenCover default).choose.leg n

/-- {name}`splittingLeg` may be computed with any splitting refining {lean}`V`. -/
private theorem splittingLeg_eq (V : PointOpenCover X) (D : CechPullbackSplitting α V.opens) :
    splittingLeg n h V = D.leg n := by
  obtain ⟨D', ⟨r₁⟩, ⟨t₁⟩, ⟨r₂⟩, ⟨t₂⟩⟩ :=
    CechPullbackSplitting.exists_common_refinement h (h V.opens V.isOpenCover default).choose D
  exact (CechPullbackSplitting.leg_eq_of_hom n _ D' r₁ t₁).trans
    (CechPullbackSplitting.leg_eq_of_hom n D D' r₂ t₂).symm

/-- The legs {name}`splittingLeg` are compatible with refinement. -/
private theorem homologyMap_cechComplexMap_comp_splittingLeg {V V' : PointOpenCover X}
    (φ : V'.toFormalCoproduct ⟶ V.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechComplexMap Q φ) n ≫ splittingLeg n h V' =
      splittingLeg n h V := by
  rw [splittingLeg_eq n h V' (h V'.opens V'.isOpenCover default).choose,
    CechPullbackSplitting.homologyMap_cechComplexMap_comp_leg, splittingLeg_eq]

variable [HasColimitsOfShape (PointOpenCover X) A]

/-- The inverse of the pullback, assembled from {name}`splittingLeg`. -/
private def splittingInv :
    (TauCeti.Topology.cechCohomology X A n).obj Q ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  cechCohomologyDesc PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (splittingLeg n h) fun _ _ _ φ ↦ homologyMap_cechComplexMap_comp_splittingLeg n h φ

@[reassoc]
private theorem toCechCohomology_app_comp_splittingInv (V : PointOpenCover X) :
    (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app Q ≫ splittingInv n h =
      splittingLeg n h V := by
  rw [toCechCohomology_opens]
  exact cechCohomologyι_app_cechCohomologyDesc _ _ n _ _ V

/-- Pulling back after {name}`splittingInv` is the identity on the Čech cohomology of {lean}`X`. -/
private theorem splittingInv_comp_cechCohomologyPullback :
    splittingInv n h ≫ cechCohomologyPullback f n α = 𝟙 _ := by
  ext V
  rw [← toCechCohomology_opens]
  refine (toCechCohomology_app_comp_splittingInv_assoc n h V _).trans ?_
  rw [splittingLeg, CechPullbackSplitting.leg_comp_cechCohomologyPullback n _ V.isOpenCover]
  exact (Category.comp_id _).symm

/-- {name}`splittingInv` after pulling back is the identity on the Čech cohomology of {lean}`Y`:
compute {name}`splittingInv` on a cover of {lean}`X` refining $`f^{-1} U` with a splitting whose
cover of {lean}`Y` refines {name (full := TopCat.Hom.CechPullbackSplitting.U)}`U`. -/
private theorem cechCohomologyPullback_comp_splittingInv :
    cechCohomologyPullback f n α ≫ splittingInv n h = 𝟙 _ := by
  ext U
  -- state the cover proof of the inverse-image family for `Opens.map`, as the complex is
  have hU : IsOpenCover fun y ↦ (Opens.map f).obj (U.opens y) := U.isOpenCover.comap f.hom
  obtain ⟨V, ⟨ψ⟩⟩ := PointOpenCover.exists_refinement _ hU
  obtain ⟨D, ⟨r⟩⟩ := h V.opens V.isOpenCover U
  have e : (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫
      cechCohomologyPullback f n α ≫ splittingInv n h =
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P := by
    rw [toCechCohomology_app_comp_cechCohomologyPullback_assoc,
      ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n ψ hU V.isOpenCover Q,
      Category.assoc, toCechCohomology_app_comp_splittingInv, splittingLeg_eq n h V D,
      CechPullbackSplitting.homologyMap_cechComplexPullback_comp_leg n D U.isOpenCover r ψ]
  rw [← toCechCohomology_opens]
  exact e.trans (Category.comp_id _).symm

include h in
/-- *Pullback isomorphisms from splittings.* If for every open cover $`T` of {lean}`X` and every
point-neighborhood cover $`U_0` of {lean}`Y` there is a splitting refining $`T` whose cover of
{lean}`Y` refines $`U_0`, then pullback $`H^n(Y, P) \longrightarrow H^n(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_forall_exists_splitting :
    IsIso (cechCohomologyPullback f n α) :=
  ⟨splittingInv n h, cechCohomologyPullback_comp_splittingInv n h,
    splittingInv_comp_cechCohomologyPullback n h⟩

end TopCat.Hom
