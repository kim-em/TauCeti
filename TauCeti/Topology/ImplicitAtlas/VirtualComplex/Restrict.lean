/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The virtual cochain complex of a restricted implicit atlas

Let $`\mathcal{C}`, obtained by {name}`TauCeti.ImplicitAtlas.Core.restrictRegLocus` with $`hR` from
{name}`TauCeti.ImplicitAtlas.Core.restrictThickening` of $`\mathcal{A}` with $`hC`, $`Y`, $`hY`, be
the restriction of an implicit atlas $`\mathcal{A}` on $`X` to a subthickening $`C_I \subseteq X_I`
over $`Y \subseteq X`, with regular loci $`R_I \subseteq C_I`, such as a transverse cut
({name (scope := "TauCeti.Topology.ImplicitAtlas.FiberProduct")}`TauCeti.ImplicitAtlas.Core.transverseCut`)
or the fiber product $`Z = X_1 \times_M X_2` of two implicit atlases inside their product
({name (scope := "TauCeti.Topology.ImplicitAtlas.FiberProduct")}`TauCeti.ImplicitAtlas.fiberProd`).
The inclusion of deformation pairs $`\iota : D^{\mathcal{C}}_{I,J,B} \to D^{\mathcal{A}}_{I,J,B}`
induces maps of the partial virtual complexes
$`R^{\mathcal{C}}_{IJ} \longrightarrow R^{\mathcal{A}}_{IJ}` that commute with the weighted interval
arrows ({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion`). This file assembles them
into a map of the virtual cochain complexes, the flag totals of the partial complexes
({name}`TauCeti.ImplicitAtlas.Core.virtualComplex`).

* *The diagrams.* For each compact $`K \subseteq Y`, the maps of partial complexes form a map of
  interval diagrams from the partial virtual complexes of $`K` for $`\mathcal{C}` to those of $`K`,
  read in $`X`, for $`\mathcal{A}`, in chain degrees, naturally in $`K`
  ({forward}`TauCeti.ImplicitAtlas.Core.partialVirtualChainDiagramInclusion`).
* *The virtual complexes.* Taking flag totals gives a map of K-presheaves on $`Y`
  $`C_{\mathrm{vir}}^{\mathcal{C}}(-; B) \longrightarrow C_{\mathrm{vir}}^{\mathcal{A}}(-; B)`, from
  the virtual complex of $`\mathcal{C}` to the pullback along $`Y \to X` of that of $`\mathcal{A}`
  ({forward}`TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`). It restricts on the top partial
  complexes $`R_{BB}` to their inclusion
  ({forward}`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexInclusion`).
* *The whole spaces.* For compact $`X` and $`Y`, the maps of the partial complexes of the whole
  spaces give a map
  $`C_{\mathrm{vir}}^{\mathcal{C}}(Y; B) \longrightarrow C_{\mathrm{vir}}^{\mathcal{A}}(X; B)`
  ({forward}`TauCeti.ImplicitAtlas.Core.virtualComplexInclusionTop`). Followed by the restriction of
  $`C_{\mathrm{vir}}^{\mathcal{A}}(-; B)` from $`X` to $`Y`, it is the component at $`Y` of the map
  of K-presheaves ({forward}`TauCeti.ImplicitAtlas.Core.virtualComplexInclusionTop_comp_map`). Its
  commutation with the global traces, the input of the fiber-product property of virtual classes, is
  in {module -checked}`TauCeti.Topology.ImplicitAtlas.Trace.Restrict`.

Both virtual complexes are formed with the same virtual dimension $`d`: this is Pardon's raw
reindexing, a chain map with the unshifted boundary. The comparison with the virtual complex of the
product in its own virtual dimension $`d_1 + d_2`, which raises the cochain degree by the
codimension $`n` of the diagonal, is in
{module -checked}`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Codimension`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6 (the virtual
  cochain complex), Definition A.7.2 (the total of an interval diagram) and the introduction to
  Section 5, which names the fiber-product property of virtual classes.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module Opposite

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y}
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-! ### The diagrams of partial virtual complexes -/

/-- *The inclusion of the diagrams of partial virtual complexes* of the restriction $`\mathcal{C}`
of {lean}`𝒜` to a subthickening with regular loci $`R_I`, for a finite set {lean}`B` of indices: for
each compact $`K \subseteq Y`, the map of interval diagrams in chain degrees from the partial
virtual complexes $`R^{\mathcal{C}}_{IJ}(K)` to the $`R^{\mathcal{A}}_{IJ}(K)`, with $`K` read as a
compact set of {lean}`X` ({name}`TopCat.KPresheaf.pullback`), given on each interval
$`I \subseteq J \subseteq B` by the inclusion of partial virtual complexes
({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion`). It commutes with the interval
arrows because the inclusion does, with the same weights. -/
def partialVirtualChainDiagramInclusion (B : Finset A) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualChainDiagram k hΓ d B ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).obj
        (𝒜.partialVirtualChainDiagram k hΓ d B) where
  app K :=
    { app x := HomologicalComplex.restrictionMap
        ((partialVirtualComplexInclusion hR k d x.unop.fst.val x.unop.snd.property).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
      -- The arrows of both diagrams are the restricted weighted interval arrows
      -- (`partialVirtualChainDiagram_obj_map`), with which the inclusion commutes.
      naturality _ _ _ := (HomologicalComplex.restrictionMap_comp ..).symm.trans <|
        (congrArg (HomologicalComplex.restrictionMap · _) (congrArg (NatTrans.app · K)
          (partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow hR hΓ _ _ _
            _)).symm).trans (HomologicalComplex.restrictionMap_comp ..) }
  -- On every interval both composites are restrictions to chain degrees, of the two sides of the
  -- naturality square of the inclusion of partial virtual complexes.
  naturality _ _ h := NatTrans.ext (funext fun x ↦
    (HomologicalComplex.restrictionMap_comp ..).symm.trans <|
      (congrArg (HomologicalComplex.restrictionMap · _)
        ((partialVirtualComplexInclusion hR k d x.unop.fst.val x.unop.snd.property).naturality
          h)).trans (HomologicalComplex.restrictionMap_comp ..))

variable {k hΓ d}

/-- The component of the inclusion of diagrams at a compact $`K \subseteq Y` and an interval
$`I \subseteq J` is the inclusion of partial virtual complexes
$`R^{\mathcal{C}}_{IJ}(K) \longrightarrow R^{\mathcal{A}}_{IJ}(K)` in chain degrees. -/
@[simp]
theorem partialVirtualChainDiagramInclusion_app_app (B : Finset A)
    (K : (Compacts (TopCat.of Y))ᵒᵖ) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((partialVirtualChainDiagramInclusion hR k hΓ d B).app K).app x =
      HomologicalComplex.restrictionMap
        ((partialVirtualComplexInclusion hR k d x.unop.fst.val x.unop.snd.property).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-! ### The virtual cochain complexes -/

variable (k hΓ d)

/-- *The inclusion of virtual cochain complexes*
$`C_{\mathrm{vir}}^{\mathcal{C}}(K; B) \longrightarrow C_{\mathrm{vir}}^{\mathcal{A}}(K; B)` of the
restriction $`\mathcal{C}` of {lean}`𝒜` to a subthickening with regular loci $`R_I`, for a finite
set {lean}`B` of indices and compact sets $`K \subseteq Y`, read as compact sets of {lean}`X`
through the pullback of K-presheaves along $`Y \to X` ({name}`TopCat.KPresheaf.pullback`): the map
of flag totals induced by the inclusions of the partial virtual complexes
$`R^{\mathcal{C}}_{IJ}(K) \longrightarrow R^{\mathcal{A}}_{IJ}(K)`, extended to cochain degrees.
Both complexes are formed with the same virtual dimension {lean}`d`. -/
def virtualComplexInclusion (B : Finset A) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplex k hΓ d B ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).obj
        (𝒜.virtualComplex k hΓ d B) :=
  -- The pullback of `C_vir^𝒜(−; B)` is, by its exposed definition and that of `virtualComplex`,
  -- the pulled-back diagram followed by the total and the extension to cochain degrees.
  Functor.whiskerRight (partialVirtualChainDiagramInclusion hR k hΓ d B)
    (IntervalDiagram.totalFunctor _ _ ⋙
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor _)

variable {k hΓ d}

/-- The component at {lean}`K` of the inclusion of virtual cochain complexes is the extension to
cochain degrees of the map of flag totals induced by the inclusion of the diagrams of partial
virtual complexes of {lean}`K`. -/
theorem virtualComplexInclusion_app (B : Finset A) (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (virtualComplexInclusion hR k hΓ d B).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((partialVirtualChainDiagramInclusion hR k hΓ d B).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- *The inclusion of virtual cochain complexes restricts to the inclusion of the top partial
complexes*: on the summand $`R^{\mathcal{C}}_{BB}` of the one-vertex flag $`(B)`
({name}`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), it is the inclusion of partial virtual
complexes $`R^{\mathcal{C}}_{BB} \longrightarrow R^{\mathcal{A}}_{BB}` followed by the summand
$`R^{\mathcal{A}}_{BB}` of $`C_{\mathrm{vir}}^{\mathcal{A}}(-; B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexInclusion (B : Finset A) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplexTopι k hΓ d B ≫
        virtualComplexInclusion hR k hΓ d B =
      partialVirtualComplexInclusion hR k d B (subset_refl B) ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.virtualComplexTopι k hΓ d B) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pullback_map_app,
    virtualComplexTopι_app, virtualComplexTopι_app, virtualComplexInclusion_app]
  -- On the summand of the one-vertex flag `(B)`, the map of totals is the component of the map
  -- of diagrams at the top interval `(B, B)`.
  have hTop := congrArg (HomologicalComplex.extendMap · (ComplexShape.embeddingUpIntLE
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))))
    (IntervalDiagram.vertexι_totalMap ((partialVirtualChainDiagramInclusion hR k hΓ d B).app K) ⊤)
  simp only [HomologicalComplex.extendMap_comp] at hTop
  -- `πStupidTrunc` is natural, so the extended restricted inclusion is the inclusion.
  have hN := HomologicalComplex.πStupidTrunc_naturality
    ((partialVirtualComplexInclusion hR k d B (subset_refl B)).app K)
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  -- The intermediate complexes agree only up to unfolding the truncations and the diagrams, so
  -- `rw` cannot reassociate; the two squares are pasted by unification instead.
  exact (Category.assoc _ _ _).trans ((_ ≫= hTop).trans
    ((Category.assoc _ _ _).symm.trans ((hN =≫ _).trans (Category.assoc _ _ _))))

/-! ### The whole spaces -/

variable [CompactSpace X] [CompactSpace Y]

variable (k hΓ d) in
/-- *The inclusion of the diagrams of partial virtual complexes of the whole spaces*: the map of
interval diagrams in chain degrees from the partial virtual complexes $`R^{\mathcal{C}}_{IJ}(Y)` to
the $`R^{\mathcal{A}}_{IJ}(X)`, for compact {lean}`X` and {lean}`Y`, given on each interval by the
inclusion of the partial virtual complexes of the whole spaces
({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop`). -/
def partialVirtualChainDiagramInclusionTop (B : Finset A) :
    (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualChainDiagram k hΓ d B).obj
        (op ⊤) ⟶
      (𝒜.partialVirtualChainDiagram k hΓ d B).obj (op ⊤) where
  app x := HomologicalComplex.restrictionMap
    (partialVirtualComplexInclusionTop hR k d x.unop.fst.val x.unop.snd.property)
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
  -- The arrows of both diagrams are the restricted weighted interval arrows
  -- (`partialVirtualChainDiagram_obj_map`), with which the inclusion commutes.
  naturality _ _ _ := (HomologicalComplex.restrictionMap_comp ..).symm.trans <|
    (congrArg (HomologicalComplex.restrictionMap · _)
      (partialVirtualComplexInclusionTop_comp_partialVirtualComplexArrow_app hR hΓ _ _ _
        _).symm).trans (HomologicalComplex.restrictionMap_comp ..)

/-- The component of the inclusion of the diagrams of the whole spaces at an interval
$`I \subseteq J` is the inclusion $`R^{\mathcal{C}}_{IJ}(Y) \longrightarrow R^{\mathcal{A}}_{IJ}(X)`
in chain degrees. -/
@[simp]
theorem partialVirtualChainDiagramInclusionTop_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (partialVirtualChainDiagramInclusionTop hR k hΓ d B).app x =
      HomologicalComplex.restrictionMap
        (partialVirtualComplexInclusionTop hR k d x.unop.fst.val x.unop.snd.property)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

variable (k hΓ d) in
/-- *The inclusion of the virtual cochain complexes of the whole spaces*
$`C_{\mathrm{vir}}^{\mathcal{C}}(Y; B) \longrightarrow C_{\mathrm{vir}}^{\mathcal{A}}(X; B)`, for
compact {lean}`X` and {lean}`Y`: the map of flag totals induced by the inclusions of the partial
virtual complexes of the whole spaces, extended to cochain degrees. Followed by the restriction of
$`C_{\mathrm{vir}}^{\mathcal{A}}(-; B)` from {lean}`X` to {lean}`Y`, it is the component at
{lean}`Y` of the inclusion of virtual cochain complexes
({forward}`TauCeti.ImplicitAtlas.Core.virtualComplexInclusionTop_comp_map`). -/
def virtualComplexInclusionTop (B : Finset A) :
    (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplex k hΓ d B).obj (op ⊤) ⟶
      (𝒜.virtualComplex k hΓ d B).obj (op ⊤) :=
  HomologicalComplex.extendMap
    (IntervalDiagram.totalMap (partialVirtualChainDiagramInclusionTop hR k hΓ d B))
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

/-- The inclusion of the virtual cochain complexes of the whole spaces is the extension to cochain
degrees of the map of flag totals induced by the inclusion of the diagrams of the whole spaces. -/
theorem virtualComplexInclusionTop_def (B : Finset A) :
    virtualComplexInclusionTop hR k hΓ d B =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap (partialVirtualChainDiagramInclusionTop hR k hΓ d B))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The inclusion of the virtual cochain complexes of the whole spaces, followed by the restriction
of $`C_{\mathrm{vir}}^{\mathcal{A}}(-; B)` from {lean}`X` to the image of {lean}`Y`, is the
component at {lean}`Y` of the inclusion of virtual cochain complexes: on every partial complex both
are induced by the inclusion of deformation spaces
({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop_comp_map`). -/
theorem virtualComplexInclusionTop_comp_map (B : Finset A) :
    virtualComplexInclusionTop hR k hΓ d B ≫ (𝒜.virtualComplex k hΓ d B).map (opHomOfLE le_top) =
      (virtualComplexInclusion hR k hΓ d B).app (op ⊤) := by
  -- Both sides are extended maps of totals (`virtualComplex_map`, `virtualComplexInclusion_app`),
  -- so it suffices to compare the maps of diagrams on every interval.
  refine (HomologicalComplex.extendMap_comp _ _ _).symm.trans
    (congrArg (HomologicalComplex.extendMap · _) ((IntervalDiagram.totalMap_comp _ _).symm.trans
      (congrArg IntervalDiagram.totalMap (NatTrans.ext (funext fun x ↦ ?_)))))
  exact (HomologicalComplex.restrictionMap_comp ..).symm.trans
    (congrArg (HomologicalComplex.restrictionMap · _)
      (partialVirtualComplexInclusionTop_comp_map hR x.unop.fst.val x.unop.snd.property))

end Core

end TauCeti.ImplicitAtlas
