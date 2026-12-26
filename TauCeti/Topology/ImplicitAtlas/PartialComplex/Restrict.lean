/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Restrict
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The partial virtual complexes of a restricted implicit atlas

Let
$`\mathcal{C} = \operatorname{restrictRegLocus}(\operatorname{restrictThickening}(\mathcal{A}, h_C, Y, h_Y), h_R)`
be the restriction of an implicit atlas $`\mathcal{A}` on $`X` to a subthickening
$`C_I \subseteq X_I` over $`Y \subseteq X`, with regular loci $`R_I \subseteq C_I`, such as a
transverse cut
({name (scope := "TauCeti.Topology.ImplicitAtlas.FiberProduct")}`TauCeti.ImplicitAtlas.Core.transverseCut`)
or the fiber product $`Z = X_1 \times_M X_2` of two implicit atlases inside their product
({name (scope := "TauCeti.Topology.ImplicitAtlas.FiberProduct")}`TauCeti.ImplicitAtlas.fiberProd`,
whose data are such a restriction of $`\mathcal{A}_1 \times \mathcal{A}_2` by
{name (scope := "TauCeti.Topology.ImplicitAtlas.FiberProduct")}`TauCeti.ImplicitAtlas.toCore_fiberProd`).
The inclusion of deformation spaces $`\iota : D^{\mathcal{C}}_{I,J,B} \to D^{\mathcal{A}}_{I,J,B}`
({name}`TauCeti.ImplicitAtlas.Core.deformationInclusion`) is an equivariant map of pairs. This file
passes it to the deformation pairs and to the partial virtual complexes
({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`).

* *The deformation pairs.* For subsets $`K' \subseteq Y` and $`K \subseteq X` with
  $`K \cap Y \subseteq K'`, $`\iota` maps the pair
  $`(D^{\mathcal{C}}, D^{\mathcal{C}} \setminus Z_K')` to
  $`(D^{\mathcal{A}}, D^{\mathcal{A}} \setminus Z_K)`, equivariantly for $`\Gamma_B`
  ({forward}`TauCeti.ImplicitAtlas.Core.deformationPairInclusion`). It commutes with the
  restrictions of the deformation pairs along inclusions of supports
  ({forward}`TauCeti.ImplicitAtlas.Core.deformationPairRestriction_comp_deformationPairInclusion`)
  and with the comparisons $`D_{I,J,B} \to D_{I',J',B}` behind the interval arrows
  ({forward}`TauCeti.ImplicitAtlas.Core.deformationPairInclusion_comp_deformationPairArrow`).
* *The partial virtual complexes.* Taking invariant relative chains, the inclusion induces, for
  every $`d`, a map of K-presheaves on $`Y` from the partial virtual complex $`R^{\mathcal{C}}_{IJ}`
  of $`\mathcal{C}` to the pullback along $`Y \to X` ({name}`TopCat.KPresheaf.pullback`) of that of
  $`\mathcal{A}`, whose value on a compact $`K \subseteq Y` is $`R^{\mathcal{A}}_{IJ}(K)`
  ({forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion`): in each degree $`q` it is
  the map of invariant chains
  $`C_{d + m_B - q}(D^{\mathcal{C}}, D^{\mathcal{C}} \setminus Z_K) \to C_{d + m_B - q}(D^{\mathcal{A}}, D^{\mathcal{A}} \setminus Z_K)`
  of the inclusion. It commutes with the comparisons of partial virtual complexes and with the
  weighted interval arrows (see
  {forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap`
  and
  {forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow`),
  with the same weights $`|\Gamma_{J \setminus J'}|^{-1}`, since the groups of $`\mathcal{C}` are
  those of $`\mathcal{A}`.
* *The whole spaces.* For compact $`X` and $`Y`, the inclusion of deformation pairs of the whole
  spaces induces a map $`R^{\mathcal{C}}_{IJ}(Y) \longrightarrow R^{\mathcal{A}}_{IJ}(X)`
  ({forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop`), the map at which the
  traces are compared. Followed by the restriction of $`R^{\mathcal{A}}_{IJ}` from $`X` to $`Y`, it
  is the component at $`Y` of the inclusion of partial virtual complexes
  ({forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop_comp_map`), and it
  commutes with the interval arrows at the whole spaces
  ({forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop_comp_partialVirtualComplexArrow_app`).
  Its commutation with the traces is in
  {module -checked}`TauCeti.Topology.ImplicitAtlas.Trace.Restrict`.

Both partial complexes are formed with the same virtual dimension $`d`: this is Pardon's raw
reindexing, a chain map with the unshifted boundary. For a fiber product of virtual dimension
$`d_Z = d_1 + d_2 - n` inside the product of virtual dimension $`d_1 + d_2`, the partial complexes
of the product formed with $`d_1 + d_2` are those formed with $`d_Z` shifted by $`-n`, with the sign
$`(-1)^{n (q - n)}` in degree $`q` ({name}`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`);
so in the native grading of the product the inclusion raises the cochain degree by $`n`, the
codimension of the diagonal of $`M`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5 and 4.2.6 (the
  partial virtual complexes and their interval arrows) and the introduction to Section 5, which
  names the fiber-product property of virtual classes.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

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

/-! ### The deformation pairs -/

/-- *The inclusion of deformation pairs*
$`(D^{\mathcal{C}}_{I,J,B}, D^{\mathcal{C}}_{I,J,B} \setminus Z_{K'}) \longrightarrow (D^{\mathcal{A}}_{I,J,B}, D^{\mathcal{A}}_{I,J,B} \setminus Z_K)`
of the restriction $`\mathcal{C}` of {lean}`𝒜` to a subthickening with regular loci $`R_I`, for
subsets $`K' \subseteq Y` and $`K \subseteq X` with $`K \cap Y \subseteq K'`, induced by the
inclusion of deformation spaces. It is equivariant for $`\Gamma_B`
({name}`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationAction`), and a point outside
$`Z_K'` goes to a point outside $`Z_K`
({name}`TauCeti.ImplicitAtlas.Core.deformationInclusion_mem_deformationSupport_iff`). -/
def deformationPairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {K' : Set Y}
    {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairFunctor I hJB K' ⟶
      𝒜.deformationPairFunctor I hJB K where
  app _ := TopPair.ofSubsetMap (TopCat.ofHom (deformationInclusion hR I hJB))
    fun p hp h ↦ hp (deformationSupport_mono hK
      ((deformationInclusion_mem_deformationSupport_iff hR p).1 h))
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun p ↦ deformationInclusion_deformationAction hR g p)

/-- The inclusion of deformation pairs is the inclusion of deformation spaces. -/
@[simp]
theorem deformationPairInclusion_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K' : Set Y} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K')
    (y : SingleObj ((α : B) → Γ α))
    (p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB) :
    TopPair.Hom.fst ((deformationPairInclusion hR I hJB hK).app y) p =
      deformationInclusion hR I hJB p :=
  TopPair.ofSubsetMap_fst_apply
    (X := TopCat.of (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB))
    _ _ p

/-- *The inclusion of deformation pairs commutes with the restrictions* of the deformation pairs
along inclusions of supports $`K'_1 \subseteq K'_2` in {lean}`Y` and $`K_1 \subseteq K_2` in
{lean}`X`: both composites are induced by the inclusion of deformation spaces. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationPairInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K'₁ K'₂ : Set Y} {K₁ K₂ : Set X} (h' : K'₁ ⊆ K'₂) (h : K₁ ⊆ K₂)
    (hK₁ : Subtype.val ⁻¹' K₁ ⊆ K'₁) (hK₂ : Subtype.val ⁻¹' K₂ ⊆ K'₂) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairRestriction I hJB h' ≫
        deformationPairInclusion hR I hJB hK₁ =
      deformationPairInclusion hR I hJB hK₂ ≫ 𝒜.deformationPairRestriction I hJB h := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairRestriction_app,
    deformationPairRestriction_app]
  -- Both composites have ambient map `deformationInclusion`, since the restrictions are identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- *The inclusion of deformation pairs commutes with the comparisons* of deformation pairs
$`D_{I,J,B} \to D_{I',J',B}` ({name}`TauCeti.ImplicitAtlas.Core.deformationPairArrow`), for
$`I \subseteq I' \subseteq J' \subseteq J \subseteq B`
({name}`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationMap`). -/
@[reassoc]
theorem deformationPairInclusion_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) {K' : Set Y} {K : Set X}
    (hK : Subtype.val ⁻¹' K ⊆ K') :
    deformationPairInclusion hR I hJB hK ≫ 𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationPairArrow hII' hI'J' hJ'J
          hJB K' ≫ deformationPairInclusion hR I' (hJ'J.trans hJB) hK := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairArrow_app, deformationPairArrow_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
    (deformationInclusion_deformationMap hR hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0).symm)

/-! ### The partial virtual complexes -/

section Complexes

variable (k : Type u) [CommRing k] (d : ℤ)

/-- *The inclusion of partial virtual complexes*
$`R^{\mathcal{C}}_{IJ}(K) \longrightarrow R^{\mathcal{A}}_{IJ}(K)` of the restriction $`\mathcal{C}`
of {lean}`𝒜` to a subthickening with regular loci $`R_I`, for compact sets $`K` of {lean}`Y`, read
as compact sets of {lean}`X` through the pullback of K-presheaves along $`Y \to X`
({name}`TopCat.KPresheaf.pullback`): the map of invariant relative chains
$`C_{d + m_B - q}(D^{\mathcal{C}}, D^{\mathcal{C}} \setminus Z_K; o_{E_B}^\vee)^{\Gamma_B} \to C_{d + m_B - q}(D^{\mathcal{A}}, D^{\mathcal{A}} \setminus Z_K; o_{E_B}^\vee)^{\Gamma_B}`
induced by the inclusion of deformation pairs, a map of K-presheaves. Both complexes are formed with
the same virtual dimension {lean}`d`. -/
def partialVirtualComplexInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplex k d I hJB ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).obj
        (𝒜.partialVirtualComplex k d I hJB) where
  app K := (invariantChainsFunctor ρ k B _).map
    (deformationPairInclusion hR I hJB (Set.preimage_image_eq _ Subtype.val_injective).subset)
  naturality K L h := by
    let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans (F.congr_map ?_) (F.map_comp _ _))
    rw [deformationPairPresheaf_map, deformationPairPresheaf_map]
    exact (deformationPairRestriction_comp_deformationPairInclusion hR I hJB
      (SetLike.coe_subset_coe.2 (leOfHom h.unop))
      (Compacts.map_mono _ (TopCat.ofHom (ContinuousMap.subtypeVal Y)).hom.continuous
        (leOfHom h.unop)) _ _)

variable {k d}

/-- The component at {lean}`K` of the inclusion of partial virtual complexes is the map of invariant
relative chains induced by the inclusion of the deformation pairs of {lean}`K`. -/
theorem partialVirtualComplexInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (partialVirtualComplexInclusion hR k d I hJB).app K =
      (invariantChainsFunctor ρ k B _).map (deformationPairInclusion hR I hJB
        (Set.preimage_image_eq _ Subtype.val_injective).subset) :=
  (rfl)

/-- *The inclusion of partial virtual complexes commutes with their comparisons*
$`R_{IJ} \longrightarrow R_{I'J'}` ({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`),
for $`I \subseteq I' \subseteq J' \subseteq J \subseteq B`. -/
@[reassoc]
theorem partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexInclusion hR k d I hJB ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB) =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexMap k d hII'
          hI'J' hJ'J hJB ≫ partialVirtualComplexInclusion hR k d I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pullback_map_app,
    partialVirtualComplexMap_app, partialVirtualComplexMap_app, partialVirtualComplexInclusion_app,
    partialVirtualComplexInclusion_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map
    (deformationPairInclusion_comp_deformationPairArrow hR hII' hI'J' hJ'J hJB _)

/-- *The inclusion of partial virtual complexes commutes with the interval arrows*
({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`): the comparisons commute with it,
and the weights $`|\Gamma_{J \setminus J'}|^{-1}` are the same, since the groups of the restriction
are those of {lean}`𝒜`. -/
@[reassoc]
theorem partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexInclusion hR k d I hJB ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Y))).map
          (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB) =
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexArrow k hΓ d hII'
          hI'J' hJ'J hJB ≫ partialVirtualComplexInclusion hR k d I' (hJ'J.trans hJB) := by
  rw [partialVirtualComplexArrow_def, partialVirtualComplexArrow_def,
    TopCat.KPresheaf.pullback_map_smul, Linear.comp_smul,
    Linear.smul_comp, partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap]

/-! ### The whole spaces -/

variable [CompactSpace X] [CompactSpace Y] (k d)

/-- *The inclusion of the partial virtual complexes of the whole spaces*
$`R^{\mathcal{C}}_{IJ}(Y) \longrightarrow R^{\mathcal{A}}_{IJ}(X)`, for compact {lean}`X` and
{lean}`Y`: the map of invariant relative chains induced by the inclusion of the deformation pairs of
the whole spaces. Followed by the restriction of $`R^{\mathcal{A}}_{IJ}` from {lean}`X` to
{lean}`Y`, it is the component at {lean}`Y` of the inclusion of partial virtual complexes
({forward}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusionTop_comp_map`). -/
def partialVirtualComplexInclusionTop (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplex k d I hJB).obj
        (Opposite.op ⊤) ⟶
      (𝒜.partialVirtualComplex k d I hJB).obj (Opposite.op ⊤) :=
  (invariantChainsFunctor ρ k B _).map (deformationPairInclusion hR I hJB (by simp))

variable {k d}

/-- The inclusion of the partial virtual complexes of the whole spaces is the map of invariant
relative chains induced by the inclusion of the deformation pairs of the whole spaces. -/
theorem partialVirtualComplexInclusionTop_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    partialVirtualComplexInclusionTop hR k d I hJB =
      (invariantChainsFunctor ρ k B _).map (deformationPairInclusion hR I hJB (by simp)) :=
  (rfl)

/-- The inclusion of the partial virtual complexes of the whole spaces, followed by the restriction
of $`R^{\mathcal{A}}_{IJ}` from {lean}`X` to the image of {lean}`Y`, is the component at {lean}`Y`
of the inclusion of partial virtual complexes: both are induced by the inclusion of deformation
spaces. -/
theorem partialVirtualComplexInclusionTop_comp_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    partialVirtualComplexInclusionTop hR k d I hJB ≫
        (𝒜.partialVirtualComplex k d I hJB).map (opHomOfLE le_top) =
      (partialVirtualComplexInclusion hR k d I hJB).app (Opposite.op ⊤) := by
  rw [partialVirtualComplexInclusionTop_def, partialVirtualComplex_map,
    partialVirtualComplexInclusion_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (F.congr_map (NatTrans.ext (funext fun _ ↦ ?_)))
  rw [NatTrans.comp_app, deformationPairRestriction_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _
    (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- *The inclusion of the partial virtual complexes of the whole spaces commutes with the interval
arrows* ({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`) at the whole spaces. -/
@[reassoc]
theorem partialVirtualComplexInclusionTop_comp_partialVirtualComplexArrow_app
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    partialVirtualComplexInclusionTop hR k d I hJB ≫
        (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB).app (Opposite.op ⊤) =
      (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplexArrow k hΓ d hII'
          hI'J' hJ'J hJB).app (Opposite.op ⊤) ≫
        partialVirtualComplexInclusionTop hR k d I' (hJ'J.trans hJB) := by
  rw [partialVirtualComplexArrow_def, partialVirtualComplexArrow_def, NatTrans.app_smul,
    NatTrans.app_smul, Linear.comp_smul, Linear.smul_comp, partialVirtualComplexMap_app,
    partialVirtualComplexMap_app, partialVirtualComplexInclusionTop_def,
    partialVirtualComplexInclusionTop_def]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine congrArg _ ((F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _)))
  exact F.congr_map (deformationPairInclusion_comp_deformationPairArrow hR hII' hI'J' hJ'J hJB _)

end Complexes

end Core

end TauCeti.ImplicitAtlas
