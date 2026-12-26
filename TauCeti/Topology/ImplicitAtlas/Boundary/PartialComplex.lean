/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary partial complexes of an implicit atlas with boundary

Let $`\mathcal{A}` be an implicit atlas with boundary ({name}`TauCeti.ImplicitAtlasWithBoundary`) of
virtual dimension $`d` on $`X`, with closed boundary $`\partial X`, and let
$`I \subseteq J \subseteq B` be finite sets of indices, $`m_B = \dim E_B`. Its partial virtual
complexes ({name}`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`)

$`R_{IJ}(K)^q = C_{d + m_B - q}(D_{I,J,B}, D_{I,J,B} \setminus Z_K; o_{E_B}^\vee)^{\Gamma_B}`

are the relative ones. The absolute partial complexes of Pardon are cones over the *boundary
partial complexes*, the invariant chains on the physical boundary piece $`\partial_x D_{I,J,B}`
({name}`TauCeti.ImplicitAtlasWithBoundary.deformationBoundary`) one dimension lower:

$`N_{IJ}(K)^q = C_{d + m_B - 1 - q}(\partial_x D_{I,J,B}, \partial_x D_{I,J,B} \setminus Z_K; o_{E_B}^\vee)^{\Gamma_B}`.

The physical boundary piece is the deformation space $`D^\partial_{I,J,B}` of the boundary atlas
({name}`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`), an implicit atlas of virtual dimension
$`d - 1` on $`\partial X`, through the closed embedding
{name}`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryInclusion`, and the support
$`Z_K \cap \partial_x D` is the support of $`K \cap \partial X` for the boundary atlas. So
$`N_{IJ}(K)` is the partial virtual complex of the boundary atlas at the compact set
$`K \cap \partial X`, and this file defines it that way: $`N_{IJ}` is the pushforward along the
closed inclusion $`\partial X \subseteq X` ({name}`TopCat.KPresheaf.pushforward`) of the partial
virtual complex of the boundary atlas, of virtual dimension $`d - 1`
({forward}`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplex`). This makes it a
K-presheaf of cochain complexes on $`X`, with the interval arrows of the boundary atlas.

* *The inclusion of the boundary pairs.* For compact $`K \subseteq X`, the inclusion
  $`D^\partial_{I,J,B} \to D_{I,J,B}` is an equivariant map of pairs
  $`(D^\partial, D^\partial \setminus Z^\partial_{K \cap \partial X}) \longrightarrow (D, D \setminus Z_K)`
  ({forward}`TauCeti.ImplicitAtlasWithBoundary.deformationBoundaryPairInclusion`), compatible with
  the restrictions in $`K` and with the comparison maps of the deformation pairs.
* *The boundary chain map.* On invariant chains it induces the map of K-presheaves
  $`N_{IJ} \longrightarrow R_{IJ}^{d-1}` from the boundary partial complex to the partial virtual
  complex $`R_{IJ}^{d-1}` of $`\mathcal{A}` computed with virtual dimension $`d - 1`, that is,
  $`R_{IJ}^{d-1}(K)^q = C_{d + m_B - 1 - q}(D_{I,J,B}, D_{I,J,B} \setminus Z_K; o_{E_B}^\vee)^{\Gamma_B}`
  ({forward}`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexι`). This is the
  pushforward $`i_*` of chains along $`\partial_x D \subseteq D`, the map from which the absolute
  partial complex is the cone. It commutes with the unweighted comparison maps and with the interval
  arrows, which carry the same weights $`|\Gamma_{J \setminus J'}|^{-1}` on both sides
  ({forward (full := TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app)}`boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app`
  in the namespace {name}`TauCeti.ImplicitAtlasWithBoundary`). So the boundary partial complexes
  form an interval diagram on the subsets of $`B`
  ({forward}`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagram`), and the boundary
  chain maps form a map of interval diagrams to the partial virtual complexes of virtual dimension
  $`d - 1` ({forward}`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι`).
* *Homotopy K-sheaf.* On a locally compact Hausdorff space, and for coefficients in which the
  orders of the isotropy groups are units, the boundary partial complexes are homotopy K-sheaves
  ({forward}`TauCeti.ImplicitAtlasWithBoundary.isHomotopyKSheaf_boundaryPartialVirtualComplex`), as
  pushforwards of the partial virtual complexes of the boundary atlas along a proper map.

The cone itself, with its comparison to the native cochain cone, is not treated here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.2.3 (the restriction
  to the boundary), Definition 4.2.5 (the relative and absolute partial complexes), Definition 4.2.6
  (the weighted interval arrows) and Lemma A.3.3 (pushforward of homotopy K-sheaves).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The inclusion of the boundary deformation pairs -/

/-- *The inclusion of the boundary deformation pairs.* For $`K' \subseteq \partial X` containing
$`K \cap \partial X`, the inclusion $`D^\partial_{I,J,B} \to D_{I,J,B}` of the deformation space of
the boundary atlas ({name}`deformationBoundaryInclusion`) is an equivariant map of pairs
$`(D^\partial_{I,J,B}, D^\partial_{I,J,B} \setminus Z^\partial_{K'}) \longrightarrow (D_{I,J,B}, D_{I,J,B} \setminus Z_K)`:
a point whose image lies in $`Z_K` lies in the support of $`K \cap \partial X` for the boundary
atlas ({name}`deformationBoundaryInclusion_mem_deformationSupport_iff`). -/
def deformationBoundaryPairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {K' : Set bd}
    {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') :
    𝒜.boundaryAtlas.deformationPairFunctor I hJB K' ⟶ 𝒜.deformationPairFunctor I hJB K where
  app _ := TopPair.ofSubsetMap
    (TopCat.ofHom ⟨𝒜.deformationBoundaryInclusion I hJB,
      𝒜.continuous_deformationBoundaryInclusion I hJB⟩)
    fun p hp h ↦ hp (deformationSupport_mono hK
      ((deformationBoundaryInclusion_mem_deformationSupport_iff p).1 h))
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun p ↦
      deformationBoundaryInclusion_deformationAction g p) ..

/-- The inclusion of the boundary deformation pairs is the inclusion
$`D^\partial_{I,J,B} \to D_{I,J,B}`. -/
@[simp]
theorem deformationBoundaryPairInclusion_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K' : Set bd} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K')
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.deformationBoundaryPairInclusion I hJB hK).app Y) p =
      𝒜.deformationBoundaryInclusion I hJB p :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.boundaryAtlas.deformationSpace I hJB)) _ _ p

/-- The components of the inclusion of the boundary deformation pairs are the maps of pairs
induced by the inclusion $`D^\partial_{I,J,B} \to D_{I,J,B}`. -/
theorem deformationBoundaryPairInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K' : Set bd} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationBoundaryPairInclusion I hJB hK).app Y = TopPair.ofSubsetMap
      (B := (𝒜.boundaryAtlas.deformationSupport I hJB K')ᶜ) (B' := (𝒜.deformationSupport I hJB K)ᶜ)
      (TopCat.ofHom ⟨𝒜.deformationBoundaryInclusion I hJB,
        𝒜.continuous_deformationBoundaryInclusion I hJB⟩)
      fun p hp h ↦ hp (deformationSupport_mono hK
        ((deformationBoundaryInclusion_mem_deformationSupport_iff p).1 h)) :=
  (rfl)

variable {𝒜}

/-- The inclusion of the boundary deformation pairs commutes with the restrictions along
$`K \subseteq L` and $`K' \subseteq L'`. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationBoundaryPairInclusion {I J B : Finset A}
    (hJB : J ⊆ B) {K' L' : Set bd} {K L : Set X} (h' : K' ⊆ L') (h : K ⊆ L)
    (hK : Subtype.val ⁻¹' K ⊆ K') (hL : Subtype.val ⁻¹' L ⊆ L') :
    𝒜.boundaryAtlas.deformationPairRestriction I hJB h' ≫
        𝒜.deformationBoundaryPairInclusion I hJB hK =
      𝒜.deformationBoundaryPairInclusion I hJB hL ≫ 𝒜.deformationPairRestriction I hJB h := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  simp only [NatTrans.comp_app, deformationPairRestriction_app,
    deformationBoundaryPairInclusion_app]
  -- Both composites have ambient map the inclusion, since the restrictions are identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The inclusion of the boundary deformation pairs commutes with the comparisons of deformation
pairs ({name}`deformationBoundaryInclusion_deformationMap`). -/
@[reassoc]
theorem deformationBoundaryPairInclusion_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) {K' : Set bd} {K : Set X}
    (hK : Subtype.val ⁻¹' K ⊆ K') :
    𝒜.deformationBoundaryPairInclusion I hJB hK ≫ 𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K =
      𝒜.boundaryAtlas.deformationPairArrow hII' hI'J' hJ'J hJB K' ≫
        𝒜.deformationBoundaryPairInclusion I' (hJ'J.trans hJB) hK := by
  -- Both composites have ambient map `p ↦ (e, t, ψ_J'J(x))`.
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply
    fun p ↦ ?_))
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [deformationBoundaryPairInclusion_app_fst_apply (p := p), deformationPairArrow_app_fst_apply,
    𝒜.boundaryAtlas.deformationPairArrow_app_fst_apply (p := p),
    deformationBoundaryPairInclusion_app_fst_apply]
  exact (deformationBoundaryInclusion_deformationMap p 0).symm

/-! ### The boundary partial complexes -/

section Complexes

variable (k : Type u) [CommRing k]

variable (𝒜) in
/-- *The boundary partial complex* $`N_{IJ}` of an implicit atlas with boundary of virtual dimension
{lean}`d` (Pardon, Definition 4.2.5), for $`I \subseteq J \subseteq B`: the K-presheaf of cochain
complexes on {lean}`X` whose value on a compact set $`K` is the partial virtual complex of the
boundary atlas, of virtual dimension $`d - 1`, at $`K \cap \partial X`, namely
$`N_{IJ}(K)^q = C_{d + m_B - 1 - q}(\partial_x D_{I,J,B}, \partial_x D_{I,J,B} \setminus Z_K; o_{E_B}^\vee)^{\Gamma_B}`.
It is the pushforward along the proper inclusion $`\partial X \subseteq X`
({name}`TopCat.KPresheaf.pushforward`) of the partial virtual complex of the boundary atlas. -/
-- The body is exposed so that the values are definitionally the partial virtual complexes of the
-- boundary atlas: the boundary chain map, a map out of these values, typechecks only then.
@[expose]
def boundaryPartialVirtualComplex (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
    𝒜.isClosed_baseBoundary.isProperMap_subtypeVal).obj
      (𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB)

/-- The value of the boundary partial complex on a compact set $`K \subseteq X` is the partial
virtual complex of the boundary atlas, of virtual dimension $`d - 1`, on $`K \cap \partial X`. -/
@[simp]
theorem boundaryPartialVirtualComplex_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplex k I hJB).obj K =
      (𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB).obj
        (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) :=
  TopCat.KPresheaf.pushforward_obj_obj ..

/-- The restrictions of the boundary partial complex are those of the partial virtual complex of the
boundary atlas, of virtual dimension $`d - 1`, along
$`L \cap \partial X \subseteq K \cap \partial X`. -/
theorem boundaryPartialVirtualComplex_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.boundaryPartialVirtualComplex k I hJB).map h =
      (𝒜.boundaryAtlas.partialVirtualComplex k (d - 1) I hJB).map
        (homOfLE (Compacts.properPreimage_mono 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal
          (leOfHom h.unop))).op :=
  TopCat.KPresheaf.pushforward_obj_map ..

variable (𝒜) in
/-- *The boundary chain map* $`i_* \colon N_{IJ} \longrightarrow R_{IJ}^{d-1}` of an implicit atlas
with boundary: the map of K-presheaves from the boundary partial complex to the partial virtual
complex $`R_{IJ}^{d-1}` of {lean}`𝒜` computed with virtual dimension $`d - 1`, induced on invariant
chains by the inclusion of the boundary deformation pairs. In cochain degree $`q` it pushes the
chains of dimension $`d + m_B - 1 - q` on $`\partial_x D_{I,J,B}` forward to $`D_{I,J,B}`. -/
def boundaryPartialVirtualComplexι (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒜.boundaryPartialVirtualComplex k I hJB ⟶ 𝒜.partialVirtualComplex k (d - 1) I hJB where
  app K := (invariantChainsFunctor ρ k B _).map
    (𝒜.deformationBoundaryPairInclusion I hJB (K := K.unop)
      (K' := Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)
      (Compacts.coe_properPreimage _ _).superset)
  naturality K L h := by
    let F := invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    refine F.congr_map ?_
    simp only [deformationPairPresheaf_map]
    exact deformationPairRestriction_comp_deformationBoundaryPairInclusion hJB _ _ _ _

/-- The component at {lean}`K` of the boundary chain map is the map of invariant chains induced by
the inclusion of the boundary deformation pairs of {lean}`K`. -/
theorem boundaryPartialVirtualComplexι_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K = (invariantChainsFunctor ρ k B _).map
      (𝒜.deformationBoundaryPairInclusion I hJB (K := K.unop)
        (K' := Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)
        (Compacts.coe_properPreimage _ _).superset) :=
  (rfl)

/-- *The boundary chain map commutes with the comparisons of partial complexes*, for
$`I \subseteq I' \subseteq J' \subseteq J \subseteq B` and a compact set $`K \subseteq X`: the
comparison maps of the boundary atlas, at $`K \cap \partial X`, are those of {lean}`𝒜` restricted to
the physical boundary pieces. -/
@[reassoc]
theorem boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexMap_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K ≫
        (𝒜.partialVirtualComplexMap k (d - 1) hII' hI'J' hJ'J hJB).app K =
      (𝒜.boundaryAtlas.partialVirtualComplexMap k (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexι k I' (hJ'J.trans hJB)).app K := by
  simp only [partialVirtualComplexMap_app, boundaryPartialVirtualComplexι_app]
  -- Both sides are images under the invariant chains of composites of maps of pairs.
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _
    (deformationBoundaryPairInclusion_comp_deformationPairArrow hII' hI'J' hJ'J hJB _)).trans
      (Functor.map_comp _ _ _))

variable (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- *The boundary chain map commutes with the interval arrows*, for
$`I \subseteq I' \subseteq J' \subseteq J \subseteq B` and a compact set $`K \subseteq X`: both
interval arrows are the comparison maps weighted by $`|\Gamma_{J \setminus J'}|^{-1}`. -/
@[reassoc]
theorem boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualComplexι k I hJB).app K ≫
        (𝒜.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app K =
      (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1) hII' hI'J' hJ'J hJB).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) ≫
        (𝒜.boundaryPartialVirtualComplexι k I' (hJ'J.trans hJB)).app K := by
  simp only [partialVirtualComplexArrow_def, NatTrans.app_smul, Linear.comp_smul,
    boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexMap_app]
  exact (Linear.smul_comp _ _ _ _ _ _).symm

variable (𝒜) in
/-- *The interval diagram of boundary partial complexes* of a finite set {lean}`B` of indices: the
boundary partial complex $`N_{IJ}` on each interval $`I \subseteq J` of subsets of {lean}`B`, and
the weighted interval arrows of the boundary atlas, pushed forward to {lean}`X`
({name}`TopCat.KPresheaf.pushforward`). -/
-- The body is exposed so that the values are definitionally the boundary partial complexes: the
-- statement of `boundaryPartialVirtualDiagram_obj` typechecks only then.
@[expose]
def boundaryPartialVirtualDiagram (B : Finset A) :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)) :=
  𝒜.boundaryAtlas.partialVirtualDiagram k hΓ (d - 1) B ⋙
    TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
      𝒜.isClosed_baseBoundary.isProperMap_subtypeVal

/-- The value of the interval diagram of boundary partial complexes on an interval $`I \subseteq J`
of subsets of {lean}`B` is the boundary partial complex $`N_{IJ}`. -/
@[simp]
theorem boundaryPartialVirtualDiagram_obj (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualDiagram k hΓ B).obj x =
      𝒜.boundaryPartialVirtualComplex k x.unop.fst.val x.unop.snd.property :=
  (rfl)

/-- The arrows of the interval diagram of boundary partial complexes are the weighted interval
arrows of the boundary atlas, of virtual dimension $`d - 1`, on $`K \cap \partial X`
({name}`partialVirtualDiagram_map` pushed forward along $`\partial X \subseteq X`). -/
theorem boundaryPartialVirtualDiagram_map_app (B : Finset A)
    {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((𝒜.boundaryPartialVirtualDiagram k hΓ B).map f).app K =
      (𝒜.boundaryAtlas.partialVirtualComplexArrow k hΓ (d - 1)
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property).app
          (op (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop)) :=
  TopCat.KPresheaf.pushforward_map_app ..

variable (𝒜) in
/-- *The boundary chain maps as a map of interval diagrams*: on each interval $`I \subseteq J` of
subsets of {lean}`B`, the boundary chain map $`N_{IJ} \longrightarrow R_{IJ}^{d-1}` to the partial
virtual complex of virtual dimension $`d - 1`. These commute with the interval arrows
({name}`boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app`). -/
def boundaryPartialVirtualDiagramι (B : Finset A) :
    𝒜.boundaryPartialVirtualDiagram k hΓ B ⟶ 𝒜.partialVirtualDiagram k hΓ (d - 1) B where
  app x := 𝒜.boundaryPartialVirtualComplexι k x.unop.fst.val x.unop.snd.property
  naturality _ _ _ := NatTrans.ext (funext fun K ↦
    (boundaryPartialVirtualComplexι_app_comp_partialVirtualComplexArrow_app k hΓ _ _ _ _ K).symm)

/-- The component of the map of interval diagrams at an interval $`I \subseteq J` is the boundary
chain map $`N_{IJ} \longrightarrow R_{IJ}^{d-1}`. -/
@[simp]
theorem boundaryPartialVirtualDiagramι_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.boundaryPartialVirtualDiagramι k hΓ B).app x =
      𝒜.boundaryPartialVirtualComplexι k x.unop.fst.val x.unop.snd.property :=
  (rfl)

include hΓ in
/-- *The boundary partial complexes are homotopy K-sheaves.* For an implicit atlas with boundary on
a locally compact Hausdorff space, and coefficients in a commutative ring in which the orders of the
isotropy groups are units, the boundary partial complex $`N_{IJ}` is a homotopy K-sheaf: it is the
pushforward along the proper inclusion $`\partial X \subseteq X` of the partial virtual complex of
the boundary atlas, which is one
({name}`TauCeti.ImplicitAtlas.Core.isHomotopyKSheaf_partialVirtualComplex`), and pushforward along a
proper map preserves homotopy K-sheaves ({name}`TopCat.KPresheaf.IsHomotopyKSheaf.pushforward`). -/
theorem isHomotopyKSheaf_boundaryPartialVirtualComplex [T2Space X] [LocallyCompactSpace X]
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.boundaryPartialVirtualComplex k I hJB).IsHomotopyKSheaf := by
  have : LocallyCompactSpace bd := 𝒜.isClosed_baseBoundary.locallyCompactSpace
  exact TopCat.KPresheaf.IsHomotopyKSheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal bd))
    𝒜.isClosed_baseBoundary.isProperMap_subtypeVal
    (𝒜.boundaryAtlas.isHomotopyKSheaf_partialVirtualComplex (k := k) hΓ (d - 1) I hJB)

end Complexes

end TauCeti.ImplicitAtlasWithBoundary
