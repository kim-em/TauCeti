/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Chains
public import TauCeti.Topology.Sheaves.KSheaf.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative singular chains as a homotopy K-sheaf

Let $`X` be a Hausdorff space and $`Z` a monotone assignment of a subset $`Z(K)` of a space $`M` to
each compact subset $`K` of $`X`. For an integer $`p`, the K-presheaf of cochain complexes
$`K \mapsto C_{p - \cdot}(M, M \setminus Z K)` ({forward}`TauCeti.localChainKPresheaf`) places the
relative singular chains $`C_n(M, M \setminus Z K)` in cochain degree $`p - n`, through Mathlib's
embedding {forward_lean}`ComplexShape.embeddingUpIntLE p`, and restricts along the maps induced by
the identity of $`M`.

This file proves that it is a homotopy K-sheaf ({name}`TopCat.KPresheaf.IsHomotopyKSheaf`, Pardon,
Definition A.2.5) when $`Z` takes $`\bot` to $`\emptyset`, unions to unions and intersections to
intersections, its values are closed, and a compact subset of $`M` disjoint from $`Z(K)` is disjoint
from $`Z(L)` for some compact neighbourhood $`L` of $`K`
({forward}`TauCeti.isHomotopyKSheaf_localChainKPresheaf`). The three axioms are the chain-level
properties of relative singular chains along closed sets (Pardon, Lemma A.6.3), proved in
{module}`TauCeti.AlgebraicTopology.Singular.LocalHomology.Chains`:

* the chains along $`Z \bot = \emptyset` vanish
  ({forward}`TauCeti.acyclic_localChainKPresheaf_obj_bot`);
* the Mayer–Vietoris map $`\operatorname{mappingCone}(\varphi) \longrightarrow F(K_2 \cap K_3)` is a
  quasi-isomorphism ({forward}`TauCeti.quasiIso_localChainKPresheaf_mayerVietorisDesc`): the
  Mayer–Vietoris sequence of relative chains along the closed sets $`Z K_2` and $`Z K_3` is short
  exact up to a quasi-isomorphism, and the mapping cone of the monomorphism of a short exact
  sequence maps quasi-isomorphically to its cokernel
  ({name}`CochainComplex.mappingCone.quasiIso_desc_of_shortExact`);
* $`F(K)` is the colimit of the $`F(L)` over the compact neighbourhoods $`L` of $`K`
  ({forward}`TauCeti.localChainKPresheaf.isColimitCoconeOfCompacts`), already as complexes, since a
  singular simplex of $`M \setminus Z K` has compact image.

For $`M = X` and $`Z(K) = K`, on a locally compact Hausdorff space, this is the homotopy K-sheaf
$`K \mapsto C_{p - \cdot}(X, X \setminus K)`
({forward}`TauCeti.isHomotopyKSheaf_localChainKPresheaf_coe`), whose cohomology in degree $`p - n`
is the local homology $`H_n(X, X \setminus K)` (Mathlib's
{name}`HomologicalComplex.extendHomologyIso`). A general $`Z` covers relative chains supported along
preimages: in Pardon's construction of virtual fundamental cycles, the partial virtual complexes of
an implicit atlas are built from relative chains $`C(D, D \setminus Z_K)` on a deformation space
$`D`, along the closed sets $`Z_K \subseteq D` lying over the compact sets $`K` of the base, and
their homotopy K-sheaf property is the input to the comparison of virtual and Čech cohomology.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition A.2.5 (homotopy
  K-sheaves) and Lemma A.6.3 (relative singular chains).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex CochainComplex

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : TopCat.{w}} {M : Type w} [TopologicalSpace M]

-- The body is exposed so that the values are definitionally the extended chain complexes: the
-- statement of `localChainKPresheaf_map`, a map between values, typechecks only then.
/-- The K-presheaf of relative singular chains $`K \mapsto C_{p - \cdot}(M, M \setminus Z K)` along
a monotone assignment {lean}`Z` of subsets of {lean}`M` to the compact subsets of {name}`X`: the
chains $`C_n(M, M \setminus Z K)` sit in cochain degree $`p - n`, and the restriction maps are
induced by the identity of {lean}`M`. -/
@[expose]
def localChainKPresheaf (Z : Compacts X →o Set M) (p : ℤ) :
    TopCat.KPresheaf (CochainComplex A ℤ) X where
  obj K := (localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p)
  map h := extendMap (localChainRestriction R (Z.monotone (leOfHom h.unop))) _
  map_id _ := by rw [localChainRestriction_refl, extendMap_id]
  map_comp _ _ := by rw [← extendMap_comp, localChainRestriction_comp]

variable (Z : Compacts X →o Set M) (p : ℤ)

@[simp]
lemma localChainKPresheaf_obj (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheaf R Z p).obj K =
      (localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p) :=
  (rfl)

@[simp]
lemma localChainKPresheaf_map {K L : (Compacts X)ᵒᵖ} (h : K ⟶ L) :
    (localChainKPresheaf R Z p).map h =
      extendMap (localChainRestriction R (Z.monotone (leOfHom h.unop))) _ :=
  (rfl)

/-- *The empty-set axiom.* If $`Z \bot = \emptyset`, the chains
$`C(M, M \setminus Z \bot) = C(M, M)` vanish. -/
theorem acyclic_localChainKPresheaf_obj_bot (hZ : Z ⊥ = ∅) :
    ((localChainKPresheaf R Z p).obj (op ⊥)).Acyclic :=
  acyclic_of_isZero _ <| ((ComplexShape.embeddingUpIntLE p).extendFunctor A).map_isZero
    (hZ ▸ isZero_localChainComplex_empty R)

variable [T2Space X]

/-- *The Mayer–Vietoris axiom.* Let $`K_1 = K_2 \sqcap K_3` and $`K_4 = K_2 \sqcup K_3` for compact
sets, and suppose {lean}`Z K₂` and {lean}`Z K₃` are closed, {lean}`Z K₄ ⊆ Z K₂ ∪ Z K₃` and
{lean}`Z K₂ ∩ Z K₃ ⊆ Z K₁`. Then the map
$`\operatorname{mappingCone}(\varphi) \longrightarrow F(K_1)` of the Mayer–Vietoris sequence
$`F(K_4) \longrightarrow F(K_2) \boxplus F(K_3) \longrightarrow F(K_1)` of
$`F = \operatorname{localChainKPresheaf}(R, Z, p)` is a quasi-isomorphism. -/
theorem quasiIso_localChainKPresheaf_mayerVietorisDesc {K₁ K₂ K₃ K₄ : Compacts X}
    (h : Lattice.BicartSq K₁ K₂ K₃ K₄) (h₂ : IsClosed (Z K₂)) (h₃ : IsClosed (Z K₃))
    (h₄ : Z K₄ ⊆ Z K₂ ∪ Z K₃) (h₁ : Z K₂ ∩ Z K₃ ⊆ Z K₁) :
    QuasiIso ((localChainKPresheaf R Z p).mayerVietorisDesc h) := by
  -- the Mayer–Vietoris sequence `C₄ ⟶ C₂ ⊞ C₃ ⟶ C₁` of chains along `Z K₂` and `Z K₃`: its first
  -- map is a monomorphism, and the second map is a quasi-isomorphism from its cokernel
  have hc : ∀ {K L : Compacts X}, K ≤ L → (Z L)ᶜ ⊆ (Z K)ᶜ :=
    fun h ↦ compl_subset_compl.2 (Z.monotone h)
  have hW : (Z K₂)ᶜ ∩ (Z K₃)ᶜ ⊆ (Z K₄)ᶜ := by
    rw [← compl_union]
    exact compl_subset_compl.2 h₄
  have hZ : (Z K₁)ᶜ ⊆ (Z K₂)ᶜ ∪ (Z K₃)ᶜ := by
    rw [← compl_inter]
    exact compl_subset_compl.2 h₁
  have hab := TopCat.relativeMayerVietorisChainToBiprod_fromBiprod R (X := TopCat.of M)
    (hc h.le₂₄) (hc h.le₃₄) (hc h.le₁₂) (hc h.le₁₃)
  have := TopCat.mono_relativeMayerVietorisChainToBiprod R (X := TopCat.of M) (U := (Z K₂)ᶜ)
    (V := (Z K₃)ᶜ) (W := (Z K₄)ᶜ) (hc h.le₂₄) (hc h.le₃₄) hW
  have := TopCat.quasiIso_cokernelDesc_relativeMayerVietorisChainFromBiprod R (X := TopCat.of M)
    (U := (Z K₂)ᶜ) (V := (Z K₃)ᶜ) (W := (Z K₄)ᶜ) (Z := (Z K₁)ᶜ) h₂.isOpen_compl
    h₃.isOpen_compl (hc h.le₂₄) (hc h.le₃₄) (hc h.le₁₂) (hc h.le₁₃) hW hZ
  rw [TopCat.KPresheaf.mayerVietorisDesc_eq_desc]
  exact mappingCone.quasiIso_desc_extendMap_of_quasiIso_cokernelDesc _ hab
    (by rw [localChainRestriction_def, localChainRestriction_def])
    (by rw [localChainRestriction_def, localChainRestriction_def]) _

/-- *The continuity axiom.* Suppose every compact subset of {lean}`M` disjoint from {lean}`Z K` is
disjoint from $`Z(L)` for some compact neighbourhood $`L` of {lean}`K`. Then the relative chains
$`C_{p - \cdot}(M, M \setminus Z K)` are the colimit of the complexes
$`C_{p - \cdot}(M, M \setminus Z L)` over the compact neighbourhoods $`L` of {lean}`K`, through the
restriction maps. -/
def localChainKPresheaf.isColimitCoconeOfCompacts (K : Compacts X)
    (hK : ∀ T : Set M, IsCompact T → Disjoint T (Z K) → ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    IsColimit ((localChainKPresheaf R Z p).coconeOfCompacts K) := by
  -- `K` has a compact neighbourhood, as the empty set is disjoint from `Z K`
  have : Nonempty K.compactNhds :=
    let ⟨L, hL, _⟩ := hK ∅ isCompact_empty (empty_disjoint _)
    ⟨⟨L, hL⟩⟩
  have : HasColimitsOfSize.{w, w} A := has_colimits_of_hasCoequalizers_and_coproducts
  have hL : ∀ ⦃L L' : (K.compactNhds)ᵒᵖ⦄, (L ⟶ L') → Z L'.unop.val ⊆ Z L.unop.val :=
    fun _ _ h ↦ Z.monotone (leOfHom h.unop)
  -- relative chains along `Z K` are the colimit of those along the `Z L`, already as complexes
  have hc := isColimitOfPreserves ((ComplexShape.embeddingUpIntLE p).extendFunctor A)
    (isColimitMapCoconeSingularChainComplexComplPairCocone R hL
      (fun L ↦ Z.monotone (Compacts.subset_of_mem_compactNhds L.unop.property))
      fun T hT hTK ↦
        let ⟨L, hLK, hLT⟩ := hK T hT hTK
        ⟨op ⟨L, hLK⟩, hLT⟩)
  -- `TopPair.singularChainComplexFunctor` is a `def`; rewriting it through `toSSetPair` exposes
  -- the values `((SSetPair.chainComplexFunctor A).obj R).obj (toSSetPair.obj _)` of `hc`
  rw [TopPair.singularChainComplexFunctor_obj_eq_toSSetPair_comp] at hc
  -- the diagram and the cocone of `hc` are those of the K-presheaf: the components below are
  -- `Iso.refl`, because `localChainComplex R S` unfolds, through the `abbrev`s
  -- `localChainComplex`, `TopPair.singularChainComplex` and `SSetPair.chainComplex`, to
  -- `((SSetPair.chainComplexFunctor A).obj R).obj (toSSetPair.obj (TopPair.ofSubset Sᶜ))`, already
  -- at reducible transparency; only the maps need `localChainRestriction_def`, through `hR`
  have hR : ∀ {S T : Set M} (h : S ⊆ T), extendMap (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 h)) R) _ =
        extendMap (localChainRestriction R h) (ComplexShape.embeddingUpIntLE p) :=
    fun h ↦ congrArg (extendMap · _) (localChainRestriction_def R h).symm
  let α : (complPairDiagram hL ⋙ TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor A).obj R) ⋙
      (ComplexShape.embeddingUpIntLE p).extendFunctor A ≅
        (Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ localChainKPresheaf R Z p :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun h ↦
      (Category.comp_id _).trans ((hR (hL h)).trans (Category.id_comp _).symm)
  exact IsColimit.precomposeHomEquiv α _ (hc.ofIsoColimit (Cocone.ext (Iso.refl _) fun L ↦
    (Category.comp_id _).trans ((hR (Z.monotone (Compacts.subset_of_mem_compactNhds
      L.unop.property))).trans (Category.id_comp _).symm)))

/-- *Relative singular chains form a homotopy K-sheaf* (Pardon, Lemma A.6.3). Let {lean}`Z` assign
to each compact subset $`K` of a Hausdorff space {name}`X` a closed subset $`Z(K)` of {lean}`M`,
monotonically, with $`Z \bot = \emptyset`, $`Z (K \sqcup L) \subseteq Z K \cup Z L` and
$`Z K \cap Z L \subseteq Z (K \sqcap L)` (so that {lean}`Z` preserves $`\sqcup` and $`\sqcap`), such
that every compact subset of {lean}`M` disjoint from $`Z(K)` is disjoint from $`Z(L)` for some
compact neighbourhood $`L` of $`K`. Then $`K \mapsto C_{p - \cdot}(M, M \setminus Z K)` is a
homotopy K-sheaf. -/
theorem isHomotopyKSheaf_localChainKPresheaf (hbot : Z ⊥ = ∅)
    (hsup : ∀ K L, Z (K ⊔ L) ⊆ Z K ∪ Z L) (hinf : ∀ K L, Z K ∩ Z L ⊆ Z (K ⊓ L))
    (hclosed : ∀ K, IsClosed (Z K))
    (hnhds : ∀ (K : Compacts X) (T : Set M), IsCompact T → Disjoint T (Z K) →
      ∃ L ∈ K.compactNhds, Disjoint T (Z L)) :
    (localChainKPresheaf R Z p).IsHomotopyKSheaf where
  acyclic_bot := acyclic_localChainKPresheaf_obj_bot R Z p hbot
  quasiIso_mayerVietorisDesc h :=
    quasiIso_localChainKPresheaf_mayerVietorisDesc R Z p h (hclosed _) (hclosed _)
      (h.sup_eq ▸ hsup _ _) (h.inf_eq ▸ hinf _ _)
  exists_isColimit_quasiIso_desc K :=
    ⟨_, localChainKPresheaf.isColimitCoconeOfCompacts R Z p K (hnhds K), by
      rw [IsColimit.desc_self]
      infer_instance⟩

/-- *Local chains form a homotopy K-sheaf.* On a locally compact Hausdorff space {lean}`M`, the
relative singular chains $`K \mapsto C_{p - \cdot}(M, M \setminus K)` on the compact subsets of
{lean}`M` form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_localChainKPresheaf_coe [T2Space M] [LocallyCompactSpace M] :
    (localChainKPresheaf R (Compacts.coeOrderHom (TopCat.of M)) p).IsHomotopyKSheaf :=
  isHomotopyKSheaf_localChainKPresheaf R _ p rfl (fun _ _ ↦ subset_rfl) (fun _ _ ↦ subset_rfl)
    (fun K ↦ K.isCompact.isClosed) fun K _ hT hTK ↦
      let ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT.isClosed hTK.symm
      ⟨L, hL, hLT.symm⟩

end TauCeti
