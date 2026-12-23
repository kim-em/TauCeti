/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.RelativeCellComplex.Map
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Boundary
public import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TauCeti.Topology.CWComplex.Classical.Map
import Mathlib.Data.Set.PowersetCard
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Preorder
import TauCeti.Topology.CWComplex.Classical.Subcomplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The CW structure on geometric realizations of simplicial sets

This file equips the geometric realization $`|X|` of any simplicial set $`X` with a CW complex
structure (using the chosen disk parametrization {name}`TauCeti.standardCellBallToOrderedSimplex`),
with canonical $`n`-cell indexing by the nondegenerate $`n`-simplices of $`X`, canonical skeletal
filtration by $`|\operatorname{skeleton}(X, n)|`, and characteristic maps
$`\operatorname{toTopObjMk}(\sigma_1) \circ \operatorname{standardCellBallToOrderedSimplex}(n)`.

For any monomorphism $`i : X \longrightarrow Y` in {name}`SSet`, transporting Mathlib's simplicial
relative cell complex {name}`SSet.relativeCellComplexOfMono` applied to $`i` along the left adjoint
{name}`SSet.toTop` and reindexing its basic cells along {name}`SSet.toTopBoundaryInclusionArrowIso`
yields a categorical relative CW complex {forward}`SSet.toTopRelativeCWComplex` applied to $`i`, a
{name}`TopCat.RelativeCWComplex` structure on {lean}`SSet.toTop.map` applied to $`i`. In particular,
monomorphisms of simplicial sets realize to closed embeddings
({forward}`SSet.isClosedEmbedding_toTop_map`), so a continuous map into $`|Y|` whose range lies in
the range of $`|i|` factors through $`|X|`
({forward}`SSet.exists_toTop_map_comp_eq_of_range_subset`). Every realization $`|X|` carries a
categorical CW structure ({forward_lean}`SSet.toTopCWComplex X`), is Hausdorff
({forward}`SSet.t2Space_toTop`), has CW type ({forward}`SSet.cwType_toTop`), and receives a
classical CW structure {forward_lean}`SSet.simplicialRealizationCW X`.

Under this CW structure:
* the $`n`-cells identify canonically with {name}`SSet.nonDegenerate` of $`X` in degree $`n`
  ({forward}`SSet.simplicialRealizationCWCellEquiv`), with characteristic maps given explicitly by
  {forward}`SSet.simplicialRealizationCW_map_apply`;
* the realization of $`\operatorname{skeleton}(X, n)` is
  {name (full := Topology.RelCWComplex.skeletonLT)}`skeletonLT` {name (full := Set.univ)}`univ`
  $`n`, so $`|\operatorname{skeleton}(X, n + 1)|` is the classical $`n`-skeleton
  {name (full := Topology.CWComplex.skeleton)}`CWComplex.skeleton` {name (full := Set.univ)}`univ`
  $`n` ({forward}`SSet.range_toTop_map_skeleton_ι`,
  {forward}`SSet.range_toTop_map_skeleton_succ_ι`);
* every simplicial map $`f : X \longrightarrow Y` realizes to a cellular map
  ({forward}`SSet.mapsTo_toTop_map_skeletonLT`, {forward}`SSet.isCellular_toTop_map`);
* every subcomplex $`A`, a {name}`SSet.Subcomplex` of $`X`, realizes to a CW subcomplex
  ({forward}`SSet.Subcomplex.toTopCWSubcomplex`), so the image of any simplicial map is a CW
  subcomplex ({forward}`SSet.range_toTop_map_eq_toTopCWSubcomplex`);
* every compact subset of $`|X|` is contained in the realization of a finite simplicial subcomplex
  ({forward}`SSet.exists_finite_subcomplex_of_isCompact`).

## References

* J. P. May, _Simplicial Objects in Algebraic Topology_, Chapter III, Theorem 14.1.
* A. Hatcher, _Algebraic Topology_, Appendix, Propositions A.1 and A.2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Convexity Metric Topology HomotopicalAlgebra

universe u

namespace SSet

/-- The geometric realization of a monomorphism $`i : X \longrightarrow Y` of simplicial sets
carries a categorical relative CW complex structure, obtained by transporting
{lean}`relativeCellComplexOfMono i` along the left adjoint {name}`SSet.toTop` and replacing each
realized simplex boundary inclusion $`|\partial\Delta[n] \hookrightarrow \Delta[n]|` by
{forward_lean}`TopCat.diskBoundaryInclusion n` via the chosen isomorphism
{forward_lean}`SSet.toTopBoundaryInclusionArrowIso n`. -/
def toTopRelativeCWComplex {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    TopCat.RelativeCWComplex (toTop.map i) :=
  ((relativeCellComplexOfMono i).map toTop).reindexCellTypes
    TopCat.RelativeCWComplex.basicCell (fun _ _ ↦ .unit)
    fun n _ ↦ toTopBoundaryInclusionArrowIso n

/-- *Monomorphisms of simplicial sets realize to closed embeddings.* -/
theorem isClosedEmbedding_toTop_map {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    IsClosedEmbedding (toTop.map i) :=
  (toTopRelativeCWComplex i).isClosedEmbedding

/-- Geometric realization preserves monomorphisms of simplicial sets. -/
instance preservesMonomorphisms_toTop : toTop.{u}.PreservesMonomorphisms where
  preserves {_ _} {i} _ :=
    (TopCat.mono_iff_injective _).2 (isClosedEmbedding_toTop_map i).injective

/-- A continuous map into $`|X|` whose range lies in the range of the realization of a
monomorphism $`i : Y \longrightarrow X` factors through $`|Y|`. -/
theorem exists_toTop_map_comp_eq_of_range_subset {X Y : SSet.{u}} (i : Y ⟶ X) [Mono i]
    {T : Type*} [TopologicalSpace T] (g : C(T, |X|)) (hg : Set.range g ⊆ Set.range (toTop.map i)) :
    ∃ g' : C(T, |Y|), (toTop.map i).hom.comp g' = g := by
  choose g' hg' using fun t ↦ hg ⟨t, rfl⟩
  -- `|i|` is an embedding, so `g'` is continuous because `|i| ∘ g' = g` is.
  have hcont : Continuous g' := (isClosedEmbedding_toTop_map i).isEmbedding.continuous_iff.2
    ((funext hg' : toTop.map i ∘ g' = g) ▸ g.continuous)
  exact ⟨⟨g', hcont⟩, ContinuousMap.ext hg'⟩

private def toTopBotArrowIso (X : SSet.{u}) :
    Arrow.mk (toTop.map (Subcomplex.ι (⊥ : X.Subcomplex))) ≅ Arrow.mk (initial.to |X|) :=
  Arrow.isoMk ((isInitialToTopBot X).uniqueUpToIso initialIsInitial) (Iso.refl _)
    ((isInitialToTopBot X).hom_ext _ _)

@[simp]
private lemma toTopBotArrowIso_hom_right (X : SSet.{u}) :
    (toTopBotArrowIso X).hom.right = 𝟙 |X| :=
  rfl

/-- The categorical CW complex structure on the geometric realization $`|X|` of a simplicial set
{lean}`X` induced by {name}`SSet.toTopRelativeCWComplex` and
{name}`SSet.toTopBoundaryInclusionArrowIso`. -/
def toTopCWComplex (X : SSet.{u}) : TopCat.CWComplex |X| :=
  (toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))).ofArrowIso (toTopBotArrowIso X)

/-- The geometric realization of every simplicial set is Hausdorff. -/
instance t2Space_toTop (X : SSet.{u}) : T2Space |X| :=
  (toTopCWComplex X).t2Space

/-- The geometric realization of every simplicial set has CW type. -/
theorem cwType_toTop (X : SSet.{u}) : TauCeti.CWType |X| :=
  (toTopCWComplex X).cwType

/-- The stage functor of {lean}`SSet.toTopRelativeCWComplex i` is
{lean}`(relativeCellComplexOfMono i).F ⋙ SSet.toTop`. -/
@[simp]
lemma toTopRelativeCWComplex_F {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    (toTopRelativeCWComplex i).F = (relativeCellComplexOfMono i).F ⋙ toTop := by
  simp [toTopRelativeCWComplex]

/-- The {lean}`n`-th categorical stage of {lean}`SSet.toTopRelativeCWComplex i` identifies with the
geometric realization of {lean}`SSet.skeletonOfMono i n`. -/
def toTopRelativeCWComplexStageIso {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ) :
    (toTopRelativeCWComplex i).F.obj n ≅ |(skeletonOfMono i n : SSet.{u})| :=
  eqToIso (congrArg (fun F ↦ F.obj n) (toTopRelativeCWComplex_F i))

/-- The stage isomorphism {name}`SSet.toTopRelativeCWComplexStageIso` intertwines the stage
inclusion of {lean}`SSet.toTopRelativeCWComplex i` with the realization of
{lean}`(SSet.skeletonOfMono i n).ι`. -/
@[simp, reassoc]
lemma toTopRelativeCWComplexStageIso_hom_comp {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ) :
    (toTopRelativeCWComplexStageIso i n).hom ≫ toTop.map (skeletonOfMono i n).ι =
      (toTopRelativeCWComplex i).incl.app n := by
  symm
  dsimp only [toTopRelativeCWComplex]
  rw [RelativeCellComplex.reindexCellTypes_incl_app, RelativeCellComplex.map_incl_app,
    eqToHom_trans_assoc, relativeCellComplexOfMono_incl_app]
  dsimp only [toTopRelativeCWComplexStageIso]
  -- `(relativeCellComplexOfMono i).F` is definitionally `(skeletonOfMono i).functor ⋙`
  -- `Subcomplex.toSSetFunctor`, `(eqToIso _).hom` is definitionally `eqToHom _`, and
  -- `(skeletonOfMono i).functor.obj n` is definitionally `skeletonOfMono i n`.
  rfl

/-- The stage isomorphism {name}`SSet.toTopRelativeCWComplexStageIso` intertwines the realization of
{lean}`(SSet.skeletonOfMono i n).ι` with the stage inclusion of
{lean}`SSet.toTopRelativeCWComplex i`. -/
@[simp, reassoc]
lemma toTopRelativeCWComplexStageIso_inv_comp {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ) :
    (toTopRelativeCWComplexStageIso i n).inv ≫ (toTopRelativeCWComplex i).incl.app n =
      toTop.map (skeletonOfMono i n).ι := by
  rw [← toTopRelativeCWComplexStageIso_hom_comp, Iso.inv_hom_id_assoc]

private lemma stageIso_hom_naturality_of_comp {Y : SSet.{u}} {W : TopCat.{u}} {f : W ⟶ |Y|}
    (c : TopCat.RelativeCWComplex f)
    {S : ℕ → Y.Subcomplex} (hS : Monotone S) {m n : ℕ} (h : m ≤ n)
    {eₘ : c.F.obj m ≅ |(S m : SSet.{u})|} {eₙ : c.F.obj n ≅ |(S n : SSet.{u})|}
    (hm : eₘ.hom ≫ toTop.map (S m).ι = c.incl.app m)
    (hn : eₙ.hom ≫ toTop.map (S n).ι = c.incl.app n) :
    c.F.map (homOfLE h) ≫ eₙ.hom =
      eₘ.hom ≫ toTop.map (Subcomplex.homOfLE (hS h)) := by
  have hnat := c.incl.naturality (homOfLE h)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hnat
  rw [← cancel_mono (toTop.map (S n).ι), Category.assoc, Category.assoc,
    hn, hnat, ← toTop.map_comp, Subcomplex.homOfLE_ι, hm]

/-- The stage isomorphism {name}`SSet.toTopRelativeCWComplexStageIso` intertwines the categorical
transition maps of {lean}`SSet.toTopRelativeCWComplex i` with the realizations of the skeletal
inclusions of {lean}`SSet.skeletonOfMono i`. -/
@[reassoc]
lemma toTopRelativeCWComplexStageIso_hom_naturality {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    {m n : ℕ} (h : m ≤ n) :
    (toTopRelativeCWComplex i).F.map (homOfLE h) ≫ (toTopRelativeCWComplexStageIso i n).hom =
      (toTopRelativeCWComplexStageIso i m).hom ≫
        toTop.map (Subcomplex.homOfLE ((skeletonOfMono i).monotone h)) :=
  stageIso_hom_naturality_of_comp (toTopRelativeCWComplex i) (skeletonOfMono i).monotone h
    (toTopRelativeCWComplexStageIso_hom_comp i m) (toTopRelativeCWComplexStageIso_hom_comp i n)

/-- The {lean}`n`-th categorical stage of {lean}`SSet.toTopCWComplex X` identifies with the
geometric realization of {lean}`X.skeleton n`. -/
def toTopCWComplexStageIso (X : SSet.{u}) (n : ℕ) :
    (toTopCWComplex X).F.obj n ≅ |(X.skeleton n : SSet.{u})| :=
  eqToIso (congrArg (fun F ↦ F.obj n)
      (RelativeCellComplex.ofArrowIso_F
        (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))) (toTopBotArrowIso X))) ≪≫
    toTopRelativeCWComplexStageIso (Subcomplex.ι (⊥ : X.Subcomplex)) n ≪≫
    toTop.mapIso (Subcomplex.eqToIso (skeletonOfMono_bot_eq_skeleton X n))

/-- The stage isomorphism {name}`SSet.toTopCWComplexStageIso` intertwines the stage inclusion of
{lean}`SSet.toTopCWComplex X` with the realization of {lean}`(X.skeleton n).ι`. -/
@[simp, reassoc]
lemma toTopCWComplexStageIso_hom_comp (X : SSet.{u}) (n : ℕ) :
    (toTopCWComplexStageIso X n).hom ≫ toTop.map (X.skeleton n).ι =
      (toTopCWComplex X).incl.app n := by
  have hι : (skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) n).ι =
      (Subcomplex.eqToIso (skeletonOfMono_bot_eq_skeleton X n)).hom ≫ (X.skeleton n).ι := by
    simp
  simp only [toTopCWComplexStageIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  rw [← toTop.map_comp, ← hι, toTopRelativeCWComplexStageIso_hom_comp]
  dsimp only [toTopCWComplex]
  rw [RelativeCellComplex.ofArrowIso_incl_app, toTopBotArrowIso_hom_right]
  simp

/-- The stage isomorphism {name}`SSet.toTopCWComplexStageIso` intertwines the realization of
{lean}`(X.skeleton n).ι` with the stage inclusion of {lean}`SSet.toTopCWComplex X`. -/
@[simp, reassoc]
lemma toTopCWComplexStageIso_inv_comp (X : SSet.{u}) (n : ℕ) :
    (toTopCWComplexStageIso X n).inv ≫ (toTopCWComplex X).incl.app n =
      toTop.map (X.skeleton n).ι := by
  rw [← toTopCWComplexStageIso_hom_comp, Iso.inv_hom_id_assoc]

/-- The stage isomorphism {name}`SSet.toTopCWComplexStageIso` intertwines the categorical transition
maps of {lean}`SSet.toTopCWComplex X` with the realizations of the skeletal inclusions of
{lean}`X.skeleton`. -/
@[reassoc]
lemma toTopCWComplexStageIso_hom_naturality (X : SSet.{u}) {m n : ℕ} (h : m ≤ n) :
    (toTopCWComplex X).F.map (homOfLE h) ≫ (toTopCWComplexStageIso X n).hom =
      (toTopCWComplexStageIso X m).hom ≫
        toTop.map (Subcomplex.homOfLE (X.skeleton.monotone h)) :=
  stageIso_hom_naturality_of_comp (toTopCWComplex X) X.skeleton.monotone h
    (toTopCWComplexStageIso_hom_comp X m) (toTopCWComplexStageIso_hom_comp X n)

private noncomputable abbrev toTopRelativeCWComplexReindexEquiv
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ) :=
  RelativeCellComplex.reindexCellTypesAttachCellsEquiv
    ((relativeCellComplexOfMono i).map toTop) TopCat.RelativeCWComplex.basicCell
    (fun _ _ ↦ .unit) (fun k _ ↦ toTopBoundaryInclusionArrowIso k) n (not_isMax n)

/-- The {lean}`n`-cells attached in {lean}`toTopRelativeCWComplex i` identify canonically with the
simplicial {lean}`n`-cells of {lean}`relativeCellComplexOfMono i`. -/
def toTopRelativeCWComplexCellEquiv {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ) :
    ((toTopRelativeCWComplex i).attachCells n (not_isMax n)).ι ≃
      relativeCellComplexOfMono.Cell i n :=
  (toTopRelativeCWComplexReindexEquiv i n).trans
    (RelativeCellComplex.mapAttachCellsEquiv
      (relativeCellComplexOfMono i) toTop n (not_isMax n))

/-- The inclusion of an {lean}`n`-cell of {lean}`toTopRelativeCWComplex i` is the classifying map of
its nondegenerate simplex, precomposed with {lean}`(toTopStdSimplexIsoDisk n).inv`. -/
lemma toTopRelativeCWComplex_cells_ι {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (n : ℕ)
    (c : ((toTopRelativeCWComplex i).attachCells n (not_isMax n)).ι) :
    (⟨n, not_isMax n, c⟩ : (toTopRelativeCWComplex i).Cells).ι =
      (toTopStdSimplexIsoDisk.{u} n).inv ≫
        toTop.map (yonedaEquiv.symm (toTopRelativeCWComplexCellEquiv i n c).simplex) := by
  dsimp only [toTopRelativeCWComplex] at c ⊢
  rw [RelativeCellComplex.reindexCellTypes_cells_ι]
  have hstep1 :
      ∀ (γ : ((relativeCellComplexOfMono i).map toTop).Cells)
        (_ : γ = ⟨n, not_isMax n, toTopRelativeCWComplexReindexEquiv i n c⟩)
        (hp : TopCat.disk.{u} n = TopCat.disk.{u} γ.j),
        eqToHom hp ≫ Arrow.rightFunc.map (toTopBoundaryInclusionArrowIso γ.j).inv ≫ γ.ι =
          (toTopStdSimplexIsoDisk.{u} n).inv ≫
            toTop.map (yonedaEquiv.symm (toTopRelativeCWComplexCellEquiv i n c).simplex) := by
    rintro _ rfl _
    rw [eqToHom_refl, Category.id_comp, RelativeCellComplex.map_cells_ι]
    have hstep2 :
        ∀ (δ : (relativeCellComplexOfMono i).Cells)
          (_ : δ = ⟨n, not_isMax n, toTopRelativeCWComplexCellEquiv i n c⟩)
          (hp : toTop.obj (Δ[n] : SSet.{u}) = toTop.obj (Δ[δ.j] : SSet.{u})),
          eqToHom hp ≫ toTop.map δ.ι =
            toTop.map (yonedaEquiv.symm (toTopRelativeCWComplexCellEquiv i n c).simplex) := by
      rintro _ rfl _
      rw [eqToHom_refl, Category.id_comp]
      exact congrArg toTop.map
        (relativeCellComplexOfMono.Cell.ι_b_ι (toTopRelativeCWComplexCellEquiv i n c))
    dsimp only [Arrow.rightFunc_map]
    rw [toTopBoundaryInclusionArrowIso_inv_right]
    exact congrArg ((toTopStdSimplexIsoDisk.{u} n).inv ≫ ·)
      (hstep2 _ (RelativeCellComplex.mapCellsEquiv_mk _ _ _ _ _) _)
  exact hstep1 _ (RelativeCellComplex.reindexCellTypesCellsEquiv_mk _ _ _ _ _ _ _) _

/-- The {lean}`n`-cells attached in {lean}`toTopCWComplex X` identify canonically with the
simplicial {lean}`n`-cells of {lean}`relativeCellComplexOfMono (Subcomplex.ι (⊥ : X.Subcomplex))`.
-/
def toTopCWComplexCellEquiv (X : SSet.{u}) (n : ℕ) :
    ((toTopCWComplex X).attachCells n (not_isMax n)).ι ≃
      relativeCellComplexOfMono.Cell (Subcomplex.ι (⊥ : X.Subcomplex)) n :=
  (RelativeCellComplex.ofArrowIsoAttachCellsEquiv
      (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex)))
      (toTopBotArrowIso X) n (not_isMax n)).trans
    (toTopRelativeCWComplexCellEquiv (Subcomplex.ι (⊥ : X.Subcomplex)) n)

@[simp]
private lemma toTopCWComplexCellEquiv_apply (X : SSet.{u}) (n : ℕ)
    (c : ((toTopCWComplex X).attachCells n (not_isMax n)).ι) :
    toTopCWComplexCellEquiv X n c =
      toTopRelativeCWComplexCellEquiv (Subcomplex.ι (⊥ : X.Subcomplex)) n
        (RelativeCellComplex.ofArrowIsoAttachCellsEquiv
          (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex)))
          (toTopBotArrowIso X) n (not_isMax n) c) :=
  rfl

/-- The inclusion of an {lean}`n`-cell of {lean}`toTopCWComplex X` is the classifying map of its
nondegenerate simplex, precomposed with {lean}`(toTopStdSimplexIsoDisk n).inv`. -/
lemma toTopCWComplex_cells_ι (X : SSet.{u}) (n : ℕ)
    (c : ((toTopCWComplex X).attachCells n (not_isMax n)).ι) :
    (⟨n, not_isMax n, c⟩ : (toTopCWComplex X).Cells).ι =
      (toTopStdSimplexIsoDisk.{u} n).inv ≫
        toTop.map (yonedaEquiv.symm (toTopCWComplexCellEquiv X n c).simplex) := by
  rw [toTopCWComplexCellEquiv_apply]
  dsimp only [toTopCWComplex] at c ⊢
  rw [RelativeCellComplex.ofArrowIso_cells_ι]
  have hstep :
      ∀ (γ : (toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex))).Cells)
        (_ : γ = ⟨n, not_isMax n,
          RelativeCellComplex.ofArrowIsoAttachCellsEquiv
            (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex)))
            (toTopBotArrowIso X) n (not_isMax n) c⟩)
        (hp : TopCat.disk.{u} n = TopCat.disk.{u} γ.j),
        eqToHom hp ≫ γ.ι ≫ (toTopBotArrowIso X).hom.right =
          (toTopStdSimplexIsoDisk.{u} n).inv ≫
            toTop.map (yonedaEquiv.symm (toTopRelativeCWComplexCellEquiv (Subcomplex.ι ⊥) n
              (RelativeCellComplex.ofArrowIsoAttachCellsEquiv
                (c := toTopRelativeCWComplex (Subcomplex.ι (⊥ : X.Subcomplex)))
                (toTopBotArrowIso X) n (not_isMax n) c)).simplex) := by
    rintro _ rfl _
    simp [toTopRelativeCWComplex_cells_ι]
  exact hstep _ (RelativeCellComplex.ofArrowIsoCellsEquiv_mk _ _ _ _ _) _

/-- The classical CW complex structure on the geometric realization $`|X|` of a simplicial set
{lean}`X` induced by {lean}`SSet.toTopCWComplex X`. Its $`n`-cells correspond canonically to the
nondegenerate $`n`-simplices of {lean}`X`, its skeletal filtration is the canonical realization
filtration $`|\operatorname{skeleton}(X, n)|`, and each characteristic map is
$`\operatorname{toTopObjMk}(\sigma_1) \circ \operatorname{standardCellBallToOrderedSimplex}(n)`. -/
@[instance_reducible]
def simplicialRealizationCW (X : SSet.{u}) : CWComplex (Set.univ : Set |X|) :=
  (toTopCWComplex X).toCWComplex

/-- The {lean}`n`-cells of {lean}`simplicialRealizationCW X` are in canonical bijection with the
nondegenerate {lean}`n`-simplices of {lean}`X`. -/
def simplicialRealizationCWCellEquiv (X : SSet.{u}) (n : ℕ) :
    (simplicialRealizationCW X).cell n ≃ X.nonDegenerate n :=
  ((toTopCWComplex X).toCWComplexCellEquiv n).trans <|
    (toTopCWComplexCellEquiv X n).trans
      { toFun c := ⟨c.simplex, c.nonDegenerate⟩
        invFun σ := { simplex := σ.val, nonDegenerate := σ.property, notMem := by simp }
        left_inv _ := rfl
        right_inv _ := rfl }

/-- The nondegenerate simplex corresponding to a cell {lean}`i` of
{lean}`simplicialRealizationCW X`. -/
private lemma simplicialRealizationCWCellEquiv_coe (X : SSet.{u}) (n : ℕ)
    (i : (simplicialRealizationCW X).cell n) :
    (simplicialRealizationCWCellEquiv X n i).val =
      (toTopCWComplexCellEquiv X n ((toTopCWComplex X).toCWComplexCellEquiv n i)).simplex := by
  simp [simplicialRealizationCWCellEquiv]

/-- The characteristic map of a cell {lean}`i` of {lean}`simplicialRealizationCW X` on the closed
unit ball is the simplex map {name}`SSet.toTopObjMk` of the corresponding nondegenerate
{lean}`n`-simplex, precomposed with {lean}`TauCeti.standardCellBallToOrderedSimplex n`. -/
lemma simplicialRealizationCW_map_apply (X : SSet.{u}) (n : ℕ)
    (i : (simplicialRealizationCW X).cell n) (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := simplicialRealizationCW X
    RelCWComplex.map (C := (Set.univ : Set |X|)) n i x =
      toTopObjMk (simplicialRealizationCWCellEquiv X n i).val
        (TauCeti.standardCellBallToOrderedSimplex n x) := by
  let _ := simplicialRealizationCW X
  rw [(toTopCWComplex X).toCWComplex_map_apply n i x, toTopCWComplex_cells_ι,
    ConcreteCategory.comp_apply, toTopStdSimplexIsoDisk_inv_diskHomeomorphClosedBall_symm,
    toTop_map_yonedaEquiv_symm_toTopHomeo_symm, simplicialRealizationCWCellEquiv_coe]

/-- Variant of {name}`simplicialRealizationCW_map_apply` indexed directly by a nondegenerate
simplex. -/
lemma simplicialRealizationCW_map_cellEquiv_symm_apply (X : SSet.{u}) (n : ℕ)
    (σ : X.nonDegenerate n) (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := simplicialRealizationCW X
    RelCWComplex.map (C := (Set.univ : Set |X|)) n
        ((simplicialRealizationCWCellEquiv X n).symm σ) x =
      toTopObjMk σ.val (TauCeti.standardCellBallToOrderedSimplex n x) := by
  let _ := simplicialRealizationCW X
  rw [simplicialRealizationCW_map_apply, Equiv.apply_symm_apply]

/-- The open cell of {lean}`SSet.simplicialRealizationCW X` indexed by a nondegenerate
{lean}`n`-simplex {lean}`σ` is the image under {lean}`SSet.toTopObjMk σ.val` of the points with
strictly positive barycentric weights. -/
lemma simplicialRealizationCW_openCell_cellEquiv_symm (X : SSet.{u}) (n : ℕ)
    (σ : X.nonDegenerate n) :
    letI := simplicialRealizationCW X
    RelCWComplex.openCell (C := (Set.univ : Set |X|)) n
        ((simplicialRealizationCWCellEquiv X n).symm σ) =
      toTopObjMk σ.val ''
        Set.ofPred fun y : StdSimplex ℝ (Fin (n + 1)) ↦ ∀ k : Fin (n + 1), 0 < y.weights k := by
  let _ := simplicialRealizationCW X
  ext p
  simp only [RelCWComplex.openCell, Set.mem_image, Metric.mem_ball, dist_zero_right,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : closedBall (0 : Fin n → ℝ) 1 := ⟨x, mem_closedBall_zero_iff.2 hx.le⟩
    refine ⟨TauCeti.standardCellBallToOrderedSimplex n z,
      (TauCeti.forall_weights_standardCellBallToOrderedSimplex_pos_iff n z).2 hx, ?_⟩
    exact (simplicialRealizationCW_map_cellEquiv_symm_apply X n σ z).symm
  · rintro ⟨y, hy, rfl⟩
    let z := (TauCeti.standardCellBallToOrderedSimplex n).symm y
    have hz : ‖z.val‖ < 1 := by
      rw [← TauCeti.forall_weights_standardCellBallToOrderedSimplex_pos_iff n z]
      simpa [z] using hy
    refine ⟨z.val, hz, ?_⟩
    simpa [z] using simplicialRealizationCW_map_cellEquiv_symm_apply X n σ z

/-- The closed cell of {lean}`SSet.simplicialRealizationCW X` indexed by a nondegenerate
{lean}`n`-simplex {lean}`σ` is the full range of {lean}`SSet.toTopObjMk σ.val`. -/
lemma simplicialRealizationCW_closedCell_cellEquiv_symm (X : SSet.{u}) (n : ℕ)
    (σ : X.nonDegenerate n) :
    letI := simplicialRealizationCW X
    RelCWComplex.closedCell (C := (Set.univ : Set |X|)) n
        ((simplicialRealizationCWCellEquiv X n).symm σ) =
      Set.range (toTopObjMk σ.val) := by
  let _ := simplicialRealizationCW X
  ext p
  simp only [RelCWComplex.closedCell, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
    Set.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : closedBall (0 : Fin n → ℝ) 1 := ⟨x, mem_closedBall_zero_iff.2 hx⟩
    exact ⟨TauCeti.standardCellBallToOrderedSimplex n z,
      (simplicialRealizationCW_map_cellEquiv_symm_apply X n σ z).symm⟩
  · rintro ⟨y, rfl⟩
    let z := (TauCeti.standardCellBallToOrderedSimplex n).symm y
    refine ⟨z.val, mem_closedBall_zero_iff.1 z.property, ?_⟩
    simpa [z] using simplicialRealizationCW_map_cellEquiv_symm_apply X n σ z

/-- The realization of {lean}`X.skeleton n` is the classical subcomplex
{name (full := Topology.RelCWComplex.skeletonLT)}`skeletonLT` {name (full := Set.univ)}`univ` $`n`
of {lean}`SSet.simplicialRealizationCW X`, the union of all closed cells of dimension $`< n`. -/
theorem range_toTop_map_skeleton_ι (X : SSet.{u}) (n : ℕ) :
    letI := simplicialRealizationCW X
    Set.range (toTop.map (X.skeleton n).ι) =
      (RelCWComplex.skeletonLT (Set.univ : Set |X|) n : Set |X|) := by
  let _ := simplicialRealizationCW X
  rw [← toTopCWComplexStageIso_inv_comp X n, ConcreteCategory.coe_comp,
    (ConcreteCategory.bijective_of_isIso (toTopCWComplexStageIso X n).inv).surjective.range_comp _]
  exact (toTopCWComplex X).range_incl_app_eq_toCWComplex_skeletonLT n

/-- The realization of {lean}`X.skeleton (n + 1)` is the classical {lean}`n`-skeleton
{name (full := Topology.CWComplex.skeleton)}`CWComplex.skeleton` {name (full := Set.univ)}`univ`
$`n` of {lean}`SSet.simplicialRealizationCW X`. -/
theorem range_toTop_map_skeleton_succ_ι (X : SSet.{u}) (n : ℕ) :
    letI := simplicialRealizationCW X
    Set.range (toTop.map (X.skeleton (n + 1)).ι) =
      (CWComplex.skeleton (Set.univ : Set |X|) n : Set |X|) := by
  let _ := simplicialRealizationCW X
  simpa [CWComplex.skeleton] using range_toTop_map_skeleton_ι X (n + 1)

/-- The geometric realization of any simplicial map preserves every
{name (full := Topology.RelCWComplex.skeletonLT)}`skeletonLT` stage of
{name}`SSet.simplicialRealizationCW`. -/
theorem mapsTo_toTop_map_skeletonLT {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    letI := simplicialRealizationCW X
    letI := simplicialRealizationCW Y
    Set.MapsTo (toTop.map f)
      (RelCWComplex.skeletonLT (Set.univ : Set |X|) n : Set |X|)
      (RelCWComplex.skeletonLT (Set.univ : Set |Y|) n : Set |Y|) := by
  let _ := simplicialRealizationCW X
  let _ := simplicialRealizationCW Y
  rw [← range_toTop_map_skeleton_ι X n, ← range_toTop_map_skeleton_ι Y n]
  let g : (X.skeleton n : SSet.{u}) ⟶ (Y.skeleton n : SSet.{u}) :=
    Subcomplex.lift ((X.skeleton n).ι ≫ f) (by
      rintro m _ ⟨⟨y, hy⟩, rfl⟩
      exact skeleton_le_preimage_skeleton f n m hy)
  have hg : g ≫ (Y.skeleton n).ι = (X.skeleton n).ι ≫ f := Subcomplex.lift_ι _ _
  rintro _ ⟨x, rfl⟩
  have hpt := ConcreteCategory.congr_hom (congrArg toTop.map hg) x
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hpt
  exact ⟨toTop.map g x, hpt⟩

/-- The geometric realization of any simplicial map preserves every classical {lean}`n`-skeleton of
{name}`SSet.simplicialRealizationCW`. -/
theorem mapsTo_toTop_map_skeleton {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    letI := simplicialRealizationCW X
    letI := simplicialRealizationCW Y
    Set.MapsTo (toTop.map f)
      (CWComplex.skeleton (Set.univ : Set |X|) n : Set |X|)
      (CWComplex.skeleton (Set.univ : Set |Y|) n : Set |Y|) := by
  let _ := simplicialRealizationCW X
  let _ := simplicialRealizationCW Y
  simpa [CWComplex.skeleton] using mapsTo_toTop_map_skeletonLT f (n + 1)

/-- *Every simplicial map realizes to a cellular map* between the induced CW structures
{name}`SSet.simplicialRealizationCW`. -/
theorem isCellular_toTop_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    letI := simplicialRealizationCW X
    letI := simplicialRealizationCW Y
    TauCeti.IsCellular (Set.univ : Set |X|) (Set.univ : Set |Y|)
      (TopCat.ofHom ⟨fun x ↦ ⟨toTop.map f x.val, trivial⟩, by fun_prop⟩) :=
  fun n _ hx ↦ mapsTo_toTop_map_skeletonLT f n hx

namespace Subcomplex

/-- Any closed cell of {lean}`SSet.simplicialRealizationCW X` whose nondegenerate simplex belongs to
a subcomplex {lean}`A` is contained in {lean}`Set.range (SSet.toTop.map A.ι)`. -/
lemma closedCell_subset_range_toTop_map_ι {X : SSet.{u}} (A : X.Subcomplex) {n : ℕ}
    (i : (simplicialRealizationCW X).cell n)
    (hi : (simplicialRealizationCWCellEquiv X n i).val ∈ A.obj (op ⦋n⦌)) :
    letI := simplicialRealizationCW X
    RelCWComplex.closedCell (C := (Set.univ : Set |X|)) n i ⊆ Set.range (toTop.map A.ι) := by
  let _ := simplicialRealizationCW X
  rintro _ ⟨x, hx, rfl⟩
  rw [simplicialRealizationCW_map_apply X n i ⟨x, hx⟩]
  refine ⟨toTopObjMk
      (⟨(simplicialRealizationCWCellEquiv X n i).val, hi⟩ : (A : SSet.{u}) _⦋n⦌)
      (TauCeti.standardCellBallToOrderedSimplex n ⟨x, hx⟩), ?_⟩
  simp [toTop_map_toTopObjMk]

/-- The image of {lean}`SSet.toTop.map A.ι` is covered by the open cells of
{lean}`SSet.simplicialRealizationCW X` indexed by nondegenerate simplices belonging to {lean}`A`. -/
lemma range_toTop_map_ι_subset_iUnion_openCell {X : SSet.{u}} (A : X.Subcomplex) :
    letI := simplicialRealizationCW X
    Set.range (toTop.map A.ι) ⊆
      ⋃ n, ⋃ (i : Set.ofPred fun i : (simplicialRealizationCW X).cell n ↦
        (simplicialRealizationCWCellEquiv X n i).val ∈ A.obj (op ⦋n⦌)),
        RelCWComplex.openCell (C := (Set.univ : Set |X|)) n i.val := by
  let _ := simplicialRealizationCW X
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ (Set.univ : Set |A|) := trivial
  rw [← (simplicialRealizationCW A).iUnion_openCell_eq_complex] at hz
  obtain ⟨n, i, x, hx, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_image] using hz
  let σA := simplicialRealizationCWCellEquiv A n i
  have hnd : σA.val.val ∈ X.nonDegenerate n := (A.mem_nonDegenerate_iff σA.val).1 σA.property
  let j := (simplicialRealizationCWCellEquiv X n).symm ⟨σA.val.val, hnd⟩
  refine Set.mem_iUnion₂.2 ⟨n, ⟨j, by simp [j]⟩, ⟨x, hx, ?_⟩⟩
  rw [simplicialRealizationCW_map_apply X n j ⟨x, ball_subset_closedBall hx⟩,
    simplicialRealizationCW_map_apply A n i ⟨x, ball_subset_closedBall hx⟩,
    toTop_map_toTopObjMk]
  simp [j, σA]

/-- Every simplicial subcomplex {lean}`A : X.Subcomplex` realizes to a classical CW subcomplex of
{lean}`SSet.simplicialRealizationCW X`, whose cells are the nondegenerate simplices of {lean}`X`
lying in {lean}`A` and whose underlying closed subset is {lean}`Set.range (SSet.toTop.map A.ι)`. -/
def toTopCWSubcomplex {X : SSet.{u}} (A : X.Subcomplex) :
    letI := simplicialRealizationCW X
    CWComplex.Subcomplex (Set.univ : Set |X|) :=
  letI := simplicialRealizationCW X
  CWComplex.Subcomplex.mk' (Set.univ : Set |X|) (Set.range (toTop.map A.ι))
    (fun n ↦ Set.ofPred fun i ↦ (simplicialRealizationCWCellEquiv X n i).val ∈ A.obj (op ⦋n⦌))
    (fun _ i ↦ closedCell_subset_range_toTop_map_ι A i.val i.property)
    (Set.Subset.antisymm
      (Set.iUnion₂_subset fun _ i ↦
        (RelCWComplex.openCell_subset_closedCell _ i.val).trans
          (closedCell_subset_range_toTop_map_ι A i.val i.property))
      (range_toTop_map_ι_subset_iUnion_openCell A))

/-- The underlying set of {lean}`A.toTopCWSubcomplex` is {lean}`Set.range (SSet.toTop.map A.ι)`. -/
@[simp]
lemma coe_toTopCWSubcomplex {X : SSet.{u}} (A : X.Subcomplex) :
    letI := simplicialRealizationCW X
    (A.toTopCWSubcomplex : Set |X|) = Set.range (toTop.map A.ι) :=
  (rfl)

/-- A cell of {lean}`SSet.simplicialRealizationCW X` belongs to {lean}`A.toTopCWSubcomplex`
precisely when its nondegenerate simplex belongs to {lean}`A`. -/
@[simp]
lemma mem_toTopCWSubcomplex_I_iff {X : SSet.{u}} (A : X.Subcomplex) (n : ℕ)
    (i : (simplicialRealizationCW X).cell n) :
    letI := simplicialRealizationCW X
    i ∈ A.toTopCWSubcomplex.I n ↔
      (simplicialRealizationCWCellEquiv X n i).val ∈ A.obj (op ⦋n⦌) :=
  Iff.rfl

/-- {name}`SSet.Subcomplex.toTopCWSubcomplex` is monotone with respect to inclusion of simplicial
subcomplexes. -/
lemma toTopCWSubcomplex_monotone (X : SSet.{u}) :
    Monotone (toTopCWSubcomplex (X := X)) := by
  intro A B hAB
  let _ := simplicialRealizationCW X
  rw [Topology.RelCWComplex.Subcomplex.le_iff_I_subset]
  intro n i hi
  rw [mem_toTopCWSubcomplex_I_iff] at hi ⊢
  exact hAB _ hi

end Subcomplex

/-- The image of the realization of any simplicial map $`i : X \longrightarrow Y` is the CW
subcomplex {lean}`(Subcomplex.range i).toTopCWSubcomplex`. -/
lemma range_toTop_map_eq_toTopCWSubcomplex {X Y : SSet.{u}} (i : X ⟶ Y) :
    letI := simplicialRealizationCW Y
    Set.range (toTop.map i) = ((Subcomplex.range i).toTopCWSubcomplex : Set |Y|) := by
  let _ := simplicialRealizationCW Y
  rw [Subcomplex.coe_toTopCWSubcomplex, ← Subcomplex.toRange_ι i, toTop.map_comp]
  exact ((TopCat.epi_iff_surjective _).1 inferInstance).range_comp _

/-- *Compact subsets of geometric realizations lie in finite simplicial subcomplexes.* For any
compact subset $`K \subseteq |X|`, there is a finite subcomplex $`A`, a {name}`SSet.Subcomplex` of
$`X`, ({forward_lean}`SSet.Finite A`) whose realization contains {lean}`K`. -/
theorem exists_finite_subcomplex_of_isCompact {X : SSet.{u}} {K : Set |X|} (hK : IsCompact K) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (toTop.map A.ι) := by
  let _ := simplicialRealizationCW X
  have hSfin := TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact
    (C := (Set.univ : Set |X|)) hK
  set S := Set.ofPred fun a : Σ n, RelCWComplex.cell (Set.univ : Set |X|) n ↦
    (K ∩ RelCWComplex.openCell (C := (Set.univ : Set |X|)) a.fst a.snd).Nonempty
  have : _root_.Finite S := hSfin.to_subtype
  let A : X.Subcomplex :=
    ⨆ a : S, Subcomplex.ofSimplex (simplicialRealizationCWCellEquiv X a.val.fst a.val.snd).val
  refine ⟨A, (finite_iSup_iff _).2 fun _ ↦ inferInstance, fun y hy ↦ ?_⟩
  have hyU : y ∈ (Set.univ : Set |X|) := trivial
  rw [← (simplicialRealizationCW X).iUnion_openCell_eq_complex] at hyU
  obtain ⟨n, i, hyi⟩ := by simpa only [Set.mem_iUnion] using hyU
  have ha : (⟨n, i⟩ : Σ n, RelCWComplex.cell (Set.univ : Set |X|) n) ∈ S := ⟨y, hy, hyi⟩
  have hiA : i ∈ A.toTopCWSubcomplex.I n := by
    rw [Subcomplex.mem_toTopCWSubcomplex_I_iff]
    exact le_iSup (fun a : S ↦
      Subcomplex.ofSimplex (simplicialRealizationCWCellEquiv X a.val.fst a.val.snd).val)
      ⟨⟨n, i⟩, ha⟩ _ (Subcomplex.mem_ofSimplex_obj _)
  rw [← Subcomplex.coe_toTopCWSubcomplex, ← A.toTopCWSubcomplex.union, Set.empty_union]
  exact Set.mem_iUnion₂.2 ⟨n, ⟨i, hiA⟩, hyi⟩

end SSet

namespace TauCeti

open SSet

private def simplicialRealizationCWStdSimplexCellEquiv (n k : ℕ) :
    (simplicialRealizationCW (Δ[n] : SSet.{u})).cell k ≃
      Set.powersetCard (Fin (n + 1)) (k + 1) :=
  (simplicialRealizationCWCellEquiv (Δ[n] : SSet.{u}) k).trans
    (stdSimplex.nonDegenerateEquiv' (n := n) (d := k))

/-- The number of {lean}`k`-cells of {lean}`simplicialRealizationCW Δ[n]` is
{lean}`Nat.choose (n + 1) (k + 1)`. -/
lemma natCard_simplicialRealizationCW_stdSimplex_cell (n k : ℕ) :
    Nat.card ((simplicialRealizationCW (Δ[n] : SSet.{u})).cell k) =
      Nat.choose (n + 1) (k + 1) := by
  rw [Nat.card_congr (simplicialRealizationCWStdSimplexCellEquiv.{u} n k),
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The CW structure on $`|\Delta[0]|` has a unique $`0`-cell. -/
@[instance_reducible]
noncomputable def uniqueSimplicialRealizationCWStdSimplexZeroCellZero :
    Unique ((simplicialRealizationCW (Δ[0] : SSet.{u})).cell 0) :=
  have hcard := Nat.card_eq_one_iff_unique.1
    (natCard_simplicialRealizationCW_stdSimplex_cell 0 0)
  ⟨⟨Classical.choice hcard.2⟩, fun y ↦ @Subsingleton.elim _ hcard.1 y _⟩

/-- The CW structure on $`|\Delta[0]|` has no cells of positive dimension. -/
lemma isEmpty_simplicialRealizationCW_stdSimplex_zero_cell_succ (n : ℕ) :
    IsEmpty ((simplicialRealizationCW (Δ[0] : SSet.{u})).cell (n + 1)) := by
  have : _root_.Finite ((simplicialRealizationCW (Δ[0] : SSet.{u})).cell (n + 1)) :=
    (Equiv.finite_iff (simplicialRealizationCWStdSimplexCellEquiv.{u} 0 (n + 1))).2 inferInstance
  rw [← Finite.card_eq_zero_iff, natCard_simplicialRealizationCW_stdSimplex_cell]
  exact Nat.choose_eq_zero_of_lt (by omega)

end TauCeti
