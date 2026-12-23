/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular chain complex of a relative CW complex

The skeleta of a relative CW complex filter it by closed subspaces, and the relative singular
homology of consecutive skeleta assembles into a chain complex: the cellular chain complex. Its
group in degree $`n` is $`H_n(X^n, X^{n-1})`, and its differential is the connecting morphism of the
long exact sequence of the triple $`(X^{n+1}, X^n, X^{n-1})` of three consecutive skeleta. That
connecting morphism factors as
$`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n) \longrightarrow H_n(X^n, X^{n-1})` through the
singular homology of the middle skeleton. Composing two consecutive differentials puts the map
$`H_{n+1}(X^{n+1}) \longrightarrow H_{n+1}(X^{n+1}, X^n)` next to the connecting morphism
$`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n)`; those two are consecutive in the long exact
sequence of the pair $`(X^{n+1}, X^n)`, so they compose to zero, and hence so do the two
differentials.

A degree carrying no cells has equal consecutive skeleta, hence a zero cellular chain group, so
the cellular chain complex of a finite-dimensional complex vanishes in high degrees.

Inclusions between arbitrary skeleta and into the whole complex give maps of pairs relative to
the base. Their induced homology maps connect skeletal relative homology to the homology of the
whole pair $`(X, X^{-1})` and are used in the cellular-to-singular comparison.

Coefficients are an object $`R` of an abelian category with coproducts, as everywhere in relative
singular homology; no ring or module structure is needed.

## Main definitions

* {forward}`TauCeti.skeletonPair`, {forward}`TauCeti.skeletonTriple`: the pair and the triple of
  consecutive skeleta.
* {forward}`TauCeti.skeletonBasePair`, {forward}`TauCeti.skeletonBaseTriple`: the pair
  $`(X^n, X^{-1})` of a skeleton relative to the base, and the triple $`(X^{n+1}, X^n, X^{-1})`.
* {forward}`TauCeti.skeletonBasePairToSucc`, {forward}`TauCeti.skeletonBasePairToSkeletonPair`: the
  maps of pairs $`(X^n, X^{-1}) \longrightarrow (X^{n+1}, X^{-1})` and
  $`(X^n, X^{-1}) \longrightarrow (X^n, X^{n-1})`.
* {forward}`TauCeti.skeletonBasePairInclusion`: the inclusion
  $`(X^n, X^{-1}) \longrightarrow (X^m, X^{-1})` for $`n \le m`.
* {forward}`TauCeti.complexBasePair`: the whole relative CW complex as the pair $`(X, X^{-1})`.
* {forward}`TauCeti.skeletonBasePairToComplex`: the inclusion
  $`(X^n, X^{-1}) \longrightarrow (X, X^{-1})`.
* {forward}`TauCeti.cellularChainGroup`: the relative homology $`H_n(X^n, X^{n-1})`.
* {forward}`TauCeti.cellularDifferential`: the cellular differential.
* {forward}`TauCeti.cellularChainComplex`: the resulting chain complex.
* {forward}`TauCeti.skeletonObjIsoOfRangeEq`, {forward}`TauCeti.skeletonObjIsoOfEqUniv`: a space
  embedded onto a skeleton, and a skeleton equal to the whole space, as skeleta; through them an
  embedding onto the $`(j - 1)`-skeleton $`\operatorname{skeletonLT}(C, j)` of a space whose
  $`j`-skeleton $`\operatorname{skeletonLT}(C, j + 1)` is everything is the inclusion of the
  skeletal pair $`(X^j, X^{j-1})` ({forward}`TauCeti.skeletonObjIsoOfRangeEq_hom_comp_map_comp`).

## Main results

* {forward}`TauCeti.cellularDifferential_eq_singularHomologyδ`: the cellular differential is the
  connecting morphism of the triple of three consecutive skeleta.
* {forward}`TauCeti.cellularDifferential_comp_cellularDifferential`: consecutive cellular
  differentials compose to zero.
* {forward}`TauCeti.isZero_cellularChainGroup` and
  {forward}`TauCeti.eventually_isZero_cellularChainGroup`: vanishing of the cellular chain groups in
  degrees without cells, and in all high degrees of a finite-dimensional complex.

The source is Hatcher, _Algebraic Topology_, Section 2.2.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- Consecutive skeleta of a relative CW complex are nested.  This is {name}`skeletonLT_mono` in the
natural-number indexing used by the skeletal filtration below. -/
lemma skeletonLT_subset_skeletonLT_succ (n : ℕ) :
    (skeletonLT C (n : ℕ∞) : Set X) ⊆ skeletonLT C ((n + 1 : ℕ) : ℕ∞) :=
  skeletonLT_mono (mod_cast n.le_succ)

/-- The topological pair of consecutive skeleta of a relative CW complex. In the indexing used here
{lean}`skeletonPair C n` is the pair $`(X^n, X^{n-1})`: its ambient space is
{lean}`skeletonLT C (n + 1)`, the {lean}`n`-skeleton, and its subspace is {lean}`skeletonLT C n`. -/
abbrev skeletonPair (n : ℕ) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of X) (skeletonLT_subset_skeletonLT_succ C n)

/-- The triple $`(X^{n+1}, X^n, X^{n-1})` of three consecutive skeleta of a relative CW complex. Its
outer pair is {lean}`skeletonPair C (n + 1)` and its inner pair is {lean}`skeletonPair C n`. -/
abbrev skeletonTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (X := TopCat.of X) (skeletonLT_subset_skeletonLT_succ C n)
    (skeletonLT_subset_skeletonLT_succ C (n + 1))

/-- The subspace of the {lean}`n`-th skeletal pair is the $`(n-1)`-skeleton. -/
@[simp]
lemma skeletonPair_snd (n : ℕ) : (skeletonPair C n).snd = skeletonObj C n := rfl

/-- The ambient space of the {lean}`n`-th skeletal pair is the {lean}`n`-skeleton. -/
@[simp]
lemma skeletonPair_fst (n : ℕ) : (skeletonPair C n).fst = skeletonObj C (n + 1) := rfl

/-! ### Spaces presented as consecutive skeleta -/

section SkeletonPresentation

variable {C} {Z : Type w} [TopologicalSpace Z]

/-- An embedding $`f : Z \to X` onto {lean}`skeletonLT C m`, the $`(m - 1)`-skeleton, identifies
{lean}`Z` with {lean}`skeletonObj C m`. -/
def skeletonObjIsoOfRangeEq {f : C(Z, X)} (hf : IsEmbedding f) {m : ℕ}
    (hm : Set.range f = skeletonLT C (m : ℕ∞)) : TopCat.of Z ≅ skeletonObj C m :=
  TopCat.isoOfHomeo (hf.toHomeomorph.trans (Homeomorph.setCongr hm))

/-- The identification of {lean}`Z` with {lean}`skeletonObj C m`, the $`(m - 1)`-skeleton, is
{lean}`f`. Not {attr}`@[simp]`: its left side is not in simp normal form, since {tactic}`simp`
rewrites the coercion of {lean}`skeletonObj C m` to a type inside it ({name}`SetLike.coe_sort_coe`).
-/
lemma coe_skeletonObjIsoOfRangeEq_hom_apply {f : C(Z, X)} (hf : IsEmbedding f) {m : ℕ}
    (hm : Set.range f = skeletonLT C (m : ℕ∞)) (z : Z) :
    ((skeletonObjIsoOfRangeEq hf hm).hom z : X) = f z :=
  (rfl)

/-- A skeleton {lean}`skeletonLT C m` that is the whole space is the whole space. -/
def skeletonObjIsoOfEqUniv {m : ℕ} (hm : (skeletonLT C (m : ℕ∞) : Set X) = Set.univ) :
    skeletonObj C m ≅ TopCat.of X :=
  TopCat.isoOfHomeo ((Homeomorph.setCongr hm).trans (Homeomorph.Set.univ X))

/-- The identification of a skeleton equal to the whole space is the inclusion. Not {attr}`@[simp]`,
for the same reason as {name}`TauCeti.coe_skeletonObjIsoOfRangeEq_hom_apply`. -/
lemma skeletonObjIsoOfEqUniv_hom_apply {m : ℕ} (hm : (skeletonLT C (m : ℕ∞) : Set X) = Set.univ)
    (x : skeletonObj C m) : (skeletonObjIsoOfEqUniv hm).hom x = (x : X) :=
  (rfl)

/-- *An embedding onto the $`(j - 1)`-skeleton of a space whose {lean}`j`-skeleton is everything*
is, up to the identifications {name}`skeletonObjIsoOfRangeEq` and {name}`skeletonObjIsoOfEqUniv`,
the inclusion of the skeletal pair $`(X^j, X^{j-1})`. Here the $`(j - 1)`-skeleton is
{lean}`skeletonLT C j` and the {lean}`j`-skeleton is {lean}`skeletonLT C (j + 1)`. -/
lemma skeletonObjIsoOfRangeEq_hom_comp_map_comp {f : C(Z, X)} (hf : IsEmbedding f) {j : ℕ}
    (hj : Set.range f = skeletonLT C (j : ℕ∞))
    (hu : (skeletonLT C ((j + 1 : ℕ) : ℕ∞) : Set X) = Set.univ) :
    (skeletonObjIsoOfRangeEq hf hj).hom ≫ (skeletonPair C j).map ≫
      (skeletonObjIsoOfEqUniv hu).hom = TopCat.ofHom f := by
  ext z
  -- All three maps are inclusions of subspaces, so the composite sends `z` to `f z`.
  exact coe_skeletonObjIsoOfRangeEq_hom_apply hf hj z

end SkeletonPresentation

/-- The base $`X^{-1} = \operatorname{skeletonLT}(C, 0)` of the skeletal filtration lies in every
skeleton. -/
lemma skeletonLT_zero_subset_skeletonLT (n : ℕ) :
    (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) ⊆ skeletonLT C (n : ℕ∞) :=
  skeletonLT_mono (mod_cast n.zero_le)

/-- The pair $`(X^n, X^{-1})` of the {lean}`n`-skeleton relative to the base of a relative CW
complex. Its ambient space is {lean}`skeletonLT C (n + 1)` and its subspace is
{lean}`skeletonLT C 0`, which is the base of the complex
({forward}`TauCeti.range_skeletonBasePair_snd`). -/
abbrev skeletonBasePair (n : ℕ) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of X) (skeletonLT_zero_subset_skeletonLT C (n + 1))

/-- The subspace of the {lean}`n`-th base pair is the $`(-1)`-skeleton. -/
lemma skeletonBasePair_snd (n : ℕ) : (skeletonBasePair C n).snd = skeletonObj C 0 := rfl

/-- The ambient space of the {lean}`n`-th base pair is the {lean}`n`-skeleton. -/
lemma skeletonBasePair_fst (n : ℕ) : (skeletonBasePair C n).fst = skeletonObj C (n + 1) := rfl

/-- The subspace $`X^{-1}` of the base pair $`(X^n, X^{-1})` is the base of the relative CW complex.
-/
lemma range_skeletonBasePair_snd (n : ℕ) :
    Set.range (fun x : (skeletonBasePair C n).snd ↦ (x.val : X)) = D :=
  Subtype.range_coe.trans <| by rw [Nat.cast_zero, skeletonLT_zero_eq_base]

/-- The triple $`(X^{n+1}, X^n, X^{-1})`. Its inner pair is {lean}`skeletonBasePair C n`, its total
pair is {lean}`skeletonBasePair C (n + 1)`, and its outer pair is {lean}`skeletonPair C (n + 1)`
({forward}`TauCeti.innerPair_obj_skeletonBaseTriple`,
{forward}`TauCeti.totalPair_obj_skeletonBaseTriple`,
{forward}`TauCeti.outerPair_obj_skeletonBaseTriple`). -/
abbrev skeletonBaseTriple (n : ℕ) : TopTriple.{w} :=
  TopTriple.ofInclusions (X := TopCat.of X) (skeletonLT_zero_subset_skeletonLT C (n + 1))
    (skeletonLT_subset_skeletonLT_succ C (n + 1))

/-- The inner pair of the triple $`(X^{n+1}, X^n, X^{-1})` is the base pair $`(X^n, X^{-1})`. -/
lemma innerPair_obj_skeletonBaseTriple (n : ℕ) :
    TopTriple.innerPair.obj (skeletonBaseTriple C n) = skeletonBasePair C n := rfl

/-- The total pair of the triple $`(X^{n+1}, X^n, X^{-1})` is the base pair $`(X^{n+1}, X^{-1})`. -/
lemma totalPair_obj_skeletonBaseTriple (n : ℕ) :
    TopTriple.totalPair.obj (skeletonBaseTriple C n) = skeletonBasePair C (n + 1) := rfl

/-- The outer pair of the triple $`(X^{n+1}, X^n, X^{-1})` is the skeletal pair $`(X^{n+1}, X^n)`.
-/
lemma outerPair_obj_skeletonBaseTriple (n : ℕ) :
    TopTriple.outerPair.obj (skeletonBaseTriple C n) = skeletonPair C (n + 1) := rfl

/-- The inclusion $`(X^n, X^{-1}) \longrightarrow (X^{n+1}, X^{-1})` of consecutive base pairs. It
is the map from the inner pair to the total pair of the triple
{lean}`TauCeti.skeletonBaseTriple C n` ({forward}`TauCeti.skeletonBasePairToSucc_def`). -/
def skeletonBasePairToSucc (n : ℕ) : skeletonBasePair C n ⟶ skeletonBasePair C (n + 1) :=
  TopTriple.innerToTotal.app (skeletonBaseTriple C n)

/-- {name}`TauCeti.skeletonBasePairToSucc` is the map from the inner pair to the total pair of the
triple {lean}`TauCeti.skeletonBaseTriple C n`. -/
lemma skeletonBasePairToSucc_def (n : ℕ) :
    skeletonBasePairToSucc C n = TopTriple.innerToTotal.app (skeletonBaseTriple C n) := (rfl)

/-- The map of pairs $`(X^n, X^{-1}) \longrightarrow (X^n, X^{n-1})` which is the identity on
$`X^n`. -/
def skeletonBasePairToSkeletonPair (n : ℕ) : skeletonBasePair C n ⟶ skeletonPair C n :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.id _)
    fun _ hx ↦ skeletonLT_zero_subset_skeletonLT C n hx

/-- The ambient component of the map to a skeletal pair is the identity. -/
@[simp]
lemma skeletonBasePairToSkeletonPair_fst (n : ℕ) :
    TopPair.Hom.fst (skeletonBasePairToSkeletonPair C n) = 𝟙 (skeletonObj C (n + 1)) := by
  ext x
  exact TopPair.ofInclusionMap_fst_apply _ _ _

/-- The base component of the map to a skeletal pair is inclusion into the lower skeleton. -/
@[simp]
lemma skeletonBasePairToSkeletonPair_snd (n : ℕ) :
    TopPair.Hom.snd (skeletonBasePairToSkeletonPair C n) =
      TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_zero_subset_skeletonLT C n)) := by
  ext x
  exact Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ _)

/-- On the ambient spaces, {name}`TauCeti.skeletonBasePairToSucc` is the inclusion
$`X^n \subseteq X^{n+1}`. -/
@[simp]
lemma coe_skeletonBasePairToSucc_fst_apply (n : ℕ) (x : (skeletonBasePair C n).fst) :
    (TopPair.Hom.fst (skeletonBasePairToSucc C n) x).val = x.val :=
  congrArg (fun f ↦ (f x).val) (TopTriple.innerToTotal_app_fst (T := skeletonBaseTriple C n))

/-- On the subspaces, {name}`TauCeti.skeletonBasePairToSucc` is the identity of $`X^{-1}`. -/
@[simp]
lemma skeletonBasePairToSucc_snd_apply (n : ℕ) (x : (skeletonBasePair C n).snd) :
    TopPair.Hom.snd (skeletonBasePairToSucc C n) x = x :=
  congrArg (fun f ↦ f x) (TopTriple.innerToTotal_app_snd (T := skeletonBaseTriple C n))

/-- In degree $`0` the map $`(X^0, X^{-1}) \longrightarrow (X^0, X^{-1})` is the identity. -/
@[simp]
lemma skeletonBasePairToSkeletonPair_zero :
    skeletonBasePairToSkeletonPair C 0 = 𝟙 (skeletonPair C 0) := by
  ext x : 2
  · exact Subtype.ext (congrArg (fun g ↦ (g x).val) (skeletonBasePairToSkeletonPair_snd C 0))
  · exact congrArg (fun g ↦ g x) (skeletonBasePairToSkeletonPair_fst C 0)

/-- In positive degree the map $`(X^{n+1}, X^{-1}) \longrightarrow (X^{n+1}, X^n)` is the map from
the total pair to the outer pair of the triple $`(X^{n+1}, X^n, X^{-1})`. -/
lemma skeletonBasePairToSkeletonPair_succ (n : ℕ) :
    skeletonBasePairToSkeletonPair C (n + 1) =
      TopTriple.totalToOuter.app (skeletonBaseTriple C n) := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · refine Eq.trans ?_ (TopTriple.totalToOuter_app_snd (T := skeletonBaseTriple C n)).symm
    ext x
    exact Subtype.ext (congrArg (fun g ↦ (g x).val) (skeletonBasePairToSkeletonPair_snd C (n + 1)))
  · refine Eq.trans ?_ (TopTriple.totalToOuter_app_fst (T := skeletonBaseTriple C n)).symm
    ext x
    exact congrArg (fun g ↦ g x) (skeletonBasePairToSkeletonPair_fst C (n + 1))

/-- Inclusion of base pairs $`(X^n, X^{-1}) \longrightarrow (X^m, X^{-1})` for $`n \le m`. -/
def skeletonBasePairInclusion {n m : ℕ} (h : n ≤ m) :
    skeletonBasePair C n ⟶ skeletonBasePair C m :=
  TopPair.ofInclusionMap _ _
    (ContinuousMap.inclusion (skeletonLT_mono (mod_cast Nat.add_le_add_right h 1)))
    (fun _ hx ↦ hx)

@[simp]
lemma coe_skeletonBasePairInclusion_fst_apply {n m : ℕ} (h : n ≤ m)
    (x : (skeletonBasePair C n).fst) :
    (TopPair.Hom.fst (skeletonBasePairInclusion C h) x).val = x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ _)

@[simp]
lemma skeletonBasePairInclusion_snd_apply {n m : ℕ} (h : n ≤ m)
    (x : (skeletonBasePair C n).snd) :
    TopPair.Hom.snd (skeletonBasePairInclusion C h) x = x :=
  Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ _)

@[simp]
lemma skeletonBasePairInclusion_refl (n : ℕ) :
    skeletonBasePairInclusion C (le_refl n) = 𝟙 _ := by
  exact TopPair.ofInclusionMap_id

/-- Inclusions of base pairs compose as inclusions. -/
@[reassoc]
lemma skeletonBasePairInclusion_comp {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) :
    skeletonBasePairInclusion C h ≫ skeletonBasePairInclusion C h' =
      skeletonBasePairInclusion C (h.trans h') := by
  unfold skeletonBasePairInclusion
  -- The preservation proofs compute through the subtype inclusions.
  erw [← TopPair.ofInclusionMap_comp]
  rfl

/-- The inclusion into the next base pair is the map of the skeletal triple. -/
lemma skeletonBasePairInclusion_succ (n : ℕ) :
    skeletonBasePairInclusion C n.le_succ = skeletonBasePairToSucc C n := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · ext x
    exact (skeletonBasePairInclusion_snd_apply C n.le_succ x).trans
      (skeletonBasePairToSucc_snd_apply C n x).symm
  · ext x
    exact Subtype.ext ((coe_skeletonBasePairInclusion_fst_apply C _ x).trans
      (coe_skeletonBasePairToSucc_fst_apply C n x).symm)

/-- The whole relative CW complex as a pair with its base
$`X^{-1} = \operatorname{skeletonLT}(C, 0)`. -/
abbrev complexBasePair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of X) (skeletonLT C 0).subset_complex

/-- The base in {name}`complexBasePair` is the actual base {lean}`D` of the relative CW complex. -/
lemma complexBasePair_eq_ofInclusion :
    complexBasePair C = TopPair.ofInclusion (X := TopCat.of X) (base_subset_complex (C := C)) := by
  simp only [complexBasePair, skeletonLT_zero_eq_base]

/-- The topological pair of a CW complex with empty base has empty subspace. -/
instance isEmpty_complexBasePair_snd [IsEmpty D] : IsEmpty (complexBasePair C).snd := by
  rw [complexBasePair_eq_ofInclusion]
  exact inferInstanceAs (IsEmpty D)

/-- Inclusion of a skeleton relative to the base into the whole relative CW complex. -/
def skeletonBasePairToComplex (n : ℕ) : skeletonBasePair C n ⟶ complexBasePair C :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (skeletonLT C _).subset_complex)
    (fun _ hx ↦ hx)

/-- The ambient component of the map to the whole pair is inclusion of the skeleton. -/
@[simp]
lemma skeletonBasePairToComplex_fst (n : ℕ) :
    TopPair.Hom.fst (skeletonBasePairToComplex C n) =
      TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C _).subset_complex) := by
  ext x
  exact TopPair.ofInclusionMap_fst_apply _ _ _

/-- The base component of the map to the whole pair is the identity. -/
@[simp]
lemma skeletonBasePairToComplex_snd (n : ℕ) :
    TopPair.Hom.snd (skeletonBasePairToComplex C n) = 𝟙 (skeletonObj C 0) := by
  ext x
  exact Subtype.ext (TopPair.ofInclusionMap_snd_apply _ _ _)

/-- Inclusion into the whole pair factors through any larger skeleton. -/
@[reassoc (attr := simp)]
lemma skeletonBasePairInclusion_comp_toComplex {n m : ℕ} (h : n ≤ m) :
    skeletonBasePairInclusion C h ≫ skeletonBasePairToComplex C m =
      skeletonBasePairToComplex C n := by
  unfold skeletonBasePairInclusion skeletonBasePairToComplex
  -- The preservation proofs compute through the subtype inclusions.
  erw [← TopPair.ofInclusionMap_comp]
  rfl

/-- If a skeleton is the whole complex, its inclusion as a pair is an isomorphism. -/
lemma isIso_skeletonBasePairToComplex_of_eq (m : ℕ)
    (hm : (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) = C) :
    IsIso (skeletonBasePairToComplex C m) := by
  have : IsIso (TopPair.Hom.fst (skeletonBasePairToComplex C m)) := by
    rw [skeletonBasePairToComplex_fst]
    exact ⟨TopCat.ofHom (ContinuousMap.inclusion hm.symm.subset),
      by ext x; rfl, by ext x; rfl⟩
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd _
    (fun x ↦ ⟨x, congrArg (fun g ↦ g x) (skeletonBasePairToComplex_snd C m)⟩)

section

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The singular homology, with coefficients in {lean}`R`, of the {lean}`n`-th stage of the skeletal
filtration of a relative CW complex, in degree {lean}`k`. -/
abbrev skeletonHomology (n k : ℕ) : A := (TopCat.toSSet.obj (skeletonObj C n)).homology R k

/-- The cellular chain group of a relative CW complex in degree {lean}`n` with coefficients in
{lean}`R`: the relative singular homology $`H_n(X^n, X^{n-1})` of the pair of consecutive skeleta.
-/
abbrev cellularChainGroup (n : ℕ) : A := (skeletonPair C n).singularHomology R n

/-- The connecting morphism $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n)` of the long exact
sequence of the skeletal pair. -/
abbrev skeletonPairδ (n : ℕ) : cellularChainGroup C R (n + 1) ⟶ skeletonHomology C R (n + 1) n :=
  (skeletonPair C (n + 1)).singularHomologyδ R (n + 1) n

/-- The map $`H_n(X^n) \longrightarrow H_n(X^n, X^{n-1})` from the singular homology of the
{lean}`n`-skeleton to the relative homology of the skeletal pair. -/
abbrev skeletonPairπ (n : ℕ) : skeletonHomology C R (n + 1) n ⟶ cellularChainGroup C R n :=
  (skeletonPair C n).singularHomologyπ R n

/-- The cellular differential $`H_{n+1}(X^{n+1}, X^n) \longrightarrow H_n(X^n, X^{n-1})`, namely the
connecting morphism of the skeletal pair followed by the map to the relative homology of the next
skeletal pair. It is the connecting morphism of the triple of three consecutive skeleta, by
{forward}`TauCeti.cellularDifferential_eq_singularHomologyδ`. -/
def cellularDifferential (n : ℕ) :
    cellularChainGroup C R (n + 1) ⟶ cellularChainGroup C R n :=
  skeletonPairδ C R n ≫ skeletonPairπ C R n

/-- The cellular differential is the connecting morphism of the skeletal pair followed by the
map to the relative homology of the next skeletal pair. -/
lemma cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ (n : ℕ) :
    cellularDifferential C R n = skeletonPairδ C R n ≫ skeletonPairπ C R n := (rfl)

/-- The cellular differential is the connecting morphism of the long exact sequence of the triple
$`(X^{n+1}, X^n, X^{n-1})` of three consecutive skeleta. -/
lemma cellularDifferential_eq_singularHomologyδ (n : ℕ) :
    cellularDifferential C R n = (skeletonTriple C n).singularHomologyδ R (n + 1) n :=
  ((skeletonTriple C n).singularHomologyδ_eq_comp_singularHomologyπ R (n + 1) n).symm

/-- The map from the singular homology of a skeleton to the relative homology of the skeletal
pair below it, followed by the connecting morphism of that pair, is zero: these are consecutive
maps in the long exact sequence of the pair $`(X^{n+1}, X^n)`. -/
@[simp]
lemma skeletonPairπ_comp_skeletonPairδ (n : ℕ) :
    skeletonPairπ C R (n + 1) ≫ skeletonPairδ C R n = 0 :=
  (skeletonPair C (n + 1)).singularHomologyπ_comp_singularHomologyδ R (n + 1) n

/-- Two consecutive cellular differentials compose to zero. -/
@[simp]
lemma cellularDifferential_comp_cellularDifferential (n : ℕ) :
    cellularDifferential C R (n + 1) ≫ cellularDifferential C R n = 0 := by
  simp only [cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ, Category.assoc,
    reassoc_of% skeletonPairπ_comp_skeletonPairδ C R n, zero_comp, comp_zero]

/-- The cellular chain complex of a relative CW complex with coefficients in {lean}`R`. -/
def cellularChainComplex : ChainComplex A ℕ :=
  ChainComplex.of (cellularChainGroup C R) (cellularDifferential C R)
    (cellularDifferential_comp_cellularDifferential C R)

/-- The objects of the cellular chain complex are the cellular chain groups. -/
@[simp]
lemma cellularChainComplex_X (n : ℕ) :
    (cellularChainComplex C R).X n = cellularChainGroup C R n := (rfl)

/-- The differentials of the cellular chain complex are the cellular differentials, transported
across {name}`TauCeti.cellularChainComplex_X`. -/
@[simp]
lemma cellularChainComplex_d (n : ℕ) :
    (cellularChainComplex C R).d (n + 1) n =
      eqToHom (cellularChainComplex_X C R (n + 1)) ≫ cellularDifferential C R n ≫
        eqToHom (cellularChainComplex_X C R n).symm := by
  -- The object equations hold by definition, so both transports are identities; the body of
  -- `cellularChainComplex` is not exposed, so reducing its differential needs an `unfold`.
  have h : ∀ m : ℕ, cellularChainComplex_X C R m = rfl := fun _ ↦ Subsingleton.elim _ _
  rw [h (n + 1), h n]
  unfold cellularChainComplex
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d _ _ n

end

section Vanishing

variable (n : ℕ) [IsEmpty (cell C n)]

/-- A relative CW complex with no {lean}`n`-cells has equal {lean}`n`-skeleton and
$`(n-1)`-skeleton. -/
lemma skeletonLT_succ_eq_of_isEmpty_cell :
    (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) = skeletonLT C (n : ℕ∞) := by
  push_cast
  rw [← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
  simp

/-- With no {lean}`n`-cells the inclusion $`X^{n-1} \longrightarrow X^n` of the skeletal pair is an
isomorphism. -/
lemma isIso_skeletonPair_map : IsIso (skeletonPair C n).map :=
  ⟨⟨TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_succ_eq_of_isEmpty_cell C n).subset),
    by ext x; rfl, by ext x; rfl⟩⟩

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The cellular chain group of a degree carrying no cells is zero: the two skeleta of the
skeletal pair agree, so its relative singular chain complex vanishes. -/
lemma isZero_cellularChainGroup : IsZero (cellularChainGroup C R n) := by
  have h : IsIso (skeletonPair C n).map := isIso_skeletonPair_map C n
  have h' : IsIso (TopCat.toSSet.map (skeletonPair C n).map) := inferInstance
  have h'' : IsIso (TopPair.toSSetPair.obj (skeletonPair C n)).hom := h'
  exact (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n).map_isZero
    (SSetPair.isZero_chainComplex _ R)

end Vanishing

/-- The cellular chain groups of a finite-dimensional relative CW complex vanish in all
sufficiently large degrees. -/
lemma eventually_isZero_cellularChainGroup [FiniteDimensional C] {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] (R : A) :
    ∀ᶠ n in Filter.atTop, IsZero (cellularChainGroup C R n) :=
  FiniteDimensional.eventually_isEmpty_cell.mono fun n hn ↦
    have : IsEmpty (cell C n) := hn
    isZero_cellularChainGroup C n R

end TauCeti
