/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental class of a sphere in relative homology

Let $`S^n` = {name}`TopCat.diskBoundary` applied to $`n + 1` be the boundary sphere of the
$`(n + 1)`-disk and $`B` a subset of it. The standard generator of the reduced homology
$`H^{\mathrm{red}}_n(S^n)` ({name}`TauCeti.reducedSingularHomologyTopCatSphereIso`) has an image in
the relative homology $`H_n(S^n, B)`, {forward}`TauCeti.diskBoundaryFundamentalClass` applied to
$`R` and $`B`. For $`B = S^n \setminus \{x\}` this is a class in the local homology of $`S^n` at
$`x`, and for $`B` the complement of finitely many points it is the class whose image under a map
$`S^n \longrightarrow Y` computes local degrees.

## Main results

* {forward}`TauCeti.diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap`: the image of
  the class under the map of pairs induced by $`g : S^n \longrightarrow Y` is the image of the
  generator under $`g`.
* {forward}`TauCeti.diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap_id`: the
  classes are compatible with enlarging $`B`.
* {forward}`TauCeti.diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap_diskBoundaryNeg`:
  the antipodal map acts on the class by $`(-1)^{n + 1}`.
* {forward}`TauCeti.isIso_diskBoundaryFundamentalClass_compl_singleton`: in positive degrees the
  class generates the local homology $`H_n(S^n, S^n \setminus \{x\})`, since $`S^n \setminus \{x\}`
  is contractible.
* {forward}`TauCeti.singularHomologyToLocalHomology_singularHomologyTopCatSphereGenerator`: for
  $`n \ge 1`, the standard generator of $`H_n(S^n; k)` maps to this class in the local homology at
  each point.
* {forward}`TauCeti.bijective_singularHomologyToLocalHomology_topCatSphere`: for $`n \ge 1`, the map
  from $`H_n(S^n; N)` to the local homology at any point is bijective.
* {forward}`TauCeti.isFundamentalClass_singularHomologyTopCatSphereGenerator`: consequently the
  standard generator of $`H_n(S^n; k)`, $`n \ge 1`, is a fundamental class of $`S^n` in the sense of
  {name}`TauCeti.IsFundamentalClass`, for every ring $`k`.
* {forward}`TauCeti.exists_isFundamentalClass_sphere`: so the unit sphere of every real normed space
  of finite dimension at least $`2` has a fundamental class.
* {forward}`TauCeti.HomologicalOrientation.map_intFundamentalClass_eq_or_eq_neg`: a homeomorphism of
  a compact oriented $`n`-manifold with $`S^n`, $`n \ge 1`, carries its integral fundamental class
  to the standard generator or to its negative.

Coefficients are an object $`R` of an abelian category with coproducts, except in the last five
results, which are about modules.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) {n : ℕ}

/-- The fundamental class of the boundary sphere $`S^n` of the $`(n + 1)`-disk read in
$`H_n(S^n, B)`: the image of the standard generator
{name}`TauCeti.reducedSingularHomologyTopCatSphereIso` of the reduced homology
$`H^{\mathrm{red}}_n(S^n)` under the quotient map to the relative homology. -/
def diskBoundaryFundamentalClass (B : Set (TopCat.diskBoundary.{w} (n + 1))) :
    R ⟶ (TopPair.ofSubset B).singularHomology R n :=
  (reducedSingularHomologyTopCatSphereIso R n).inv ≫
    (reducedSingularHomologyι R n).app (TopCat.diskBoundary.{w} (n + 1)) ≫
      (TopPair.ofSubset B).singularHomologyπ R n

lemma diskBoundaryFundamentalClass_def (B : Set (TopCat.diskBoundary.{w} (n + 1))) :
    diskBoundaryFundamentalClass R B =
      (reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (reducedSingularHomologyι R n).app (TopCat.diskBoundary.{w} (n + 1)) ≫
          (TopPair.ofSubset B).singularHomologyπ R n :=
  (rfl)

/-- The image of {lean}`diskBoundaryFundamentalClass R B` under the map of pairs induced by
{lean}`g` is the image of the standard generator under {lean}`g`, read in $`H_n(Y, B')`. -/
@[reassoc]
lemma diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap
    {B : Set (TopCat.diskBoundary.{w} (n + 1))} {Y : TopCat.{w}} {B' : Set Y}
    (g : TopCat.diskBoundary.{w} (n + 1) ⟶ Y) (h : MapsTo g B B') :
    diskBoundaryFundamentalClass R B ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g h) R n =
      (reducedSingularHomologyTopCatSphereIso R n).inv ≫
        (reducedSingularHomologyι R n).app (TopCat.diskBoundary.{w} (n + 1)) ≫
          SSet.homologyMap (TopCat.toSSet.map g) R n ≫
            (TopPair.ofSubset B').singularHomologyπ R n := by
  have hπ := SSetPair.homologyπ_naturality (TopPair.toSSetPair.map (TopPair.ofSubsetMap g h)) R n
  rw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst] at hπ
  -- Ambient singular homology appears both as the target of `reducedSingularHomologyι` and as the
  -- source of `singularHomologyπ`; the two presentations agree only up to unfolding, so the
  -- rewrite across them uses `erw`.
  rw [diskBoundaryFundamentalClass, Category.assoc]
  erw [Category.assoc, ← hπ]
  rfl

/-- The fundamental classes of $`S^n` in $`H_n(S^n, B)` and $`H_n(S^n, B')` correspond under the map
induced by an inclusion $`B \subseteq B'`. -/
@[reassoc (attr := simp)]
lemma diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap_id
    {B B' : Set (TopCat.diskBoundary.{w} (n + 1))}
    (h : MapsTo (𝟙 (TopCat.diskBoundary.{w} (n + 1))) B B') :
    diskBoundaryFundamentalClass R B ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) h) R n =
      diskBoundaryFundamentalClass R B' := by
  refine (diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap R _ _).trans ?_
  rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
  -- The identity sits between the two presentations of ambient singular homology.
  erw [Category.id_comp]
  rfl

/-- The antipodal map acts by $`(-1)^{n + 1}` on the fundamental class of $`S^n` in $`H_n(S^n, B)`,
for {lean}`B` invariant under it. -/
@[reassoc (attr := simp)]
lemma diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap_diskBoundaryNeg
    {B : Set (TopCat.diskBoundary.{w} (n + 1))} (h : MapsTo (diskBoundaryNeg.{w} (n + 1)) B B) :
    diskBoundaryFundamentalClass R B ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap _ h) R n =
      ((-1 : ℤ) ^ (n + 1)) • diskBoundaryFundamentalClass R B := by
  have hι := (reducedSingularHomologyι R n).naturality (diskBoundaryNeg.{w} (n + 1))
  rw [reducedSingularHomologyFunctor_map_diskBoundaryNeg, Preadditive.zsmul_comp,
    Category.id_comp] at hι
  have hF : ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (diskBoundaryNeg.{w} (n + 1)) =
      SSet.homologyMap (TopCat.toSSet.map (diskBoundaryNeg.{w} (n + 1))) R n := rfl
  rw [diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap]
  -- As in `diskBoundaryFundamentalClass_comp_singularHomologyMap_ofSubsetMap`, the rewrite
  -- crosses the two presentations of ambient singular homology.
  erw [← Category.assoc ((reducedSingularHomologyι R n).app _), ← hι.trans (congrArg _ hF),
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rfl

/-- In positive degrees, the fundamental class of $`S^n` generates the local homology
$`H_n(S^n, S^n \setminus \{x\})`, since $`S^n \setminus \{x\}` is contractible. -/
theorem isIso_diskBoundaryFundamentalClass_compl_singleton (k : ℕ)
    (x : TopCat.diskBoundary.{w} (k + 1 + 1)) :
    IsIso (diskBoundaryFundamentalClass R {x}ᶜ) := by
  let e : (TopCat.diskBoundary.{w} (k + 1 + 1) : Type w) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1 := Homeomorph.ulift
  have : ContractibleSpace (TopPair.ofSubset ({x}ᶜ :
      Set (TopCat.diskBoundary.{w} (k + 1 + 1)))).snd :=
    (e.subtype (q := (· ∈ ({x.down}ᶜ : Set _))) fun v ↦
      not_congr ⟨fun h ↦ congrArg ULift.down h, fun h ↦ ULift.ext h⟩).contractibleSpace_iff.2
      (contractibleSpace_sphere_compl_singleton _)
  have : IsIso ((reducedSingularHomologyι R (k + 1)).app
      (TopCat.diskBoundary.{w} (k + 1 + 1))) := by
    rw [reducedSingularHomologyι_succ_app]
    infer_instance
  have : IsIso ((TopPair.ofSubset ({x}ᶜ :
      Set (TopCat.diskBoundary.{w} (k + 1 + 1)))).singularHomologyπ R (k + 1)) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace _ R k
  -- The three factors are invertible, but their objects agree only up to unfolding.
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› ‹_›)

/-- For $`n \ge 1`, the image of the standard generator of $`H_n(S^n; k)` in the local homology
$`H_n(S^n, S^n \setminus \{x\}; k)` is the fundamental class {name}`diskBoundaryFundamentalClass`
applied to $`1`. Here {forward_lean}`TopCat.sphere n` is
{forward_lean}`TopCat.diskBoundary (n + 1)`, and the generator, stated in
{name}`AlgebraicTopology.singularHomologyFunctor`, is applied to maps out of {name}`SSet.homology`;
the two presentations of singular homology agree only after unfolding, which this lemma records
once. -/
lemma singularHomologyToLocalHomology_singularHomologyTopCatSphereGenerator (k : Type w) [Ring k]
    (d : ℕ) (x : TopCat.sphere.{w} (d + 1)) :
    singularHomologyToLocalHomology (ModuleCat.of k k) x (d + 1)
        (singularHomologyTopCatSphereGenerator k d) =
      (diskBoundaryFundamentalClass (ModuleCat.of k k)
        ({x}ᶜ : Set (TopCat.diskBoundary.{w} (d + 1 + 1)))).hom 1 := by
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ _ x _).trans ?_
  rw [singularHomologyTopCatSphereGenerator_def, diskBoundaryFundamentalClass_def]
  rfl

/-- In positive dimension the map $`H_n(S^n; N) \to H_n(S^n, S^n \setminus \{x\}; N)` from the
homology of the sphere to its local homology at any point {lean}`x` is bijective:
$`S^n \setminus \{x\}` is contractible. -/
theorem bijective_singularHomologyToLocalHomology_topCatSphere {Λ : Type*} [Ring Λ]
    (N : ModuleCat.{w} Λ) (d : ℕ) (x : TopCat.sphere.{w} (d + 1)) :
    Function.Bijective (singularHomologyToLocalHomology N x (d + 1)) := by
  have : ContractibleSpace (TopPair.ofSubset ({x}ᶜ : Set (TopCat.sphere.{w} (d + 1)))).snd :=
    contractibleSpace_diskBoundary_compl_singleton x
  rw [show ⇑(singularHomologyToLocalHomology N x (d + 1)) = _ from
    funext (singularHomologyToLocalHomology_eq_singularHomologyπ N x)]
  exact ConcreteCategory.bijective_of_isIso
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.sphere.{w} (d + 1)))).singularHomologyπ N (d + 1))

/-- *The standard generator of $`H_n(S^n; k)` is a fundamental class.* For every ring {lean}`k` and
$`n \ge 1`, the image of the standard generator
{name}`TauCeti.singularHomologyTopCatSphereGenerator` of $`H_n(S^n; k)` in the local homology
$`H_n(S^n, S^n \setminus \{x\}; k)` generates it, at every point {lean}`x`. -/
theorem isFundamentalClass_singularHomologyTopCatSphereGenerator (k : Type w) [Ring k] (d : ℕ) :
    IsFundamentalClass (M := TopCat.sphere.{w} (d + 1)) (N := ModuleCat.of k k) (n := d + 1)
      (singularHomologyTopCatSphereGenerator k d) := by
  refine (isFundamentalClass_iff _).2 fun x ↦ ?_
  -- The goal carries the topology of the lifted metric sphere, found while elaborating the
  -- statement, rather than that of `TopCat.sphere (d + 1)`, so it is transported along the
  -- lemma by `congrArg` instead of `rw`.
  refine (congrArg (k ∙ · = ⊤)
    (singularHomologyToLocalHomology_singularHomologyTopCatSphereGenerator k d x)).mpr ?_
  have h := isIso_diskBoundaryFundamentalClass_compl_singleton (ModuleCat.of k k) d x
  -- `h` is stated for `{x}ᶜ` as a subset of `TopCat.diskBoundary (d + 1 + 1)`, so it is passed to
  -- `asIso` explicitly rather than found by instance search.
  exact (@asIso _ _ _ _ _ h).toLinearEquiv.span_singleton_apply_eq_top_iff.2
    Ideal.span_singleton_one

/-- *The unit sphere of a finite-dimensional real normed space has a fundamental class.* For a real
normed space {lean}`E` of dimension $`d + 2`, the image of the standard generator of
$`H_{d+1}(S^{d+1}; k)` under a homeomorphism from the standard sphere is a fundamental class of the
unit sphere of {lean}`E`, for every ring {lean}`k`. -/
theorem exists_isFundamentalClass_sphere {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 2) (k : Type w) [Ring k] :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of (sphere (0 : E) 1))).homology (ModuleCat.of k k)
      (d + 1) : ModuleCat.{w} k), IsFundamentalClass μ :=
  ⟨_, (isFundamentalClass_singularHomologyTopCatSphereGenerator k d).map_homeomorph
    (Homeomorph.ulift.trans (sphereHomeomorphOfFinrankEq (by rw [finrank_euclideanSpace_fin, hd])))⟩

namespace HomologicalOrientation

open AlgebraicTopology MonoidalCategory

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}
  (o : HomologicalOrientation M E (d + 1)) (hn : Module.finrank ℝ E = d + 1)

/-- *A homeomorphism with the standard sphere carries the fundamental class to $`\pm \gamma`.* For a
compact oriented $`(d + 1)`-manifold {lean}`M` and a homeomorphism {lean}`h` of {lean}`M` with the
standard sphere $`S^{d+1}`, the image $`h_*[M]_{\mathbb{Z}}` of the integral fundamental class is
the standard generator $`\gamma` of $`H_{d+1}(S^{d+1}; \mathbb{Z})` or its negative. -/
theorem map_intFundamentalClass_eq_or_eq_neg (h : M ≃ₜ TopCat.sphere.{0} (d + 1)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hn) =
        singularHomologyTopCatSphereGenerator ℤ d ∨
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hn) =
        -singularHomologyTopCatSphereGenerator ℤ d := by
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  set H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))
  -- `(h⁻¹)_* γ` is a fundamental class of `M`, so it is `± [M]_ℤ`, and `h_* (h⁻¹)_* γ = γ`.
  have hγ : (H.map (TopCat.ofHom h.toContinuousMap)).hom
      ((H.map (TopCat.ofHom h.symm.toContinuousMap)).hom
        (singularHomologyTopCatSphereGenerator ℤ d)) =
      singularHomologyTopCatSphereGenerator ℤ d :=
    congrArg (fun φ ↦ φ.hom (singularHomologyTopCatSphereGenerator ℤ d))
      (H.mapIso (TopCat.isoOfHomeo (X := TopCat.of M) h)).inv_hom_id
  rcases (o.isFundamentalClass_iff_eq_intFundamentalClass_or_eq_neg hn _).1
      ((isFundamentalClass_singularHomologyTopCatSphereGenerator ℤ d).map_homeomorph h.symm) with
    h' | h'
  · exact Or.inl (by rw [← h']; exact hγ)
  · exact Or.inr (by rw [← neg_neg (o.intFundamentalClass hn), ← h', map_neg]; exact congrArg _ hγ)

end HomologicalOrientation

end TauCeti
