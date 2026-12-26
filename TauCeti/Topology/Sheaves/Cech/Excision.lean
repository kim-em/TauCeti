/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Splitting
public import TauCeti.Topology.Sheaves.Cech.Supports
import TauCeti.Topology.Sets.OpenCover
import scripts.DocRoles

set_option doc.verso true

/-!
# Excision for Čech cohomology with supports

Let $`S` be a closed subset of a topological space $`X` and $`W` an open neighbourhood of $`S`. The
Čech cohomology $`H^n_S(X; P)` of a presheaf $`P` with supports in $`S`
({name}`TauCeti.Topology.supportedCechCohomology`) is the Čech cohomology of the presheaf
$`\Gamma_S P` of sections supported in $`S`. _Excision_ says that it only depends on $`P` near $`S`:
restriction to the open subspace $`W` ({name}`TopologicalSpace.Opens.cechCohomologyRestrict`) is an
isomorphism

$`H^n(X; \Gamma_S P) \cong H^n(W; (\Gamma_S P)|_W)`

in every degree ({forward}`TauCeti.Topology.isIso_cechCohomologyRestrict_supportedSections`). No
separation, compactness or sheaf condition is needed. In Pardon's theory of virtual fundamental
cycles this is the step of the comparison $`H^n_c(U; F) \cong H^n_c(X; j_! F)` for an open subset
$`j : U \longrightarrow X` which, for each compact $`K \subseteq U`, computes the Čech cohomology of
$`X` with supports in $`K` on $`U`.

The theorem behind it concerns presheaves supported in a closed set. Let $`f : X \longrightarrow Y`
be an open embedding, $`S \subseteq Y` a closed subset of its range, and
$`\alpha : P \longrightarrow f_* Q` a morphism from a presheaf $`P` on $`Y` to the pushforward of a
presheaf $`Q` on $`X`. Suppose that $`P` vanishes on the opens disjoint from $`S`, that $`Q`
vanishes on the opens disjoint from $`f^{-1} S`, and that $`\alpha` is an isomorphism on the opens
contained in the range of $`f`. Then pullback along $`f` is an isomorphism
$`H^n(Y, P) \cong H^n(X, Q)`
({forward}`TopCat.Hom.isIso_cechCohomologyPullback_of_isOpenEmbedding_of_isZero`). The sections of
$`\Gamma_S P` over an open disjoint from $`S` vanish, so excision is the case of the inclusion
$`W \longrightarrow X`.

The proof constructs splittings in the sense of {name}`TopCat.Hom.CechPullbackSplitting`. A
point-neighborhood cover $`V` of $`X` is pushed to the cover of $`Y` which assigns to a point $`y`
of the range the image $`f(V(x))` of the open at its preimage $`x`, cut down to $`Y \setminus S`
when $`y \notin S`, and to a point outside the range the open $`Y \setminus S`. In the inverse image
of this cover, the members of the points outside the range are replaced by $`\emptyset`; what
remains refines $`V`. On a tuple of members meeting $`S`, all members lie in the range, where
$`\alpha` is an isomorphism and nothing was replaced; on a tuple of members one of which misses
$`S`, both Čech factors vanish. So the comparison of Čech complexes is an isomorphism.

## Main results

* {forward}`TopCat.Hom.isIso_cechCohomologyPullback_of_isOpenEmbedding_of_isZero`: pullback along an
  open embedding is an isomorphism on Čech cohomology for coefficients supported in a closed subset
  of its range.
* {forward}`TauCeti.Topology.isIso_cechCohomologyRestrict_supportedSections`: excision, the
  restriction $`H^n_S(X; P) \longrightarrow H^n(W; (\Gamma_S P)|_W)` to an open neighbourhood $`W`
  of $`S` is an isomorphism.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definition A.4.3 and Lemma A.4.7.
* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), for refinement maps of Čech
  complexes.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] {X Y : TopCat.{u}}

namespace TopCat.Hom

variable {f : X ⟶ Y} {S : Set Y} {P : Y.Presheaf A} {Q : X.Presheaf A}
  {α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q}

/-- The comparison of Čech complexes for a family {lean}`U` of opens of {lean}`Y`, each contained in
the range of {lean}`f` or disjoint from {lean}`S`, refined by a family $`W \le f^{-1} U` which
agrees with $`f^{-1} U` on the members meeting {lean}`S`, is an isomorphism, when {lean}`P` and
{lean}`Q` vanish off {lean}`S` and $`f^{-1} S` and {lean}`α` is an isomorphism over the range of
{lean}`f`. -/
private theorem isIso_cechComplexPullback_comp_cechComplexMap
    (hα : ∀ O : Opens Y, (O : Set Y) ⊆ Set.range f → IsIso (α.app (op O)))
    (hP : ∀ O : Opens Y, Disjoint (O : Set Y) S → IsZero (P.obj (op O)))
    (hQ : ∀ O : Opens X, Disjoint (O : Set X) (f ⁻¹' S) → IsZero (Q.obj (op O)))
    {ι : Type u} {U : ι → Opens Y} {W : ι → Opens X} (hle : ∀ i, W i ≤ (Opens.map f).obj (U i))
    (hU : ∀ i, (U i : Set Y) ⊆ Set.range f ∨ Disjoint (U i : Set Y) S)
    (hW : ∀ i, ¬Disjoint (U i : Set Y) S → W i = (Opens.map f).obj (U i)) :
    IsIso (cechComplexPullback f U α ≫ cechComplexMap Q
      (⟨id, fun i ↦ homOfLE (hle i)⟩ :
        FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i))) := by
  set φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i) :=
    ⟨id, fun i ↦ homOfLE (hle i)⟩
  have (n : ℕ) : IsIso ((cechComplexPullback f U α ≫ cechComplexMap Q φ).f n) := by
    -- in degree `n` the comparison is the product of its maps `c a` on the tuples of members
    let c (a : Fin (n + 1) → ι) := α.app (op (∏ᶜ fun j ↦ U (a j))) ≫
      Q.map (inv (piComparison (Opens.map f) fun j ↦ U (a j))).op ≫
        Q.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op
    have e : (cechComplexPullback f U α ≫ cechComplexMap Q φ).f n = Limits.Pi.map c :=
      Pi.hom_ext _ _ fun a ↦ (cechComplexPullback_comp_cechComplexMap_f_π f U α φ n a).trans
        (Pi.map_π c a).symm
    have (a : Fin (n + 1) → ι) : IsIso (c a) := by
      by_cases h : ∃ j, Disjoint (U (a j) : Set Y) S
      · -- a member misses `S`, so both factors vanish
        obtain ⟨j, hj⟩ := h
        refine IsZero.isIso (hP _ (hj.mono_left (Pi.π (fun l ↦ U (a l)) j).le)) (hQ _ ?_) _
        exact (hj.preimage f).mono_left ((Pi.π (fun l ↦ W (a l)) j).le.trans (hle (a j)))
      · -- all members meet `S`, so they lie in the range of `f` and were not replaced
        push Not at h
        have := hα _ fun y hy ↦ (hU (a 0)).resolve_right (h 0) ((Pi.π (fun l ↦ U (a l)) 0).le hy)
        have hW' : (∏ᶜ fun j ↦ W (a j)) = ∏ᶜ fun j ↦ (Opens.map f).obj (U (a j)) :=
          congrArg (fun F ↦ ∏ᶜ F) (funext fun j ↦ hW _ (h j))
        have : IsIso (Limits.Pi.map fun j ↦ φ.φ (a j)) :=
          ⟨⟨homOfLE hW'.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
        infer_instance
    rw [e]
    exact Pi.map_isIso _
  exact HomologicalComplex.Hom.isIso_of_components _

variable (hα : ∀ O : Opens Y, (O : Set Y) ⊆ Set.range f → IsIso (α.app (op O)))
  (hP : ∀ O : Opens Y, Disjoint (O : Set Y) S → IsZero (P.obj (op O)))
  (hQ : ∀ O : Opens X, Disjoint (O : Set X) (f ⁻¹' S) → IsZero (Q.obj (op O)))
  (hf : IsOpenEmbedding f) (hS : IsClosed S) (hSf : S ⊆ Set.range f)

include hf hS hSf in
/-- *Pushing a cover forward along an open embedding.* A point-neighborhood cover {lean}`V` of
{lean}`X` gives the cover of {lean}`Y` assigning to a point $`y = f(x)` of the range the image
$`f(V(x))`, cut down to $`Y \setminus S` when $`y \notin S`, and to a point outside the range the
open $`Y \setminus S`; intersect it with any point-neighborhood cover {lean}`U₀` of {lean}`Y`. Its
members at points outside the range miss {lean}`S`, and its member at a point $`y` of the range lies
in the image of the open of {lean}`V` at the preimage of $`y`. -/
private theorem exists_pointOpenCover_of_isOpenEmbedding [Nonempty X] (V : PointOpenCover X)
    (U₀ : PointOpenCover Y) :
    ∃ U : PointOpenCover Y, (∀ y, U.opens y ≤ U₀.opens y) ∧
      (∀ y, y ∉ Set.range f → Disjoint (U.opens y : Set Y) S) ∧
      ∀ y, y ∈ Set.range f → (U.opens y : Set Y) ⊆ f '' V.opens (Function.invFun f y) := by
  classical
  let E : Y → Opens Y := fun y ↦
    (if y ∈ Set.range f then
      ⟨f '' V.opens (Function.invFun f y), hf.isOpenMap _ (V.opens _).isOpen⟩ else ⊤) ⊓
      (if y ∈ S then ⊤ else ⟨Sᶜ, hS.isOpen_compl⟩)
  have hyE (y : Y) : y ∈ E y := by
    refine ⟨?_, ?_⟩
    · split_ifs with hy
      · exact ⟨Function.invFun f y, V.mem_opens _, Function.invFun_eq hy⟩
      · trivial
    · split_ifs with hy
      · trivial
      · exact hy
  refine ⟨⟨fun y ↦ U₀.opens y ⊓ E y, fun y ↦ ⟨U₀.mem_opens y, hyE y⟩⟩, fun y ↦ inf_le_left,
    fun y hy ↦ Set.disjoint_left.2 fun z hz hzS ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have hyS : y ∉ S := fun h ↦ hy (hSf h)
    have hz' := hz.2.2
    simp only [hyS, ↓reduceIte] at hz'
    exact hz' hzS
  · have hz' := hz.2.1
    simp only [hy, ↓reduceIte] at hz'
    exact hz'

include hα hP hQ hf hS hSf in
/-- *Splittings for open embeddings.* Push a point-neighborhood cover $`V` of {lean}`X` refining
{lean}`T` forward to a cover $`U` of {lean}`Y` ({name}`exists_pointOpenCover_of_isOpenEmbedding`).
Its inverse image, with the members of the points outside the range replaced by $`\emptyset`,
refines $`V`, and agrees with $`f^{-1} U` on the members meeting {lean}`S`. -/
private theorem exists_splitting_of_isOpenEmbedding [Nonempty X] {τ : Type u} (T : τ → Opens X)
    (hT : IsOpenCover T) (U₀ : PointOpenCover Y) :
    ∃ D : CechPullbackSplitting α T,
      Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct) := by
  classical
  obtain ⟨V, ⟨ψ⟩⟩ := PointOpenCover.exists_refinement T hT
  obtain ⟨U, hU₀, hUS, hUf⟩ := exists_pointOpenCover_of_isOpenEmbedding hf hS hSf V U₀
  let W : Y → Opens X := fun y ↦ if y ∈ Set.range f then (Opens.map f).obj (U.opens y) else ⊥
  have hle (y : Y) : W y ≤ (Opens.map f).obj (U.opens y) := by
    simp only [W]
    split_ifs
    exacts [le_rfl, bot_le]
  have hWV (y : Y) : W y ≤ V.opens (Function.invFun f y) := by
    simp only [W]
    split_ifs with hy
    · intro x hx
      obtain ⟨x', hx', hxx'⟩ := hUf y hy hx
      exact hf.injective hxx' ▸ hx'
    · exact bot_le
  have hWcov : IsOpenCover W :=
    IsOpenCover.of_forall_exists_mem fun x ↦ ⟨f x, by simpa [W] using U.mem_opens (f x)⟩
  refine ⟨⟨Y, U.opens, U.isOpenCover, Y, W, hWcov,
    (⟨Function.invFun f, fun y ↦ homOfLE (hWV y)⟩ :
      FormalCoproduct.mk _ W ⟶ V.toFormalCoproduct) ≫ ψ,
    ⟨id, fun y ↦ homOfLE (hle y)⟩, ?_⟩, ⟨PointOpenCover.homOfOpensLE hU₀⟩⟩
  refine isIso_cechComplexPullback_comp_cechComplexMap hα hP hQ hle (fun y ↦ ?_) fun y hy ↦ ?_
  · by_cases hy : y ∈ Set.range f
    · exact Or.inl ((hUf y hy).trans (Set.image_subset_range _ _))
    · exact Or.inr (hUS y hy)
  · have hy' : y ∈ Set.range f := by
      by_contra h
      exact hy (hUS y h)
    simp only [W, hy', ↓reduceIte]

include hα hP hQ hf hS hSf in
/-- *Pullback along an open embedding, for coefficients supported in a closed subset of its range.*
Let $`f : X \longrightarrow Y` be an open embedding and {lean}`S` a closed subset of {lean}`Y`
contained in the range of {lean}`f`. Let $`\alpha : P \longrightarrow f_* Q` be an isomorphism on
the opens contained in the range of {lean}`f`, where {lean}`P` vanishes on the opens disjoint from
{lean}`S` and {lean}`Q` on the opens disjoint from $`f^{-1} S`. Then pullback
$`H^n(Y, P) \longrightarrow H^n(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_isOpenEmbedding_of_isZero [CategoryWithHomology A]
    [HasColimitsOfShape (PointOpenCover X) A] [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ) :
    IsIso (cechCohomologyPullback f n α) := by
  cases isEmpty_or_nonempty X with
  | inr _ =>
    exact isIso_cechCohomologyPullback_of_forall_exists_splitting n fun T hT U₀ ↦
      exists_splitting_of_isOpenEmbedding hα hP hQ hf hS hSf T hT U₀
  | inl _ =>
    -- `S` is empty, so `P` vanishes, and so do both Čech cohomologies
    have hS₀ : S = ∅ := Set.subset_empty_iff.1 fun y hy ↦ (hSf hy).elim fun x _ ↦ isEmptyElim x
    have hP₀ : IsZero P := Functor.isZero _ fun O ↦ hP O.unop (by simp [hS₀])
    exact IsZero.isIso ((cechCohomology Y A n).map_isZero hP₀)
      (isZero_cechCohomology_obj_of_isEmpty X A n Q) _

end TopCat.Hom

namespace TauCeti.Topology

variable [HasKernels A] [CategoryWithHomology A] {X : TopCat.{u}} (W : Opens X)
  [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover ((Opens.toTopCat X).obj W)) A] (n : ℕ)

attribute [local instance] Preadditive.hasEqualizers_of_hasKernels

/-- *Excision for Čech cohomology with supports.* For a closed subset {lean}`S` of {lean}`X`
contained in an open subset {lean}`W`, restriction to {lean}`W` is an isomorphism from the Čech
cohomology $`H^n_S(X; P)` with supports in {lean}`S` to the Čech cohomology of the restriction to
{lean}`W` of the presheaf $`\Gamma_S P` of sections supported in {lean}`S`. -/
theorem isIso_cechCohomologyRestrict_supportedSections {S : Closeds X} (hSW : (S : Set X) ⊆ W)
    (P : (Opens X)ᵒᵖ ⥤ A) :
    IsIso (W.cechCohomologyRestrict n ((supportedSections A S).obj P)) := by
  have hr : Set.range W.inclusion' = W := Subtype.range_coe
  rw [Opens.cechCohomologyRestrict_eq]
  refine TopCat.Hom.isIso_cechCohomologyPullback_of_isOpenEmbedding_of_isZero (S := S)
    (fun O hO ↦ ?_) (fun O hO ↦ isZero_supportedSections_obj_obj S P O hO) (fun O hO ↦ ?_)
    W.isOpenEmbedding S.isClosed (hr ▸ hSW) n
  · -- over an open `O ⊆ W`, the counit `W ∩ O ⟶ O` is an equality
    have : IsIso (W.isOpenEmbedding.isOpenMap.adjunction.counit.app O) := by
      refine ⟨⟨homOfLE fun x hx ↦ ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      obtain ⟨x', rfl⟩ := hO hx
      exact ⟨x', hx, rfl⟩
    rw [Functor.whiskerRight_app, NatTrans.op_app]
    infer_instance
  · -- the image of an open disjoint from `S` is disjoint from `S`
    refine isZero_supportedSections_obj_obj S P _ (Set.disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ hxS
    exact Set.disjoint_left.1 hO hx hxS

end TauCeti.Topology
