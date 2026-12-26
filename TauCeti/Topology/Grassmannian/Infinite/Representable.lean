/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Topology.Compactness.Paracompact
public import TauCeti.Topology.Grassmannian.Infinite.Classification
public import TauCeti.Topology.Homotopy.Homotopic.Rel
public import TauCeti.Topology.VectorBundle.FiniteRank.RankClassFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinite Grassmannian represents rank-$`k` bundles

Let $`\mathrm{HoPara}` be the homotopy category of paracompact Hausdorff spaces
({name}`TauCeti.ParacompactHomotopyCat`), and for {forward_lean}`RCLike 𝕜` let
$`\operatorname{rankClassFunctor}(\Bbbk, k) : \mathrm{HoPara}^{\mathrm{op}} \to \mathrm{Type}_u`
({name}`TauCeti.rankClassFunctor`) send $`X` to the isomorphism classes of rank-$`k` vector-bundle
cores over $`X`. The infinite Grassmannian $`\operatorname{Gr}_k(\Bbbk^\infty)`, lifted to the
universe of the bases, is paracompact and Hausdorff, hence an object of $`\mathrm{HoPara}`
({forward}`TauCeti.infiniteGrassmannianObj`), and it represents this functor
({forward}`TauCeti.rankClassFunctorRepresentableBy`): the homotopy class of a map
$`f : X \to \operatorname{Gr}_k(\Bbbk^\infty)` corresponds to the class of $`f\cdot\gamma_k`, the
pullback of the universal tautological bundle ({forward}`TauCeti.universalRankClass`). The bijection
is the fixed-rank classification {name}`TauCeti.infiniteGrassmannian.classificationEquiv`
({forward}`TauCeti.rankClassFunctorRepresentableBy_homEquiv_homMk`), and its naturality is the
composite-pullback identity $`(f \circ g)\cdot\gamma_k = g\cdot(f\cdot\gamma_k)`.

The homotopy category is needed: over $`[0, 1]` every rank-$`k` bundle is trivial, while
$`C([0, 1], \operatorname{Gr}_k(\Bbbk^\infty))` has more than one element for $`k \ge 1`.

## Main definitions

* {forward}`TauCeti.infiniteGrassmannianObj`: the Grassmannian as an object of $`\mathrm{HoPara}`.
* {forward}`TauCeti.infiniteGrassmannianULiftProj`: the projection from the lifted Grassmannian.
* {forward}`TauCeti.universalRankClass`: the class of its universal bundle.
* {forward}`TauCeti.rankClassFunctorRepresentableBy`: the Grassmannian represents rank-$`k` bundles.

## Main results

* {forward}`TauCeti.rankClassFunctorRepresentableBy_homEquiv_id`: the universal element is
  {forward (full := TauCeti.universalRankClass)}`universalRankClass`.
* {forward}`TauCeti.rankClassFunctorRepresentableBy_homEquiv_homMk`: the bijection sends the class
  of $`f` to {name (full := TauCeti.infiniteGrassmannian.classificationEquiv)}`classificationEquiv`
  of the class of $`f` followed by the projection from the lift.

## References

* J. Milnor and J. Stasheff, _Characteristic Classes_, §5; A. Hatcher, *Vector Bundles and
  K-Theory*, Theorem 1.16.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TauCeti

open FiniteRankBundleCore

variable (𝕜 : Type) [RCLike 𝕜] (k : ℕ)

/-- The infinite Grassmannian $`\operatorname{Gr}_k(\Bbbk^\infty)`, lifted to the universe $`u`, as
an object of the homotopy category of paracompact Hausdorff spaces. -/
abbrev infiniteGrassmannianObj : ParacompactHomotopyCat.{u} :=
  ParacompactHomotopyCat.of (TopCat.of (ULift.{u} (infiniteGrassmannian 𝕜 k)))

/-- The projection
$`\operatorname{ULift}(\operatorname{Gr}_k(\Bbbk^\infty)) \to \operatorname{Gr}_k(\Bbbk^\infty)`,
the homeomorphism {name}`Homeomorph.ulift`. -/
abbrev infiniteGrassmannianULiftProj :
    C(ULift.{u} (infiniteGrassmannian 𝕜 k), infiniteGrassmannian 𝕜 k) :=
  (Homeomorph.ulift.{u} (X := infiniteGrassmannian 𝕜 k)).toContinuousMap

/-- The class of the universal tautological bundle $`\gamma_k`, pulled back to the lifted
Grassmannian along the projection {name}`ULift.down`. -/
abbrev universalRankClass : (rankClassFunctor 𝕜 k).obj (op (infiniteGrassmannianObj.{u} 𝕜 k)) :=
  infiniteGrassmannian.classificationEquiv 𝕜 (ULift.{u} (infiniteGrassmannian 𝕜 k)) k
    (Quotient.mk _ (infiniteGrassmannianULiftProj.{u} 𝕜 k))

/-- Homotopy classes $`X \longrightarrow \operatorname{Gr}_k(\Bbbk^\infty)` in $`\mathrm{HoPara}`
are rank-{lean}`k` classes over {lean}`X`: the composite of
{name}`ParacompactHomotopyCat.homotopicQuotientEquivHom`, post-composition with the projection from
the lift ({name}`Homeomorph.homotopicQuotientCongr`) and
{name}`TauCeti.infiniteGrassmannian.classificationEquiv`.
-/
private def rankClassHomEquiv (X : ParacompactHomotopyCat.{u}) :
    (X ⟶ infiniteGrassmannianObj.{u} 𝕜 k) ≃ RankClass 𝕜 X.as.obj k :=
  (ParacompactHomotopyCat.homotopicQuotientEquivHom _ _).symm.trans <|
    (Homeomorph.ulift.homotopicQuotientCongr X.as.obj).trans <|
      -- `classificationEquiv` writes the homotopy setoid out; it is `homotopicSetoid`.
      (Quotient.congrRight fun _ _ ↦ homotopicSetoid_iff).trans
        (infiniteGrassmannian.classificationEquiv 𝕜 X.as.obj k)

private theorem rankClassHomEquiv_homMk {X : ParacompactHomotopyCat.{u}}
    (f : C(X.as.obj, ULift.{u} (infiniteGrassmannian 𝕜 k))) :
    rankClassHomEquiv 𝕜 k X
        (ParacompactHomotopyCat.homMk (Y := infiniteGrassmannianObj.{u} 𝕜 k) f) =
      infiniteGrassmannian.classificationEquiv 𝕜 X.as.obj k
        (Quotient.mk _ ((infiniteGrassmannianULiftProj.{u} 𝕜 k).comp f)) := by
  rw [rankClassHomEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    ParacompactHomotopyCat.homotopicQuotientEquivHom_symm_homMk
      (Y := infiniteGrassmannianObj.{u} 𝕜 k) f,
    Homeomorph.homotopicQuotientCongr_mk]
  -- `Quotient.congrRight` sends `⟦g⟧` to `⟦g⟧`; Mathlib has no `_mk` lemma for it.
  rfl

/-- *The infinite Grassmannian represents rank-{lean}`k` vector bundles* on the homotopy category of
paracompact Hausdorff spaces: the homotopy class of $`f : X \to \operatorname{Gr}_k(\Bbbk^\infty)`
corresponds to the class of the pullback $`f\cdot\gamma_k` of the universal bundle. The bijection is
{name}`TauCeti.infiniteGrassmannian.classificationEquiv`, read through the projection from the lift.
-/
def rankClassFunctorRepresentableBy :
    (rankClassFunctor 𝕜 k).RepresentableBy (infiniteGrassmannianObj.{u} 𝕜 k) where
  homEquiv {X} := rankClassHomEquiv 𝕜 k X
  homEquiv_comp {X X'} f g := by
    obtain ⟨a, rfl⟩ := ParacompactHomotopyCat.homMk_surjective f
    obtain ⟨b, rfl⟩ := ParacompactHomotopyCat.homMk_surjective g
    -- `(rankClassFunctor 𝕜 k).map (homMk a).op` is `pullbackRankClass a k`
    -- (`rankClassFunctor_map_homMk`), stated here on `RankClass` rather than on the functor's
    -- objects so that the rewrites below see well-typed terms.
    change rankClassHomEquiv 𝕜 k X
        (ParacompactHomotopyCat.homMk a ≫ ParacompactHomotopyCat.homMk b) =
      pullbackRankClass a k (rankClassHomEquiv 𝕜 k X' (ParacompactHomotopyCat.homMk b))
    rw [← ParacompactHomotopyCat.homMk_comp, rankClassHomEquiv_homMk, rankClassHomEquiv_homMk,
      ← ContinuousMap.comp_assoc, infiniteGrassmannian.classificationEquiv_comp]

/-- The bijection of {name}`rankClassFunctorRepresentableBy` sends the class of {lean}`f` to the
class that {name (full := TauCeti.infiniteGrassmannian.classificationEquiv)}`classificationEquiv`
assigns to {lean}`f` followed by the projection from the lift. -/
@[simp]
theorem rankClassFunctorRepresentableBy_homEquiv_homMk {X : ParacompactHomotopyCat.{u}}
    (f : C(X.as.obj, ULift.{u} (infiniteGrassmannian 𝕜 k))) :
    (rankClassFunctorRepresentableBy 𝕜 k).homEquiv
        (ParacompactHomotopyCat.homMk (Y := infiniteGrassmannianObj.{u} 𝕜 k) f) =
      infiniteGrassmannian.classificationEquiv 𝕜 X.as.obj k
        (Quotient.mk _ ((infiniteGrassmannianULiftProj.{u} 𝕜 k).comp f)) :=
  rankClassHomEquiv_homMk 𝕜 k f

/-- The universal element of {name}`rankClassFunctorRepresentableBy` is the class of the universal
bundle. -/
@[simp]
theorem rankClassFunctorRepresentableBy_homEquiv_id :
    (rankClassFunctorRepresentableBy 𝕜 k).homEquiv (𝟙 _) = universalRankClass.{u} 𝕜 k := by
  rw [← ParacompactHomotopyCat.homMk_id, rankClassFunctorRepresentableBy_homEquiv_homMk,
    ContinuousMap.comp_id]

end TauCeti
