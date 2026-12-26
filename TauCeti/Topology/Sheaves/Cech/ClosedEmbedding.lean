/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.Topology.Sheaves.Cech.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of a pushforward along a closed embedding

Let $`f : X \longrightarrow Y` be a closed embedding of a nonempty space $`X`, or more generally an
inducing map with closed range, and $`Q` a presheaf on $`X`. The Čech cohomology of the pushforward
$`f_* Q` on $`Y` is the Čech cohomology of $`Q` on $`X`, in every degree: pullback along $`f`
({name}`TopCat.Hom.cechCohomologyPullback`) is an isomorphism $`H^n(Y, f_* Q) \cong H^n(X, Q)`
({forward}`TauCeti.Topology.cechCohomologyPushforwardIso`). No separation, compactness or sheaf
condition is needed. For instance, cohomology on a component of a nodal curve, pushed forward to the
curve, is computed on the component.

For a cover $`U` of $`Y`, the Čech complex of $`f_* Q` for $`U` is the Čech complex of $`Q` for the
inverse-image family $`f^{-1} U`, so the pullback is computed cover by cover. Its inverse extends
covers of $`X` to covers of $`Y` ({name}`TauCeti.Topology.PointOpenCover.extend`): a
point-neighborhood cover $`V` of $`X` gives the cover of $`Y` assigning to each point $`y` the open
$`f(V(x)) \cup (\operatorname{range}(f))^c`, where $`x = \operatorname{invFun}(f, y)` is a preimage
of $`y` when there is one and an arbitrary point of $`X` otherwise. Since $`f` is inducing, the
inverse image of $`f(V(x)) \cup (\operatorname{range}(f))^c` is $`V(x)`, so the inverse image of
this cover is the family $`y \mapsto V(\operatorname{invFun}(f, y))`. It refines $`V` through
{name}`Function.invFun` of $`f` ({name}`TauCeti.Topology.PointOpenCover.extendRefinement`), so these
covers give splittings in the sense of {name}`TopCat.Hom.CechPullbackSplitting`, and the pullback is
an isomorphism by {name}`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_exists_splitting`.

For arbitrary presheaves the nonemptiness assumption matters. If $`X` is empty and $`Y` is a point,
the degree $`0` Čech cohomology of $`f_* Q` is $`Q(\emptyset)`, while every Čech cohomology group on
the empty space vanishes. For a sheaf, $`Q(\emptyset)` is zero and the comparison holds for all
$`X`.

## Main results

* {forward}`TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range`: for an
  inducing map with closed range and an isomorphism of coefficients $`P \cong f_* Q`, the pullback
  $`H^n(Y, P) \longrightarrow H^n(X, Q)` is an isomorphism.
* {forward}`TauCeti.Topology.cechCohomologyPushforwardIso`: the isomorphism
  $`H^n(Y, f_* Q) \cong H^n(X, Q)`, natural in $`Q`
  ({forward}`TauCeti.Topology.cechCohomologyPushforwardIso_naturality`).
* {forward}`TauCeti.Topology.cechCohomologyPushforwardIsoOfSheaf` allows an empty source for
  sheaves.

## References

* R. Hartshorne, _Algebraic Geometry_, Graduate Texts in Mathematics 52, Springer, 1977,
  Lemma III.2.10, for the corresponding statement in sheaf cohomology.
* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), for refinement maps of Čech
  complexes.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite _root_.Topology
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] {X Y : TopCat.{u}}

namespace TopCat.Hom

variable {f : X ⟶ Y} (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
  (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) (hf : IsInducing f)
  (hr : IsClosed (Set.range f)) [Nonempty X] [IsIso α]

include hf hr in
/-- *Splittings for inducing maps with closed range.* Refine {lean}`T` by a point-neighborhood cover
$`V` of {lean}`X` and intersect {lean}`U₀` with the extension of $`V`. The inverse image of this
cover refines $`V` through {name}`TauCeti.Topology.PointOpenCover.extendRefinement`, and pulling
back to it is an isomorphism of Čech complexes because {lean}`α` is. -/
private theorem exists_splitting_of_isInducing {τ : Type u} (T : τ → Opens X)
    (hT : IsOpenCover T) (U₀ : PointOpenCover Y) :
    ∃ D : CechPullbackSplitting α T,
      Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct) := by
  obtain ⟨V, ⟨ψ⟩⟩ := PointOpenCover.exists_refinement T hT
  let U := U₀.inter (V.extend hf hr)
  refine ⟨⟨Y, U.opens, U.isOpenCover, Y, fun y ↦ (Opens.map f).obj (U.opens y),
    U.isOpenCover.comap f.hom,
    comapRefinement f (U₀.le_inter_right (V.extend hf hr)).some ≫ V.extendRefinement hf hr ≫ ψ,
    𝟙 _, ?_⟩, U₀.le_inter_left (V.extend hf hr)⟩
  rw [cechComplexMap_id, Category.comp_id]
  infer_instance

variable [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A]

include hf hr in
/-- *Pullback along an inducing map with closed range is an isomorphism on Čech cohomology.* If
{lean}`f` is an inducing map with closed range from a nonempty space, for instance a closed
embedding, and the coefficient morphism $`P \longrightarrow f_* Q` is an isomorphism, then pullback
$`H^n(Y, P) \longrightarrow H^n(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range :
    IsIso (cechCohomologyPullback f n α) :=
  isIso_cechCohomologyPullback_of_forall_exists_splitting n fun T hT U₀ ↦
    exists_splitting_of_isInducing α hf hr T hT U₀

end TopCat.Hom

namespace TauCeti.Topology

section Presheaf

variable [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A] {f : X ⟶ Y} (hf : IsInducing f)
  (hr : IsClosed (Set.range f)) [Nonempty X] (n : ℕ) (Q : X.Presheaf A)

include hf hr in
/-- *Čech cohomology of a pushforward along a closed embedding.* For an inducing map {lean}`f` with
closed range from a nonempty space {lean}`X`, for instance a closed embedding, and a presheaf
{lean}`Q` on {lean}`X`, the Čech cohomology of $`f_* Q` on {lean}`Y` is the Čech cohomology of
{lean}`Q` on {lean}`X`, by pullback along {lean}`f`. -/
def cechCohomologyPushforwardIso :
    (cechCohomology Y A n).obj ((TopCat.Presheaf.pushforward A f).obj Q) ≅
      (cechCohomology X A n).obj Q :=
  have := TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range n
    (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q)) hf hr
  asIso (TopCat.Hom.cechCohomologyPullback f n (𝟙 _))

/-- The isomorphism $`H^n(Y, f_* Q) \cong H^n(X, Q)` is pullback along {lean}`f`. -/
@[simp]
theorem cechCohomologyPushforwardIso_hom :
    (cechCohomologyPushforwardIso hf hr n Q).hom =
      TopCat.Hom.cechCohomologyPullback f n (𝟙 _) :=
  (rfl)

/-- The isomorphism $`H^n(Y, f_* Q) \cong H^n(X, Q)` is natural in the presheaf {lean}`Q`. -/
@[reassoc]
theorem cechCohomologyPushforwardIso_naturality {Q' : X.Presheaf A} (γ : Q ⟶ Q') :
    (cechCohomology Y A n).map ((TopCat.Presheaf.pushforward A f).map γ) ≫
        (cechCohomologyPushforwardIso hf hr n Q').hom =
      (cechCohomologyPushforwardIso hf hr n Q).hom ≫ (cechCohomology X A n).map γ := by
  rw [cechCohomologyPushforwardIso_hom, cechCohomologyPushforwardIso_hom]
  exact TopCat.Hom.cechCohomologyPullback_naturality f n (𝟙 _) (𝟙 _) _ γ (by simp)

end Presheaf

section Sheaf

variable [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A] {f : X ⟶ Y} (hf : IsInducing f)
  (hr : IsClosed (Set.range f)) (n : ℕ) (Q : TopCat.Sheaf A X)

include hf hr in
/-- Pullback along an inducing map with closed range identifies the Čech cohomology of a
pushforward sheaf with that of the original sheaf, even when the source is empty. -/
def cechCohomologyPushforwardIsoOfSheaf :
    (cechCohomology Y A n).obj ((TopCat.Presheaf.pushforward A f).obj Q.obj) ≅
      (cechCohomology X A n).obj Q.obj := by
  have : IsIso (TopCat.Hom.cechCohomologyPullback f n
      (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj))) := by
    cases isEmpty_or_nonempty X with
    | inr _ =>
      exact TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range n
        (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj)) hf hr
    | inl _ =>
      refine IsZero.isIso (isZero_cechCohomology_obj_of_isZero Y A n _ ?_)
        (isZero_cechCohomology_obj_of_isEmpty X A n Q.obj) _
      intro U
      have hU : (Opens.map f).obj U.unop = ⊥ := Subsingleton.elim _ _
      exact (Q.isTerminalOfEqEmpty hU).isZero
  exact asIso (TopCat.Hom.cechCohomologyPullback f n (𝟙 _))

/-- The comparison on sheaves is given by Čech pullback. -/
@[simp]
theorem cechCohomologyPushforwardIsoOfSheaf_hom :
    (cechCohomologyPushforwardIsoOfSheaf hf hr n Q).hom =
      TopCat.Hom.cechCohomologyPullback f n (𝟙 _) :=
  (rfl)

/-- The closed-embedding comparison is natural in the coefficient sheaf. -/
@[reassoc]
theorem cechCohomologyPushforwardIsoOfSheaf_naturality {Q' : TopCat.Sheaf A X}
    (γ : Q.obj ⟶ Q'.obj) :
    (cechCohomology Y A n).map ((TopCat.Presheaf.pushforward A f).map γ) ≫
        (cechCohomologyPushforwardIsoOfSheaf hf hr n Q').hom =
      (cechCohomologyPushforwardIsoOfSheaf hf hr n Q).hom ≫ (cechCohomology X A n).map γ := by
  rw [cechCohomologyPushforwardIsoOfSheaf_hom, cechCohomologyPushforwardIsoOfSheaf_hom]
  exact TopCat.Hom.cechCohomologyPullback_naturality f n (𝟙 _) (𝟙 _) _ γ (by simp)

/-- The inverse of the closed-embedding comparison is natural in the coefficient sheaf. -/
@[reassoc]
theorem cechCohomologyPushforwardIsoOfSheaf_inv_naturality {Q' : TopCat.Sheaf A X}
    (γ : Q.obj ⟶ Q'.obj) :
    (cechCohomology X A n).map γ ≫ (cechCohomologyPushforwardIsoOfSheaf hf hr n Q').inv =
      (cechCohomologyPushforwardIsoOfSheaf hf hr n Q).inv ≫
        (cechCohomology Y A n).map ((TopCat.Presheaf.pushforward A f).map γ) :=
  (CommSq.vert_inv ⟨cechCohomologyPushforwardIsoOfSheaf_naturality hf hr n Q γ⟩).w

end Sheaf

end TauCeti.Topology
