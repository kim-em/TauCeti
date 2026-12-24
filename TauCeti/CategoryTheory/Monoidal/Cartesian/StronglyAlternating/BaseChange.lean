/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.StronglyAlternating
public import TauCeti.CategoryTheory.Sites.Over.Post
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of strongly alternating pairings

Let $`C` be a category with pullbacks and a Grothendieck topology $`J`, and let $`A` and $`M` be
group objects of $`\operatorname{Over}(S)`. For group schemes, $`C` is the category of schemes, $`J`
is the fpqc or fppf topology, $`A` is a commutative group scheme over $`S` and $`M` is the
multiplicative group. A pairing $`e : A \otimes A \longrightarrow M` is strongly alternating for
{name}`CategoryTheory.GrothendieckTopology.over` of $`J` at $`S`
({name}`TauCeti.CategoryTheory.IsStronglyAlternating`) when, locally on $`S`, it is the commutator
pairing of an extension ({name}`TauCeti.CategoryTheory.CommutatorExtension`): a sheaf of groups $`E`
with maps of presheaves of groups from the points of $`M` and to the points of $`A`, the first
injective with central image the kernel of the second, the second locally surjective. For an
arbitrary $`J` the presheaves of points of $`A` and $`M` need not be sheaves; when $`J` is
subcanonical, as the fpqc and fppf topologies are, they are, and the witness is a central extension
$`1 \to M \to E \to A \to 1` of sheaves of groups. This file shows that the property is stable under
arbitrary base change $`p : S' \longrightarrow S`
({forward}`TauCeti.CategoryTheory.IsStronglyAlternating.baseChange`), carrying the witnessing
extensions along.

Over $`U` in $`\operatorname{Over}(S)`, the middle term of an extension is a sheaf of groups $`E` on
the slice over $`U`. Its base change over $`U \times_S S'`
({forward}`TauCeti.CategoryTheory.CommutatorExtension.baseChange`) has, over an object
$`V \longrightarrow U \times_S S'`, the sections of $`E` over the composite $`V \longrightarrow U`,
with $`V` regarded over $`S` ({forward}`TauCeti.CategoryTheory.baseChangeSliceFunctor`). Points of
the base change $`X \times_S S'` of a group object over $`V` are points of $`X` over $`V` by
transposition along the adjunction {name}`CategoryTheory.Over.mapPullbackAdj` between
{name}`CategoryTheory.Over.map` $`p` and {name}`CategoryTheory.Over.pullback` $`p`, an isomorphism
of groups natural in $`V` ({forward}`TauCeti.CategoryTheory.baseChangePointsIso`), so the structure
maps of $`E` transport to the base change. The sheaf condition survives because the slice functor is
continuous ({name}`CategoryTheory.Over.isContinuous_post_map`), and local surjectivity because it is
cocontinuous.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, _Modularity theorems for abelian surfaces_,
  arXiv:2502.20645v1, Remark 10.3.2 and (10.3.3).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

open scoped Obj

attribute [local instance] Over.cartesianMonoidalCategory

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} (p : S' ⟶ S)

section Points

variable (U : Over S)

/-- The functor from the slice of {lean}`Over S'` over the base change $`U \times_S S'` to the slice
of {lean}`Over S` over {lean}`U`: a morphism $`V \longrightarrow U \times_S S'` goes to its
composite with the projection to {lean}`U`, with $`V` regarded over {lean}`S` through {lean}`S'`. It
is left adjoint to {lean}`Over.post (Over.pullback p)` ({name}`Over.postAdjunctionRight`). -/
noncomputable abbrev baseChangeSliceFunctor : Over ((Over.pullback p).obj U) ⥤ Over U :=
  Over.post (Over.map p) ⋙ Over.map ((Over.mapPullbackAdj p).counit.app U)

/-- The points of a base change $`X \times_S S'` over $`V`, for $`V` in the slice over
$`U \times_S S'`, are the points of $`X` over the image of $`V` in the slice over {lean}`U`:
transposition along {lean}`Over.map p ⊣ Over.pullback p` is an isomorphism of groups, natural in
$`V`. -/
noncomputable def baseChangePointsIso (G : Over S) [GrpObj G] :
    (Over.forget ((Over.pullback p).obj U)).op ⋙ yonedaGrpObj ((Over.pullback p).obj G) ≅
      (baseChangeSliceFunctor p U).op ⋙ (Over.forget U).op ⋙ yonedaGrpObj G :=
  NatIso.ofComponents
    (fun V ↦ MulEquiv.toGrpIso
      { toEquiv := ((Over.mapPullbackAdj p).homEquiv V.unop.left G).symm
        map_mul' := Over.mapPullbackAdj_homEquiv_symm_mul p })
    (fun g ↦ by
      ext x
      exact Adjunction.homEquiv_naturality_left_symm _ g.unop.left x)

/-- The forward components of {name}`baseChangePointsIso` are transposition along
{lean}`Over.map p ⊣ Over.pullback p`. -/
lemma baseChangePointsIso_hom_app_apply (G : Over S) [GrpObj G]
    (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (x : V.unop.left ⟶ (Over.pullback p).obj G) :
    ((baseChangePointsIso p U G).hom.app V).hom x =
      ((Over.mapPullbackAdj p).homEquiv V.unop.left G).symm x :=
  (rfl)

/-- The inverse components of {name}`baseChangePointsIso` are transposition along
{lean}`Over.map p ⊣ Over.pullback p`. -/
lemma baseChangePointsIso_inv_app_apply (G : Over S) [GrpObj G]
    (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (x : (Over.map p).obj V.unop.left ⟶ G) :
    ((baseChangePointsIso p U G).inv.app V).hom x =
      (Over.mapPullbackAdj p).homEquiv V.unop.left G x :=
  (rfl)

end Points

variable {J : GrothendieckTopology C} {A M : Over S} [GrpObj A] [GrpObj M]

namespace CommutatorExtension

variable {e : A ⊗ A ⟶ M} {U : Over S} (W : CommutatorExtension (J.over S) e U)

/-- The base change along $`p : S' \longrightarrow S` of an extension over {lean}`U` whose
commutator pairing is {lean}`e` (a sheaf of groups with maps from the points of {lean}`M` and to the
points of {lean}`A`, see {name}`CommutatorExtension`): an extension over $`U \times_S S'` whose
commutator pairing is the base change of {lean}`e`. Its sections over
$`V \longrightarrow U \times_S S'` are the sections of the original extension over
$`V \longrightarrow U`. -/
@[expose] noncomputable def baseChange :
    CommutatorExtension (J.over S')
      (Functor.LaxMonoidal.μ (Over.pullback p) A A ≫ (Over.pullback p).map e)
      ((Over.pullback p).obj U) where
  middle := (baseChangeSliceFunctor p U).op ⋙ W.middle
  isSheaf := (baseChangeSliceFunctor p U).op_comp_isSheaf_of_isSheaf _ ((J.over S).over U) _
    W.isSheaf
  inl := (baseChangePointsIso p U M).hom ≫ Functor.whiskerLeft _ W.inl
  rightHom := Functor.whiskerLeft _ W.rightHom ≫ (baseChangePointsIso p U A).inv
  inl_injective V := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, GrpCat.hom_comp,
      MonoidHom.coe_comp]
    exact (W.inl_injective _).comp
      (ConcreteCategory.bijective_of_isIso ((baseChangePointsIso p U M).hom.app V)).1
  range_inl_eq_ker_rightHom V := by
    ext u
    have h := SetLike.ext_iff.mp
      (W.range_inl_eq_ker_rightHom (op ((baseChangeSliceFunctor p U).obj V.unop))) u
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, NatTrans.comp_app,
      Functor.whiskerLeft_app, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at h ⊢
    rw [map_eq_one_iff _ (ConcreteCategory.bijective_of_isIso
      ((baseChangePointsIso p U A).inv.app V)).1]
    exact (ConcreteCategory.bijective_of_isIso
      ((baseChangePointsIso p U M).hom.app V)).2.exists.symm.trans h
  -- The component of the composite `inl` at `V` is that of `W.inl` after the component of
  -- `baseChangePointsIso` (`NatTrans.comp_app`), so `m` goes to the inclusion by `W` of its image
  -- in the points of `M`, which unification supplies.
  commute_inl V m u := W.commute_inl _ _ u
  isLocallySurjective_rightHom := by
    have : (baseChangeSliceFunctor p U).IsCocontinuous ((J.over S').over _)
        ((J.over S).over U) :=
      isCocontinuous_comp _ _ ((J.over S').over _) ((J.over S).over _)
    have := W.isLocallySurjective_rightHom
    have := Presheaf.isLocallySurjective_whisker ((J.over S').over _) ((J.over S).over U)
      (baseChangeSliceFunctor p U) W.rightHom
    infer_instance
  commutatorElement_eq V u v := by
    -- By definition (`baseChangePointsIso_hom_app_apply`, `baseChangePointsIso_inv_app_apply`),
    -- the structure maps of the base change are those of `W` composed with transposition along
    -- `Over.map p ⊣ Over.pullback p`, which turns the base-changed pairing of two transposed
    -- points into `e` (`Over.mapPullbackAdj_homEquiv_symm_lift_comp_baseChange`).
    rw [W.commutatorElement_eq]
    exact congrArg (W.inl.app _).hom
      (Over.mapPullbackAdj_homEquiv_symm_lift_comp_baseChange p e _ _).symm

/-- The sections of the base-changed extension over $`V \longrightarrow U \times_S S'` are the
sections of the original extension over the composite $`V \longrightarrow U`. -/
@[simp]
lemma baseChange_middle : (W.baseChange p).middle = (baseChangeSliceFunctor p U).op ⋙ W.middle :=
  (rfl)

/-- The inclusion of the base change of {lean}`M` into the base-changed extension is the inclusion
of {lean}`M` applied to transposed points. -/
lemma baseChange_inl_app_apply (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (m : V.unop.left ⟶ (Over.pullback p).obj M) :
    ((W.baseChange p).inl.app V).hom m =
      (W.inl.app (op ((baseChangeSliceFunctor p U).obj V.unop))).hom
        (((Over.mapPullbackAdj p).homEquiv V.unop.left M).symm m) :=
  (rfl)

/-- The projection of the base-changed extension to the base change of {lean}`A` is the transpose of
the projection of the original extension. -/
lemma baseChange_rightHom_app_apply (V : (Over ((Over.pullback p).obj U))ᵒᵖ)
    (u : W.middle.obj (op ((baseChangeSliceFunctor p U).obj V.unop))) :
    ((W.baseChange p).rightHom.app V).hom u =
      (Over.mapPullbackAdj p).homEquiv V.unop.left A
        ((W.rightHom.app (op ((baseChangeSliceFunctor p U).obj V.unop))).hom u) :=
  (rfl)

end CommutatorExtension

/-- *Base change of strongly alternating pairings.* If $`e : A \otimes A \longrightarrow M` is
strongly alternating over {lean}`S`, then its base change along any $`p : S' \longrightarrow S` is
strongly alternating over {lean}`S'`: the local extensions ({name}`CommutatorExtension`) witnessing
strong alternation over the members $`U` of a covering family of {lean}`S` base change to witnesses
over the members $`U \times_S S'` of a covering family of {lean}`S'`. -/
theorem IsStronglyAlternating.baseChange {e : A ⊗ A ⟶ M}
    (he : IsStronglyAlternating (J.over S) e) :
    IsStronglyAlternating (J.over S')
      (Functor.LaxMonoidal.μ (Over.pullback p) A A ≫ (Over.pullback p).map e) := by
  obtain ⟨R, hR, hW⟩ := (isStronglyAlternating_def _).mp he
  refine (isStronglyAlternating_def _).mpr ⟨Presieve.ofArrows
    (fun i : Σ U : Over S, {f : U ⟶ 𝟙_ (Over S) // R f} ↦ (Over.pullback p).obj i.1)
    (fun _ ↦ toUnit _), ?_, ?_⟩
  · -- The base change of the covering sieve generated by `R` is covering, and each of its
    -- arrows factors through the base change of a member of `R`.
    refine (J.over S').superset_covering ?_ ((J.over S').pullback_stable
      (Functor.LaxMonoidal.ε (Over.pullback p))
      ((GrothendieckTopology.coverPreserving_overPullback J p).cover_preserve hR))
    rintro V h ⟨Z, g, k, ⟨U, a, f, hf, rfl⟩, -⟩
    exact ⟨_, k ≫ (Over.pullback p).map a, toUnit _,
      Presieve.ofArrows.mk (⟨U, f, hf⟩ : Σ U : Over S, {f : U ⟶ 𝟙_ (Over S) // R f}),
      toUnit_unique _ _⟩
  · rintro _ _ ⟨⟨U, f, hf⟩⟩
    obtain ⟨W⟩ := hW f hf
    exact ⟨W.baseChange p⟩

end TauCeti.CategoryTheory
