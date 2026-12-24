/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of relative sheaf cohomology

Let
$`pb : \operatorname{Sheaf}(J, \mathrm{Ab}) \longrightarrow \operatorname{Sheaf}(K, \mathrm{Ab})` be
an exact additive functor between categories of abelian sheaves on sites $`(C, J)` and $`(D, K)`,
and $`c : \mathbb{Z}[u(-)] \longrightarrow pb \mathbb{Z}[-]` a natural comparison of free abelian
sheaves along a functor $`u : C \longrightarrow D`, as for the pullback
{name}`CategoryTheory.Sheaf.H'.pullback` of cohomology over objects. For a morphism
$`i : U \longrightarrow V` of $`C`, the relative cohomology
$`H^n(V, U; G) = \operatorname{Ext}^n(\mathbb{Z}_{V,U}, G)` is $`\operatorname{Ext}` out of the
cokernel $`\mathbb{Z}_{V,U}` of $`\mathbb{Z}_U \longrightarrow \mathbb{Z}_V`
({name}`CategoryTheory.Sheaf.relativeH'`).

A commutative square $`i' \gg b = a \gg u(i)` from a morphism $`i' : U' \longrightarrow V'` of $`D`
to $`u(i)` induces a map of relative free sheaves
$`\mathbb{Z}_{V',U'} \longrightarrow pb \mathbb{Z}_{V,U}`, the map of cokernels induced by
$`\mathbb{Z}[a] \gg c_U` and $`\mathbb{Z}[b] \gg c_V`
({forward}`TauCeti.CategoryTheory.relativeFreeYonedaSheafToPullback`). Applying $`pb` to a class and
precomposing with this map gives the pullback

the additive group homomorphism $`H^n(V, U; G) \longrightarrow H^n(V', U'; pb\, G)`

({forward}`CategoryTheory.Sheaf.relativeH'.pullback`). It is compatible with the long exact
sequences of the pairs: with the maps $`H^n(V, U; G) \longrightarrow H^n(V, G)` forgetting the
subobject ({forward}`CategoryTheory.Sheaf.relativeH'.toH'_pullback`) and, when $`i` and $`i'` are
monomorphisms, with the connecting maps $`H^n(U, G) \longrightarrow H^{n+1}(V, U; G)`
({forward}`CategoryTheory.Sheaf.relativeH'.pullback_δ`), where the absolute groups are pulled back
along $`b` and $`a` by {name}`CategoryTheory.Sheaf.H'.pullback`. For a morphism of sites, the
pullback in degree zero is the unit $`G(V) \longrightarrow (u^* G)(u(V))` of the adjunction
$`u^* \dashv u_*` on sections vanishing along $`i`, followed by restriction along $`b`
({forward}`CategoryTheory.Sheaf.relativeH'.coe_zeroEquiv_pullback_sheafPullback`).

For the site of open subsets of a topological space and the inverse image along a continuous map
$`f`, the square from $`f^{-1} W \setminus f^{-1} S \longrightarrow f^{-1} W` to the image of
$`W \setminus S \longrightarrow W` gives the pullback
$`H^n_S(W, G) \longrightarrow H^n_{f^{-1} S}(f^{-1} W, f^{-1} G)` of cohomology with supports in a
closed subset $`S`.

## Main declarations

* {forward}`TauCeti.CategoryTheory.relativeFreeYonedaSheafToPullback`: the comparison
  $`\mathbb{Z}_{V',U'} \longrightarrow pb \mathbb{Z}_{V,U}` of relative free sheaves;
* {forward}`CategoryTheory.Sheaf.relativeH'.pullback`: the pullback
  the additive group homomorphism $`H^n(V, U; G) \longrightarrow H^n(V', U'; pb\, G)`;
* {forward}`CategoryTheory.Sheaf.relativeH'.pullback_naturality`: naturality in the coefficient
  sheaf;
* {forward}`CategoryTheory.Sheaf.relativeH'.map_pullback` and
  {forward (full := CategoryTheory.Sheaf.relativeH'.pullback_map)}`relativeH'.pullback_map`:
  compatibility with the maps {name}`CategoryTheory.Sheaf.relativeH'.map` induced by morphisms of
  pairs on either side;
* {forward}`CategoryTheory.Sheaf.relativeH'.toH'_pullback` and
  {forward (full := CategoryTheory.Sheaf.relativeH'.pullback_δ)}`relativeH'.pullback_δ`:
  compatibility with the long exact sequences of the pairs.
-/

public section

open CategoryTheory Abelian Limits Opposite

universe w v u₁ u₂

namespace TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  (pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v})
  {u : C ⥤ D} (c : u ⋙ freeYonedaSheafFunctor K ⟶ freeYonedaSheafFunctor J ⋙ pb)
  {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V') (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V)

noncomputable section

variable [pb.PreservesZeroMorphisms]

/-- The comparison $`\mathbb{Z}_{V',U'} \longrightarrow pb \mathbb{Z}_{V,U}` of relative free
sheaves induced by a commutative square $`i' \gg b = a \gg u(i)`: the map of cokernels induced by
$`\mathbb{Z}[b] \gg c_V : \mathbb{Z}[V'] \longrightarrow pb \mathbb{Z}[V]`. -/
def relativeFreeYonedaSheafToPullback (w : i' ≫ b = a ≫ u.map i) :
    relativeFreeYonedaSheaf K i' ⟶ pb.obj (relativeFreeYonedaSheaf J i) :=
  cokernel.desc _ ((freeYonedaSheafFunctor K).map b ≫ c.app V ≫ pb.map (cokernel.π _)) <| by
    rw [← Sheaf.H'.map_comp_app_comp_map_of_comm_assoc pb c a b i i' w, ← pb.map_comp,
      cokernel.condition, pb.map_zero, comp_zero, comp_zero]

variable (w : i' ≫ b = a ≫ u.map i)

/-- On $`\mathbb{Z}[V']`, the comparison of relative free sheaves is
$`\mathbb{Z}[V'] \longrightarrow \mathbb{Z}[u(V)] \longrightarrow pb \mathbb{Z}[V]` followed by the
image under {lean}`pb` of $`\mathbb{Z}[V] \longrightarrow \mathbb{Z}_{V,U}`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_relativeFreeYonedaSheafToPullback :
    cokernel.π _ ≫ relativeFreeYonedaSheafToPullback pb c i i' a b w =
      (freeYonedaSheafFunctor K).map b ≫ c.app V ≫ pb.map (cokernel.π _) :=
  cokernel.π_desc _ _ _

/-- The morphism from the short complex
$`\mathbb{Z}_{U'} \longrightarrow \mathbb{Z}_{V'} \longrightarrow \mathbb{Z}_{V',U'}` of {lean}`i'`
to the image under {lean}`pb` of the short complex
$`\mathbb{Z}_U \longrightarrow \mathbb{Z}_V \longrightarrow \mathbb{Z}_{V,U}` of {lean}`i`, induced
by a commutative square $`i' \gg b = a \gg u(i)`. -/
private def relativeFreeYonedaSequenceToPullback :
    relativeFreeYonedaSequence K i' ⟶ (relativeFreeYonedaSequence J i).map pb where
  τ₁ := (freeYonedaSheafFunctor K).map a ≫ c.app U
  τ₂ := (freeYonedaSheafFunctor K).map b ≫ c.app V
  τ₃ := relativeFreeYonedaSheafToPullback pb c i i' a b w
  comm₁₂ := Sheaf.H'.map_comp_app_comp_map_of_comm pb c a b i i' w
  comm₂₃ := (Category.assoc _ _ _).trans
    (cokernel_π_relativeFreeYonedaSheafToPullback pb c i i' a b w).symm

section map

/-- Precomposing the comparison with a map of relative free sheaves on {lean}`D` is the comparison
for the composite square. -/
@[reassoc (attr := simp)]
lemma relativeFreeYonedaSheafMap_comp_relativeFreeYonedaSheafToPullback {U'' V'' : D}
    (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V') (w' : i'' ≫ b' = a' ≫ i') :
    relativeFreeYonedaSheafMap K i'' i' a' b' w' ≫
        relativeFreeYonedaSheafToPullback pb c i i' a b w =
      relativeFreeYonedaSheafToPullback pb c i i'' (a' ≫ a) (b' ≫ b)
        (by rw [reassoc_of% w', w, Category.assoc]) :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- Following the comparison by the image under {lean}`pb` of a map of relative free sheaves on
{lean}`C` is the comparison for the composite square. -/
@[reassoc (attr := simp)]
lemma relativeFreeYonedaSheafToPullback_comp_map_relativeFreeYonedaSheafMap {U₀ V₀ : C}
    (i₀ : U₀ ⟶ V₀) (a₀ : U₀ ⟶ U) (b₀ : V₀ ⟶ V) (w₀ : i₀ ≫ b₀ = a₀ ≫ i) (a : U' ⟶ u.obj U₀)
    (b : V' ⟶ u.obj V₀) (w : i' ≫ b = a ≫ u.map i₀) :
    relativeFreeYonedaSheafToPullback pb c i₀ i' a b w ≫
        pb.map (relativeFreeYonedaSheafMap J i₀ i a₀ b₀ w₀) =
      relativeFreeYonedaSheafToPullback pb c i i' (a ≫ u.map a₀) (b ≫ u.map b₀)
        (by rw [reassoc_of% w, ← Functor.map_comp, w₀, Functor.map_comp, Category.assoc]) := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  have h := c.naturality b₀
  dsimp only [Functor.comp_map] at h
  simp only [cokernel_π_relativeFreeYonedaSheafToPullback_assoc, Category.assoc,
    cokernel_π_relativeFreeYonedaSheafToPullback, Functor.map_comp]
  rw [← pb.map_comp, cokernel_π_relativeFreeYonedaSheafMap, pb.map_comp, reassoc_of% h]

end map

end

end TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.relativeH'

open TauCeti TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})]
  (pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}) [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {u : C ⥤ D} (c : u ⋙ freeYonedaSheafFunctor K ⟶ freeYonedaSheafFunctor J ⋙ pb)
  (G : Sheaf J AddCommGrpCat.{v})
  {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V') (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V)
  (w : i' ≫ b = a ≫ u.map i)

noncomputable section

/-- The pullback the additive group homomorphism $`H^n(V, U; G) \longrightarrow H^n(V', U'; pb\, G)`
of relative cohomology along an exact additive functor {lean}`pb` and a natural comparison
$`c : \mathbb{Z}[u(-)] \longrightarrow pb \mathbb{Z}[-]` of free abelian sheaves, for a commutative
square $`i' \gg b = a \gg u(i)`: a class in $`\operatorname{Ext}^n(\mathbb{Z}_{V,U}, G)` is sent to
its image under {lean}`pb`, precomposed with the comparison
$`\mathbb{Z}_{V',U'} \longrightarrow pb \mathbb{Z}_{V,U}`. -/
def pullback (n : ℕ) : G.relativeH' i n →+ (pb.obj G).relativeH' i' n :=
  ((Ext.mk₀ (relativeFreeYonedaSheafToPullback pb c i i' a b w)).precomp _ (zero_add n)).comp
    (pb.mapExtAddHom _ G n)

/-- The defining formula of {name}`pullback`. -/
lemma pullback_apply {n : ℕ} (x : G.relativeH' i n) :
    pullback pb c G i i' a b w n x =
      (Ext.mk₀ (relativeFreeYonedaSheafToPullback pb c i i' a b w)).comp
        (x.mapExactFunctor pb) (zero_add n) :=
  (rfl)

/-- The pullback of relative cohomology is natural in the coefficient sheaf. -/
lemma pullback_naturality {G₁ G₂ : Sheaf J AddCommGrpCat.{v}} (f : G₁ ⟶ G₂) {n : ℕ}
    (x : G₁.relativeH' i n) :
    pullback pb c G₂ i i' a b w n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (pullback pb c G₁ i i' a b w n x).comp (Ext.mk₀ (pb.map f)) (add_zero n) := by
  rw [pullback_apply, pullback_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- In degree zero, the pullback sends the class of a map $`g : \mathbb{Z}_{V,U} \longrightarrow G`
to the composite $`\mathbb{Z}_{V',U'} \longrightarrow pb \mathbb{Z}_{V,U} \longrightarrow pb G`. -/
@[simp]
lemma addEquiv₀_pullback (x : G.relativeH' i 0) :
    Ext.addEquiv₀ (pullback pb c G i i' a b w 0 x) =
      relativeFreeYonedaSheafToPullback pb c i i' a b w ≫ pb.map (Ext.addEquiv₀ x) := by
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [AddEquiv.apply_symm_apply, pullback_apply, Ext.addEquiv₀_symm_apply,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← Ext.addEquiv₀_symm_apply,
    AddEquiv.apply_symm_apply]

section map

/-- Restricting the pullback along a morphism of pairs in {lean}`D` is pulling back along the
composite square. -/
lemma map_pullback {U'' V'' : D} (i'' : U'' ⟶ V'') (a' : U'' ⟶ U') (b' : V'' ⟶ V')
    (w' : i'' ≫ b' = a' ≫ i') {n : ℕ} (x : G.relativeH' i n) :
    map (pb.obj G) i' i'' a' b' w' n (pullback pb c G i i' a b w n x) =
      pullback pb c G i i'' (a' ≫ a) (b' ≫ b) (by rw [reassoc_of% w', w, Category.assoc]) n x := by
  rw [map_apply, pullback_apply, pullback_apply, Ext.mk₀_comp_mk₀_assoc,
    relativeFreeYonedaSheafMap_comp_relativeFreeYonedaSheafToPullback]

/-- Pulling back after the map induced by a morphism of pairs in {lean}`C` is pulling back along the
composite square. -/
lemma pullback_map {U₀ V₀ : C} (i₀ : U₀ ⟶ V₀) (a₀ : U₀ ⟶ U) (b₀ : V₀ ⟶ V)
    (w₀ : i₀ ≫ b₀ = a₀ ≫ i) (a : U' ⟶ u.obj U₀) (b : V' ⟶ u.obj V₀)
    (w : i' ≫ b = a ≫ u.map i₀) {n : ℕ} (x : G.relativeH' i n) :
    pullback pb c G i₀ i' a b w n (map G i i₀ a₀ b₀ w₀ n x) =
      pullback pb c G i i' (a ≫ u.map a₀) (b ≫ u.map b₀)
        (by rw [reassoc_of% w, ← Functor.map_comp, w₀, Functor.map_comp, Category.assoc]) n x := by
  rw [pullback_apply, pullback_apply, map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc,
    relativeFreeYonedaSheafToPullback_comp_map_relativeFreeYonedaSheafMap]

end map

section sequence

/-- The pullback of relative cohomology is compatible with the maps
$`H^n(V, U; G) \longrightarrow H^n(V, G)` of the long exact sequences of the pairs, the absolute
cohomology being pulled back along {lean}`b`. -/
lemma toH'_pullback {n : ℕ} (x : G.relativeH' i n) :
    toH' (pb.obj G) i' n (pullback pb c G i i' a b w n x) =
      H'.pullback pb c G n b (toH' G i n x) := by
  apply ((pb.obj G).H'AddEquivExt n V').injective
  have hx : (toH' G i n x : Ext ((freeYonedaSheafFunctor J).obj V) G n) =
      (Ext.mk₀ (cokernel.π ((freeYonedaSheafFunctor J).map i))).comp x (zero_add n) :=
    H'AddEquivExt_toH' G i x
  rw [H'AddEquivExt_toH', pullback_apply, H'.pullback_apply, hx, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
    cokernel_π_relativeFreeYonedaSheafToPullback, Category.assoc]
  -- The right-hand side is the same class seen through `H'AddEquivExt`, which is the identity.
  rfl

/-- The pullback of relative cohomology is compatible with the connecting maps
$`H^n(U, G) \longrightarrow H^{n+1}(V, U; G)` of the long exact sequences of the pairs, the absolute
cohomology being pulled back along {lean}`a`. -/
lemma pullback_δ [Mono i] [Mono i'] {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) (x : G.H' n₀ U) :
    pullback pb c G i i' a b w n₁ (δ G i h x) =
      δ (pb.obj G) i' h (H'.pullback pb c G n₀ a x) := by
  have hS := relativeFreeYonedaSequence_shortExact J i
  have hS' := relativeFreeYonedaSequence_shortExact K i'
  let φ := relativeFreeYonedaSequenceToPullback pb c i i' a b w
  -- `δ` and `H'.pullback` are not unfolded by `change`, so they are rewritten by their formulas
  -- as terms; rewriting would retype the class `x` between `H'` and `Ext`.
  refine (congrArg (pullback pb c G i i' a b w n₁) (δ_apply G i h x)).trans
    ((pullback_apply pb c G i i' a b w _).trans (Eq.trans ?_
      ((δ_apply (pb.obj G) i' h _).trans (congrArg (fun y ↦ hS'.extClass.comp
        ((pb.obj G).H'AddEquivExt n₀ U' y) h) (H'.pullback_apply pb c G n₀ a x))).symm))
  -- `Hⁿ(U, G)` is `Ext` out of `ℤ_U`, the first term of the short exact sequence of `i`, only up
  -- to unfolding; restate the class with that source so that the `Ext` lemmas below apply.
  change Ext (relativeFreeYonedaSequence J i).X₁ G n₀ at x
  -- The comparison `relativeFreeYonedaSheafToPullback` and `ℤ[a] ≫ c_U` are the components `τ₃`
  -- and `τ₁` of the morphism of short complexes `φ`, and `H'AddEquivExt` is the identity.
  change (Ext.mk₀ φ.τ₃).comp ((hS.extClass.comp x h).mapExactFunctor pb) (zero_add n₁) =
    hS'.extClass.comp ((Ext.mk₀ φ.τ₁).comp (x.mapExactFunctor pb) (zero_add n₀)) h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add 1) h (by lia),
    ← hS'.extClass_naturality (hS.map_of_exact pb) φ,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n₀) (by lia)]

end sequence

end

end CategoryTheory.Sheaf.relativeH'

namespace CategoryTheory.Sheaf.relativeH'

open TauCeti TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  (G : Sheaf J AddCommGrpCat.{v})
  {U V : C} (i : U ⟶ V) {U' V' : D} (i' : U' ⟶ V') (a : U' ⟶ u.obj U) (b : V' ⟶ u.obj V)
  (w : i' ≫ b = a ≫ u.map i)

/-- For a morphism of sites {lean}`u`, the pullback of relative cohomology in degree zero, read on
sections vanishing along {lean}`i` and {lean}`i'`, is the unit $`G(V) \longrightarrow (u^* G)(u(V))`
of the adjunction $`u^* \dashv u_*` followed by restriction along $`b : V' \longrightarrow u(V)`. -/
lemma coe_zeroEquiv_pullback_sheafPullback (x : G.relativeH' i 0) :
    (zeroEquiv _ i' (pullback (u.sheafPullback AddCommGrpCat.{v} J K)
        (u.freeYonedaSheafToSheafPullback J K) G i i' a b w 0 x) :
        ((u.sheafPullback AddCommGrpCat.{v} J K).obj G).obj.obj (op V')) =
      ((u.sheafPullback AddCommGrpCat.{v} J K).obj G).obj.map b.op
        (((u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K).unit.app G).hom.app (op V)
          (zeroEquiv G i x : G.obj.obj (op V))) := by
  have h := H'.cohomologyZeroSectionsEquiv_pullback_sheafPullback (K := K) u G b (toH' G i 0 x)
  rw [cohomologyZeroSectionsEquiv_apply, cohomologyZeroSectionsEquiv_apply,
    ← toH'_pullback _ _ G i i' a b w] at h
  rw [← freeYonedaSheafSectionsEquiv_addEquiv₀_toH', ← freeYonedaSheafSectionsEquiv_addEquiv₀_toH']
  -- The goal is `h` read through `H'AddEquivExt`, which is the identity.
  exact h

end CategoryTheory.Sheaf.relativeH'
