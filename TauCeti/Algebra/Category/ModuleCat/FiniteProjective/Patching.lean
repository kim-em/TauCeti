/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.RingTheory.Patching.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Patching triples and the patching functor of a fibre product of rings

Let $`\pi_1` from $`A_1` to $`Q` and $`\pi_2` from $`A_2` to $`Q` be ring homomorphisms between
possibly noncommutative rings, and let $`D = A_1 \times_Q A_2` be their fibre product, Mathlib's
{name}`RingHom.pullback` π₁ π₂, with projections $`p_1` and $`p_2`. A *patching triple*
$`(P_1, P_2, \alpha)` consists of finitely generated projective right modules $`P_1` over $`A_1` and
$`P_2` over $`A_2` and an isomorphism $`\alpha : P_1 \otimes Q \cong P_2 \otimes Q` of right
$`Q`-modules; a morphism of patching triples is a pair of module maps compatible with the
isomorphisms. The category of patching triples is the categorical pullback of the two
extension-of-scalars functors on finitely generated projective right modules.

Every finitely generated projective right $`D`-module $`P` gives the patching triple
$`(P \otimes_D A_1, P \otimes_D A_2, \alpha_P)`, whose isomorphism $`\alpha_P` is the canonical one
through $`P \otimes_D Q` ({name}`RingHom.finiteProjectiveModulesExtendScalarsCompIso` for the square
$`\pi_1 \circ p_1 = \pi_2 \circ p_2`). It sends $`(p \otimes a) \otimes q` to
$`(p \otimes 1) \otimes (\pi_1(a) \cdot q)`, in particular $`(p \otimes 1) \otimes 1` to
$`(p \otimes 1) \otimes 1`
({name}`RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_tmul`); on underlying
modules it is the gluing isomorphism {name}`TauCeti.BalancedExtension.commSqEquiv`. This is the
*patching functor*. Milnor's patching theorem says that it is an equivalence of categories as soon
as $`\pi_1` or $`\pi_2` is surjective; the inverse sends $`(P_1, P_2, \alpha)` to the fibre product
module $`\{(x, y) \in P_1 \times P_2 \mid \alpha(x \otimes 1) = y \otimes 1\}`.

The patching functor is fully faithful for all $`\pi_1` and $`\pi_2`. On underlying modules this is
{name}`TauCeti.BalancedExtension.existsUnique_map_eq_and_map_eq` over the square of opposite rings:
a compatible pair of maps $`P \otimes_D A_j \to P' \otimes_D A_j` comes from exactly one map
$`P \to P'`, because a finitely generated projective module over $`D` is the patched module of its
triple.

When $`\pi_1` or $`\pi_2` is surjective, the patched module $`M(P_1, P_2, \alpha)` of every patching
triple is finitely generated projective and its triple is isomorphic to $`(P_1, P_2, \alpha)`
through the comparison maps $`M \otimes_D A_j \to P_j` ({name}`TauCeti.finite_patchedModule`,
{name}`TauCeti.projective_patchedModule`, {name}`TauCeti.PatchedModule.bijective_compareFst`,
{name}`TauCeti.PatchedModule.bijective_compareSnd`). This file packages these module-level
statements as the patched module functor and the counit of an equivalence of categories whose
functor is the patching functor: this is *Milnor's patching theorem*
({forward}`RingHom.milnor_patching`). The unit is the isomorphism
$`p \mapsto (p \otimes 1, p \otimes 1)` of a module with the patched module of its triple
({name}`TauCeti.patchedModuleEquiv`). Essential surjectivity needs the surjective leg: for the
inclusions $`\mathbb{Z} \to \mathbb{Q} \leftarrow \mathbb{Z}` the fibre product is $`\mathbb{Z}`,
and the triple $`(\mathbb{Z}, \mathbb{Z}, 2)` is not isomorphic to the image
$`(\mathbb{Z}, \mathbb{Z}, 1)` of any module.

## Main definitions

* {forward}`RingHom.PatchingTriples` π₁ π₂: the category of patching triples, with the gluing
  isomorphism {forward}`RingHom.PatchingTriples.gluing` of a triple.
* {forward}`RingHom.patchingFunctor` π₁ π₂: the functor
  $`P \mapsto (P \otimes_D A_1, P \otimes_D A_2, \alpha_P)` from finitely generated projective right
  $`D`-modules to patching triples.
* {forward}`RingHom.patchedModuleFunctor` π₁ π₂ hπ: with a surjective leg, the functor
  $`(P_1, P_2, \alpha) \mapsto M(P_1, P_2, \alpha)` from patching triples to finitely generated
  projective right $`D`-modules.
* {forward}`RingHom.patchingUnitIso` hπ P: the isomorphism $`p \mapsto (p \otimes 1, p \otimes 1)`
  of $`P` with the patched module of its patching triple.
* {forward}`RingHom.patchingCounitIso` hπ T: the isomorphism of the patching triple of $`M(T)` with
  $`T`.
* {forward}`RingHom.patchingEquivalence` π₁ π₂ hπ: the equivalence of categories formed by these two
  functors.

## Main results

* {forward}`RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv`: for
  every commuting square, the isomorphism
  {name}`RingHom.finiteProjectiveModulesExtendScalarsCompIso` is the gluing isomorphism
  {name}`TauCeti.BalancedExtension.commSqEquiv` on underlying modules.
* {forward}`RingHom.faithful_patchingFunctor`, {forward}`RingHom.full_patchingFunctor`: the patching
  functor is faithful and full.
* {forward}`RingHom.milnor_patching`: with a surjective leg, the patching functor is an equivalence.
* {forward}`RingHom.fst_patchingUnitIso_hom`, {forward}`RingHom.snd_patchingUnitIso_hom`: the unit
  sends $`p` to $`(p \otimes 1, p \otimes 1)`.

## References

* J. Milnor, _Introduction to Algebraic K-Theory_, Annals of Mathematics Studies 72 (1971), §2
  (projective modules over a fibre product of rings).
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter I, Milnor Patching
  Theorem 2.7, p. 12.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti BalancedExtension

namespace RingHom

universe u

section Square

variable {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D] (f₁ : A →+* B) (g₁ : B →+* D)
  (f₂ : A →+* C) (g₂ : C →+* D) (h : g₁.comp f₁ = g₂.comp f₂)

/-- For every commuting square $`g_1 \circ f_1 = g_2 \circ f_2`, the component at {lean}`P` of
{name}`RingHom.finiteProjectiveModulesExtendScalarsCompIso` is, on underlying modules, the gluing
isomorphism {lean}`TauCeti.BalancedExtension.commSqEquiv h P.obj`, a linear isomorphism
$`D \otimes_B (B \otimes_A P) \simeq D \otimes_C (C \otimes_A P)`. -/
theorem finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv
    (P : (finiteProjectiveModules A).FullSubcategory) :
    ((finiteProjectiveModulesExtendScalarsCompIso f₁ g₁ f₂ g₂ h).hom.app P).hom.hom =
      (commSqEquiv h P.obj).toLinearMap :=
  LinearMap.ext fun x ↦
    (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_apply f₁ g₁ f₂ g₂ h P x).trans <|
      (LinearEquiv.symm_apply_eq _).2 (cancelBaseChange_commSqEquiv h x).symm

end Square

variable {A₁ A₂ Q : Type u} [Ring A₁] [Ring A₂] [Ring Q] (π₁ : A₁ →+* Q) (π₂ : A₂ →+* Q)

/-- The category of *patching triples* of ring homomorphisms {lean}`π₁ : A₁ →+* Q` and
{lean}`π₂ : A₂ →+* Q`: the categorical pullback of the extension-of-scalars functors along
{lean}`π₁` and {lean}`π₂` on finitely generated projective right modules. An object is a triple
$`(P_1, P_2, \alpha)` with $`P_j` a finitely generated projective right $`A_j`-module and
$`\alpha : P_1 \otimes Q \cong P_2 \otimes Q` an isomorphism of right {lean}`Q`-modules; a morphism
is a pair of module maps compatible with the isomorphisms. -/
abbrev PatchingTriples : Type (u + 1) :=
  CategoricalPullback (RingHom.op π₁).finiteProjectiveModulesExtendScalars
    (RingHom.op π₂).finiteProjectiveModulesExtendScalars

/-- The *patching functor* of the fibre product $`D = A_1 \times_Q A_2` of {lean}`π₁ : A₁ →+* Q` and
{lean}`π₂ : A₂ →+* Q`: it sends a finitely generated projective right $`D`-module $`P` to the
patching triple $`(P \otimes_D A_1, P \otimes_D A_2, \alpha_P)`, where
$`\alpha_P : (P \otimes_D A_1) \otimes Q \cong (P \otimes_D A_2) \otimes Q` is the canonical
isomorphism through $`P \otimes_D Q`, and a map to the pair of its extensions. -/
-- Exposed so that the components of the image of a module or map are definitionally its
-- extensions, as recorded by the `simps` lemmas.
@[expose, simps! obj_fst obj_snd obj_iso map_fst map_snd]
def patchingFunctor : FiniteProjectiveRight (π₁.pullback π₂) ⥤ π₁.PatchingTriples π₂ :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    { fst := (RingHom.op (π₁.pullbackFst π₂)).finiteProjectiveModulesExtendScalars
      snd := (RingHom.op (π₁.pullbackSnd π₂)).finiteProjectiveModulesExtendScalars
      iso := finiteProjectiveModulesExtendScalarsCompIso _ _ _ _ (op_pullback_comm_sq π₁ π₂) }

/-- The first component of the image of a map {lean}`f` under the patching functor is, on underlying
modules, the extension {name}`TauCeti.BalancedExtension.map` of {lean}`f` along the first
projection. -/
private theorem patchingFunctor_map_fst_hom_hom {P P' : FiniteProjectiveRight (π₁.pullback π₂)}
    (f : P ⟶ P') :
    ((patchingFunctor π₁ π₂).map f).fst.hom.hom = map (RingHom.op (π₁.pullbackFst π₂)) f.hom.hom :=
  -- The `eqToHom`s of `finiteProjectiveModulesExtendScalars_map_hom` are identities.
  congr($(patchingFunctor_map_fst π₁ π₂ f).hom.hom).trans
    congr($(finiteProjectiveModulesExtendScalars_map_hom _ f).hom)

/-- The second component of the image of a map {lean}`f` under the patching functor is, on
underlying modules, the extension {name}`TauCeti.BalancedExtension.map` of {lean}`f` along the
second projection. -/
private theorem patchingFunctor_map_snd_hom_hom {P P' : FiniteProjectiveRight (π₁.pullback π₂)}
    (f : P ⟶ P') :
    ((patchingFunctor π₁ π₂).map f).snd.hom.hom = map (RingHom.op (π₁.pullbackSnd π₂)) f.hom.hom :=
  -- The `eqToHom`s of `finiteProjectiveModulesExtendScalars_map_hom` are identities.
  congr($(patchingFunctor_map_snd π₁ π₂ f).hom.hom).trans
    congr($(finiteProjectiveModulesExtendScalars_map_hom _ f).hom)

/-- A map $`P \to P'` of finitely generated projective right modules over $`A_1 \times_Q A_2` is
determined by a compatible pair of maps of their extensions to {lean}`A₁` and {lean}`A₂`. -/
private theorem existsUnique_patchingFunctor {P P' : FiniteProjectiveRight (π₁.pullback π₂)}
    (g₁ : BalancedExtension (RingHom.op (π₁.pullbackFst π₂)) P.obj →ₗ[A₁ᵐᵒᵖ]
      BalancedExtension (RingHom.op (π₁.pullbackFst π₂)) P'.obj)
    (g₂ : BalancedExtension (RingHom.op (π₁.pullbackSnd π₂)) P.obj →ₗ[A₂ᵐᵒᵖ]
      BalancedExtension (RingHom.op (π₁.pullbackSnd π₂)) P'.obj)
    (hg : ∀ x, commSqEquiv (op_pullback_comm_sq π₁ π₂) P'.obj (map (RingHom.op π₁) g₁ x) =
      map (RingHom.op π₂) g₂ (commSqEquiv (op_pullback_comm_sq π₁ π₂) P.obj x)) :
    ∃! g : P.obj →ₗ[(π₁.pullback π₂)ᵐᵒᵖ] P'.obj,
      map (RingHom.op (π₁.pullbackFst π₂)) g = g₁ ∧ map (RingHom.op (π₁.pullbackSnd π₂)) g = g₂ :=
  existsUnique_map_eq_and_map_eq (op_pullback_comm_sq π₁ π₂)
    (fun _ _ ↦ existsUnique_op_pullbackFst_eq_and_op_pullbackSnd_eq π₁ π₂) g₁ g₂ hg

/-- The extensions to {lean}`Q` of the two components of a morphism of patching triples between
images of the patching functor are intertwined by the gluing isomorphisms {name}`commSqEquiv`. -/
private theorem commSqEquiv_map_hom_fst {P P' : FiniteProjectiveRight (π₁.pullback π₂)}
    (φ : (patchingFunctor π₁ π₂).obj P ⟶ (patchingFunctor π₁ π₂).obj P')
    (x : BalancedExtension (RingHom.op π₁)
      (BalancedExtension (RingHom.op (π₁.pullbackFst π₂)) P.obj)) :
    commSqEquiv (op_pullback_comm_sq π₁ π₂) P'.obj (map (RingHom.op π₁) φ.fst.hom.hom x) =
      map (RingHom.op π₂) φ.snd.hom.hom (commSqEquiv (op_pullback_comm_sq π₁ π₂) P.obj x) :=
  -- The components of `φ.w` are these maps up to the definitional identification of the extended
  -- modules with balanced extensions.
  (LinearMap.congr_fun (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv
      _ _ _ _ (op_pullback_comm_sq π₁ π₂) P') _).symm.trans
    ((congr($(φ.w).hom x)).trans (congrArg _ (LinearMap.congr_fun
      (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv
        _ _ _ _ (op_pullback_comm_sq π₁ π₂) P) x)))

/-- *The patching functor is faithful*: a map of finitely generated projective right modules over
$`A_1 \times_Q A_2` is determined by its extensions to {lean}`A₁` and {lean}`A₂`. -/
instance faithful_patchingFunctor : (patchingFunctor π₁ π₂).Faithful where
  map_injective {_ _} φ ψ hφψ :=
    ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
      (existsUnique_patchingFunctor π₁ π₂ _ _ (commSqEquiv_map _ φ.hom.hom)).unique ⟨rfl, rfl⟩
        ⟨(patchingFunctor_map_fst_hom_hom π₁ π₂ ψ).symm.trans
            (congr($(congrArg CategoricalPullback.Hom.fst hφψ).hom.hom).symm.trans
              (patchingFunctor_map_fst_hom_hom π₁ π₂ φ)),
          (patchingFunctor_map_snd_hom_hom π₁ π₂ ψ).symm.trans
            (congr($(congrArg CategoricalPullback.Hom.snd hφψ).hom.hom).symm.trans
              (patchingFunctor_map_snd_hom_hom π₁ π₂ φ))⟩

/-- *The patching functor is full*: a morphism of patching triples between the images of finitely
generated projective right modules $`P` and $`P'` over $`A_1 \times_Q A_2` is the image of a map
$`P \to P'`. -/
instance full_patchingFunctor : (patchingFunctor π₁ π₂).Full where
  map_surjective {P P'} φ := by
    obtain ⟨g, hg, -⟩ := existsUnique_patchingFunctor π₁ π₂ _ _ (commSqEquiv_map_hom_fst π₁ π₂ φ)
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        ((patchingFunctor_map_fst_hom_hom π₁ π₂ _).trans hg.1)))
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        ((patchingFunctor_map_snd_hom_hom π₁ π₂ _).trans hg.2)))⟩

section Equivalence

variable {π₁ π₂}

/-- The gluing isomorphism $`\alpha : P_1 \otimes Q \simeq P_2 \otimes Q` of a patching triple
$`(P_1, P_2, \alpha)`, as a linear equivalence of balanced extensions. -/
def PatchingTriples.gluing (T : π₁.PatchingTriples π₂) :
    BalancedExtension (RingHom.op π₁) T.fst.obj ≃ₗ[Qᵐᵒᵖ]
      BalancedExtension (RingHom.op π₂) T.snd.obj :=
  ((finiteProjectiveModules Qᵐᵒᵖ).ι.mapIso T.iso).toLinearEquiv

@[simp]
theorem PatchingTriples.gluing_apply (T : π₁.PatchingTriples π₂)
    (x : BalancedExtension (RingHom.op π₁) T.fst.obj) :
    T.gluing x = T.iso.hom.hom x :=
  (rfl)

/-- The two components of a morphism of patching triples are intertwined by the gluing
isomorphisms. -/
theorem PatchingTriples.gluing_map {T T' : π₁.PatchingTriples π₂} (φ : T ⟶ T')
    (x : BalancedExtension (RingHom.op π₁) T.fst.obj) :
    T'.gluing (map (RingHom.op π₁) φ.fst.hom.hom x) =
      map (RingHom.op π₂) φ.snd.hom.hom (T.gluing x) :=
  congr($(φ.w).hom x)

/-- A surjective leg of {lean}`π₁` and {lean}`π₂` gives a surjective leg of the square of opposite
rings, the hypothesis of the module-level patching results. -/
private theorem surjective_op_or_surjective_op
    (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂) :
    Function.Surjective (RingHom.op π₁) ∨ Function.Surjective (RingHom.op π₂) :=
  hπ.imp (surjective_op_iff _).2 (surjective_op_iff _).2

/-- *Milnor patching*: with a surjective leg, the patched module of a patching triple
$`(P_1, P_2, \alpha)` is a finitely generated projective right module over $`A_1 \times_Q A_2`. -/
theorem finiteProjectiveModules_patchedModule
    (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂) (T : π₁.PatchingTriples π₂) :
    finiteProjectiveModules (π₁.pullback π₂)ᵐᵒᵖ
      (ModuleCat.of _ (PatchedModule (op_pullback_comm_sq π₁ π₂) T.gluing.toLinearMap)) :=
  finiteProjectiveModules_iff.2
    ⟨finite_patchedModule _ T.gluing
        (fun _ _ ↦ existsUnique_op_pullbackFst_eq_and_op_pullbackSnd_eq π₁ π₂)
        (surjective_op_or_surjective_op hπ),
      projective_patchedModule _ T.gluing
        (fun _ _ ↦ existsUnique_op_pullbackFst_eq_and_op_pullbackSnd_eq π₁ π₂)
        (surjective_op_or_surjective_op hπ)⟩

variable (π₁ π₂) in
/-- The *patched module functor* of a fibre product $`D = A_1 \times_Q A_2` with a surjective leg:
it sends a patching triple $`(P_1, P_2, \alpha)` to the patched module
$`M(P_1, P_2, \alpha) = \{(x, y) \in P_1 \times P_2 \mid \alpha(x \otimes 1) = y \otimes 1\}`, a
finitely generated projective right $`D`-module by Milnor's theorem
({name}`TauCeti.finite_patchedModule`, {name}`TauCeti.projective_patchedModule`), and a morphism
$`(g_1, g_2)` to $`(x, y) \mapsto (g_1 x, g_2 y)`. It is the inverse of the patching functor
({forward}`RingHom.patchingEquivalence`). -/
-- Exposed so that the underlying module of the image of a triple is definitionally its patched
-- module, as recorded by `RingHom.patchedModuleFunctor_obj_obj`.
@[expose, simps! obj_obj]
def patchedModuleFunctor (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂) :
    π₁.PatchingTriples π₂ ⥤ FiniteProjectiveRight (π₁.pullback π₂) where
  obj T := ⟨ModuleCat.of _ (PatchedModule (op_pullback_comm_sq π₁ π₂) T.gluing.toLinearMap),
    finiteProjectiveModules_patchedModule hπ T⟩
  map φ := ObjectProperty.homMk (ModuleCat.ofHom
    (PatchedModule.map φ.fst.hom.hom φ.snd.hom.hom (PatchingTriples.gluing_map φ)))

@[simp]
theorem patchedModuleFunctor_map_hom_hom (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂)
    {T T' : π₁.PatchingTriples π₂} (φ : T ⟶ T') :
    ((patchedModuleFunctor π₁ π₂ hπ).map φ).hom.hom =
      PatchedModule.map φ.fst.hom.hom φ.snd.hom.hom (PatchingTriples.gluing_map φ) :=
  (rfl)

variable (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂)

/-- The morphism from the patching triple of $`M(P_1, P_2, \alpha)` to $`T = (P_1, P_2, \alpha)`
given by the comparison maps $`M \otimes A_1 \to P_1` and $`M \otimes A_2 \to P_2`. -/
private def patchingCounit (T : π₁.PatchingTriples π₂) :
    (patchingFunctor π₁ π₂).obj ((patchedModuleFunctor π₁ π₂ hπ).obj T) ⟶ T where
  fst := ObjectProperty.homMk (ModuleCat.ofHom (PatchedModule.compareFst _ T.gluing.toLinearMap))
  snd := ObjectProperty.homMk (ModuleCat.ofHom (PatchedModule.compareSnd _ T.gluing.toLinearMap))
  w := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦
    -- The structure isomorphism of the patching triple of `M` is `commSqEquiv`, and the
    -- comparison maps intertwine it with the gluing isomorphism of `T`; the two sides of `w` are
    -- these maps up to the definitional identification of the extended modules with balanced
    -- extensions, as in `commSqEquiv_map_hom_fst`.
    (PatchedModule.map_compareSnd_commSqEquiv _ T.gluing.toLinearMap x).symm.trans
      (congrArg _ (LinearMap.congr_fun
        (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv _ _ _ _ _ _)
        x).symm)))

/-- *Milnor patching: every patching triple is patched from a module.* With a surjective leg, the
patching triple of the patched module $`M(P_1, P_2, \alpha)` is isomorphic to
$`T = (P_1, P_2, \alpha)`, through the comparison maps $`M \otimes_D A_1 \to P_1` and
$`M \otimes_D A_2 \to P_2`, which are bijective by Milnor's theorem. This is the counit of the
patching equivalence ({forward}`RingHom.patchingEquivalence`). -/
def patchingCounitIso (T : π₁.PatchingTriples π₂) :
    (patchingFunctor π₁ π₂).obj ((patchedModuleFunctor π₁ π₂ hπ).obj T) ≅ T :=
  CategoricalPullback.mkIso
    (ObjectProperty.isoMk _ (LinearEquiv.ofBijective _ (PatchedModule.bijective_compareFst _
      T.gluing (fun _ _ ↦ existsUnique_op_pullbackFst_eq_and_op_pullbackSnd_eq π₁ π₂)
      (surjective_op_or_surjective_op hπ))).toModuleIso)
    (ObjectProperty.isoMk _ (LinearEquiv.ofBijective _ (PatchedModule.bijective_compareSnd _
      T.gluing (fun _ _ ↦ existsUnique_op_pullbackFst_eq_and_op_pullbackSnd_eq π₁ π₂)
      (surjective_op_or_surjective_op hπ))).toModuleIso)
    (patchingCounit hπ T).w

/-- The first component of {name}`RingHom.patchingCounitIso` is the comparison map
$`M \otimes_D A_1 \to P_1`, $`(x, y) \otimes a \mapsto x a`. -/
@[simp]
theorem patchingCounitIso_hom_fst_hom_hom (T : π₁.PatchingTriples π₂) :
    (patchingCounitIso hπ T).hom.fst.hom.hom = PatchedModule.compareFst _ T.gluing.toLinearMap :=
  (rfl)

/-- The second component of {name}`RingHom.patchingCounitIso` is the comparison map
$`M \otimes_D A_2 \to P_2`, $`(x, y) \otimes a \mapsto y a`. -/
@[simp]
theorem patchingCounitIso_hom_snd_hom_hom (T : π₁.PatchingTriples π₂) :
    (patchingCounitIso hπ T).hom.snd.hom.hom = PatchedModule.compareSnd _ T.gluing.toLinearMap :=
  (rfl)

/-- {name}`RingHom.patchingCounitIso` is natural in morphisms of patching triples. -/
@[reassoc]
theorem patchingCounitIso_hom_naturality {T T' : π₁.PatchingTriples π₂} (φ : T ⟶ T') :
    (patchingFunctor π₁ π₂).map ((patchedModuleFunctor π₁ π₂ hπ).map φ) ≫
        (patchingCounitIso hπ T').hom = (patchingCounitIso hπ T).hom ≫ φ :=
  CategoricalPullback.hom_ext
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦
      PatchedModule.compareFst_map_map _ _ _ _ _ x)))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦
      PatchedModule.compareSnd_map_map _ _ _ _ _ x)))

/-- The isomorphism $`p \mapsto (p \otimes 1, p \otimes 1)` of a finitely generated projective right
module {lean}`P` over $`A_1 \times_Q A_2` with the patched module of its patching triple:
{name}`TauCeti.patchedModuleEquiv`, whose gluing map {name}`TauCeti.BalancedExtension.commSqEquiv`
is the gluing isomorphism of the patching triple of {lean}`P`
({name}`RingHom.finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv`). This is
the unit of the patching equivalence ({forward}`RingHom.patchingEquivalence`). -/
def patchingUnitIso (P : FiniteProjectiveRight (π₁.pullback π₂)) :
    P ≅ (patchedModuleFunctor π₁ π₂ hπ).obj ((patchingFunctor π₁ π₂).obj P) :=
  ObjectProperty.isoMk _ ((patchedModuleEquiv (op_pullback_comm_sq π₁ π₂)
    (fun _ _ ↦ existsUnique_op_pullbackFst_eq_and_op_pullbackSnd_eq π₁ π₂) P.obj).trans
      (PatchedModule.equivOfEq (α' := ((patchingFunctor π₁ π₂).obj P).gluing.toLinearMap)
        (finiteProjectiveModulesExtendScalarsCompIso_hom_app_hom_eq_commSqEquiv
          _ _ _ _ (op_pullback_comm_sq π₁ π₂) P).symm)).toModuleIso

/-- {name}`RingHom.patchingUnitIso` sends $`p` to $`(p \otimes 1, p \otimes 1)`: its first
component. -/
@[simp]
theorem fst_patchingUnitIso_hom (P : FiniteProjectiveRight (π₁.pullback π₂)) (x : P.obj) :
    ((patchingUnitIso hπ P).hom.hom.hom x).fst = tmul (RingHom.op (π₁.pullbackFst π₂)) 1 x :=
  (PatchedModule.fst_equivOfEq _ _).trans
    ((congrArg PatchedModule.fst (patchedModuleEquiv_apply _ _ _ x)).trans
      (PatchedModule.fst_toPatchedModule _ x))

/-- {name}`RingHom.patchingUnitIso` sends $`p` to $`(p \otimes 1, p \otimes 1)`: its second
component. -/
@[simp]
theorem snd_patchingUnitIso_hom (P : FiniteProjectiveRight (π₁.pullback π₂)) (x : P.obj) :
    ((patchingUnitIso hπ P).hom.hom.hom x).snd = tmul (RingHom.op (π₁.pullbackSnd π₂)) 1 x :=
  (PatchedModule.snd_equivOfEq _ _).trans
    ((congrArg PatchedModule.snd (patchedModuleEquiv_apply _ _ _ x)).trans
      (PatchedModule.snd_toPatchedModule _ x))

/-- {name}`RingHom.patchingUnitIso` is natural in maps of finitely generated projective modules. -/
@[reassoc]
theorem patchingUnitIso_hom_naturality {P P' : FiniteProjectiveRight (π₁.pullback π₂)}
    (f : P ⟶ P') :
    f ≫ (patchingUnitIso hπ P').hom =
      (patchingUnitIso hπ P).hom ≫
        (patchedModuleFunctor π₁ π₂ hπ).map ((patchingFunctor π₁ π₂).map f) :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ PatchedModule.ext
    -- Both sides of each component send `p` to `1 ⊗ f p`.
    ((fst_patchingUnitIso_hom hπ P' _).trans <| (map_tmul _ _ _).symm.trans <|
      (LinearMap.congr_fun (patchingFunctor_map_fst_hom_hom π₁ π₂ f) _).symm.trans <|
        (congrArg _ (fst_patchingUnitIso_hom hπ P x).symm).trans
          (PatchedModule.fst_map _ _ _ _).symm)
    ((snd_patchingUnitIso_hom hπ P' _).trans <| (map_tmul _ _ _).symm.trans <|
      (LinearMap.congr_fun (patchingFunctor_map_snd_hom_hom π₁ π₂ f) _).symm.trans <|
        (congrArg _ (snd_patchingUnitIso_hom hπ P x).symm).trans
          (PatchedModule.snd_map _ _ _ _).symm)))

/-- The triangle identity of {name}`RingHom.patchingUnitIso` and {name}`RingHom.patchingCounitIso`:
the image of the unit under the patching functor, followed by the counit, is the identity. -/
@[reassoc (attr := simp)]
theorem patchingFunctor_map_patchingUnitIso_hom_comp_patchingCounitIso_hom
    (P : FiniteProjectiveRight (π₁.pullback π₂)) :
    (patchingFunctor π₁ π₂).map (patchingUnitIso hπ P).hom ≫
      (patchingCounitIso hπ ((patchingFunctor π₁ π₂).obj P)).hom = 𝟙 _ :=
  -- Each component of the composite sends `1 ⊗ p` to `1 • (1 ⊗ p)` through the comparison map.
  CategoricalPullback.hom_ext
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (BalancedExtension.hom_ext fun x ↦
      (congrArg (PatchedModule.compareFst _ _) ((LinearMap.congr_fun
        (patchingFunctor_map_fst_hom_hom π₁ π₂ _) _).trans (map_tmul _ _ _))).trans <|
          (PatchedModule.compareFst_tmul _ _ 1 _).trans <|
            (one_smul _ _).trans (fst_patchingUnitIso_hom hπ P x))))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (BalancedExtension.hom_ext fun x ↦
      (congrArg (PatchedModule.compareSnd _ _) ((LinearMap.congr_fun
        (patchingFunctor_map_snd_hom_hom π₁ π₂ _) _).trans (map_tmul _ _ _))).trans <|
          (PatchedModule.compareSnd_tmul _ _ 1 _).trans <|
            (one_smul _ _).trans (snd_patchingUnitIso_hom hπ P x))))

variable (π₁ π₂) in
/-- *Milnor's patching theorem*, as an equivalence of categories. Let $`D = A_1 \times_Q A_2` be the
fibre product of ring homomorphisms {lean}`π₁ : A₁ →+* Q` and {lean}`π₂ : A₂ →+* Q`, one of which is
surjective. The patching functor $`P \mapsto (P \otimes_D A_1, P \otimes_D A_2, \alpha_P)` from
finitely generated projective right $`D`-modules to patching triples is an equivalence, with inverse
the patched module functor
$`(P_1, P_2, \alpha) \mapsto M(P_1, P_2, \alpha) = \{(x, y) \in P_1 \times P_2 \mid \alpha(x \otimes 1) = y \otimes 1\}`.
Its unit is {name}`RingHom.patchingUnitIso`, $`p \mapsto (p \otimes 1, p \otimes 1)`, and its counit
is {name}`RingHom.patchingCounitIso`. -/
-- Exposed so that its functor and inverse are definitionally the patching and patched module
-- functors, and its unit and counit are `RingHom.patchingUnitIso` and `RingHom.patchingCounitIso`,
-- as recorded by the `simps` lemmas.
@[expose, simps! functor inverse unitIso_hom_app unitIso_inv_app counitIso_hom_app
  counitIso_inv_app]
def patchingEquivalence :
    FiniteProjectiveRight (π₁.pullback π₂) ≌ π₁.PatchingTriples π₂ where
  functor := patchingFunctor π₁ π₂
  inverse := patchedModuleFunctor π₁ π₂ hπ
  unitIso := NatIso.ofComponents (patchingUnitIso hπ) (patchingUnitIso_hom_naturality hπ)
  counitIso := NatIso.ofComponents (patchingCounitIso hπ) (patchingCounitIso_hom_naturality hπ)
  functor_unitIso_comp := patchingFunctor_map_patchingUnitIso_hom_comp_patchingCounitIso_hom hπ

variable (π₁ π₂) in
include hπ in
/-- *Milnor's patching theorem.* For ring homomorphisms {lean}`π₁ : A₁ →+* Q` and
{lean}`π₂ : A₂ →+* Q`, one of which is surjective, the patching functor
$`P \mapsto (P \otimes_D A_1, P \otimes_D A_2, \alpha_P)` from finitely generated projective right
modules over $`D = A_1 \times_Q A_2` to patching triples is an equivalence of categories; its
inverse is the patched module functor ({name}`RingHom.patchingEquivalence`). -/
theorem milnor_patching : (patchingFunctor π₁ π₂).IsEquivalence :=
  (patchingEquivalence π₁ π₂ hπ).isEquivalence_functor

end Equivalence

end RingHom
