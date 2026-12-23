/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative spectrum of the symmetric algebra of a free sheaf is affine space

For a finite type $`I`, the relative spectrum
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` of the symmetric algebra of the free
sheaf on $`I` is the affine space $`\mathbb{A}(I; X)` over $`X`.

Both schemes represent $`I`-tuples of global functions. For a scheme $`q : T \longrightarrow X` over
$`X`, a morphism $`T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` over
$`X` is a module map $`\mathcal{O}_X^I \longrightarrow q_* \mathcal{O}_T`, that is an $`I`-indexed
family of global sections of $`q_* \mathcal{O}_T`, that is an $`I`-indexed family of global
functions on $`T`
({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraFreeHomEquiv)}`relativeSpecSymmetricAlgebraFreeHomEquiv`).
On the other side, Mathlib's {name}`AlgebraicGeometry.AffineSpace.homOfVector` builds the morphism
$`T \longrightarrow \mathbb{A}(I; X)` over $`X` with prescribed coordinates. The isomorphism
{forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraFreeIso)}`relativeSpecSymmetricAlgebraFreeIso`
matches the two descriptions: a point of
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` goes to the point of
$`\mathbb{A}(I; X)` with the same coordinates
({forward (full := TauCeti.AlgebraicGeometry.comp_relativeSpecSymmetricAlgebraFreeIso_hom_left)}`comp_relativeSpecSymmetricAlgebraFreeIso_hom_left`),
and conversely
({forward (full := TauCeti.AlgebraicGeometry.homOfVector_comp_relativeSpecSymmetricAlgebraFreeIso_inv_left)}`homOfVector_comp_relativeSpecSymmetricAlgebraFreeIso_inv_left`).

The isomorphism also matches the additive group structures. The group of points of
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` over $`T` is the group of module maps
$`\mathcal{O}_X^I \longrightarrow q_* \mathcal{O}_T`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraHomAddEquiv`), and
taking values on the basis sections is additive, so the coordinates of a sum of points are the sums
of their coordinates
({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraFreeHomEquiv_add)}`relativeSpecSymmetricAlgebraFreeHomEquiv_add`).
The group of points of $`\mathbb{A}(I; X)` is $`\Gamma(T, \top)^I`
({name}`AlgebraicGeometry.AffineSpace.homAsOverRingEquiv`), so the isomorphism is a homomorphism of
additive group schemes over $`X`
({forward (full := TauCeti.AlgebraicGeometry.isAddMonHom_relativeSpecSymmetricAlgebraFreeIso_hom)}`isAddMonHom_relativeSpecSymmetricAlgebraFreeIso_hom`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraFreeHomEquiv`: morphisms
  $`T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` over $`X` are
  $`I`-indexed families of global functions on $`T`;
* {forward_lean}`TauCeti.AlgebraicGeometry.affineSpaceOver X I`: the affine space
  $`\mathbb{A}(I; X)` as an affine scheme over $`X`;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraFreeIso`: the isomorphism
  $`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I) \cong \mathbb{A}(I; X)` of affine
  schemes over $`X`;
* {forward}`TauCeti.AlgebraicGeometry.isAddMonHom_relativeSpecSymmetricAlgebraFreeIso_hom`: it is an
  isomorphism of additive group schemes over $`X`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

variable (X) in
-- The body is exposed so that the underlying scheme and structure morphism compute: the type of
-- `affineSpaceOver_hom` depends on `affineSpaceOver_left` holding by unfolding.
/-- The affine space {lean}`𝔸(I; X)` over {lean}`X`, as an affine scheme over {lean}`X`. -/
@[expose]
def affineSpaceOver (I : Type u) : AffineSchemeOver X :=
  MorphismProperty.Over.mk ⊤ (𝔸(I; X) ↘ X) inferInstance

/-- The underlying scheme of {lean}`affineSpaceOver X I` is {lean}`𝔸(I; X)`. -/
@[simp]
lemma affineSpaceOver_left (I : Type u) : (affineSpaceOver X I).left = 𝔸(I; X) :=
  (rfl)

/-- The structure morphism of {lean}`affineSpaceOver X I` is the projection {lean}`𝔸(I; X) ⟶ X`. -/
@[simp]
lemma affineSpaceOver_hom (I : Type u) : (affineSpaceOver X I).hom = 𝔸(I; X) ↘ X :=
  (rfl)

variable (I : Type u) [Finite I]

/-- *Points of $`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)`.* For a finite type
{lean}`I` and a scheme $`q : T \longrightarrow X` over {lean}`X`, morphisms
$`T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` over {lean}`X`
correspond to {lean}`I`-indexed families of global functions on {lean}`T`. It is
{name}`relativeSpecSymmetricAlgebraHomEquiv` followed by {name}`Scheme.Hom.freeHomPushforwardEquiv`.
-/
def relativeSpecSymmetricAlgebraFreeHomEquiv (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) ≃
      (I → Γ(T.left, ⊤)) :=
  (relativeSpecSymmetricAlgebraHomEquiv _ T).trans (T.hom.freeHomPushforwardEquiv I)

/-- The family of global functions of a point of
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` is that of its module map
$`\mathcal{O}_X^I \longrightarrow q_* \mathcal{O}_T`. -/
lemma relativeSpecSymmetricAlgebraFreeHomEquiv_apply (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    relativeSpecSymmetricAlgebraFreeHomEquiv I T t =
      T.hom.freeHomPushforwardEquiv I (relativeSpecSymmetricAlgebraHomEquiv _ T t) :=
  (rfl)

/-- The bijection {name}`relativeSpecSymmetricAlgebraFreeHomEquiv` is natural in the scheme over
{lean}`X`: composing a point with $`g : T' \longrightarrow T` over {lean}`X` pulls back its global
functions along {lean}`g`. -/
lemma relativeSpecSymmetricAlgebraFreeHomEquiv_comp {T' T : Over X} (g : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    relativeSpecSymmetricAlgebraFreeHomEquiv I T' (g ≫ t) =
      g.left.appTop ∘ relativeSpecSymmetricAlgebraFreeHomEquiv I T t := by
  rw [relativeSpecSymmetricAlgebraFreeHomEquiv_apply,
    relativeSpecSymmetricAlgebraFreeHomEquiv_apply, relativeSpecSymmetricAlgebraHomEquiv_comp]
  exact Scheme.Hom.freeHomPushforwardEquiv_comp g.left (Over.w g) I _

/-- The point of {lean}`𝔸(I; X)` with the coordinates of a point
$`t : T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` is the composite
of {lean}`t` with the point of {lean}`𝔸(I; X)` given by the coordinates of the identity. -/
private lemma comp_homOfVector_relativeSpecSymmetricAlgebraFreeHomEquiv_id (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    t.left ≫ AffineSpace.homOfVector ((relativeSpec X).obj
        (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I)))).hom
        (relativeSpecSymmetricAlgebraFreeHomEquiv I _ (𝟙 _)) =
      AffineSpace.homOfVector T.hom (relativeSpecSymmetricAlgebraFreeHomEquiv I T t) :=
  (AffineSpace.comp_homOfVector _ _ _).trans (congrArg₂ AffineSpace.homOfVector (Over.w t)
    ((relativeSpecSymmetricAlgebraFreeHomEquiv_comp I t (𝟙 _)).symm.trans
      (congrArg _ (Category.comp_id t))))

/-- The point of $`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` with the coordinates
of the point {lean}`AffineSpace.homOfVector T.hom v` of {lean}`𝔸(I; X)` has coordinates {lean}`v`.
-/
private lemma relativeSpecSymmetricAlgebraFreeHomEquiv_homMk_homOfVector_comp (T : Over X)
    (v : I → Γ(T.left, ⊤)) :
    relativeSpecSymmetricAlgebraFreeHomEquiv I T
        (Over.homMk (V := Over.mk (𝔸(I; X) ↘ X)) (AffineSpace.homOfVector T.hom v)
            (AffineSpace.homOfVector_over _ _) ≫
          (relativeSpecSymmetricAlgebraFreeHomEquiv I _).symm (AffineSpace.coord X)) = v := by
  rw [relativeSpecSymmetricAlgebraFreeHomEquiv_comp, Equiv.apply_symm_apply]
  exact funext (AffineSpace.homOfVector_appTop_coord _ _)

variable (X) in
/-- *$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` is the affine space
{lean}`𝔸(I; X)`.* For a finite type {lean}`I`, the relative spectrum of the symmetric algebra of the
free sheaf on {lean}`I` is isomorphic over {lean}`X` to the affine space {lean}`𝔸(I; X)`, compatibly
with the descriptions of the points of both as {lean}`I`-tuples of global functions
({forward}`comp_relativeSpecSymmetricAlgebraFreeIso_hom_left` and
{forward}`homOfVector_comp_relativeSpecSymmetricAlgebraFreeIso_inv_left`). -/
def relativeSpecSymmetricAlgebraFreeIso :
    (relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))) ≅
      affineSpaceOver X I :=
  MorphismProperty.Over.isoMk
    { hom := AffineSpace.homOfVector _ (relativeSpecSymmetricAlgebraFreeHomEquiv I _ (𝟙 _))
      inv := ((relativeSpecSymmetricAlgebraFreeHomEquiv I (Over.mk (𝔸(I; X) ↘ X))).symm
        (AffineSpace.coord X)).left
      hom_inv_id := congrArg CommaMorphism.left
        ((relativeSpecSymmetricAlgebraFreeHomEquiv I _).injective
          (relativeSpecSymmetricAlgebraFreeHomEquiv_homMk_homOfVector_comp I _ _))
      inv_hom_id := by
        refine (comp_homOfVector_relativeSpecSymmetricAlgebraFreeHomEquiv_id I _ _).trans ?_
        rw [Equiv.apply_symm_apply]
        -- The point of `𝔸(I; X)` with the standard coordinates is the identity.
        exact AffineSpace.hom_ext (f := AffineSpace.homOfVector (𝔸(I; X) ↘ X) (AffineSpace.coord X))
          (g := 𝟙 𝔸(I; X)) (by simp) (by simp) }
    (AffineSpace.homOfVector_over _ _)

/-- The isomorphism
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I) \cong \mathbb{A}(I; X)` sends a point
{lean}`t` of $`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` over {lean}`X` to the
point of {lean}`𝔸(I; X)` with the same coordinates. -/
lemma comp_relativeSpecSymmetricAlgebraFreeIso_hom_left (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    t.left ≫ (relativeSpecSymmetricAlgebraFreeIso X I).hom.left =
      AffineSpace.homOfVector T.hom (relativeSpecSymmetricAlgebraFreeHomEquiv I T t) :=
  comp_homOfVector_relativeSpecSymmetricAlgebraFreeHomEquiv_id I T t

/-- The inverse isomorphism
$`\mathbb{A}(I; X) \cong \operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` sends the point
of {lean}`𝔸(I; X)` with coordinates {lean}`v` to the point of
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` with coordinates {lean}`v`. -/
lemma homOfVector_comp_relativeSpecSymmetricAlgebraFreeIso_inv_left (T : Over X)
    (v : I → Γ(T.left, ⊤)) :
    AffineSpace.homOfVector T.hom v ≫ (relativeSpecSymmetricAlgebraFreeIso X I).inv.left =
      ((relativeSpecSymmetricAlgebraFreeHomEquiv I T).symm v).left :=
  congrArg CommaMorphism.left ((Equiv.eq_symm_apply _).mpr
    (relativeSpecSymmetricAlgebraFreeHomEquiv_homMk_homOfVector_comp I T v))

-- Not a simp lemma: simp unfolds `symmetricAlgebra` in the type of its left-hand side.
/-- The coordinates of the isomorphism
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I) \cong \mathbb{A}(I; X)` are those of the
tautological point of $`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)`. -/
lemma relativeSpecSymmetricAlgebraFreeIso_hom_left_appTop_coord (i : I) :
    (relativeSpecSymmetricAlgebraFreeIso X I).hom.left.appTop (AffineSpace.coord X i) =
      relativeSpecSymmetricAlgebraFreeHomEquiv I _ (𝟙 _) i :=
  AffineSpace.homOfVector_appTop_coord _ _ i

section Group

open CartesianMonoidalCategory AddMonObj

/-- The coordinates of a sum of points of
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` are the sums of their coordinates: the
module map of a sum of points is the sum of their module maps
({name}`relativeSpecSymmetricAlgebraHomEquiv_add`), and the values of module maps
$`\mathcal{O}_X^I \longrightarrow q_* \mathcal{O}_T` on the basis sections are additive. -/
lemma relativeSpecSymmetricAlgebraFreeHomEquiv_add (T : Over X)
    (t₁ t₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    relativeSpecSymmetricAlgebraFreeHomEquiv I T (t₁ + t₂) =
      relativeSpecSymmetricAlgebraFreeHomEquiv I T t₁ +
        relativeSpecSymmetricAlgebraFreeHomEquiv I T t₂ := by
  funext i
  rw [relativeSpecSymmetricAlgebraFreeHomEquiv_apply, relativeSpecSymmetricAlgebraHomEquiv_add,
    Pi.add_apply, relativeSpecSymmetricAlgebraFreeHomEquiv_apply,
    relativeSpecSymmetricAlgebraFreeHomEquiv_apply, Scheme.Hom.freeHomPushforwardEquiv_apply,
    Scheme.Hom.freeHomPushforwardEquiv_apply]
  -- The sum of module maps given by `relativeSpecSymmetricAlgebraHomEquiv_add` is typed in
  -- `linearFunctionalsPresheaf`, so `freeHomPushforwardEquiv_apply` applies to it only as a term.
  -- Its value on a basis section is, by definition of the sum of morphisms of sheaves of modules
  -- (`SheafOfModules.add_val`, `PresheafOfModules.add_app`), the sum of the values; Mathlib states
  -- no lemma for `SheafOfModules.sectionsMap` of a sum.
  exact (Scheme.Hom.freeHomPushforwardEquiv_apply _ I _ i).trans
    ((congrArg _ rfl).trans (map_add _ _ _))

/-- The point of {lean}`𝔸(I; X)` corresponding to a point {lean}`t` of
$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I)` under the isomorphism
{name}`relativeSpecSymmetricAlgebraFreeIso` has the coordinates of {lean}`t`. -/
lemma homAsOverEquiv_comp_relativeSpecSymmetricAlgebraFreeIso_hom (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
    AffineSpace.homAsOverEquiv (S := X) T (t ≫ (MorphismProperty.Over.forget _ _ X).map
        (relativeSpecSymmetricAlgebraFreeIso X I).hom) =
      relativeSpecSymmetricAlgebraFreeHomEquiv I T t :=
  funext fun i ↦ (AffineSpace.homAsOverEquiv_apply T _ i).trans <|
    (congrArg (fun f ↦ f.appTop (AffineSpace.coord X i))
      (comp_relativeSpecSymmetricAlgebraFreeIso_hom_left I T t)).trans
        (AffineSpace.homOfVector_appTop_coord _ _ i)

/-- *$`\operatorname{Spec}_X(\operatorname{Sym} \mathcal{O}_X^I) \cong \mathbb{A}(I; X)` is an
isomorphism of additive group schemes.* The isomorphism {name}`relativeSpecSymmetricAlgebraFreeIso`
respects the zero sections and the additions, for the additive group structure of
$`\operatorname{Spec}_X(\operatorname{Sym} F)` ({name}`addGrpObjRelativeSpecSymmetricAlgebra`) and
the additive group of the ring scheme {lean}`𝔸(I; X)`
({name}`AlgebraicGeometry.AffineSpace.commRingObjAsOver`). -/
instance isAddMonHom_relativeSpecSymmetricAlgebraFreeIso_hom :
    IsAddMonHom (N' := 𝔸(I; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).map (relativeSpecSymmetricAlgebraFreeIso X I).hom) := by
  -- Composing with the isomorphism is additive on points, since it preserves coordinates.
  have hadd {T : Over X} (t₁ t₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I))))) :
      ((t₁ + t₂) ≫ (MorphismProperty.Over.forget _ _ X).map
          (relativeSpecSymmetricAlgebraFreeIso X I).hom : T ⟶ 𝔸(I; X).asOver X) =
        (t₁ ≫ (MorphismProperty.Over.forget _ _ X).map
          (relativeSpecSymmetricAlgebraFreeIso X I).hom : T ⟶ 𝔸(I; X).asOver X) +
          (t₂ ≫ (MorphismProperty.Over.forget _ _ X).map
            (relativeSpecSymmetricAlgebraFreeIso X I).hom : T ⟶ 𝔸(I; X).asOver X) :=
    (AffineSpace.homAsOverEquiv T).injective (by
      rw [AffineSpace.homAsOverEquiv_add,
        homAsOverEquiv_comp_relativeSpecSymmetricAlgebraFreeIso_hom,
        homAsOverEquiv_comp_relativeSpecSymmetricAlgebraFreeIso_hom,
        homAsOverEquiv_comp_relativeSpecSymmetricAlgebraFreeIso_hom,
        relativeSpecSymmetricAlgebraFreeHomEquiv_add])
  refine ⟨?_, ?_⟩
  · -- The zero section is the zero point over `X`, and composing with the isomorphism is additive.
    have h := (AddMonoidHom.mk' (fun t : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (QuasicoherentSheaf.free X I)))) ↦
      (t ≫ (MorphismProperty.Over.forget _ _ X).map (relativeSpecSymmetricAlgebraFreeIso X I).hom :
        𝟙_ (Over X) ⟶ 𝔸(I; X).asOver X)) hadd).map_zero
    simpa only [AddMonoidHom.mk'_apply, Hom.zero_def, toUnit_unique (toUnit _) (𝟙 _),
      Category.id_comp] using h
  · -- The addition is the sum of the two projections, and composing with the isomorphism is
    -- additive.
    have h := hadd (fst _ _) (snd _ _)
    simp only [Hom.add_def, lift_fst_snd, Category.id_comp] at h
    exact h.trans (congrArg (· ≫ _) (lift_fst_comp_snd_comp _ _))

end Group

end TauCeti.AlgebraicGeometry
