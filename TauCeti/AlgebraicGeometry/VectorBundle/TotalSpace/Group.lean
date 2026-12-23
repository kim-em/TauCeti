/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero section and fibrewise addition on the total space of a vector bundle

The geometric total space $`\mathbb{V}(E) = \operatorname{Spec}_X(\operatorname{Sym} E^\vee)` of a
finite locally free sheaf $`E` on a scheme $`X` is the relative spectrum of a symmetric algebra, so
it carries the structure of a commutative group scheme over $`X`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`addGrpObjRelativeSpecSymmetricAlgebra`): a zero
section $`X \longrightarrow \mathbb{V}(E)` and an addition
$`\mathbb{V}(E) \times_X \mathbb{V}(E) \longrightarrow \mathbb{V}(E)` over $`X`. This file
identifies that structure with addition of sections. For a scheme $`q : T \longrightarrow X` over
$`X`, the bijection {forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv` between
morphisms $`T \longrightarrow \mathbb{V}(E)` over $`X` and sections
$`\mathcal{O}_T \longrightarrow q^* E` is an isomorphism of abelian groups
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceHomAddEquiv)}`totalSpaceHomAddEquiv`). Hence

* the point $`T \longrightarrow X \longrightarrow \mathbb{V}(E)` through the zero section of
  $`\mathbb{V}(E)` corresponds to the zero section of $`q^* E`
  ({forward (full := TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_toUnit_comp_zero)}`totalSpaceHomEquiv_toUnit_comp_zero`,
  and
  {forward (full := TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_zero_eq_zero)}`totalSpaceHomEquiv_zero_eq_zero`
  for $`T = X`); and
* adding two points $`t_1, t_2 : T \longrightarrow \mathbb{V}(E)` with the addition morphism of
  $`\mathbb{V}(E)` corresponds to adding their sections of $`q^* E`
  ({forward (full := TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_add)}`totalSpaceHomEquiv_lift_comp_add`).

A morphism $`a : E \longrightarrow F` of finite locally free sheaves induces a homomorphism of group
schemes $`\mathbb{V}(E) \longrightarrow \mathbb{V}(F)`
({forward (full := TauCeti.AlgebraicGeometry.isAddMonHom_totalSpaceScheme_map)}`isAddMonHom_totalSpaceScheme_map`),
so $`E \mapsto \mathbb{V}(E)` is a functor to group objects of {name}`CategoryTheory.Over` $`X`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceAddGrp)}`totalSpaceAddGrp`).

The bijection {forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv` is the additive
bijection
$`\operatorname{Hom}_X(T, \operatorname{Spec}_X(\operatorname{Sym} E^\vee)) \simeq_{+} \operatorname{Hom}(q^*(E^\vee), \mathcal{O}_T)`
of
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraPullbackHomAddEquiv`,
followed by precomposition with the base-change isomorphism
$`\mathcal{H}om(q^* E, \mathcal{O}_T) \cong q^*(E^\vee)` and by the identification of linear
functionals on $`\mathcal{H}om(q^* E, \mathcal{O}_T)` with sections of $`q^* E`. The last step is
additive because the tensor product of $`\mathcal{O}_T`-modules is additive in each variable.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.addGrpObjTotalSpaceScheme` and
  {forward}`TauCeti.AlgebraicGeometry.isCommAddMonObjTotalSpaceScheme`: the total space of a vector
  bundle is a commutative additive group object of {name}`CategoryTheory.Over` $`X`;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceHomAddEquiv`: its group of $`T`-points is the group
  of sections of $`q^* E`;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_toUnit_comp_zero`,
  {forward}`TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_zero_eq_zero` and
  {forward}`TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_add`: the zero section and
  fibrewise addition in terms of sections;
* {forward}`TauCeti.AlgebraicGeometry.isAddMonHom_totalSpaceScheme_map` and
  {forward}`TauCeti.AlgebraicGeometry.totalSpaceAddGrp`: morphisms of vector bundles induce
  homomorphisms of group schemes, functorially.

## References

These use the convention $`V(F) = \operatorname{Spec}_X(\operatorname{Sym} F)`, in which the total
space of $`E` is $`V(E^\vee)`; see {name}`TauCeti.AlgebraicGeometry.totalSpaceScheme`.

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

/-- *The total space of a vector bundle is an additive group scheme over {lean}`X`.* The total space
$`\mathbb{V}(E)` is the relative spectrum $`\operatorname{Spec}_X(\operatorname{Sym} E^\vee)`, with
the group structure of {name}`addGrpObjRelativeSpecSymmetricAlgebra`; its group of $`T`-points is
the group of sections of $`q^* E` ({forward}`totalSpaceHomAddEquiv`). -/
instance addGrpObjTotalSpaceScheme :
    AddGrpObj ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :=
  addGrpObjRelativeSpecSymmetricAlgebra ((toQuasicoherent X).obj (dual E))

/-- *The additive group structure of the total space of a vector bundle is commutative.* -/
instance isCommAddMonObjTotalSpaceScheme :
    IsCommAddMonObj ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :=
  isCommAddMonObjRelativeSpecSymmetricAlgebra ((toQuasicoherent X).obj (dual E))

/-- *The group of points of the total space of a vector bundle is the group of sections.* For a
finite locally free sheaf {lean}`E` on {lean}`X` and a scheme $`q : T \longrightarrow X` over
{lean}`X`, the bijection {name}`totalSpaceHomEquiv` between morphisms
$`T \longrightarrow \mathbb{V}(E)` over {lean}`X` and global sections
$`\mathcal{O}_T \longrightarrow q^* E` is an isomorphism of groups, for the group structure on
{lean}`T`-points given by {name}`addGrpObjTotalSpaceScheme` and addition of sections. -/
def totalSpaceHomAddEquiv (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) ≃+
      (𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) where
  toEquiv := totalSpaceHomEquiv E T
  map_add' t₁ t₂ := by
    -- The linear functional on `q^* (E^∨)` of a point is additive in the point ...
    have h : relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T
        (t₁ + t₂) =
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T t₁ +
          relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T t₂ :=
      (relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply _ T _).symm.trans <|
        ((relativeSpecSymmetricAlgebraPullbackHomAddEquiv _ T).map_add t₁ t₂).trans <|
          congrArg₂ (· + ·) (relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply _ T t₁)
            (relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply _ T t₂)
    -- ... and passing from a functional on `𝓗om(q^* E, 𝒪_T)` to a section of `q^* E` is additive,
    -- since tensoring `𝒪_T`-modules is additive in each variable.
    let : MonoidalPreadditive T.left.Modules := SheafOfModules.monoidalPreadditive T.left.sheaf
    simp only [Equiv.toFun_as_coe, totalSpaceHomEquiv_apply, h, Preadditive.comp_add,
      Scheme.Modules.dualHomUnitEquiv_apply, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp]

/-- The section of a point of $`\mathbb{V}(E)` in the group of sections of $`q^* E` is the one given
by {name}`totalSpaceHomEquiv`. -/
@[simp]
lemma totalSpaceHomAddEquiv_apply (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceHomAddEquiv E T t = totalSpaceHomEquiv E T t :=
  (rfl)

/-- The point of $`\mathbb{V}(E)` of a section of $`q^* E` is the one given by
{name}`totalSpaceHomEquiv`. -/
@[simp]
lemma totalSpaceHomAddEquiv_symm_apply (T : Over X)
    (s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) :
    (totalSpaceHomAddEquiv E T).symm s = (totalSpaceHomEquiv E T).symm s :=
  (rfl)

/-- *The zero point of the total space is the zero section.* For a scheme $`q : T \longrightarrow X`
over {lean}`X`, the point $`T \longrightarrow X \longrightarrow \mathbb{V}(E)` through the zero
section of the group scheme $`\mathbb{V}(E)` corresponds to the zero section of $`q^* E`. -/
@[simp]
lemma totalSpaceHomEquiv_toUnit_comp_zero (T : Over X) :
    totalSpaceHomEquiv E T
      (toUnit T ≫ (ζ : 𝟙_ (Over X) ⟶
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))) = 0 :=
  -- `toUnit T ≫ ζ` is by definition the zero point `0 : T ⟶ 𝕍(E)`
  (totalSpaceHomAddEquiv E T).map_zero

/-- *The zero section of the total space is the zero section of the vector bundle.* The zero section
$`X \longrightarrow \mathbb{V}(E)` over {lean}`X` of the group scheme $`\mathbb{V}(E)` corresponds
to the zero section of $`(\mathbb{1}_X)^* E`. Not a {tactic}`simp` lemma: {tactic}`simp` rewrites
the unit object of {lean}`Over X` in the type of the section;
{name}`totalSpaceHomEquiv_toUnit_comp_zero` is the {tactic}`simp` form over an arbitrary base. -/
lemma totalSpaceHomEquiv_zero_eq_zero :
    totalSpaceHomEquiv E (𝟙_ (Over X))
      (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) =
      0 := by
  simpa using totalSpaceHomEquiv_toUnit_comp_zero E (𝟙_ (Over X))

/-- *Fibrewise addition on the total space is addition of sections.* For points
$`t_1 t_2 : T \longrightarrow \mathbb{V}(E)` over {lean}`X`, the point
$`T \longrightarrow \mathbb{V}(E) \times_X \mathbb{V}(E) \longrightarrow \mathbb{V}(E)` obtained
from the pair $`(t_1, t_2)` and the addition morphism of $`\mathbb{V}(E)` corresponds to the sum of
the sections of $`q^* E` of {lean}`t₁` and {lean}`t₂`. -/
@[simp]
lemma totalSpaceHomEquiv_lift_comp_add {T : Over X}
    (t₁ t₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceHomEquiv E T (lift t₁ t₂ ≫ σ) =
      totalSpaceHomEquiv E T t₁ + totalSpaceHomEquiv E T t₂ :=
  -- `lift t₁ t₂ ≫ σ` is by definition the sum `t₁ + t₂` of points
  (totalSpaceHomAddEquiv E T).map_add t₁ t₂

variable {E} in
/-- *A morphism of vector bundles is a homomorphism of group schemes on total spaces.* The morphism
$`\mathbb{V}(E) \longrightarrow \mathbb{V}(F)` over {lean}`X` induced by $`a : E \longrightarrow F`
respects the zero sections and fibrewise addition. -/
instance isAddMonHom_totalSpaceScheme_map {F : FiniteLocallyFreeSheaf X} (a : E ⟶ F) :
    IsAddMonHom ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a)) :=
  -- `(totalSpaceScheme X).map a` is by definition (`totalSpaceScheme_map`) the relative-spectrum
  -- map of `Sym` of the dual map `F^∨ ⟶ E^∨`
  isAddMonHom_relativeSpec_map ((toQuasicoherent X).map (dualFunctor.map a.op : dual F ⟶ dual E))

variable (X) in
/-- The total space $`E \mapsto \mathbb{V}(E)` as a covariant functor from finite locally free
sheaves on {lean}`X` to group schemes over {lean}`X`: the dual $`E^\vee`, followed by the
contravariant functor {name}`relativeSpecSymmetricAlgebraAddGrp` from quasicoherent sheaves to group
schemes. Its underlying functor to {lean}`Over X` is the total space {lean}`totalSpaceScheme X`
({forward}`totalSpaceAddGrp_obj_X` and {forward}`totalSpaceAddGrp_map_hom_hom`). -/
-- exposed so that its underlying objects are seen to be the total spaces: without this, the
-- statement of `totalSpaceAddGrp_map_hom_hom` does not typecheck
@[expose]
def totalSpaceAddGrp : FiniteLocallyFreeSheaf X ⥤ AddGrp (Over X) :=
  dualFunctor.rightOp ⋙ (toQuasicoherent X).op ⋙ relativeSpecSymmetricAlgebraAddGrp X

/-- The group scheme {lean}`(totalSpaceAddGrp X).obj E` is the total space $`\mathbb{V}(E)`. -/
@[simp]
lemma totalSpaceAddGrp_obj_X :
    ((totalSpaceAddGrp X).obj E).X =
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) :=
  (rfl)

/-- The homomorphism of group schemes {lean}`(totalSpaceAddGrp X).map a` is the map of total spaces
induced by {lean}`a`. -/
@[simp]
lemma totalSpaceAddGrp_map_hom_hom {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F) :
    ((totalSpaceAddGrp X).map a).hom.hom =
      (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a) :=
  (rfl)

end

end TauCeti.AlgebraicGeometry
