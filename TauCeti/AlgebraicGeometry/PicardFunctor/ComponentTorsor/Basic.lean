/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Scheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.GrpObj
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# The components of the Picard scheme and their torsor structure

Let $`f : X \longrightarrow S` be a morphism of schemes. The relative Picard fppf sheaf of $`f` has
the degree-$`d` components $`\operatorname{Pic}^d_{X/S}`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativePicardDegreeFppfSubfunctor f d`), the
sections of degree $`d` on every geometric fibre. As for the whole Picard sheaf
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`HasPicardScheme`), the representability of
$`\operatorname{Pic}^d_{X/S}` is a property with a canonical representing object:
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`HasPicardComponent f d` says that
$`\operatorname{Pic}^d_{X/S}` is representable, and the *degree-$`d` component of the Picard scheme*
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`picardComponent f d`, an object of
$`\operatorname{Over}(S)`, is the representing object chosen by Mathlib's
{name (full := CategoryTheory.Functor.reprX)}`Functor.reprX`. When the Picard scheme exists too,
this component is a subobject of it
({forward (full := TauCeti.AlgebraicGeometry.picardComponentι)}`picardComponentι`). For a smooth
proper geometrically connected curve $`X` over a field $`k`, possibly without a rational point, this
is $`\operatorname{Pic}^d_{X/k}`.

For a smooth proper geometrically connected family of curves $`f`:

* $`\operatorname{Pic}^0_{X/S}` is a commutative group scheme over $`S`. Its group law is the tensor
  product of line-bundle classes, transported by Yoneda from the degree-zero Picard sheaf
  $`\operatorname{relativePicardDegreeZeroFppfSheaf}(f)`, whose sections are those of
  $`\operatorname{Pic}^0_{X/S}`
  ({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativePicardDegreeZeroFppfSheafIso`).
* Tensor product of line-bundle classes is a morphism
  $`\operatorname{Pic}^d_{X/S} \times_S \operatorname{Pic}^e_{X/S} \longrightarrow \operatorname{Pic}^{d+e}_{X/S}`
  ({forward (full := TauCeti.AlgebraicGeometry.picardComponentAdd)}`picardComponentAdd`). In
  particular $`\operatorname{Pic}^0_{X/S}` acts on $`\operatorname{Pic}^d_{X/S}` by tensor product
  ({forward (full := TauCeti.AlgebraicGeometry.picardComponentSMul)}`picardComponentSMul`).
* *$`\operatorname{Pic}^d_{X/S}` is a $`\operatorname{Pic}^0_{X/S}`-torsor for the fppf topology*
  ({forward (full := TauCeti.AlgebraicGeometry.isTorsor_picardComponent)}`isTorsor_picardComponent`).
  The action is simply transitive on points, since two classes of degree $`d` differ by a class of
  degree zero; and $`\operatorname{Pic}^d_{X/S}` has a section over the fppf covering
  $`X \longrightarrow S`, namely $`d` times the class of the graph of the diagonal, a relative
  effective Cartier divisor of degree one
  ({name (full := TauCeti.AlgebraicGeometry.relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty)}`relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty`).
  Consequently $`\operatorname{Pic}^d_{X/S} \longrightarrow S` is surjective, and the class of the
  torsor in {name (full := CategoryTheory.Sheaf.NonabelianH1)}`Sheaf.NonabelianH1` is trivial
  exactly when $`\operatorname{Pic}^d_{X/S}` has a section over $`S`
  ({name}`TauCeti.GroupScheme.mk_toTorsor_eq_one_iff`).
* $`\operatorname{Pic}^d_{X/S}` is proper over $`S` when $`\operatorname{Pic}^0_{X/S}` is
  ({forward (full := TauCeti.AlgebraicGeometry.isProper_picardComponent)}`isProper_picardComponent`),
  and smooth when $`\operatorname{Pic}^0_{X/S}` is
  ({forward (full := TauCeti.AlgebraicGeometry.smooth_picardComponent)}`smooth_picardComponent`), by
  fppf descent along the torsor. Neither conclusion needs a section of $`f` or of
  $`\operatorname{Pic}^d_{X/S}`.
* The addition {forward (full := TauCeti.AlgebraicGeometry.picardComponentAdd)}`picardComponentAdd`
  is $`\operatorname{Pic}^0_{X/S}`-equivariant in each variable. Hence *the classes of the torsors
  add*: under the contracted product of torsors under the commutative group
  $`\operatorname{Pic}^0_{X/S}`, the class of $`\operatorname{Pic}^{d+e}_{X/S}` is the product of
  the classes of $`\operatorname{Pic}^d_{X/S}` and $`\operatorname{Pic}^e_{X/S}`
  ({forward (full := TauCeti.AlgebraicGeometry.mk_toTorsor_picardComponent_mul_mk_toTorsor_picardComponent)}`mk_toTorsor_picardComponent_mul_mk_toTorsor_picardComponent`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.HasPicardComponent`: $`\operatorname{Pic}^d_{X/S}` is
  representable;
* {forward}`TauCeti.AlgebraicGeometry.picardComponent`: its representing object;
* {forward}`TauCeti.AlgebraicGeometry.picardComponentι`: the monomorphism into the Picard scheme,
  with {forward}`TauCeti.AlgebraicGeometry.picardComponentLift` lifting the points of degree $`d`
  and {forward}`TauCeti.AlgebraicGeometry.exists_comp_picardComponentι_eq_iff`: a point of the
  Picard scheme factors through this monomorphism exactly when its class has degree $`d`;
* the {name (full := CategoryTheory.CommGrpObj)}`CommGrpObj` instance on the degree-zero component:
  the group law of $`\operatorname{Pic}^0_{X/S}`;
* {forward}`TauCeti.AlgebraicGeometry.picardComponentZeroHomMulEquiv`: the sections of
  $`\operatorname{Pic}^0_{X/S}` over $`T` form the group of sections over $`T` of the degree-zero
  Picard sheaf;
* the {name (full := CategoryTheory.ModObj)}`ModObj` instance of the degree-zero component on the
  degree-$`d` component: the action on $`\operatorname{Pic}^d_{X/S}`;
* {forward}`TauCeti.AlgebraicGeometry.isTorsor_picardComponent`: $`\operatorname{Pic}^d_{X/S}` is a
  $`\operatorname{Pic}^0_{X/S}`-torsor;
* {forward}`TauCeti.AlgebraicGeometry.isProper_picardComponent`,
  {forward}`TauCeti.AlgebraicGeometry.smooth_picardComponent`: properness and smoothness inherited
  from $`\operatorname{Pic}^0_{X/S}`;
* the instance {forward}`TauCeti.AlgebraicGeometry.isIso_leftSMul_picardComponent`: the action is
  simply transitive, so the difference morphism of pseudo-torsors
  $`\operatorname{diff} : \operatorname{Pic}^d_{X/S} \times_S \operatorname{Pic}^d_{X/S} \longrightarrow \operatorname{Pic}^0_{X/S}`
  applies; it sends $`(L, M)` to $`M \otimes L^{-1}`
  ({forward}`TauCeti.AlgebraicGeometry.picardComponentRepresentableBy_homEquiv_diff_val`), and in
  degree zero to $`M \cdot L^{-1}`
  ({forward}`TauCeti.AlgebraicGeometry.lift_diff_picardComponent_zero`);
* {forward}`TauCeti.AlgebraicGeometry.picardComponentAdd`: the addition
  $`\operatorname{Pic}^d \times_S \operatorname{Pic}^e \longrightarrow \operatorname{Pic}^{d'}` for
  $`d + e = d'`, which represents the sum of classes
  ({forward (full := TauCeti.AlgebraicGeometry.picardComponentRepresentableBy_homEquiv_add_val)}`picardComponentRepresentableBy_homEquiv_add_val`);
* {forward}`TauCeti.AlgebraicGeometry.mk_toTorsor_picardComponent_mul_mk_toTorsor_picardComponent`:
  the class of $`\operatorname{Pic}^{d+e}_{X/S}` is the product of the classes of
  $`\operatorname{Pic}^d_{X/S}` and $`\operatorname{Pic}^e_{X/S}`;
* the {name (full := CategoryTheory.IsMonHom)}`IsMonHom` instance on
  {forward (full := TauCeti.AlgebraicGeometry.picardComponentι)}`picardComponentι` in degree zero
  and {forward}`TauCeti.AlgebraicGeometry.smul_comp_picardComponentι`:
  $`\operatorname{Pic}^0_{X/S}` is a subgroup scheme of the Picard scheme, acting on
  $`\operatorname{Pic}^d_{X/S}` by the restricted group law.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.2 and 9.4.
* B. Poonen, M. Stoll, _The Cassels–Tate pairing on polarized abelian varieties_, Ann. of Math.
  150 (1999), Section 2.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe w u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- A morphism $`f : X \longrightarrow S` *has a degree-{lean}`d` Picard component* when the
degree-{lean}`d` component $`\operatorname{Pic}^d_{X/S}` of its relative Picard fppf sheaf is
representable on schemes over {lean}`S`. -/
abbrev HasPicardComponent (d : ℤ) : Prop :=
  (relativePicardDegreeFppfSubfunctor f d).toFunctor.IsRepresentable

/-- The *degree-{lean}`d` component of the Picard scheme* of $`f : X \longrightarrow S`: the
representing object of the degree-{lean}`d` component $`\operatorname{Pic}^d_{X/S}` of the relative
Picard fppf sheaf, as a scheme over {lean}`S`. -/
def picardComponent (d : ℤ) [HasPicardComponent f d] : Over S :=
  (relativePicardDegreeFppfSubfunctor f d).toFunctor.reprX

/-- The representation of $`\operatorname{Pic}^d_{X/S}` by {lean}`picardComponent f d`: morphisms
$`T \longrightarrow \operatorname{picardComponent}(f, d)` of schemes over {lean}`S` are the sections
of $`\operatorname{Pic}^d_{X/S}` over $`T`. -/
def picardComponentRepresentableBy (d : ℤ) [HasPicardComponent f d] :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy (picardComponent f d) :=
  Functor.representableBy _

section PicardScheme

variable (d : ℤ) [HasPicardScheme f] [HasPicardComponent f d]

/-- The inclusion of the degree-{lean}`d` component {lean}`picardComponent f d` into the Picard
scheme, representing the inclusion of $`\operatorname{Pic}^d_{X/S}` into the relative Picard fppf
sheaf. -/
def picardComponentι : picardComponent f d ⟶ picardScheme f :=
  (picardSchemeRepresentableBy f).homEquiv.symm
    ((picardComponentRepresentableBy f d).homEquiv (𝟙 _)).val

/-- A point of {lean}`picardComponent f d`, composed with the inclusion into the Picard scheme, is
the section of the relative Picard fppf sheaf it represents. -/
theorem picardSchemeRepresentableBy_homEquiv_comp_picardComponentι {T : Over S}
    (φ : T ⟶ picardComponent f d) :
    (picardSchemeRepresentableBy f).homEquiv (φ ≫ picardComponentι f d) =
      ((picardComponentRepresentableBy f d).homEquiv φ).val := by
  rw [picardComponentι, (picardSchemeRepresentableBy f).homEquiv_comp, Equiv.apply_symm_apply,
    ← Category.comp_id φ, (picardComponentRepresentableBy f d).homEquiv_comp, Category.comp_id]
  -- The restriction of a section of the subfunctor `Picᵈ_{X/S}` is computed in the sheaf.
  rfl

/-- The degree-{lean}`d` component is a subobject of the Picard scheme. -/
instance : Mono (picardComponentι f d) where
  right_cancellation g h hgh := by
    refine (picardComponentRepresentableBy f d).homEquiv.injective (Subtype.ext ?_)
    rw [← picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
      ← picardSchemeRepresentableBy_homEquiv_comp_picardComponentι, hgh]

/-- A point of the Picard scheme whose class has degree {lean}`d` lifts to the degree-{lean}`d`
component {lean}`picardComponent f d`. -/
def picardComponentLift {T : Over S} (ψ : T ⟶ picardScheme f)
    (h : (picardSchemeRepresentableBy f).homEquiv ψ ∈
      (relativePicardDegreeFppfSubfunctor f d).obj (op T)) :
    T ⟶ picardComponent f d :=
  (picardComponentRepresentableBy f d).homEquiv.symm ⟨_, h⟩

/-- The lift of a point of the Picard scheme to {lean}`picardComponent f d` factors it through
{lean}`picardComponentι f d`. -/
@[reassoc (attr := simp)]
theorem picardComponentLift_comp_picardComponentι {T : Over S} (ψ : T ⟶ picardScheme f)
    (h : (picardSchemeRepresentableBy f).homEquiv ψ ∈
      (relativePicardDegreeFppfSubfunctor f d).obj (op T)) :
    picardComponentLift f d ψ h ≫ picardComponentι f d = ψ := by
  refine (picardSchemeRepresentableBy f).homEquiv.injective ?_
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι, picardComponentLift,
    Equiv.apply_symm_apply]

/-- A point of the Picard scheme factors through the degree-{lean}`d` component exactly when its
class has degree {lean}`d`. -/
theorem exists_comp_picardComponentι_eq_iff {T : Over S} (ψ : T ⟶ picardScheme f) :
    (∃ φ : T ⟶ picardComponent f d, φ ≫ picardComponentι f d = ψ) ↔
      (picardSchemeRepresentableBy f).homEquiv ψ ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op T) := by
  refine ⟨?_, fun h ↦ ⟨_, picardComponentLift_comp_picardComponentι f d ψ h⟩⟩
  rintro ⟨φ, rfl⟩
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  exact ((picardComponentRepresentableBy f d).homEquiv φ).property

end PicardScheme

/-! ### Addition of components -/

section Add

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  (d e d' : ℤ) (h : d + e = d') [HasPicardComponent f d] [HasPicardComponent f e]
  [HasPicardComponent f d']

/-- The *addition*
$`\operatorname{Pic}^d_{X/S} \times_S \operatorname{Pic}^e_{X/S} \longrightarrow \operatorname{Pic}^{d'}_{X/S}`
for $`d + e = d'`, by tensor product of line-bundle classes: the morphism representing the sum of
the two projections, which has degree $`d + e = d'`. -/
def picardComponentAdd : picardComponent f d ⊗ picardComponent f e ⟶ picardComponent f d' :=
  (picardComponentRepresentableBy f d').homEquiv.symm
    ⟨((picardComponentRepresentableBy f d).homEquiv (fst _ _)).val +
        ((picardComponentRepresentableBy f e).homEquiv (snd _ _)).val,
      h ▸ add_mem_relativePicardDegreeFppfSubfunctor_obj f
        ((picardComponentRepresentableBy f d).homEquiv (fst _ _)).property
        ((picardComponentRepresentableBy f e).homEquiv (snd _ _)).property⟩

/-- Composing with the addition morphism adds the represented classes of the two components. -/
private lemma picardComponentRepresentableBy_homEquiv_comp_add_val {T : Over S}
    (g : T ⟶ picardComponent f d ⊗ picardComponent f e) :
    ((picardComponentRepresentableBy f d').homEquiv (g ≫ picardComponentAdd f d e d' h)).val =
      ((picardComponentRepresentableBy f d).homEquiv (g ≫ fst _ _)).val +
        ((picardComponentRepresentableBy f e).homEquiv (g ≫ snd _ _)).val := by
  rw [(picardComponentRepresentableBy f d').homEquiv_comp, picardComponentAdd,
    Equiv.apply_symm_apply, (picardComponentRepresentableBy f d).homEquiv_comp,
    (picardComponentRepresentableBy f e).homEquiv_comp]
  exact ((relativePicardFppfSheaf f).obj.map g.op).hom.map_add _ _

/-- The sum under {name}`picardComponentAdd` of a section {lean}`x` of $`\operatorname{Pic}^d_{X/S}`
and a section {lean}`y` of $`\operatorname{Pic}^e_{X/S}` represents the sum of their classes, that
is, the tensor product of line-bundle classes. -/
theorem picardComponentRepresentableBy_homEquiv_add_val {T : Over S}
    (x : T ⟶ picardComponent f d) (y : T ⟶ picardComponent f e) :
    ((picardComponentRepresentableBy f d').homEquiv
        (lift x y ≫ picardComponentAdd f d e d' h)).val =
      ((picardComponentRepresentableBy f d).homEquiv x).val +
        ((picardComponentRepresentableBy f e).homEquiv y).val := by
  rw [picardComponentRepresentableBy_homEquiv_comp_add_val, lift_fst, lift_snd]

end Add

section Torsor

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

/-! ### The group law of $`\operatorname{Pic}^0` -/

/-- The degree-zero Picard fppf sheaf is represented by the degree-zero component. -/
def picardComponentZeroRepresentableBy :
    ((relativePicardDegreeZeroFppfSheaf f).obj ⋙
      forget AddCommGrpCat).RepresentableBy (picardComponent f 0) :=
  (picardComponentRepresentableBy f 0).ofIso (relativePicardDegreeZeroFppfSheafIso f).symm

/-- In the degree-zero representation a point represents the component class transported
through the degree-zero sheaf identification. -/
theorem picardComponentZeroRepresentableBy_homEquiv {T : Over S}
    (φ : T ⟶ picardComponent f 0) :
    (picardComponentZeroRepresentableBy f).homEquiv φ =
      (relativePicardDegreeZeroFppfSheafIso f).inv.app (op T)
        ((picardComponentRepresentableBy f 0).homEquiv φ) := (rfl)

/-- The degree-zero inclusion sends the additive class of a point to its underlying Picard
class. -/
theorem relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv
    {T : Over S} (a : T ⟶ picardComponent f 0) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        ((picardComponentZeroRepresentableBy f).homEquiv a) =
      ((picardComponentRepresentableBy f 0).homEquiv a).val := by
  rw [picardComponentZeroRepresentableBy_homEquiv]
  exact relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafIso_inv_app f _

/-- The representation of the degree-zero Picard sheaf, written multiplicatively, by
{lean}`picardComponent f 0`, through the identification {name}`relativePicardDegreeZeroFppfSheafIso`
of its sections with those of $`\operatorname{Pic}^0_{X/S}`. -/
def picardComponentZeroMulRepresentableBy :
    (((relativePicardDegreeZeroFppfSheaf f).obj ⋙ AddCommGrpCat.toCommGrp) ⋙
      forget CommGrpCat).RepresentableBy (picardComponent f 0) :=
  (picardComponentZeroRepresentableBy f).toMultiplicative

/-- The *group law of $`\operatorname{Pic}^0_{X/S}`*: tensor product of line-bundle classes of
degree zero, transported by Yoneda from the degree-zero Picard sheaf written multiplicatively. -/
instance : CommGrpObj (picardComponent f 0) :=
  CommGrpObj.ofRepresentableBy (picardComponent f 0) _ (picardComponentZeroMulRepresentableBy f)

/-- The group structure on the canonical component comes from the degree-zero sheaf
representation. -/
theorem picardComponentZeroCommGrpObj_eq :
    (inferInstance : CommGrpObj (picardComponent f 0)) =
      CommGrpObj.ofRepresentableBy (picardComponent f 0) _
        (picardComponentZeroRepresentableBy f).toMultiplicative :=
  (rfl)

/-- The representation {lean}`picardComponentZeroMulRepresentableBy f` is
{lean}`picardComponentRepresentableBy f 0`, followed by {name}`relativePicardDegreeZeroFppfSheafIso`
and {name}`Multiplicative.ofAdd`. -/
lemma picardComponentZeroMulRepresentableBy_homEquiv' {T : Over S}
    (φ : T ⟶ picardComponent f 0) :
    (picardComponentZeroMulRepresentableBy f).homEquiv' φ =
      Multiplicative.ofAdd ((relativePicardDegreeZeroFppfSheafIso f).inv.app (op T)
        ((picardComponentRepresentableBy f 0).homEquiv φ)) :=
  ((picardComponentZeroRepresentableBy f).toMultiplicative_homEquiv' φ).trans
    (congrArg Multiplicative.ofAdd (picardComponentZeroRepresentableBy_homEquiv f φ))

/-- The representing bijection of {lean}`picardComponentZeroMulRepresentableBy f` as an isomorphism
of groups: sections of $`\operatorname{Pic}^0_{X/S}` multiply as the sections of the degree-zero
Picard sheaf that they represent. -/
def picardComponentZeroHomMulEquiv (T : Over S) :
    (T ⟶ picardComponent f 0) ≃*
      AddCommGrpCat.toCommGrp.obj ((relativePicardDegreeZeroFppfSheaf f).obj.obj (op T)) :=
  Functor.RepresentableBy.homMulEquiv
    (F := ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ AddCommGrpCat.toCommGrp) ⋙
      forget₂ CommGrpCat GrpCat) (picardComponentZeroMulRepresentableBy f) T

/-- {name}`picardComponentZeroHomMulEquiv` is the representing bijection of
{lean}`picardComponentZeroMulRepresentableBy f`. -/
@[simp]
lemma picardComponentZeroHomMulEquiv_apply {T : Over S} (φ : T ⟶ picardComponent f 0) :
    picardComponentZeroHomMulEquiv f T φ =
      (picardComponentZeroMulRepresentableBy f).homEquiv' φ :=
  Functor.RepresentableBy.homMulEquiv_apply _ φ

/-- The pointwise group equivalence and the degree-zero representation give the same class. -/
theorem picardComponentZeroHomMulEquiv_toAdd {T : Over S} (φ : T ⟶ picardComponent f 0) :
    (picardComponentZeroHomMulEquiv f T φ).toAdd =
      (picardComponentZeroRepresentableBy f).homEquiv φ := by
  simp only [picardComponentZeroHomMulEquiv_apply,
    picardComponentZeroMulRepresentableBy_homEquiv',
    picardComponentZeroRepresentableBy_homEquiv]
  rfl

-- The lemmas below about `(picardComponentRepresentableBy f d).homEquiv` are not `@[simp]`: `simp`
-- rewrites the type of the sections of `Picᵈ_{X/S}` by `Subfunctor.toFunctor_obj` and
-- `Functor.comp_obj`, after which their left-hand sides no longer match.
/-- The class represented by a section of $`\operatorname{Pic}^0_{X/S}` is the image, under the
inclusion {name}`relativePicardDegreeZeroFppfSheafι`, of the section of the degree-zero Picard sheaf
that it represents through {lean}`picardComponentZeroMulRepresentableBy f`. -/
theorem picardComponentRepresentableBy_homEquiv_val {T : Over S}
    (φ : T ⟶ picardComponent f 0) :
    ((picardComponentRepresentableBy f 0).homEquiv φ).val =
      (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        ((picardComponentZeroMulRepresentableBy f).homEquiv' φ).toAdd := by
  rw [picardComponentZeroMulRepresentableBy_homEquiv',
    ← picardComponentZeroRepresentableBy_homEquiv]
  exact
    (relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv
      f φ).symm

/-- The unit section of $`\operatorname{Pic}^0_{X/S}` represents the trivial class. -/
theorem picardComponentRepresentableBy_homEquiv_one_val (T : Over S) :
    ((picardComponentRepresentableBy f 0).homEquiv (1 : T ⟶ picardComponent f 0)).val = 0 := by
  rw [picardComponentRepresentableBy_homEquiv_val, ← picardComponentZeroHomMulEquiv_apply, map_one]
  exact map_zero _

/-- The product of two sections of $`\operatorname{Pic}^0_{X/S}` represents the sum of their
classes, that is, the tensor product of line-bundle classes. -/
theorem picardComponentRepresentableBy_homEquiv_mul_val {T : Over S}
    (φ ψ : T ⟶ picardComponent f 0) :
    ((picardComponentRepresentableBy f 0).homEquiv (φ * ψ)).val =
      ((picardComponentRepresentableBy f 0).homEquiv φ).val +
        ((picardComponentRepresentableBy f 0).homEquiv ψ).val := by
  simp only [picardComponentRepresentableBy_homEquiv_val, ← picardComponentZeroHomMulEquiv_apply,
    map_mul]
  exact map_add _ _ _

/-- The inverse of a section of $`\operatorname{Pic}^0_{X/S}` represents the negative of its class.
-/
theorem picardComponentRepresentableBy_homEquiv_inv_val {T : Over S}
    (φ : T ⟶ picardComponent f 0) :
    ((picardComponentRepresentableBy f 0).homEquiv φ⁻¹).val =
      -((picardComponentRepresentableBy f 0).homEquiv φ).val :=
  eq_neg_of_add_eq_zero_left (by
    rw [← picardComponentRepresentableBy_homEquiv_mul_val, inv_mul_cancel,
      picardComponentRepresentableBy_homEquiv_one_val])

/-! ### The action of $`\operatorname{Pic}^0` on $`\operatorname{Pic}^d` -/

variable (d : ℤ) [HasPicardComponent f d]

/-- The *action of $`\operatorname{Pic}^0_{X/S}` on $`\operatorname{Pic}^d_{X/S}`* by tensor product
of line-bundle classes: the addition
$`\operatorname{Pic}^0_{X/S} \times_S \operatorname{Pic}^d_{X/S} \longrightarrow \operatorname{Pic}^d_{X/S}`,
since $`0 + d = d`.
-/
def picardComponentSMul : picardComponent f 0 ⊗ picardComponent f d ⟶ picardComponent f d :=
  picardComponentAdd f 0 d d (zero_add d)

/-- $`\operatorname{Pic}^0_{X/S}` acts on $`\operatorname{Pic}^d_{X/S}` through
{name}`picardComponentSMul`. -/
instance : ModObj (picardComponent f 0) (picardComponent f d) where
  smul := picardComponentSMul f d
  one_smul := by
    refine (picardComponentRepresentableBy f d).homEquiv.injective (Subtype.ext ?_)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, leftUnitor_hom,
      picardComponentSMul, picardComponentRepresentableBy_homEquiv_comp_add_val, whiskerRight_fst,
      whiskerRight_snd]
    rw [toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def,
      picardComponentRepresentableBy_homEquiv_one_val, zero_add]
  mul_smul := by
    refine (picardComponentRepresentableBy f d).homEquiv.injective (Subtype.ext ?_)
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionObj, ← Category.assoc,
      picardComponentSMul, picardComponentRepresentableBy_homEquiv_comp_add_val]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd]
    rw [← Category.assoc, picardComponentRepresentableBy_homEquiv_comp_add_val]
    simp only [Category.assoc, associator_hom_fst, associator_hom_snd_fst,
      associator_hom_snd_snd]
    rw [show fst (picardComponent f 0 ⊗ picardComponent f 0) (picardComponent f d) ≫ μ =
        (fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _) by
          rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id],
      picardComponentRepresentableBy_homEquiv_mul_val, add_assoc]

/-- The action of a section {lean}`m` of $`\operatorname{Pic}^0_{X/S}` on a section {lean}`x` of
$`\operatorname{Pic}^d_{X/S}` represents the sum of their classes, that is, the tensor product of
line-bundle classes. -/
theorem picardComponentRepresentableBy_homEquiv_smul_val {T : Over S}
    (m : T ⟶ picardComponent f 0) (x : T ⟶ picardComponent f d) :
    ((picardComponentRepresentableBy f d).homEquiv (m • x)).val =
      ((picardComponentRepresentableBy f 0).homEquiv m).val +
        ((picardComponentRepresentableBy f d).homEquiv x).val := by
  rw [Hom.smul_def]
  exact picardComponentRepresentableBy_homEquiv_add_val f 0 d d (zero_add d) m x

/-- *$`\operatorname{Pic}^0_{X/S}` acts simply transitively on $`\operatorname{Pic}^d_{X/S}`*: the
morphism $`(m, x) \mapsto (m \cdot x, x)` from $`\operatorname{Pic}^0 \times_S \operatorname{Pic}^d`
to $`\operatorname{Pic}^d \times_S \operatorname{Pic}^d` is an isomorphism, since two classes of
degree {lean}`d` differ by a unique class of degree zero. -/
instance isIso_leftSMul_picardComponent :
    IsIso (ModObj.leftSMul (picardComponent f 0) (picardComponent f d)) := by
  rw [ModObj.isIso_leftSMul_iff]
  intro T x y
  let e₀ := picardComponentRepresentableBy f 0
  let e := picardComponentRepresentableBy f d
  have hm : (e.homEquiv y).val - (e.homEquiv x).val ∈
      (relativePicardDegreeFppfSubfunctor f 0).obj (op T) := by
    have := sub_mem_relativePicardDegreeFppfSubfunctor_obj f (e.homEquiv y).property
      (e.homEquiv x).property
    rwa [sub_self] at this
  refine ⟨e₀.homEquiv.symm ⟨_, hm⟩, ?_, fun m hm' ↦ ?_⟩
  · refine e.homEquiv.injective (Subtype.ext ?_)
    rw [picardComponentRepresentableBy_homEquiv_smul_val, Equiv.apply_symm_apply, sub_add_cancel]
  · refine e₀.homEquiv.injective (Subtype.ext ?_)
    rw [Equiv.apply_symm_apply]
    exact eq_sub_of_add_eq (by rw [← picardComponentRepresentableBy_homEquiv_smul_val, hm'])

/-- *$`\operatorname{Pic}^d_{X/S}` is a $`\operatorname{Pic}^0_{X/S}`-torsor* for the fppf topology,
for a smooth proper geometrically connected family of curves {lean}`f` (Poonen–Stoll, Section 2).
The action is simply transitive ({name}`isIso_leftSMul_picardComponent`), and
$`\operatorname{Pic}^d_{X/S}` has a section over the fppf covering {lean}`f` itself: {lean}`d` times
the class of the graph of the diagonal. -/
theorem isTorsor_picardComponent :
    (Scheme.fppfTopology.over S).IsTorsor (Grp.mk (picardComponent f 0)) (picardComponent f d) where
  isIso_leftSMul := isIso_leftSMul_picardComponent f d
  coversTop := by
    have := SmoothOfRelativeDimension.smooth 1 f
    rw [Scheme.fppfTopology.coversTop_over_iff]
    obtain ⟨σ, hσ⟩ := relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty f d
    let p := (picardComponentRepresentableBy f d).homEquiv.symm ⟨σ, hσ⟩
    -- The fppf covering `f` factors through the structure morphism of `picardComponent f d`.
    refine Scheme.fppfTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck f.singleton_mem_fppfPrecoverage)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact ⟨_, p.left, (picardComponent f d).hom, Presieve.singleton.mk, Over.w p⟩

/-- The structure morphism of $`\operatorname{Pic}^d_{X/S}` is surjective, as for every torsor. -/
instance : Surjective (picardComponent f d).hom :=
  GroupScheme.surjective_of_isTorsor (isTorsor_picardComponent f d)

/-! ### Properties inherited from $`\operatorname{Pic}^0` -/

/-- *$`\operatorname{Pic}^d_{X/S}` is proper when $`\operatorname{Pic}^0_{X/S}` is*, as every torsor
under a proper group scheme is. No section of {lean}`f` and no section of
$`\operatorname{Pic}^d_{X/S}` is needed. -/
theorem isProper_picardComponent [IsProper (picardComponent f 0).hom] :
    IsProper (picardComponent f d).hom :=
  GroupScheme.isProper_of_isTorsor (isTorsor_picardComponent f d)

/-- *$`\operatorname{Pic}^d_{X/S}` is smooth when $`\operatorname{Pic}^0_{X/S}` is*, as every torsor
under a smooth group scheme is. No section of {lean}`f` and no section of
$`\operatorname{Pic}^d_{X/S}` is needed. -/
theorem smooth_picardComponent [Smooth (picardComponent f 0).hom] :
    Smooth (picardComponent f d).hom :=
  GroupScheme.smooth_of_isTorsor (isTorsor_picardComponent f d)

/-! ### The difference morphism -/

/-- The difference {name}`ModObj.diff` of two sections {lean}`x`, {lean}`y` of
$`\operatorname{Pic}^d_{X/S}`, a section of $`\operatorname{Pic}^0_{X/S}`, represents the difference
of their classes: $`\delta(x, y)` is the class of $`M \otimes L^{-1}` when {lean}`x`, {lean}`y` are
the classes of $`L`, $`M`. -/
theorem picardComponentRepresentableBy_homEquiv_diff_val {T : Over S}
    (x y : T ⟶ picardComponent f d) :
    ((picardComponentRepresentableBy f 0).homEquiv
        (lift x y ≫ ModObj.diff (picardComponent f 0) (picardComponent f d))).val =
      ((picardComponentRepresentableBy f d).homEquiv y).val -
        ((picardComponentRepresentableBy f d).homEquiv x).val :=
  eq_sub_of_add_eq (by
    rw [← picardComponentRepresentableBy_homEquiv_smul_val, ModObj.lift_diff_smul])

/-- $`\operatorname{Pic}^0_{X/S}` acts on itself by its group law. -/
theorem picardComponentSMul_zero : picardComponentSMul f 0 = μ[picardComponent f 0] := by
  refine (picardComponentRepresentableBy f 0).homEquiv.injective (Subtype.ext ?_)
  -- Both sides represent the sum of the classes of the two projections.
  have hsmul := picardComponentRepresentableBy_homEquiv_comp_add_val f 0 0 0 (zero_add 0) (𝟙 _)
  have hmul := picardComponentRepresentableBy_homEquiv_mul_val f
    (fst (picardComponent f 0) (picardComponent f 0)) (snd _ _)
  simp only [Category.id_comp] at hsmul
  rw [Hom.mul_def, lift_fst_snd, Category.id_comp] at hmul
  exact hsmul.trans hmul.symm

/-- In degree zero the difference is computed by the group law: $`\delta(L, M) = M \cdot L^{-1}`, so
$`\operatorname{Pic}^0_{X/S}` is the trivial torsor under itself, with the unit section as origin.
-/
theorem lift_diff_picardComponent_zero {T : Over S} (x y : T ⟶ picardComponent f 0) :
    lift x y ≫ ModObj.diff (picardComponent f 0) (picardComponent f 0) = y * x⁻¹ :=
  ModObj.lift_diff_eq_mul_inv (picardComponentSMul_zero f) x y

/-! ### Compatibility with the Picard scheme -/

section PicardScheme

variable [HasPicardScheme f]

/-- The inclusion of $`\operatorname{Pic}^0_{X/S}` into the Picard scheme is a homomorphism of group
objects: $`\operatorname{Pic}^0_{X/S}` is a subgroup scheme of the Picard scheme. -/
instance : IsMonHom (picardComponentι f 0) := by
  refine isMonHom_of_picardScheme_homEquiv f _ ?_
  rw [MonObj.mul_eq_mul (picardComponent f 0),
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardComponentRepresentableBy_homEquiv_mul_val]

/-- In the Picard scheme, the action of $`\operatorname{Pic}^0_{X/S}` on
$`\operatorname{Pic}^d_{X/S}` is the restriction of the group law. -/
theorem smul_comp_picardComponentι {T : Over S} (m : T ⟶ picardComponent f 0)
    (x : T ⟶ picardComponent f d) :
    (m • x) ≫ picardComponentι f d = (m ≫ picardComponentι f 0) * (x ≫ picardComponentι f d) := by
  refine (picardSchemeRepresentableBy f).homEquiv.injective ?_
  rw [picardSchemeRepresentableBy_homEquiv_mul,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    picardComponentRepresentableBy_homEquiv_smul_val]

end PicardScheme

end Torsor

/-! ### The classes of the torsors -/

section Add

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  (d e : ℤ) [HasPicardComponent f d] [HasPicardComponent f e] [HasPicardComponent f (d + e)]
  [HasPicardComponent f 0] [HasWeakSheafify (Scheme.fppfTopology.over S) (Type (max u w))]
  [(Scheme.fppfTopology.over S).WEqualsLocallyBijective (Type (max u w))]

/-- *The classes of the Picard torsors add*: under the contracted product of
$`\operatorname{Pic}^0_{X/S}`-torsors, the product of the classes of $`\operatorname{Pic}^d_{X/S}`
and $`\operatorname{Pic}^e_{X/S}` is the class of $`\operatorname{Pic}^{d+e}_{X/S}`, since tensor
product of line-bundle classes
$`\operatorname{Pic}^d \times_S \operatorname{Pic}^e \longrightarrow \operatorname{Pic}^{d+e}` is
$`\operatorname{Pic}^0`-equivariant in each variable. -/
theorem mk_toTorsor_picardComponent_mul_mk_toTorsor_picardComponent :
    Sheaf.NonabelianH1.mk (GrothendieckTopology.IsTorsor.toTorsor.{w}
        (isTorsor_picardComponent f d)) *
      Sheaf.NonabelianH1.mk (GrothendieckTopology.IsTorsor.toTorsor.{w}
        (isTorsor_picardComponent f e)) =
      Sheaf.NonabelianH1.mk (GrothendieckTopology.IsTorsor.toTorsor.{w}
        (isTorsor_picardComponent f (d + e))) := by
  refine GrothendieckTopology.IsTorsor.mk_toTorsor_mul_mk_toTorsor _ _ _
    (picardComponentAdd f d e (d + e) rfl) (fun T g x y ↦ ?_) (fun T g x y ↦ ?_) <;>
  · refine (picardComponentRepresentableBy f (d + e)).homEquiv.injective (Subtype.ext ?_)
    rw [picardComponentRepresentableBy_homEquiv_add_val,
      picardComponentRepresentableBy_homEquiv_smul_val,
      picardComponentRepresentableBy_homEquiv_smul_val,
      picardComponentRepresentableBy_homEquiv_add_val]
    abel

end Add

end

end TauCeti.AlgebraicGeometry
