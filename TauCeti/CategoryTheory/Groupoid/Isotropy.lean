/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Category.QuiverTotal
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropy groups of a groupoid on total arrows

The isotropy group {forward}`TauCeti.Isotropy` of a groupoid $`C` at an object $`x` consists of the
total arrows with source and target $`x`. Its product $`g \cdot h` is $`h \gg g`, first $`h` and
then $`g`, so that it is isomorphic to Mathlib's automorphism group {name}`CategoryTheory.Aut` of
$`x` ({forward}`TauCeti.Isotropy.mulEquivAut`). It is equivalent to the endpoint subtype of the
arrows $`g` of {name}`Quiver.Total` of $`C` with {name}`Quiver.Total.left` and
{name}`Quiver.Total.right` equal to $`x` ({forward}`TauCeti.Isotropy.equivSubtype`), and each
isotropy arrow lies in the source fibre over $`x` ({forward}`TauCeti.Isotropy.toSourceFiber`).

In a groupoid, an arrow $`f : x \longrightarrow y` conjugates the isotropy group at $`x` onto the
isotropy group at $`y`, $`g \mapsto f g f^{-1}` ({forward}`TauCeti.Isotropy.conj`), functorially in
$`f`. Conjugation along an isotropy arrow is an inner automorphism
({forward}`TauCeti.Isotropy.conj_eq_mulAutConj`), so conjugations along two arrows
$`x \longrightarrow y` differ by an inner automorphism of the isotropy group at $`y`
({forward}`TauCeti.Isotropy.conj_eq_trans_mulAutConj`).

## Main definitions

* {forward}`TauCeti.Isotropy` of $`C` at $`x`: the isotropy group of $`C` at $`x`, a monoid in any
  category and a group in a groupoid.
* {forward}`TauCeti.Isotropy.mulEquivAut`: its isomorphism with {name}`CategoryTheory.Aut` of $`x`.
* {forward}`TauCeti.Isotropy.equivSubtype`: its equivalence with the endpoint subtype of total
  arrows.
* {forward}`TauCeti.Isotropy.conj`: conjugation along an arrow of a groupoid.
-/

public section

open CategoryTheory

namespace TauCeti

/-- The *isotropy group* of a category {lean}`C` at an object {lean}`x`: the total arrows of
{lean}`C` whose source and target are both {lean}`x`. Its product $`g \cdot h` is $`h \gg g`, first
$`h` and then $`g`, as in {lean}`CategoryTheory.Aut x`; Mathlib's
{name (scope := "Mathlib.CategoryTheory.Groupoid.VertexGroup")}`CategoryTheory.Groupoid.vertexGroup`
on $`x \longrightarrow x` uses the opposite product.

It is a structure rather than the endpoint subtype
{lean}`{g : Quiver.Total C // g.left = x ∧ g.right = x}` so that its group and topology are
instances on a type of its own instead of on a {name}`Subtype` of the total arrows, and so that this
dedicated type carries the manifold structure, the non-instance atlas
{name (scope := "TauCeti.Geometry.Manifold.Groupoid.Isotropy.Basic")}`TauCeti.IsLieGroupoid.isotropyChartedSpace`.
{forward}`TauCeti.Isotropy.equivSubtype` converts between this structure and the subtype. -/
@[ext]
structure Isotropy (C : Type*) [Category C] (x : C) where
  /-- The underlying total arrow. -/
  arrow : Quiver.Total C
  /-- The source of the arrow is {lean}`x`. -/
  left_eq : arrow.left = x
  /-- The target of the arrow is {lean}`x`. -/
  right_eq : arrow.right = x

namespace Isotropy

variable {C : Type*} [Category C] {x : C}

/-- Every isotropy arrow at {lean}`x` is an endomorphism $`x \longrightarrow x`, so a statement
about isotropy arrows may be checked on endomorphisms of {lean}`x`. -/
@[elab_as_elim]
theorem induction_on {motive : Isotropy C x → Prop} (g : Isotropy C x)
    (hom : ∀ f : x ⟶ x, motive ⟨⟨x, x, f⟩, rfl, rfl⟩) : motive g := by
  obtain ⟨⟨y, z, f⟩, hy, hz⟩ := g
  dsimp only at hy hz
  subst hy hz
  exact hom f

/-- The isotropy group at {lean}`x` is equivalent to the subtype of total arrows with source and
target {lean}`x`. -/
def equivSubtype (x : C) : Isotropy C x ≃ {g : Quiver.Total C // g.left = x ∧ g.right = x} where
  toFun g := ⟨g.arrow, g.left_eq, g.right_eq⟩
  invFun g := ⟨g.val, g.property.1, g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivSubtype_apply (g : Isotropy C x) :
    (equivSubtype x g : Quiver.Total C) = g.arrow :=
  (rfl)

@[simp]
theorem arrow_equivSubtype_symm_apply (g : {g : Quiver.Total C // g.left = x ∧ g.right = x}) :
    ((equivSubtype x).symm g).arrow = g.val :=
  (rfl)

/-- An isotropy arrow at {lean}`x`, as an arrow of the source fibre over {lean}`x`. -/
def toSourceFiber (g : Isotropy C x) : {a : Quiver.Total C // a.left = x} :=
  ⟨g.arrow, g.left_eq⟩

@[simp]
theorem coe_toSourceFiber (g : Isotropy C x) : (g.toSourceFiber : Quiver.Total C) = g.arrow :=
  (rfl)

/-- Including an isotropy arrow into the source fibre and then into the total arrows is the
underlying arrow map. -/
theorem val_comp_toSourceFiber :
    Subtype.val ∘ (toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) =
      Isotropy.arrow :=
  (rfl)

/-- The isotropy arrows at {lean}`x` are the arrows of the source fibre over {lean}`x` whose target
is {lean}`x`. -/
theorem range_toSourceFiber :
    Set.range (toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) =
      {a | a.val.right = x} :=
  Set.ext fun a ↦ ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.right_eq, fun h ↦ ⟨⟨a.val, a.property, h⟩, rfl⟩⟩

instance : One (Isotropy C x) :=
  ⟨⟨⟨x, x, 𝟙 x⟩, rfl, rfl⟩⟩

instance : Mul (Isotropy C x) :=
  ⟨fun g h ↦ ⟨h.arrow.comp g.arrow (h.right_eq.trans g.left_eq.symm),
    (Quiver.Total.comp_left _ _ _).trans h.left_eq,
    (Quiver.Total.comp_right _ _ _).trans g.right_eq⟩⟩

@[simp]
theorem arrow_one : (1 : Isotropy C x).arrow = ⟨x, x, 𝟙 x⟩ :=
  (rfl)

/-- The product $`g \cdot h` in the isotropy group is the composite $`h \gg g`. -/
@[simp]
theorem arrow_mul (g h : Isotropy C x) :
    (g * h).arrow = h.arrow.comp g.arrow (h.right_eq.trans g.left_eq.symm) :=
  (rfl)

/-- The isotropy arrows at {lean}`x` form a monoid in any category, as the endomorphisms of
{lean}`x` do. -/
instance : Monoid (Isotropy C x) where
  mul_assoc g h k := Isotropy.ext (Quiver.Total.comp_assoc _ _ _ _ _ _ _).symm
  one_mul g := g.induction_on fun _ ↦ Isotropy.ext (by simp)
  mul_one g := g.induction_on fun _ ↦ Isotropy.ext (by simp)

variable [IsGroupoid C]

noncomputable instance : Inv (Isotropy C x) :=
  ⟨fun g ↦ ⟨⟨g.arrow.right, g.arrow.left, inv g.arrow.hom⟩, g.right_eq, g.left_eq⟩⟩

@[simp]
theorem arrow_inv (g : Isotropy C x) :
    g⁻¹.arrow = ⟨g.arrow.right, g.arrow.left, inv g.arrow.hom⟩ :=
  (rfl)

noncomputable instance : Group (Isotropy C x) where
  inv_mul_cancel g := g.induction_on fun _ ↦ Isotropy.ext (by simp)

/-- The isotropy group at {lean}`x` is the automorphism group {lean}`Aut x`: an arrow $`g` with
source and target {lean}`x` is read as the automorphism $`g : x \longrightarrow x`. -/
noncomputable def mulEquivAut (x : C) : Isotropy C x ≃* Aut x where
  toFun g := .of (asIso (Quiver.homOfEq g.arrow.hom g.left_eq g.right_eq))
  invFun e := ⟨⟨x, x, e.asIso.hom⟩, rfl, rfl⟩
  left_inv g := Isotropy.ext (Quiver.Total.mk_homOfEq _ _ _)
  right_inv e := by
    ext : 2
    simp
  map_mul' g h := by
    -- Compare both automorphisms as total arrows `x ⟶ x`.
    have key : (⟨x, x, Quiver.homOfEq (g * h).arrow.hom (g * h).left_eq (g * h).right_eq⟩ :
          Quiver.Total C) =
        ⟨x, x, Quiver.homOfEq h.arrow.hom h.left_eq h.right_eq ≫
          Quiver.homOfEq g.arrow.hom g.left_eq g.right_eq⟩ := by
      rw [Quiver.Total.mk_homOfEq, Quiver.Total.mk_homOfEq_comp_homOfEq, arrow_mul]
    refine Aut.ext (Iso.ext ?_)
    rw [Aut.mul_asIso, Iso.trans_hom]
    exact eq_of_heq (Quiver.Total.mk.inj key).2.2

@[simp]
theorem mulEquivAut_apply_asIso_hom (g : Isotropy C x) :
    (mulEquivAut x g).asIso.hom = Quiver.homOfEq g.arrow.hom g.left_eq g.right_eq :=
  (rfl)

@[simp]
theorem arrow_mulEquivAut_symm_apply (e : Aut x) :
    ((mulEquivAut x).symm e).arrow = ⟨x, x, e.asIso.hom⟩ :=
  (rfl)

/-! ### Conjugation along an arrow -/

variable {y z : C}

/-- *Conjugation along an arrow.* An arrow $`f : x \longrightarrow y` of a groupoid carries the
isotropy arrow $`h : x \longrightarrow x` to
$`\operatorname{inv}(f) \gg h \gg f : y \longrightarrow y`, which is $`f h f^{-1}` in the isotropy
product. This is a group isomorphism {lean}`Isotropy C x ≃* Isotropy C y`: Mathlib's transport of
automorphisms along an isomorphism, {name}`CategoryTheory.Aut.autMulEquivOfIso`, read through
{name}`TauCeti.Isotropy.mulEquivAut`. -/
noncomputable def conj (f : x ⟶ y) : Isotropy C x ≃* Isotropy C y :=
  ((mulEquivAut x).trans (Aut.autMulEquivOfIso (asIso f))).trans (mulEquivAut y).symm

/-- Conjugation along $`f : x \longrightarrow y` sends the isotropy arrow $`h : x \longrightarrow x`
to {lean}`inv f ≫ h ≫ f`. -/
@[simp]
theorem conj_mk (f : x ⟶ y) (h : x ⟶ x) :
    conj f ⟨⟨x, x, h⟩, rfl, rfl⟩ = ⟨⟨y, y, inv f ≫ h ≫ f⟩, rfl, rfl⟩ :=
  Isotropy.ext (by simp [conj])

/-- The arrow of the conjugate $`f g f^{-1}` is the composite of the total arrows $`f^{-1}`,
{lean}`g` and {lean}`f`, in that order. -/
@[simp]
theorem arrow_conj_apply (f : x ⟶ y) (g : Isotropy C x) :
    (conj f g).arrow =
      ((⟨y, x, inv f⟩ : Quiver.Total C).comp g.arrow g.left_eq.symm).comp ⟨x, y, f⟩
        ((Quiver.Total.comp_right _ _ _).trans g.right_eq) :=
  g.induction_on fun h ↦ by simp

/-- Conjugation along an identity arrow is the identity. -/
@[simp]
theorem conj_id (x : C) : conj (𝟙 x) = MulEquiv.refl (Isotropy C x) :=
  MulEquiv.ext fun g ↦ g.induction_on fun h ↦ by simp

/-- Conjugation along a composite is the composite of the conjugations. -/
theorem conj_comp (f : x ⟶ y) (g : y ⟶ z) : conj (f ≫ g) = (conj f).trans (conj g) :=
  MulEquiv.ext fun k ↦ k.induction_on fun h ↦ by simp

/-- Conjugation along {lean}`f` is inverse to conjugation along {lean}`inv f`. -/
@[simp]
theorem conj_symm (f : x ⟶ y) : (conj f).symm = conj (inv f) :=
  MulEquiv.ext fun k ↦ (MulEquiv.symm_apply_eq _).2 <| by
    rw [← MulEquiv.trans_apply, ← conj_comp, IsIso.inv_hom_id, conj_id, MulEquiv.refl_apply]

/-- Conjugation along an isotropy arrow $`g : x \longrightarrow x` is the inner automorphism of the
isotropy group given by {lean}`g`. -/
theorem conj_eq_mulAutConj (g : x ⟶ x) :
    conj g = MulAut.conj (⟨⟨x, x, g⟩, rfl, rfl⟩ : Isotropy C x) :=
  MulEquiv.ext fun k ↦ k.induction_on fun h ↦ Isotropy.ext (by simp [MulAut.conj_apply])

/-- *Conjugations along parallel arrows differ by an inner automorphism.* Conjugation along
$`f' : x \longrightarrow y` is conjugation along $`f : x \longrightarrow y` followed by the inner
automorphism of the isotropy group at {lean}`y` given by the isotropy arrow {lean}`inv f ≫ f'`. -/
theorem conj_eq_trans_mulAutConj (f f' : x ⟶ y) :
    conj f' = (conj f).trans
      (MulAut.conj (⟨⟨y, y, inv f ≫ f'⟩, rfl, rfl⟩ : Isotropy C y)) := by
  rw [← conj_eq_mulAutConj, ← conj_comp, IsIso.hom_inv_id_assoc]

end Isotropy

end TauCeti
