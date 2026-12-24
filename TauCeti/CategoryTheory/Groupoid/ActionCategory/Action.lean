/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Action groupoids act on equivariant maps

Let a monoid $`M` act on types $`X` and $`Y`, and let $`f : X \to Y` be an equivariant map. The
action category $`M \ltimes Y` ({name}`CategoryTheory.ActionCategory` of $`M` and $`Y`), whose
arrows $`y \longrightarrow m \cdot y` are labelled by $`m \in M`, acts on the map $`x \mapsto f x`
from $`X` to its objects ({forward}`TauCeti.GroupoidAction.instActionCategory`): the arrow labelled
$`m` with source $`f(x)` sends $`x` to $`m \cdot x`. Equivariance $`f (m \cdot x) = m \cdot f x`
says exactly that $`m \cdot x` lies over the target of the arrow.

This is how a group action appears as a groupoid action along a moment map: for a Hamiltonian action
of a Lie group $`G` with equivariant moment map $`\mu : P \to \mathfrak{g}^*`, the action groupoid
$`G \ltimes \mathfrak{g}^*` of the coadjoint action is the cotangent groupoid
$`T^*G \rightrightarrows \mathfrak{g}^*`, and it acts on $`P` along $`\mu` by this construction.

The isotropy group at the object of $`y` consists of the arrows $`y \longrightarrow y`, whose labels
are the elements of the stabilizer of $`y`: sending an arrow to its label is a group isomorphism
onto the stabilizer ({forward}`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`). The
isotropy group acts on the fibre $`f^{-1}(y)` through these labels
({forward}`TauCeti.GroupoidAction.coe_smul_actionCategory`), so it acts freely there when $`G` does
({forward}`TauCeti.GroupoidAction.isCancelSMul_isotropy`). Two points of the fibre lie in one
isotropy orbit exactly when some element of $`G` carries one to the other
({forward}`TauCeti.GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq`). So when $`G` acts
transitively on $`Y`, for instance on a homogeneous space $`Y = G / H`, the orbit space of the
isotropy action at any $`y` is the orbit space $`X / G`
({forward}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`), compatibly with the
bijections between isotropy quotients induced by the arrows of $`G \ltimes Y`.

Its action domain, the pairs of an arrow and a point over its source, is $`M \times X`
({forward}`TauCeti.GroupoidAction.actionDomainEquiv`), and read there the action map is
$`(m, x) \mapsto m \cdot x` ({forward}`TauCeti.GroupoidAction.act_actionDomainEquiv`).

## Main definitions

* {forward}`TauCeti.GroupoidAction.instActionCategory`: the action of $`M \ltimes Y` on an
  equivariant map $`f : X \to Y`.
* {forward}`TauCeti.GroupoidAction.actionDomainEquiv`: the identification of its action domain with
  $`M \times X`.
* {forward}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`: for a transitive action
  on $`Y`, the isotropy quotient at $`y` is the orbit space $`X / G`.
* {forward}`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`: the isotropy group of a group
  action groupoid at $`x` is the stabilizer of $`x`.

## Main results

* {forward}`CategoryTheory.ActionCategory.range_isotropy_label`: the labels of the isotropy arrows
  at $`x` are the elements of the stabilizer of $`x`.
* {forward}`TauCeti.GroupoidAction.isCancelSMul_isotropy`: the isotropy group at $`y` acts freely on
  the fibre $`f^{-1}(y)` when the points of the fibre have trivial stabilizers.
* {forward}`TauCeti.GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq`: two points of the
  fibre have the same isotropy orbit exactly when they lie in one $`G`-orbit.
* {forward}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient_isotropyQuotientEquiv`:
  these identifications are compatible with the arrow-induced bijections of isotropy quotients.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40.
-/

public section

open CategoryTheory

namespace TauCeti.GroupoidAction

variable {M : Type*} [Monoid M] {X Y : Type*} [MulAction M X] [MulAction M Y]

/-- *The action groupoid acts on equivariant maps.* For an equivariant map {lean}`f : X →[M] Y`, the
action category $`M \ltimes Y` acts on the map $`x \mapsto f x` from {lean}`X` to its objects: the
arrow labelled $`m` with source $`f(x)` sends $`x` to $`m \cdot x`, which lies over its target
$`m \cdot f x`. -/
instance instActionCategory (f : X →[M] Y) :
    GroupoidAction (ActionCategory M Y) (fun x ↦ ActionCategory.objEquiv M Y (f x)) where
  act a x _ := a.hom.hom • x
  p_act a x h := by
    -- The target of `a` is the translate of its source `f x` by its label.
    obtain ⟨a₁, a₂, g⟩ := a
    obtain rfl : a₁ = ActionCategory.objEquiv M Y (f x) := h
    rw [map_smul]
    exact (congrArg (ActionCategory.objEquiv M Y) g.map_val).trans (ActionCategory.back_coe a₂)
  act_unit x := one_smul M x
  act_comp a b x _ hab := by
    rw [ActionCategory.comp_hom_hom, mul_smul]

variable (f : X →[M] Y)

/-- The arrow labelled $`m` acts by $`m \cdot \cdot`. -/
@[simp]
theorem act_actionCategory (a : Quiver.Total (ActionCategory M Y)) (x : X)
    (h : a.left = ActionCategory.objEquiv M Y (f x)) :
    act (p := fun x ↦ ActionCategory.objEquiv M Y (f x)) a x h = a.hom.hom • x :=
  (rfl)

/-- *The isotropy action is the stabilizer action.* The isotropy group of $`M \ltimes Y` at the
object of {lean}`y` acts on the fibre of {lean}`f` over {lean}`y` through the labels of its arrows,
which fix {lean}`y`. -/
theorem coe_smul_actionCategory {y : Y}
    (g : Isotropy (ActionCategory M Y) (ActionCategory.objEquiv M Y y))
    (z : {z : X // ActionCategory.objEquiv M Y (f z) = ActionCategory.objEquiv M Y y}) :
    ((g • z : {z : X // ActionCategory.objEquiv M Y (f z) = ActionCategory.objEquiv M Y y}) : X) =
      g.arrow.hom.hom • (z : X) :=
  (rfl)

/-- An arrow $`y \longrightarrow y'` of $`M \ltimes Y` moves the points of the fibre $`f^{-1}(y)` by
its label. -/
theorem coe_fiberMap_actionCategory {y y' : Y}
    (φ : ActionCategory.objEquiv M Y y ⟶ ActionCategory.objEquiv M Y y')
    (x : {z : X // ActionCategory.objEquiv M Y (f z) = ActionCategory.objEquiv M Y y}) :
    (fiberMap (p := fun z ↦ ActionCategory.objEquiv M Y (f z)) φ x : X) = φ.hom • (x : X) :=
  (coe_fiberMap φ x).trans (act_actionCategory f _ _ _)

/-- *The action domain is $`M \times X`.* For the action of $`M \ltimes Y` on an equivariant map
{lean}`f`, a pair of an arrow and a point over its source is determined by the label of the arrow
and the point: the pair $`(m, x)` corresponds to the arrow labelled $`m` with source $`f(x)`,
together with $`x`. -/
def actionDomainEquiv :
    M × X ≃ {q : Quiver.Total (ActionCategory M Y) × X //
      q.1.left = ActionCategory.objEquiv M Y (f q.2)} where
  toFun q := ⟨((ActionCategory.totalEquiv M Y).symm (q.1, f q.2), q.2),
    ActionCategory.totalEquiv_symm_apply_left _⟩
  invFun q := (q.val.1.hom.hom, q.val.2)
  left_inv q := Prod.ext (ActionCategory.totalEquiv_symm_apply_hom_hom _) rfl
  right_inv q := by
    -- The arrow `q.1` has label `q.1.hom.hom` and source `f q.2`.
    have hq : q.val.1.left.back = f q.val.2 :=
      (congrArg ActionCategory.back q.property).trans (ActionCategory.coe_back _)
    refine Subtype.ext (Prod.ext ((ActionCategory.totalEquiv M Y).symm_apply_eq.2 ?_) rfl)
    rw [ActionCategory.totalEquiv_apply, hq]

@[simp]
theorem coe_actionDomainEquiv_apply (q : M × X) :
    (actionDomainEquiv f q : Quiver.Total (ActionCategory M Y) × X) =
      ((ActionCategory.totalEquiv M Y).symm (q.1, f q.2), q.2) := by
  simp [actionDomainEquiv]

@[simp]
theorem actionDomainEquiv_symm_apply
    (q : {q : Quiver.Total (ActionCategory M Y) × X //
      q.1.left = ActionCategory.objEquiv M Y (f q.2)}) :
    (actionDomainEquiv f).symm q = (q.val.1.hom.hom, q.val.2) := by
  simp [actionDomainEquiv]

/-- Read on $`M \times X`, the action map is $`(m, x) \mapsto m \cdot x`. -/
theorem act_actionDomainEquiv (q : M × X) :
    act (p := fun x ↦ ActionCategory.objEquiv M Y (f x)) (actionDomainEquiv f q).val.1
      (actionDomainEquiv f q).val.2 (actionDomainEquiv f q).property = q.1 • q.2 := by
  simp [actionDomainEquiv]

end TauCeti.GroupoidAction

namespace CategoryTheory.ActionCategory

open MulAction

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

variable (G) in
/-- *The isotropy group of an action groupoid is the stabilizer.* The isotropy group of
$`G \ltimes X` at the object of {lean}`x`, the arrows $`x \longrightarrow x` multiplied by
$`g \cdot h = h \gg g`, is the stabilizer of {lean}`x`: an arrow is sent to its label
({forward}`CategoryTheory.ActionCategory.coe_isotropyMulEquivStabilizer_apply`). It is the composite
of the identifications of both groups with the automorphism group of the object of {lean}`x`,
{name}`TauCeti.Isotropy.mulEquivAut` and
{name}`CategoryTheory.ActionCategory.stabilizerMulEquivAut`. Every element of the stabilizer is
kept, also one acting trivially on all of {lean}`X`. -/
noncomputable def isotropyMulEquivStabilizer (x : X) :
    TauCeti.Isotropy (ActionCategory G X) (objEquiv G X x) ≃* stabilizer G x :=
  (TauCeti.Isotropy.mulEquivAut _).trans (stabilizerMulEquivAut G x).symm

/-- The element of the stabilizer corresponding to an isotropy arrow is its label. -/
@[simp]
theorem coe_isotropyMulEquivStabilizer_apply (x : X)
    (g : TauCeti.Isotropy (ActionCategory G X) (objEquiv G X x)) :
    (isotropyMulEquivStabilizer G x g : G) = g.arrow.hom.hom := by
  induction g using TauCeti.Isotropy.induction_on with
  | hom f =>
    rw [isotropyMulEquivStabilizer, MulEquiv.trans_apply, coe_stabilizerMulEquivAut_symm_apply,
      TauCeti.Isotropy.mulEquivAut_apply_asIso_hom, Quiver.homOfEq_rfl]

/-- The isotropy arrow corresponding to an element {lean}`g` of the stabilizer of {lean}`x` is
labelled by {lean}`g`. -/
@[simp]
theorem hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply (x : X) (g : stabilizer G x) :
    ((isotropyMulEquivStabilizer G x).symm g).arrow.hom.hom = g := by
  rw [← coe_isotropyMulEquivStabilizer_apply, MulEquiv.apply_symm_apply]

/-- The isotropy arrow corresponding to an element of the stabilizer of {lean}`x` has source
{lean}`x`. -/
@[simp]
theorem left_arrow_isotropyMulEquivStabilizer_symm_apply (x : X) (g : stabilizer G x) :
    ((isotropyMulEquivStabilizer G x).symm g).arrow.left = objEquiv G X x :=
  ((isotropyMulEquivStabilizer G x).symm g).left_eq

variable (G) in
/-- *The labels of the isotropy arrows are the stabilizer.* The labels of the arrows of
$`G \ltimes X` from {lean}`x` to itself are exactly the elements of {lean}`G` fixing {lean}`x`. -/
theorem range_isotropy_label (x : X) :
    Set.range (fun g : TauCeti.Isotropy (ActionCategory G X) (objEquiv G X x) ↦ g.arrow.hom.hom) =
      stabilizer G x := by
  ext g
  refine ⟨?_, fun hg ↦ ⟨(isotropyMulEquivStabilizer G x).symm ⟨g, hg⟩,
    hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply x ⟨g, hg⟩⟩⟩
  rintro ⟨k, rfl⟩
  simpa only [SetLike.mem_coe, coe_isotropyMulEquivStabilizer_apply] using
    (isotropyMulEquivStabilizer G x k).property

end CategoryTheory.ActionCategory

namespace TauCeti.GroupoidAction

open CategoryTheory MulAction

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y] (f : X →[G] Y)

/-- An element of {lean}`G` carrying a point of the fibre $`f^{-1}(y)` of an equivariant map into
that fibre is the label of an arrow of the isotropy group of $`G \ltimes Y` at {lean}`y`: by
equivariance it fixes {lean}`y`. -/
theorem exists_isotropy_label_eq {y : Y} {g : G} {x x' : X} (hx : f x = y) (hx' : f x' = y)
    (hgx : g • x = x') :
    ∃ k : Isotropy (ActionCategory G Y) (ActionCategory.objEquiv G Y y), k.arrow.hom.hom = g := by
  have hg : g ∈ stabilizer G y := by
    rw [mem_stabilizer_iff, ← hx, ← map_smul, hgx, hx', hx]
  exact ⟨(ActionCategory.isotropyMulEquivStabilizer G y).symm ⟨g, hg⟩,
    ActionCategory.hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply _ _⟩

/-- *The isotropy group acts freely on a fibre* of an equivariant map {lean}`f` when every point of
the fibre $`f^{-1}(y)` has trivial stabilizer in {lean}`G`. -/
theorem isCancelSMul_isotropy (y : Y) (hfree : ∀ x, f x = y → stabilizer G x = ⊥) :
    IsCancelSMul (Isotropy (ActionCategory G Y) (ActionCategory.objEquiv G Y y))
      {z : X // ActionCategory.objEquiv G Y (f z) = ActionCategory.objEquiv G Y y} := by
  refine isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦ (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have hgz : g.arrow.hom.hom • (z : X) = z :=
    (coe_smul_actionCategory f g z).symm.trans (congrArg Subtype.val (mem_stabilizer_iff.1 hg))
  -- The label of `g` fixes the point `z` of the fibre, so it is trivial.
  refine (ActionCategory.isotropyMulEquivStabilizer G y).injective (Subtype.ext ?_)
  rw [map_one, ActionCategory.coe_isotropyMulEquivStabilizer_apply]
  exact (Subgroup.eq_bot_iff_forall _).1
    (hfree z ((ActionCategory.objEquiv G Y).injective z.property)) _ (mem_stabilizer_iff.2 hgz)

/-- *Isotropy orbits are {lean}`G`-orbits.* Two points of the fibre $`f^{-1}(y)` of an equivariant
map have the same class in the orbit space of the isotropy group of $`G \ltimes Y` at {lean}`y`
exactly when some element of {lean}`G` carries the first to the second: by equivariance such an
element fixes {lean}`y`, so it labels an arrow $`y \longrightarrow y`. -/
theorem isotropyQuotient_mk_eq_mk_iff_exists_smul_eq {y : Y}
    (x x' : {z : X // ActionCategory.objEquiv G Y (f z) = ActionCategory.objEquiv G Y y}) :
    (Quotient.mk'' x : IsotropyQuotient (ActionCategory G Y)
        (fun z ↦ ActionCategory.objEquiv G Y (f z)) (ActionCategory.objEquiv G Y y)) =
      Quotient.mk'' x' ↔ ∃ g : G, g • (x : X) = x' := by
  rw [isotropyQuotient_mk_eq_mk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.hom, (coe_fiberMap_actionCategory f φ x).symm.trans (congrArg Subtype.val hφ)⟩
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := exists_isotropy_label_eq f
      ((ActionCategory.objEquiv G Y).injective x.property)
      ((ActionCategory.objEquiv G Y).injective x'.property) hg
    induction k using Isotropy.induction_on with
    | hom φ => exact ⟨φ, Subtype.ext ((coe_fiberMap_actionCategory f φ x).trans (hk ▸ hg))⟩

/-- The {lean}`G`-orbit of a point is invariant under the action of $`G \ltimes Y`. -/
private theorem mk_act_actionCategory (a : Quiver.Total (ActionCategory G Y)) (x : X)
    (h : a.left = ActionCategory.objEquiv G Y (f x)) :
    (Quotient.mk'' (act (p := fun z ↦ ActionCategory.objEquiv G Y (f z)) a x h) :
      orbitRel.Quotient G X) = Quotient.mk'' x := by
  rw [act_actionCategory]
  exact Quotient.sound' (orbitRel_apply.2 (mem_orbit _ _))

variable [IsPretransitive G Y]

/-- *The isotropy quotient of a transitive action groupoid is the orbit space.* When {lean}`G` acts
transitively on {lean}`Y`, the orbit space $`f^{-1}(y) / \Gamma_y` of the isotropy group of
$`G \ltimes Y` at {lean}`y` acting on the fibre of an equivariant map {lean}`f : X →[G] Y` is the
orbit space $`X / G`, by $`[x] \mapsto [x]`: every {lean}`G`-orbit meets the fibre, and two points
of the fibre lie in one {lean}`G`-orbit exactly when they lie in one isotropy orbit
({name}`TauCeti.GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq`). With $`Y = G / G_y`,
this identifies $`X / G` with $`f^{-1}(y) / G_y`. -/
noncomputable def isotropyQuotientEquivOrbitRelQuotient (y : Y) :
    IsotropyQuotient (ActionCategory G Y) (fun z ↦ ActionCategory.objEquiv G Y (f z))
        (ActionCategory.objEquiv G Y y) ≃ orbitRel.Quotient G X :=
  Equiv.ofBijective
    (isotropyQuotientLift (fun x ↦ (Quotient.mk'' (x : X) : orbitRel.Quotient G X))
      fun φ x ↦ (congrArg _ (coe_fiberMap φ x)).trans (mk_act_actionCategory f _ _ _))
    ⟨by
      intro q q' hqq'
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨x', rfl⟩ := Quotient.mk''_surjective q'
      rw [isotropyQuotientLift_mk, isotropyQuotientLift_mk] at hqq'
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact' hqq'))
      exact ((isotropyQuotient_mk_eq_mk_iff_exists_smul_eq f x' x).2 ⟨g, hg⟩).symm,
    by
      rintro ⟨x⟩
      obtain ⟨g, hg⟩ := exists_smul_eq G (f x) y
      refine ⟨Quotient.mk'' ⟨g • x, congrArg (ActionCategory.objEquiv G Y)
        (by rw [map_smul, hg])⟩, ?_⟩
      rw [isotropyQuotientLift_mk]
      exact Quotient.sound' (orbitRel_apply.2 (mem_orbit _ _))⟩

/-- {name}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient` sends the isotropy orbit of
a point of the fibre to its {lean}`G`-orbit. -/
@[simp]
theorem isotropyQuotientEquivOrbitRelQuotient_mk (y : Y)
    (x : {z : X // ActionCategory.objEquiv G Y (f z) = ActionCategory.objEquiv G Y y}) :
    isotropyQuotientEquivOrbitRelQuotient f y (Quotient.mk'' x) = Quotient.mk'' (x : X) :=
  isotropyQuotientLift_mk _ _ x

/-- The inverse of {name}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient` sends the
{lean}`G`-orbit of a point {lean}`x` of the fibre $`f^{-1}(y)` to its isotropy orbit. -/
theorem isotropyQuotientEquivOrbitRelQuotient_symm_mk {y : Y} (x : X) (hx : f x = y) :
    (isotropyQuotientEquivOrbitRelQuotient f y).symm (Quotient.mk'' x) =
      Quotient.mk'' ⟨x, congrArg (ActionCategory.objEquiv G Y) hx⟩ := by
  rw [Equiv.symm_apply_eq, isotropyQuotientEquivOrbitRelQuotient_mk]

/-- The identifications of the isotropy quotients at {lean}`y` and at {lean}`y'` with $`X / G` are
compatible with the bijection $`[x] \mapsto [\varphi \cdot x]` induced by an arrow
$`\varphi : y \longrightarrow y'` ({name}`TauCeti.GroupoidAction.isotropyQuotientEquiv`). -/
theorem isotropyQuotientEquivOrbitRelQuotient_isotropyQuotientEquiv {y y' : Y}
    (φ : ActionCategory.objEquiv G Y y ⟶ ActionCategory.objEquiv G Y y')
    (q : IsotropyQuotient (ActionCategory G Y) (fun z ↦ ActionCategory.objEquiv G Y (f z))
      (ActionCategory.objEquiv G Y y)) :
    isotropyQuotientEquivOrbitRelQuotient f y' (isotropyQuotientEquiv φ q) =
      isotropyQuotientEquivOrbitRelQuotient f y q :=
  isotropyQuotientLift_isotropyQuotientEquiv _ (mk_act_actionCategory f) φ q

end TauCeti.GroupoidAction
