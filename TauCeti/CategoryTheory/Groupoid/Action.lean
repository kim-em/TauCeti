/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.CategoryTheory.Groupoid.Isotropy
import scripts.DocRoles

set_option doc.verso true

/-!
# Groupoid actions on maps and their isotropy quotients

Let $`C` be a category, read through its total arrows {name}`Quiver.Total` of $`C`, and let
$`p : X \to C` be a map, the _anchor_ (or moment map) of the action. A *left action* of $`C` on $`p`
({forward}`TauCeti.GroupoidAction` of $`C` and $`p`) lets an arrow $`a` act on the points $`x` of
the fibre of $`p` over its source, $`s(a) = p(x)`, so it is a map on the fibre product
$`\operatorname{Total}(C) \times_{s, p} X`, with

* $`p(a \cdot x) = t(a)`: the point $`a \cdot x` lies over the target of $`a`;
* $`𝟙 \cdot x = x` for the identity at $`p(x)`;
* $`(a \gg b) \cdot x = b \cdot (a \cdot x)`: first $`a`, then $`b`.

For a group $`G` with an action on $`X`, read as a category with one object, this is the action of
$`G` ({forward}`TauCeti.GroupoidAction.instSingleObj`), and every category acts on the target map of
its total arrows by composition ({forward}`TauCeti.GroupoidAction.instTotalRight`). A groupoid also
acts on the source map, an arrow $`k` sending $`a` to $`k^{-1} \gg a`
({forward}`TauCeti.GroupoidAction.instTotalLeft`).

An arrow $`f : m \longrightarrow n` carries the fibre of $`p` over $`m` to the fibre over $`n`
({forward}`TauCeti.GroupoidAction.fiberMap`), functorially, so an action is a functor
$`C \to \mathrm{Type}` sending $`m` to the fibre $`p^{-1}(m)`
({forward}`TauCeti.GroupoidAction.toFunctor`). For an isomorphism $`f`, for instance any arrow of a
groupoid, {forward}`TauCeti.GroupoidAction.fiberMap` of $`f` is a bijection, with inverse the map of
$`\operatorname{inv}(f)` ({forward}`TauCeti.GroupoidAction.fiberEquiv`).

The arrows $`\xi \longrightarrow \xi` form the isotropy group $`\operatorname{Isotropy}(C, \xi)`,
with product $`g \cdot h = h \gg g`, and the action restricts to a {name}`MulAction` of
$`\operatorname{Isotropy}(C, \xi)` on the fibre $`Z_{\xi} = p^{-1}(\xi)`
({forward}`TauCeti.GroupoidAction.instMulActionIsotropy`). Two points of $`Z_{\xi}` are in the same
orbit exactly when an arrow $`\xi \longrightarrow \xi` carries the first to the second
({forward}`TauCeti.GroupoidAction.orbitRel_iff`), and the orbit space $`Z_{\xi} / \Gamma_{\xi}` is
Mathlib's {name}`MulAction.orbitRel.Quotient` ({forward}`TauCeti.GroupoidAction.IsotropyQuotient`).
In a groupoid an arrow $`f : \xi \longrightarrow \eta` induces the bijection
$`[x] \mapsto [f \cdot x]` of orbit spaces
({forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv`): a second arrow
$`f' : \xi \longrightarrow \eta` differs from $`f` by the arrow $`\operatorname{inv}(f) \gg f'` of
the isotropy group at $`\eta`, so the bijection does not depend on the arrow
({forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv_eq`), although conjugation
$`\Gamma_{\xi} \to \Gamma_{\eta}` along $`f` ({name}`TauCeti.Isotropy.conj`) does: transport along
$`f` carries $`g \cdot x` to $`(f g f^{-1}) \cdot (f \cdot x)`
({forward}`TauCeti.GroupoidAction.fiberMap_smul`). These bijections respect identities, composites
and inverses, and maps over $`C` commuting with two actions
({forward}`TauCeti.GroupoidAction.IsEquivariant`) induce maps of orbit spaces commuting with them
({forward}`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap_isotropyQuotientEquiv`). A
function on the fibre over $`\xi` invariant under the arrows $`\xi \longrightarrow \xi` descends to
the orbit space ({forward}`TauCeti.GroupoidAction.isotropyQuotientLift`), and a function on $`X`
invariant under the whole action descends compatibly with the arrow-induced bijections
({forward}`TauCeti.GroupoidAction.isotropyQuotientLift_isotropyQuotientEquiv`).

Conversely, a functor $`F : C \to \mathrm{Type}` acts on its total space
$`\left(\Sigma_m F(m)\right) \to C` ({forward}`TauCeti.GroupoidAction.instSigma`), whose fibre
functor is $`F` again ({forward}`TauCeti.GroupoidAction.toFunctorSigmaIso`), and an action is
recovered from its fibre functor by {name}`Equiv.sigmaFiberEquiv`
({forward}`TauCeti.GroupoidAction.isEquivariant_sigmaFiberEquiv`). Equivariant maps are exactly the
natural transformations of fibre functors
({forward}`TauCeti.GroupoidAction.equivariantEquivNatTrans`).

These are the algebraic orbit spaces of the isotropy actions on the levels of the moment map of a
groupoid action. For a Lie groupoid acting on a manifold with a free and proper isotropy action on
a regular level, they carry the smooth structure on which reduction by a symplectic groupoid takes
place.

## Main definitions

* {forward}`TauCeti.GroupoidAction` of $`C` and $`p`: a left action of the category $`C` on the map
  $`p : X \to C`.
* {forward}`TauCeti.GroupoidAction.graph`: the graph $`(a, x) \mapsto (a, x, a \cdot x)` of an
  action.
* {forward}`TauCeti.GroupoidAction.instId`: the action of a category on its objects along the
  identity.
* {forward}`TauCeti.GroupoidAction.fiberMap`, {forward}`TauCeti.GroupoidAction.fiberEquiv`: the
  transport between fibres along an arrow.
* {forward}`TauCeti.GroupoidAction.toFunctor`: the functor $`C \to \mathrm{Type}` of fibres of an
  action.
* {forward}`TauCeti.GroupoidAction.instMulActionIsotropy`: the action of the isotropy group at
  $`\xi` on the fibre over $`\xi`.
* {forward}`TauCeti.GroupoidAction.IsotropyQuotient` (at $`\xi`, for $`C` and $`p`): its orbit
  space.
* {forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv`: the bijection of orbit spaces induced by
  an arrow of a groupoid.
* {forward}`TauCeti.GroupoidAction.isotropyQuotientLift`: the descent of invariant functions to the
  orbit space.
* {forward}`TauCeti.GroupoidAction.IsEquivariant`: maps over $`C` commuting with two actions, and
  {forward}`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap` the maps they induce on orbit
  spaces.
* {forward}`TauCeti.GroupoidAction.instSigma`: the action of a functor $`C \to \mathrm{Type}` on its
  total space.

## Main results

* {forward}`TauCeti.GroupoidAction.orbitRel_iff`: the orbit relation of the isotropy action.
* {forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv_eq`: the bijection of orbit spaces does not
  depend on the connecting arrow.
* {forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv_id`,
  {forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv_comp`,
  {forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv_symm`: its identity, composition and
  inverse laws.
* {forward}`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap_isotropyQuotientEquiv`:
  equivariant maps commute with these bijections.
* {forward}`TauCeti.GroupoidAction.toFunctorSigmaIso`,
  {forward}`TauCeti.GroupoidAction.isEquivariant_sigmaFiberEquiv`: actions on maps to $`C` and
  functors $`C \to \mathrm{Type}` determine each other.
* {forward}`TauCeti.GroupoidAction.equivariantEquivNatTrans`: equivariant maps are the natural
  transformations of fibre functors.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4 (actions of Lie groupoids
  and the isotropy quotients of their moment map levels).
* K. C. H. Mackenzie, _General Theory of Lie Groupoids and Lie Algebroids_, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

universe u v w w'

open CategoryTheory

namespace TauCeti

/-- A *left action* of a category {lean}`C` on a map $`p : X \to C`. An arrow $`a` acts on the
points $`x` lying over its source, $`s(a) = p(x)`, so the action is a map on the fibre product of
the source map of {lean}`C` and {lean}`p`. The point $`a \cdot x` lies over the target of $`a`, the
identity arrows act trivially, and $`(a \gg b) \cdot x = b \cdot (a \cdot x)`. For a groupoid
{lean}`C` this is a groupoid action with moment map {lean}`p`. -/
class GroupoidAction (C : Type u) [Category.{v} C] {X : Type w} (p : X → C) where
  /-- The action of the arrow {lean}`a` on a point {lean}`x` lying over its source. -/
  act (a : Quiver.Total C) (x : X) (h : a.left = p x) : X
  /-- The point $`a \cdot x` lies over the target of {lean}`a`. -/
  p_act (a : Quiver.Total C) (x : X) (h : a.left = p x) : p (act a x h) = a.right
  /-- The identity arrow at {lean}`p x` fixes {lean}`x`. -/
  act_unit (x : X) : act ⟨p x, p x, 𝟙 (p x)⟩ x rfl = x
  /-- Acting by a composite $`a \gg b` is acting by {lean}`a` and then by {lean}`b`. -/
  act_comp (a b : Quiver.Total C) (x : X) (ha : a.left = p x) (hab : a.right = b.left) :
    act (a.comp b hab) x ((Quiver.Total.comp_left a b hab).trans ha) =
      act b (act a x ha) ((p_act a x ha).trans hab).symm

namespace GroupoidAction

variable {C : Type u} [Category.{v} C] {X : Type w} {p : X → C} [GroupoidAction C p]

/-- The action of an arrow on a point only depends on the arrow and the point. -/
theorem act_congr {a a' : Quiver.Total C} {x x' : X} (ha : a = a') (hx : x = x')
    (h : a.left = p x) (h' : a'.left = p x') :
    act a x h = act a' x' h' := by
  subst ha hx
  rfl

/-- The *graph* $`(a, x) \mapsto (a, x, a \cdot x)` of the action, defined on the fibre product
$`\{(a, x) \mid s(a) = p(x)\}` of the source map and {lean}`p`. -/
def graph (q : {q : Quiver.Total C × X // q.1.left = p q.2}) : Quiver.Total C × X × X :=
  (q.val.1, q.val.2, act q.val.1 q.val.2 q.property)

@[simp]
theorem graph_apply (q : {q : Quiver.Total C × X // q.1.left = p q.2}) :
    graph q = (q.val.1, q.val.2, act q.val.1 q.val.2 q.property) :=
  (rfl)

/-! ### Transport between fibres -/

/-- The transport $`x \mapsto f \cdot x` from the fibre of {lean}`p` over {lean}`m` to the fibre
over {lean}`n` along an arrow $`f : m \longrightarrow n`. -/
def fiberMap {m n : C} (f : m ⟶ n) (x : {x : X // p x = m}) : {x : X // p x = n} :=
  ⟨act ⟨m, n, f⟩ x.val x.property.symm, p_act _ _ _⟩

@[simp]
theorem coe_fiberMap {m n : C} (f : m ⟶ n) (x : {x : X // p x = m}) :
    (fiberMap f x : X) = act ⟨m, n, f⟩ x.val x.property.symm :=
  (rfl)

/-- The identity arrow transports every fibre to itself identically. -/
@[simp]
theorem fiberMap_id (m : C) (x : {x : X // p x = m}) : fiberMap (𝟙 m) x = x := by
  obtain ⟨x, rfl⟩ := x
  exact Subtype.ext (act_unit x)

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem fiberMap_comp {m n k : C} (f : m ⟶ n) (g : n ⟶ k) (x : {x : X // p x = m}) :
    fiberMap (f ≫ g) x = fiberMap g (fiberMap f x) :=
  Subtype.ext <| (act_congr (Quiver.Total.mk_comp_mk f g).symm rfl _ _).trans
    (act_comp ⟨m, n, f⟩ ⟨n, k, g⟩ x.val x.property.symm rfl)

/-- The *fibre functor* of an action: the functor {lean}`C ⥤ Type` sending $`m` to the fibre of
{lean}`p` over $`m` and an arrow to the transport along it. -/
@[expose, simps obj]
def toFunctor (C : Type u) [Category.{v} C] {X : Type w} (p : X → C) [GroupoidAction C p] :
    C ⥤ Type w where
  obj m := {x : X // p x = m}
  map f := TypeCat.ofHom (fiberMap f)
  map_id m := by
    ext x
    exact congrArg Subtype.val (fiberMap_id m x)
  map_comp f g := by
    ext x
    exact congrArg Subtype.val (fiberMap_comp f g x)

@[simp]
theorem toFunctor_map_apply {m n : C} (f : m ⟶ n) (x : {x : X // p x = m}) :
    (toFunctor C p).map f x = fiberMap f x :=
  (rfl)

/-- Transport along an isomorphism {lean}`f` followed by transport along {lean}`inv f` is the
identity. -/
@[simp]
theorem fiberMap_inv_fiberMap {m n : C} (f : m ⟶ n) [IsIso f] (x : {x : X // p x = m}) :
    fiberMap (inv f) (fiberMap f x) = x := by
  rw [← fiberMap_comp, IsIso.hom_inv_id, fiberMap_id]

/-- Transport along {lean}`inv f` followed by transport along an isomorphism {lean}`f` is the
identity. -/
@[simp]
theorem fiberMap_fiberMap_inv {m n : C} (f : m ⟶ n) [IsIso f] (x : {x : X // p x = n}) :
    fiberMap f (fiberMap (inv f) x) = x := by
  rw [← fiberMap_comp, IsIso.inv_hom_id, fiberMap_id]

/-- Transport along an isomorphism $`f : m \longrightarrow n`, for instance any arrow of a groupoid,
is a bijection from the fibre over {lean}`m` to the fibre over {lean}`n`, with inverse the transport
along {lean}`inv f`. -/
def fiberEquiv {m n : C} (f : m ⟶ n) [IsIso f] : {x : X // p x = m} ≃ {x : X // p x = n} where
  toFun := fiberMap f
  invFun := fiberMap (inv f)
  left_inv := fiberMap_inv_fiberMap f
  right_inv := fiberMap_fiberMap_inv f

@[simp]
theorem fiberEquiv_apply {m n : C} (f : m ⟶ n) [IsIso f] (x : {x : X // p x = m}) :
    fiberEquiv f x = fiberMap f x :=
  (rfl)

@[simp]
theorem fiberEquiv_symm_apply {m n : C} (f : m ⟶ n) [IsIso f] (x : {x : X // p x = n}) :
    (fiberEquiv f).symm x = fiberMap (inv f) x :=
  (rfl)

/-- An arrow {lean}`a` whose morphism is an isomorphism, for instance any arrow of a groupoid, acts
injectively on the points over its source. The bijection onto the points over its target is
{name}`TauCeti.GroupoidAction.fiberEquiv`. -/
theorem act_eq_act_iff (a : Quiver.Total C) [IsIso a.hom] {x y : X} (hx : a.left = p x)
    (hy : a.left = p y) :
    act a x hx = act a y hy ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ act_congr rfl h hx hy⟩
  obtain ⟨m, n, f⟩ := a
  exact congrArg Subtype.val
    ((fiberEquiv f).injective (a₁ := ⟨x, hx.symm⟩) (a₂ := ⟨y, hy.symm⟩) (Subtype.ext h))

/-! ### The action of the isotropy groups on the fibres -/

/-- Acting by the product $`g \cdot h` of two isotropy arrows is acting by {lean}`h` and then by
{lean}`g`. -/
theorem act_arrow_mul {ξ : C} (g h : Isotropy C ξ) (x : X) (hx : (g * h).arrow.left = p x)
    (hx' : h.arrow.left = p x) (hx'' : g.arrow.left = p (act h.arrow x hx')) :
    act (g * h).arrow x hx = act g.arrow (act h.arrow x hx') hx'' :=
  (act_congr (Isotropy.arrow_mul g h) rfl _ ((Quiver.Total.comp_left _ _ _).trans hx')).trans
    (act_comp _ _ _ _ _)

/-- The isotropy group {lean}`Isotropy C ξ`, the arrows $`\xi \longrightarrow \xi` with product
$`g \cdot h = h \gg g`, acts on the fibre of {lean}`p` over {lean}`ξ` by restricting the action. The
product law makes this an ordinary left action: $`(g \cdot h) \cdot x = g \cdot (h \cdot x)`. -/
instance instMulActionIsotropy (ξ : C) : MulAction (Isotropy C ξ) {x : X // p x = ξ} where
  smul g x := ⟨act g.arrow x.val (g.left_eq.trans x.property.symm), (p_act _ _ _).trans g.right_eq⟩
  one_smul x := by
    obtain ⟨x, rfl⟩ := x
    exact Subtype.ext (act_unit x)
  mul_smul g h x := Subtype.ext <| act_arrow_mul g h x.val _ _ _

/-- The isotropy group acts on the fibre through the action of its arrows. -/
@[simp]
theorem coe_smul {ξ : C} (g : Isotropy C ξ) (x : {x : X // p x = ξ}) :
    ((g • x : {x : X // p x = ξ}) : X) = act g.arrow x.val (g.left_eq.trans x.property.symm) :=
  (rfl)

/-- The arrow $`\xi \longrightarrow \xi` underlying an element of the isotropy group acts on the
fibre over {lean}`ξ` as that element. -/
theorem fiberMap_eq_smul {ξ : C} (f : ξ ⟶ ξ) (x : {x : X // p x = ξ}) :
    fiberMap f x = (⟨⟨ξ, ξ, f⟩, rfl, rfl⟩ : Isotropy C ξ) • x :=
  (rfl)

/-- *The orbit relation of the isotropy action.* Two points of the fibre over {lean}`ξ` are in the
same orbit of the isotropy group at {lean}`ξ` exactly when an arrow $`\xi \longrightarrow \xi`
carries the first to the second. Mathlib's {name}`MulAction.orbitRel` relates {lean}`x` to {lean}`y`
when {lean}`x` is in the orbit of {lean}`y`, the reverse order, which the inverse arrow restores. -/
theorem orbitRel_iff [IsGroupoid C] {ξ : C} (x y : {x : X // p x = ξ}) :
    MulAction.orbitRel (Isotropy C ξ) {x : X // p x = ξ} x y ↔ ∃ f : ξ ⟶ ξ, fiberMap f x = y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    induction g using Isotropy.induction_on with
    | hom f => exact ⟨f, fiberMap_eq_smul f x⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, (fiberMap_eq_smul f x).symm⟩

section IsGroupoid

variable [IsGroupoid C]

variable (C p) in
/-- The orbit space $`Z_{\xi} / \Gamma_{\xi}` of the action of the isotropy group $`\Gamma_{\xi}` at
{lean}`ξ` on the fibre $`Z_{\xi}` of {lean}`p` over {lean}`ξ`. -/
abbrev IsotropyQuotient (ξ : C) : Type w :=
  MulAction.orbitRel.Quotient (Isotropy C ξ) {x : X // p x = ξ}

/-- Two points of the fibre over {lean}`ξ` have the same class in the orbit space exactly when an
arrow $`\xi \longrightarrow \xi` carries the first to the second. -/
theorem isotropyQuotient_mk_eq_mk_iff {ξ : C} (x y : {x : X // p x = ξ}) :
    (Quotient.mk'' x : IsotropyQuotient C p ξ) = Quotient.mk'' y ↔
      ∃ f : ξ ⟶ ξ, fiberMap f x = y :=
  Quotient.eq''.trans (orbitRel_iff x y)

/-- Transport along $`f : \xi \longrightarrow \eta` intertwines the isotropy actions at {lean}`ξ`
and {lean}`η` through conjugation along {lean}`f`: it carries $`g \cdot x` to
$`(f g f^{-1}) \cdot (f \cdot x)`. -/
theorem fiberMap_smul {ξ η : C} (f : ξ ⟶ η) (g : Isotropy C ξ) (x : {x : X // p x = ξ}) :
    fiberMap f (g • x) = Isotropy.conj f g • fiberMap f x := by
  induction g using Isotropy.induction_on with
  | hom e =>
    rw [Isotropy.conj_mk, ← fiberMap_eq_smul, ← fiberMap_eq_smul, ← fiberMap_comp,
      ← fiberMap_comp]
    simp

/-- Two arrows $`f f' : \xi \longrightarrow \eta` transport every point of the fibre over {lean}`ξ`
into the same orbit of the isotropy group at {lean}`η`: they differ by the isotropy element
{lean}`inv f ≫ f'`. -/
theorem fiberMap_eq_smul_fiberMap {ξ η : C} (f f' : ξ ⟶ η) (x : {x : X // p x = ξ}) :
    fiberMap f' x = (⟨⟨η, η, inv f ≫ f'⟩, rfl, rfl⟩ : Isotropy C η) • fiberMap f x := by
  rw [← fiberMap_eq_smul, ← fiberMap_comp, IsIso.hom_inv_id_assoc]

/-- The map $`[x] \mapsto [f \cdot x]` of orbit spaces induced by an arrow
$`f : \xi \longrightarrow \eta`. -/
def isotropyQuotientMap {ξ η : C} (f : ξ ⟶ η) :
    IsotropyQuotient C p ξ → IsotropyQuotient C p η :=
  Quotient.map' (fiberMap f) fun x y h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨Isotropy.conj f g, by rw [← fiberMap_smul, hg]⟩)

@[simp]
theorem isotropyQuotientMap_mk {ξ η : C} (f : ξ ⟶ η) (x : {x : X // p x = ξ}) :
    isotropyQuotientMap f (Quotient.mk'' x : IsotropyQuotient C p ξ) =
      Quotient.mk'' (fiberMap f x) :=
  (rfl)

/-- The map of orbit spaces induced by an arrow does not depend on the arrow. -/
theorem isotropyQuotientMap_eq {ξ η : C} (f f' : ξ ⟶ η) :
    isotropyQuotientMap (p := p) f = isotropyQuotientMap f' := by
  funext q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientMap_mk, isotropyQuotientMap_mk, fiberMap_eq_smul_fiberMap f f' x]
  exact (Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit _ _))).symm

/-- The identity arrow induces the identity map of orbit spaces. -/
@[simp]
theorem isotropyQuotientMap_id (ξ : C) (q : IsotropyQuotient C p ξ) :
    isotropyQuotientMap (𝟙 ξ) q = q := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientMap_mk, fiberMap_id]

/-- The map of orbit spaces induced by $`f \gg g` is the composite of the maps induced by {lean}`f`
and by {lean}`g`. -/
theorem isotropyQuotientMap_comp {ξ η ζ : C} (f : ξ ⟶ η) (g : η ⟶ ζ)
    (q : IsotropyQuotient C p ξ) :
    isotropyQuotientMap (f ≫ g) q = isotropyQuotientMap g (isotropyQuotientMap f q) := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientMap_mk, isotropyQuotientMap_mk, isotropyQuotientMap_mk, fiberMap_comp]

/-- *The bijection of orbit spaces induced by an arrow.* An arrow $`f : \xi \longrightarrow \eta` of
a groupoid induces the bijection $`[x] \mapsto [f \cdot x]` from the orbit space of the isotropy
action at {lean}`ξ` to that at {lean}`η`, with inverse induced by {lean}`inv f`. It does not depend
on {lean}`f` ({forward}`TauCeti.GroupoidAction.isotropyQuotientEquiv_eq`). -/
def isotropyQuotientEquiv {ξ η : C} (f : ξ ⟶ η) :
    IsotropyQuotient C p ξ ≃ IsotropyQuotient C p η where
  toFun := isotropyQuotientMap f
  invFun := isotropyQuotientMap (inv f)
  left_inv q := by rw [← isotropyQuotientMap_comp, IsIso.hom_inv_id, isotropyQuotientMap_id]
  right_inv q := by rw [← isotropyQuotientMap_comp, IsIso.inv_hom_id, isotropyQuotientMap_id]

@[simp]
theorem isotropyQuotientEquiv_apply {ξ η : C} (f : ξ ⟶ η) (q : IsotropyQuotient C p ξ) :
    isotropyQuotientEquiv f q = isotropyQuotientMap f q :=
  (rfl)

theorem isotropyQuotientEquiv_mk {ξ η : C} (f : ξ ⟶ η) (x : {x : X // p x = ξ}) :
    isotropyQuotientEquiv f (Quotient.mk'' x : IsotropyQuotient C p ξ) =
      Quotient.mk'' (fiberMap f x) :=
  (rfl)

/-- The bijection of orbit spaces induced by an arrow $`\xi \longrightarrow \eta` does not depend on
the arrow. -/
theorem isotropyQuotientEquiv_eq {ξ η : C} (f f' : ξ ⟶ η) :
    isotropyQuotientEquiv (p := p) f = isotropyQuotientEquiv f' :=
  Equiv.coe_fn_injective (isotropyQuotientMap_eq f f')

/-- The identity arrow induces the identity bijection of orbit spaces. -/
@[simp]
theorem isotropyQuotientEquiv_id (ξ : C) :
    isotropyQuotientEquiv (p := p) (𝟙 ξ) = Equiv.refl _ :=
  Equiv.ext (isotropyQuotientMap_id ξ)

/-- The bijection of orbit spaces induced by $`f \gg g` is the composite of the bijections induced
by {lean}`f` and by {lean}`g`. -/
theorem isotropyQuotientEquiv_comp {ξ η ζ : C} (f : ξ ⟶ η) (g : η ⟶ ζ) :
    isotropyQuotientEquiv (p := p) (f ≫ g) =
      (isotropyQuotientEquiv f).trans (isotropyQuotientEquiv g) :=
  Equiv.ext (isotropyQuotientMap_comp f g)

/-- The inverse of the bijection of orbit spaces induced by {lean}`f` is the bijection induced by
{lean}`inv f`. -/
@[simp]
theorem isotropyQuotientEquiv_symm {ξ η : C} (f : ξ ⟶ η) :
    (isotropyQuotientEquiv (p := p) f).symm = isotropyQuotientEquiv (inv f) :=
  Equiv.ext fun _ ↦ rfl

/-- *Invariant functions descend to the orbit space.* A function on the fibre over {lean}`ξ` which
is invariant under the arrows $`\xi \longrightarrow \xi` factors through the orbit space of the
isotropy action. -/
def isotropyQuotientLift {Z : Sort*} {ξ : C} (F : {x : X // p x = ξ} → Z)
    (hF : ∀ (f : ξ ⟶ ξ) x, F (fiberMap f x) = F x) : IsotropyQuotient C p ξ → Z :=
  Quotient.lift (s := MulAction.orbitRel _ _) F fun x y h ↦ by
    obtain ⟨f, rfl⟩ := (orbitRel_iff x y).mp h
    exact (hF f x).symm

@[simp]
theorem isotropyQuotientLift_mk {Z : Sort*} {ξ : C} (F : {x : X // p x = ξ} → Z)
    (hF : ∀ (f : ξ ⟶ ξ) x, F (fiberMap f x) = F x) (x : {x : X // p x = ξ}) :
    isotropyQuotientLift F hF (Quotient.mk'' x : IsotropyQuotient C p ξ) = F x :=
  (rfl)

/-- The descended function is the only function on the orbit space restricting to {lean}`F`. -/
theorem eq_isotropyQuotientLift {Z : Sort*} {ξ : C} (F : {x : X // p x = ξ} → Z)
    (hF : ∀ (f : ξ ⟶ ξ) x, F (fiberMap f x) = F x) (G : IsotropyQuotient C p ξ → Z)
    (hG : ∀ x, G (Quotient.mk'' x) = F x) : G = isotropyQuotientLift F hF := by
  funext q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  exact hG x

/-- A function on {lean}`X` invariant under the whole action descends to every orbit space of an
isotropy action, compatibly with the bijections induced by the arrows. -/
theorem isotropyQuotientLift_isotropyQuotientEquiv {Z : Sort*} (F : X → Z)
    (hF : ∀ a x h, F (act a x h) = F x) {ξ η : C} (f : ξ ⟶ η) (q : IsotropyQuotient C p ξ) :
    isotropyQuotientLift (fun x : {x : X // p x = η} ↦ F x)
        (fun g x ↦ (congrArg F (coe_fiberMap g x)).trans (hF _ _ _))
        (isotropyQuotientEquiv f q) =
      isotropyQuotientLift (fun x : {x : X // p x = ξ} ↦ F x)
        (fun g x ↦ (congrArg F (coe_fiberMap g x)).trans (hF _ _ _)) q := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientEquiv_mk, isotropyQuotientLift_mk, isotropyQuotientLift_mk, coe_fiberMap]
  exact hF _ _ _

end IsGroupoid

/-! ### Equivariant maps -/

section Equivariant

variable {Y : Type w'} {p' : Y → C} [GroupoidAction C p']

/-- A map $`\varphi : X \to Y` is *equivariant* for actions of {lean}`C` on $`p : X \to C` and
$`p' : Y \to C` when it lies over {lean}`C`, $`p' \circ \varphi = p`, and commutes with the actions:
$`\varphi (a \cdot x) = a \cdot \varphi x`. -/
structure IsEquivariant (p : X → C) (p' : Y → C) [GroupoidAction C p] [GroupoidAction C p']
    (φ : X → Y) : Prop where
  /-- The map lies over {lean}`C`. -/
  p_comp (x : X) : p' (φ x) = p x
  /-- The map commutes with the actions. -/
  map_act (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    φ (act a x h) = act a (φ x) (h.trans (p_comp x).symm)

/-- The identity map is equivariant. -/
protected theorem IsEquivariant.id : IsEquivariant p p id where
  p_comp _ := rfl
  map_act _ _ _ := rfl

/-- A composite of equivariant maps is equivariant. -/
theorem IsEquivariant.comp {Z : Type*} {p'' : Z → C} [GroupoidAction C p''] {ψ : Y → Z}
    {φ : X → Y} (hψ : IsEquivariant p' p'' ψ) (hφ : IsEquivariant p p' φ) :
    IsEquivariant p p'' (ψ ∘ φ) where
  p_comp x := (hψ.p_comp (φ x)).trans (hφ.p_comp x)
  map_act a x h := (congrArg ψ (hφ.map_act a x h)).trans (hψ.map_act a (φ x) _)

namespace IsEquivariant

variable {φ : X → Y} (hφ : IsEquivariant p p' φ)
include hφ

/-- An equivariant map restricts to maps of fibres. -/
def fiberRestrict (m : C) (x : {x : X // p x = m}) : {y : Y // p' y = m} :=
  ⟨φ x, (hφ.p_comp x).trans x.property⟩

@[simp]
theorem coe_fiberRestrict (m : C) (x : {x : X // p x = m}) :
    (hφ.fiberRestrict m x : Y) = φ x :=
  (rfl)

/-- An equivariant map commutes with transport between fibres. -/
theorem fiberRestrict_fiberMap {m n : C} (f : m ⟶ n) (x : {x : X // p x = m}) :
    hφ.fiberRestrict n (fiberMap f x) = fiberMap f (hφ.fiberRestrict m x) :=
  Subtype.ext (hφ.map_act _ _ _)

/-- An equivariant map commutes with the isotropy actions on fibres. -/
theorem fiberRestrict_smul {ξ : C} (g : Isotropy C ξ) (x : {x : X // p x = ξ}) :
    hφ.fiberRestrict ξ (g • x) = g • hφ.fiberRestrict ξ x :=
  Subtype.ext (hφ.map_act _ _ _)

end IsEquivariant

section IsGroupoid

variable [IsGroupoid C]

/-- The map of orbit spaces of the isotropy actions at {lean}`ξ` induced by an equivariant map. -/
def IsEquivariant.isotropyQuotientMap {φ : X → Y} (hφ : IsEquivariant p p' φ) (ξ : C) :
    IsotropyQuotient C p ξ → IsotropyQuotient C p' ξ :=
  Quotient.map' (hφ.fiberRestrict ξ) fun x y h ↦ by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, by rw [← hφ.fiberRestrict_smul, hg]⟩)

@[simp]
theorem IsEquivariant.isotropyQuotientMap_mk {φ : X → Y} (hφ : IsEquivariant p p' φ) {ξ : C}
    (x : {x : X // p x = ξ}) :
    hφ.isotropyQuotientMap ξ (Quotient.mk'' x : IsotropyQuotient C p ξ) =
      Quotient.mk'' (hφ.fiberRestrict ξ x) :=
  (rfl)

/-- *Equivariant maps commute with the bijections of orbit spaces.* The map of orbit spaces induced
by an equivariant map intertwines the bijections induced by an arrow
$`f : \xi \longrightarrow \eta`. -/
theorem IsEquivariant.isotropyQuotientMap_isotropyQuotientEquiv {φ : X → Y}
    (hφ : IsEquivariant p p' φ) {ξ η : C} (f : ξ ⟶ η) (q : IsotropyQuotient C p ξ) :
    hφ.isotropyQuotientMap η (isotropyQuotientEquiv f q) =
      isotropyQuotientEquiv f (hφ.isotropyQuotientMap ξ q) := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientEquiv_mk, hφ.isotropyQuotientMap_mk, hφ.isotropyQuotientMap_mk,
    isotropyQuotientEquiv_mk, hφ.fiberRestrict_fiberMap]

/-- The identity map induces the identity map of orbit spaces. -/
@[simp]
theorem IsEquivariant.isotropyQuotientMap_id (ξ : C) (q : IsotropyQuotient C p ξ) :
    (IsEquivariant.id (p := p)).isotropyQuotientMap ξ q = q := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [IsEquivariant.isotropyQuotientMap_mk]
  exact congrArg _ (Subtype.ext (IsEquivariant.coe_fiberRestrict _ ξ x))

/-- The map of orbit spaces induced by a composite of equivariant maps is the composite of the
induced maps. -/
theorem IsEquivariant.isotropyQuotientMap_comp {Z : Type*} {p'' : Z → C} [GroupoidAction C p'']
    {ψ : Y → Z} {φ : X → Y} (hψ : IsEquivariant p' p'' ψ) (hφ : IsEquivariant p p' φ) (ξ : C)
    (q : IsotropyQuotient C p ξ) :
    (hψ.comp hφ).isotropyQuotientMap ξ q =
      hψ.isotropyQuotientMap ξ (hφ.isotropyQuotientMap ξ q) := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [IsEquivariant.isotropyQuotientMap_mk, hφ.isotropyQuotientMap_mk, hψ.isotropyQuotientMap_mk]
  exact congrArg _
    (Subtype.ext (by simp only [IsEquivariant.coe_fiberRestrict, Function.comp_apply]))

end IsGroupoid

end Equivariant

/-! ### Actions as functors

An action of $`C` on $`p` is the same as a functor $`C \to \mathrm{Type}` sending $`m` to the fibre
of $`p` over $`m`: the fibre functor {forward}`TauCeti.GroupoidAction.toFunctor` goes one way, the
action of a functor on its total space $`\Sigma_m F(m)` the other way, and equivariant maps are the
natural transformations of fibre functors. -/

section Functor

/-- *The action of a functor on its total space.* A functor {lean}`F : C ⥤ Type` makes {lean}`C` act
on the first projection {lean}`Σ m, F.obj m → C`: an arrow $`f : m \longrightarrow n` sends
$`\langle m, v\rangle` to $`\langle n, F(f)(v)\rangle`
({forward}`TauCeti.GroupoidAction.act_sigma_mk`). -/
instance instSigma (F : C ⥤ Type w) : GroupoidAction C (Sigma.fst : (Σ m, F.obj m) → C) where
  act a y h := ⟨a.right, F.map (Quiver.homOfEq a.hom h rfl) y.snd⟩
  p_act _ _ _ := rfl
  act_unit y := by
    obtain ⟨m, v⟩ := y
    simp
  act_comp a b y ha hab := by
    obtain ⟨m, v⟩ := y
    obtain ⟨x, x', f⟩ := a
    obtain ⟨z, z', g⟩ := b
    dsimp only at ha hab
    subst ha hab
    -- Replace the composite total arrow by `⟨x, z', f ≫ g⟩` before reading off its morphism.
    have key (c : Quiver.Total C) (hc : c = ⟨x, z', f ≫ g⟩) (h : c.left = x) :
        (⟨c.right, F.map (Quiver.homOfEq c.hom h rfl) v⟩ : Σ m, F.obj m) =
          ⟨z', F.map (f ≫ g) v⟩ := by
      subst hc
      simp
    exact (key _ (Quiver.Total.mk_comp_mk f g) _).trans (by simp)

/-- In the action of a functor {lean}`F` on its total space, an arrow {lean}`a` acts through the
morphism {lean}`F.map a.hom`. -/
theorem act_sigma (F : C ⥤ Type w) (a : Quiver.Total C) (y : Σ m, F.obj m) (h : a.left = y.fst) :
    act (p := (Sigma.fst : (Σ m, F.obj m) → C)) a y h =
      ⟨a.right, F.map (Quiver.homOfEq a.hom h rfl) y.snd⟩ :=
  (rfl)

/-- In the action of a functor {lean}`F` on its total space, $`f : m \longrightarrow n` sends
$`\langle m, v\rangle` to {lean}`(⟨n, F.map f v⟩ : Σ m, F.obj m)`. -/
@[simp]
theorem act_sigma_mk (F : C ⥤ Type w) {m n : C} (f : m ⟶ n) (v : F.obj m) :
    act (p := (Sigma.fst : (Σ m, F.obj m) → C)) ⟨m, n, f⟩ ⟨m, v⟩ rfl = ⟨n, F.map f v⟩ := by
  rw [act_sigma, Quiver.homOfEq_rfl]

/-- The identification {name}`Equiv.sigmaSubtype` of the fibres of {lean}`Σ m, F.obj m → C` with the
values of {lean}`F` carries the transport along {lean}`f` to {lean}`F.map f`. -/
theorem sigmaSubtype_fiberMap (F : C ⥤ Type w) {m n : C} (f : m ⟶ n)
    (y : {s : Σ m, F.obj m // s.fst = m}) :
    Equiv.sigmaSubtype n (fiberMap f y) = F.map f (Equiv.sigmaSubtype m y) := by
  obtain ⟨⟨m, v⟩, rfl⟩ := y
  rw [← Equiv.eq_symm_apply]
  -- The `rfl` unfolds `Equiv.sigmaSubtype`, whose inverse sends `⟨n, v⟩` to `⟨⟨n, v⟩, rfl⟩`.
  exact Subtype.ext ((coe_fiberMap f _).trans (by rw [act_sigma_mk]; rfl))

/-- The fibre functor of the action of {lean}`F` on its total space is {lean}`F`, through the
identification {name}`Equiv.sigmaSubtype` of the fibres of {lean}`Σ m, F.obj m → C` with the values
of {lean}`F`. -/
def toFunctorSigmaIso (F : C ⥤ Type (max u w)) :
    toFunctor C (Sigma.fst : (Σ m, F.obj m) → C) ≅ F :=
  NatIso.ofComponents (fun m ↦ (Equiv.sigmaSubtype m).toIso) fun f ↦ by
    ext y
    exact sigmaSubtype_fiberMap F f y

@[simp]
theorem toFunctorSigmaIso_hom_app_apply (F : C ⥤ Type (max u w)) (m : C)
    (y : {s : Σ m, F.obj m // s.fst = m}) :
    (toFunctorSigmaIso F).hom.app m y = Equiv.sigmaSubtype m y :=
  (rfl)

@[simp]
theorem toFunctorSigmaIso_inv_app_apply (F : C ⥤ Type (max u w)) (m : C) (v : F.obj m) :
    (toFunctorSigmaIso F).inv.app m v = (Equiv.sigmaSubtype m).symm v :=
  (rfl)

/-- An action is recovered from its fibre functor: {lean}`Equiv.sigmaFiberEquiv p` identifies the
total space $`\Sigma m, p^{-1}(m)` of the fibre functor with {lean}`X` equivariantly. -/
theorem isEquivariant_sigmaFiberEquiv :
    IsEquivariant (Sigma.fst : (Σ m, (toFunctor C p).obj m) → C) p (Equiv.sigmaFiberEquiv p) where
  p_comp y := y.snd.property
  map_act a y h := by
    obtain ⟨m, x, rfl⟩ := y
    obtain ⟨x', n, f⟩ := a
    dsimp only at h
    subst h
    simp only [act_sigma, Quiver.homOfEq_rfl, toFunctor_map_apply]
    -- The `rfl` unfolds `Equiv.sigmaFiberEquiv`, which sends `⟨m, x⟩` to the point `x : X`.
    rfl

variable {Y : Type w} {p' : Y → C} [GroupoidAction C p']

/-- An equivariant map is a natural transformation of fibre functors, with components its
restrictions to the fibres. -/
def IsEquivariant.natTrans {φ : X → Y} (hφ : IsEquivariant p p' φ) :
    toFunctor C p ⟶ toFunctor C p' where
  app m := TypeCat.ofHom (hφ.fiberRestrict m)
  naturality _ _ f := by
    ext x
    exact hφ.fiberRestrict_fiberMap f x

@[simp]
theorem IsEquivariant.natTrans_app_apply {φ : X → Y} (hφ : IsEquivariant p p' φ) (m : C)
    (x : {x : X // p x = m}) : hφ.natTrans.app m x = hφ.fiberRestrict m x :=
  (rfl)

/-- The map of total spaces given by a natural transformation of fibre functors. -/
def ofNatTrans (τ : toFunctor C p ⟶ toFunctor C p') (x : X) : Y :=
  (τ.app (p x) ⟨x, rfl⟩).val

@[simp]
theorem ofNatTrans_apply (τ : toFunctor C p ⟶ toFunctor C p') (x : X) :
    ofNatTrans τ x = (τ.app (p x) ⟨x, rfl⟩).val :=
  (rfl)

/-- The components of a natural transformation of fibre functors agree on equal points of equal
fibres. -/
private theorem val_app_congr (τ : toFunctor C p ⟶ toFunctor C p') {m m' : C} (hm : m = m')
    (x : {x : X // p x = m}) (x' : {x : X // p x = m'}) (hx : x.val = x'.val) :
    (τ.app m x).val = (τ.app m' x').val := by
  subst hm
  rw [Subtype.ext hx]

/-- A natural transformation of fibre functors is an equivariant map of total spaces. -/
theorem isEquivariant_ofNatTrans (τ : toFunctor C p ⟶ toFunctor C p') :
    IsEquivariant p p' (ofNatTrans τ) where
  p_comp x := (τ.app (p x) ⟨x, rfl⟩).property
  map_act a x h := by
    -- Naturality of `τ` along the arrow `p x ⟶ a.right` underlying `a`.
    have hval := congrArg Subtype.val
      (NatTrans.naturality_apply τ (Quiver.homOfEq a.hom h rfl) ⟨x, rfl⟩)
    simp only [toFunctor_map_apply] at hval
    refine (val_app_congr τ (p_act a x h) _ _ ?_).trans (hval.trans ?_)
    · exact (act_congr (Quiver.Total.mk_homOfEq a h rfl) rfl _ _).symm
    · exact act_congr (Quiver.Total.mk_homOfEq a h rfl) rfl _ _

/-- *Equivariant maps are natural transformations.* The equivariant maps from an action on {lean}`p`
to an action on {lean}`p'` correspond bijectively to the natural transformations of their fibre
functors. -/
def equivariantEquivNatTrans :
    {φ : X → Y // IsEquivariant p p' φ} ≃ (toFunctor C p ⟶ toFunctor C p') where
  toFun φ := φ.property.natTrans
  invFun τ := ⟨ofNatTrans τ, isEquivariant_ofNatTrans τ⟩
  left_inv _ := rfl
  right_inv τ := by
    ext m ⟨x, hx⟩
    subst hx
    rfl

@[simp]
theorem equivariantEquivNatTrans_apply (φ : {φ : X → Y // IsEquivariant p p' φ}) :
    equivariantEquivNatTrans φ = φ.property.natTrans :=
  (rfl)

@[simp]
theorem coe_equivariantEquivNatTrans_symm_apply (τ : toFunctor C p ⟶ toFunctor C p') :
    ((equivariantEquivNatTrans.symm τ : {φ : X → Y // IsEquivariant p p' φ}) : X → Y) =
      ofNatTrans τ :=
  (rfl)

end Functor

/-! ### Examples -/

section SingleObj

variable (G : Type u) [Monoid G] (Z : Type w) [MulAction G Z]

/-- A monoid action of {lean}`G` on {lean}`Z` is an action of the one-object category
{lean}`SingleObj G` on the constant map {lean}`Z → SingleObj G`: the arrow $`g` acts by
$`g \cdot \cdot`. -/
instance instSingleObj : GroupoidAction (SingleObj G) (fun _ : Z ↦ SingleObj.star G) where
  act a z _ := (a.hom : G) • z
  p_act _ _ _ := rfl
  act_unit z := one_smul G z
  act_comp a b z _ hab := by
    obtain ⟨x, y, f⟩ := a
    obtain ⟨y', w, g⟩ := b
    obtain rfl : y' = y := hab.symm
    rw [Quiver.Total.mk_comp_mk, SingleObj.comp_as_mul]
    exact mul_smul (g : G) (f : G) z

/-- An arrow $`g` of {lean}`SingleObj G` acts by $`g \cdot \cdot`. -/
@[simp]
theorem act_singleObj (a : Quiver.Total (SingleObj G)) (z : Z) (h) :
    act (p := fun _ : Z ↦ SingleObj.star G) a z h = (a.hom : G) • z :=
  (rfl)

/-- The isotropy group of {lean}`SingleObj G` at its object acts on {lean}`Z` through the underlying
elements of {lean}`G`: the product $`g \cdot h = h \gg g` of the isotropy group is the product of
{lean}`G`, so the restricted action is the given one. -/
theorem coe_smul_singleObj (g : Isotropy (SingleObj G) (SingleObj.star G))
    (z : {z : Z // (fun _ : Z ↦ SingleObj.star G) z = SingleObj.star G}) :
    ((g • z : {z : Z // (fun _ : Z ↦ SingleObj.star G) z = SingleObj.star G}) : Z) =
      (g.arrow.hom : G) • (z : Z) :=
  (rfl)

end SingleObj

section TotalRight

variable (C)

/-- Every category acts on the target map of its total arrows by composition: the arrow $`g` sends
an arrow $`a` with target the source of $`g` to $`a \gg g`. -/
instance instTotalRight : GroupoidAction C (Quiver.Total.right : Quiver.Total C → C) where
  act g a h := a.comp g h.symm
  p_act g a h := Quiver.Total.comp_right a g h.symm
  act_unit a := Quiver.Total.comp_unit a
  act_comp _ _ _ _ _ := (Quiver.Total.comp_assoc _ _ _ _ _ _ _).symm

variable {C}

/-- In the action on the target map, an arrow {lean}`g` acts by composition after it. -/
@[simp]
theorem act_totalRight (g a : Quiver.Total C) (h : g.left = a.right) :
    act (p := (Quiver.Total.right : Quiver.Total C → C)) g a h = a.comp g h.symm :=
  (rfl)

/-- In a groupoid, the isotropy group at {lean}`ξ` acts freely on the arrows with target {lean}`ξ`.
-/
theorem smul_totalRight_eq_self_iff [IsGroupoid C] {ξ : C} (g : Isotropy C ξ)
    (a : {a : Quiver.Total C // a.right = ξ}) : g • a = a ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ one_smul _ a⟩
  have h' := congrArg Subtype.val h
  rw [coe_smul, act_totalRight] at h'
  -- Cancelling `a` on the left of `a ≫ g = a` leaves `g = 𝟙 ξ`.
  have key := Quiver.Total.inv_comp_comp a.val g.arrow (a.property.trans g.left_eq.symm)
    (by simp)
  rw [Quiver.Total.comp_congr rfl h' _ rfl, Quiver.Total.inv_comp_self] at key
  refine Isotropy.ext (key.symm.trans ?_)
  obtain ⟨a, rfl⟩ := a
  exact Isotropy.arrow_one.symm

end TotalRight

section TotalLeft

variable (C) [IsGroupoid C]

/-- *A groupoid acts on the sources of its arrows* by composing before them with the inverse: the
arrow $`k` sends an arrow $`a` with the same source as $`k` to $`k^{-1} \gg a`, whose source is
the target of $`k`. As a right action of {lean}`C` on the source map this is
$`a \cdot k = k \gg a`. -/
instance instTotalLeft : GroupoidAction C (Quiver.Total.left : Quiver.Total C → C) where
  act k a h := (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total C).comp a h
  p_act _ _ _ := Quiver.Total.comp_left _ _ _
  act_unit a :=
    (Quiver.Total.comp_congr (a' := ⟨a.left, a.left, 𝟙 a.left⟩) (by simp) rfl _ rfl).trans
      (Quiver.Total.unit_comp a)
  act_comp k k' a hk hkk' :=
    -- `(k ≫ k')⁻¹ ≫ a = k'⁻¹ ≫ (k⁻¹ ≫ a)`.
    (Quiver.Total.comp_congr (Quiver.Total.inv_comp k k' hkk') rfl _
      ((Quiver.Total.comp_right _ _ _).trans hk)).trans (Quiver.Total.comp_assoc _ _ _ _ _ _ _)

variable {C}

/-- In the action on the source map, an arrow {lean}`k` acts by composition before it with its
inverse. -/
@[simp]
theorem act_totalLeft (k a : Quiver.Total C) (h : k.left = a.left) :
    act (p := (Quiver.Total.left : Quiver.Total C → C)) k a h =
      (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total C).comp a h :=
  (rfl)

end TotalLeft

section Id

variable (C)

/-- Every category acts on its objects along the identity map: an arrow sends its source to its
target. -/
instance instId : GroupoidAction C (id : C → C) where
  act a _ _ := a.right
  p_act _ _ _ := rfl
  act_unit _ := rfl
  act_comp a b _ _ hab := Quiver.Total.comp_right a b hab

variable {C}

/-- In the action on the objects, an arrow sends its source to its target. -/
@[simp]
theorem act_id (a : Quiver.Total C) (x : C) (h : a.left = id x) :
    act (p := (id : C → C)) a x h = a.right :=
  (rfl)

end Id

end GroupoidAction

end TauCeti
