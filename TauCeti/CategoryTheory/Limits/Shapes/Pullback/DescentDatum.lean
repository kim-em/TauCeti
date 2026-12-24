/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.Comma.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent data on objects over a base, relative to a morphism

Let $`p : S' \longrightarrow S` be a morphism in a category with pullbacks. A descent datum on an
object $`\pi : X \longrightarrow S'` over $`S'` relative to $`p` identifies the fibres of $`X` over
any two points of $`S'` with the same image in $`S`, compatibly with composition. This file records
it in _action form_: a morphism

$`\operatorname{act} : S' \times_S X \longrightarrow X`, written $`(s, x) \mapsto s \cdot x`,

lying over the first projection ($`\pi (s \cdot x) = s`), with $`\pi x \cdot x = x` and the cocycle
condition $`s_1 \cdot (s_2 \cdot x) = s_1 \cdot x`. In other words,
{forward (full := TauCeti.DescentDatum.act)}`act` is an action of the groupoid
$`S' \times_S S' \rightrightarrows S'` on $`X`.

Mathematically this is the classical notion of a descent datum, an isomorphism
$`\varphi : \operatorname{pr}_1^* X \cong \operatorname{pr}_2^* X` over $`S' \times_S S'` satisfying
$`\varphi_{13} = \varphi_{23} \circ \varphi_{12}`: on points, $`\varphi` sends $`x` in the fibre
over $`s_1` to $`s_2 \cdot x` in the fibre over $`s_2`, and the normalisation and the cocycle
condition make $`s_1 \cdot` inverse to $`s_2 \cdot` on these fibres. The action form involves only
the pullbacks $`S' \times_S X` and $`S' \times_S (S' \times_S X)`, so the cocycle condition is a
single equation between two morphisms $`S' \times_S (S' \times_S X) \longrightarrow X`, with no
reassociation of iterated pullbacks. It is the geometric counterpart of the coaction form
{name (scope := "TauCeti.RingTheory.Flat.EffectiveDescent")}`TauCeti.Algebra.DescentDatum` of a
descent datum on an algebra: for affine schemes, {forward (full := TauCeti.DescentDatum.act)}`act`
is $`\operatorname{Spec}` of the coaction
({name (scope := "TauCeti.AlgebraicGeometry.Descent.Affine")}`TauCeti.Algebra.DescentDatum.specEquiv`).

Mathlib's
{name (scope := "Mathlib.CategoryTheory.Sites.Descent.DescentData")}`CategoryTheory.Pseudofunctor.DescentData`
describes descent data for a pseudofunctor to {name (full := CategoryTheory.Cat)}`Cat`, relative to
a family of morphisms. The structure here is the concrete special case of the pullback pseudofunctor
$`X \mapsto \operatorname{Over}(X)` and a single morphism $`p`, which Mathlib does not construct.

## Main definitions

* {forward}`TauCeti.DescentDatum` applied to $`p` and $`X`: a descent datum on
  $`X : \operatorname{Over}(S')` relative to $`p : S' \longrightarrow S`.
* {forward}`TauCeti.DescentDatum.isEquivalenceRelation`: the action and the second projection
  $`S' \times_S X \longrightarrow X` form an internal equivalence relation on $`X`.
* {forward}`TauCeti.DescentDatum.Hom`: a morphism over $`S'` intertwining the actions, with
  {forward (full := TauCeti.DescentDatum.Hom.id)}`Hom.id`,
  {forward (full := TauCeti.DescentDatum.Hom.comp)}`Hom.comp`, and the inverse
  {forward (full := TauCeti.DescentDatum.Hom.inv)}`Hom.inv` of a morphism which is an isomorphism
  over $`S'`.
* {forward}`TauCeti.DescentDatum.transport` of $`e` and $`E`: the descent datum transported from
  $`E` along an isomorphism $`e : X \cong Y` over $`S'`, with the isomorphism
  {forward (full := TauCeti.DescentDatum.transportHom)}`transportHom` of $`e` and $`E` to $`E`.
* {forward}`TauCeti.DescentDatum.pullbackAlong` of $`D` and $`q`: the descent datum obtained from
  $`D` after an arbitrary base change $`q : T \longrightarrow S`, functorial on morphisms of descent
  data. Its carrier and its action space are the base changes along $`q` of $`X` and of the action
  space $`S' \times_S X`
  ({forward (full := TauCeti.DescentDatum.isPullback_pullbackAlongObj)}`isPullback_pullbackAlongObj`,
  {forward (full := TauCeti.DescentDatum.isPullback_pullbackAlongActionComparison)}`isPullback_pullbackAlongActionComparison`).
* {forward}`TauCeti.DescentDatum.baseChange` of $`p` and $`X`: the canonical descent datum on the
  base change $`X \times_S S'` of an object $`X` over $`S`, acting by $`s \cdot (x, s_0) = (x, s)`,
  with the morphism {forward (full := TauCeti.DescentDatum.baseChangeHom)}`baseChangeHom` of $`p`
  and $`f`, a {forward (full := TauCeti.DescentDatum.Hom)}`Hom` from
  {forward (full := TauCeti.DescentDatum.baseChange)}`baseChange` of $`p` and $`X` to that of $`p`
  and $`Y` induced by $`f : X \longrightarrow Y` over $`S`, a pullback of $`f`
  ({forward (full := TauCeti.DescentDatum.isPullback_baseChangeHom)}`isPullback_baseChangeHom`). A
  morphism of descent data from or to a canonical descent datum interacts with the action as
  {forward (full := TauCeti.DescentDatum.Hom.lift_comp_act)}`Hom.lift_comp_act` and
  {forward (full := TauCeti.DescentDatum.Hom.lift_act_comp_fst)}`Hom.lift_act_comp_fst` describe.
* {forward}`TauCeti.DescentDatum.Hom.ofPullbackAlong` of $`f`: a morphism $`f` from a canonical
  descent datum to {forward}`TauCeti.DescentDatum.pullbackAlong` of $`D` and $`q` gives a morphism
  from the canonical descent datum on $`Y_0 \times_S S'` to $`D`. When $`q` is the inclusion of an
  open of a scheme, this transports effectivity of the base change of $`D` over the open to
  effectivity of the restriction of $`D` to the preimage of the open.
* {forward}`TauCeti.DescentDatum.transportArrow` of $`e` and $`D`: the descent datum relative to
  $`q` obtained from a descent datum $`D` relative to $`p` along an isomorphism of arrows
  $`e : \operatorname{Arrow.mk}(p) \cong \operatorname{Arrow.mk}(q)`, functorial on morphisms,
  inverse to transport along
  {name}`CategoryTheory.Iso.symm` of $`e`
  ({forward (full := TauCeti.DescentDatum.transportArrowSymmHom)}`transportArrowSymmHom`), and
  compatible with canonical descent data
  ({forward (full := TauCeti.DescentDatum.baseChangeTransportArrowHom)}`baseChangeTransportArrowHom`).

* {forward}`TauCeti.DescentDatum.overBaseChange` of $`f`: for a morphism
  $`f : \operatorname{Hom}(D, \operatorname{baseChange}(p, X_0))` to a canonical descent datum, the
  descent datum on $`Z \longrightarrow X_0 \times_S S'` relative to the base change
  $`X_0 \times_S S' \longrightarrow X_0` of $`p`, with
  {forward}`TauCeti.DescentDatum.Hom.ofOverBaseChange` translating effectivity of it back to
  effectivity of $`D`, compatibly with $`f`
  ({forward (full := TauCeti.DescentDatum.Hom.comp_ofOverBaseChange)}`Hom.comp_ofOverBaseChange`).
* {forward}`TauCeti.DescentDatum.map` of $`L` and $`D`: transport of descent data and their
  morphisms along a pullback-preserving functor $`L`, with reflection of descent-datum morphisms
  along faithful functors ({forward (full := TauCeti.DescentDatum.Hom.ofMap)}`Hom.ofMap`) and
  compatibility with canonical base-change data
  ({forward (full := TauCeti.DescentDatum.baseChangeMapHom)}`baseChangeMapHom`).

A descent datum $`D` is _effective_ when there are an object $`X` over $`S` and a morphism
$`\operatorname{baseChange}(p, X) \longrightarrow D` of descent data which is an isomorphism over
$`S'`. Effectivity is invariant under isomorphisms of arrows
({forward}`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_transportArrow`), so an effectivity
theorem proved for a normal form of $`p`, such as $`\operatorname{Spec}` of a ring map, applies to
every arrow isomorphic to it.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII, §1.
* The Stacks Project, Chapter _Descent_, Section _Descent data for schemes over schemes_.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} (p : S' ⟶ S)

/-- A descent datum on {lean}`X : Over S'` relative to $`p : S' \longrightarrow S`, in action form:
a morphism $`\operatorname{act} : S' \times_S X \longrightarrow X`, $`(s, x) \mapsto s \cdot x`,
with $`\pi (s \cdot x) = s`, $`\pi x \cdot x = x` and $`s_1 \cdot (s_2 \cdot x) = s_1 \cdot x`,
where $`\pi` is {lean}`X.hom`. -/
@[ext]
structure DescentDatum (X : Over S') where
  /-- The action $`S' \times_S X \longrightarrow X`, $`(s, x) \mapsto s \cdot x`. -/
  act : pullback p (X.hom ≫ p) ⟶ X.left
  /-- The action moves $`x` into the fibre over $`s`: $`\pi (s \cdot x) = s`. -/
  act_hom : act ≫ X.hom = pullback.fst p (X.hom ≫ p)
  /-- Normalisation: $`\pi x \cdot x = x`. -/
  lift_act : pullback.lift X.hom (𝟙 X.left) (by simp) ≫ act = 𝟙 X.left
  /-- The cocycle condition: $`s_1 \cdot (s_2 \cdot x) = s_1 \cdot x` on
  $`S' \times_S (S' \times_S X)`. -/
  act_assoc :
    pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ act)
        (by rw [Category.assoc, reassoc_of% act_hom]; exact pullback.condition) ≫ act =
      pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
        (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ pullback.snd p (X.hom ≫ p))
        (by
          rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
          exact pullback.condition) ≫ act

namespace DescentDatum

attribute [reassoc (attr := simp)] act_hom lift_act

variable {p}

/-- The action of a descent datum lies over {lean}`S`: $`\pi (s \cdot x) = \pi x` for
$`\pi` is {lean}`X.hom ≫ p`. -/
@[reassoc]
theorem act_comp_hom_comp {X : Over S'} (D : DescentDatum p X) :
    D.act ≫ X.hom ≫ p = pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p := by
  rw [D.act_hom_assoc, pullback.condition]

/-- Acting by $`\pi x` undoes the action by $`s`: $`\pi x \cdot (s \cdot x) = x`, where $`\pi` is
{lean}`X.hom`. So every point $`x` of {lean}`X` is obtained by acting with $`\pi x` on the point
$`s \cdot x` in the fibre over any $`s` with the same image in {lean}`S`. -/
@[reassoc (attr := simp)]
theorem lift_act_comp_act {X : Over S'} (D : DescentDatum p X) :
    pullback.lift (pullback.snd p (X.hom ≫ p) ≫ X.hom) D.act
        (by rw [Category.assoc, D.act_comp_hom_comp]) ≫ D.act =
      pullback.snd p (X.hom ≫ p) := by
  -- Evaluate the cocycle condition at `(π x, (s, x))`.
  have h := pullback.lift (f := p) (g := pullback.fst p (X.hom ≫ p) ≫ p)
    (pullback.snd p (X.hom ≫ p) ≫ X.hom) (𝟙 _) (by simp [pullback.condition]) ≫= D.act_assoc
  simp only [← Category.assoc] at h
  convert h using 2
  · exact pullback.hom_ext (by simp) (by simp)
  · symm
    calc _ = (pullback.snd p (X.hom ≫ p) ≫ pullback.lift X.hom (𝟙 X.left) (by simp)) ≫ D.act := by
          congr 1
          exact pullback.hom_ext (by simp) (by simp)
      _ = _ := by simp

section EquivalenceRelation

variable {X : Over S'} (D : DescentDatum p X)

local notation "a" => D.act
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
local notation "pr₁" => pullback.fst p (X.hom ≫ p)

/-- The action and the second projection $`S' \times_S X \longrightarrow X` form an internal
equivalence relation on {lean}`X`, in which $`(s, x)` relates $`s \cdot x` to $`x`. Reflexivity is
the normalisation $`\pi x \cdot x = x`, symmetry sends $`(s, x)` to $`(\pi x, s \cdot x)`
({name}`lift_act_comp_act`), and transitivity sends a pair of arrows $`(s_1, s_2 \cdot x)`,
$`(s_2, x)` to $`(s_1, x)` by the cocycle condition. -/
theorem isEquivalenceRelation : IsEquivalenceRelation a pr₂ := by
  have hc : pullback.fst pr₂ a ≫ pr₁ ≫ p = pullback.snd pr₂ a ≫ pr₁ ≫ p := by
    simp only [pullback.condition, pullback.condition_assoc, act_hom_assoc]
  let t : pullback pr₂ a ⟶ pullback p (X.hom ≫ p) :=
    pullback.lift (pullback.fst pr₂ a ≫ pr₁) (pullback.snd pr₂ a ≫ pr₂)
      (by simpa only [Category.assoc, pullback.condition] using hc)
  have ht : t ≫ a = pullback.fst pr₂ a ≫ a := by
    -- Evaluate the cocycle condition at the final base point together with the first arrow.
    have h := pullback.lift (f := p) (g := pr₁ ≫ p) (pullback.fst pr₂ a ≫ pr₁)
      (pullback.snd pr₂ a) (by simpa only [Category.assoc] using hc) ≫= D.act_assoc
    simp only [← Category.assoc] at h
    convert h.symm using 2 <;> apply pullback.hom_ext <;> simp [t, pullback.condition]
  exact ⟨⟨{ right_cancellation := fun _ f g h₁ h₂ ↦
              pullback.hom_ext (by simpa using h₁ =≫ X.hom) h₂
            r := pullback.lift X.hom (𝟙 _) (by simp)
            s := pullback.lift (pr₂ ≫ X.hom) a (by rw [Category.assoc, D.act_comp_hom_comp])
            symmetry₁ := D.lift_act_comp_act
            c := PullbackCone.mk _ _ pullback.condition
            isLimit := pullbackIsPullback pr₂ a
            t := t
            transitivity₁ := ht }⟩⟩

end EquivalenceRelation

section Hom

variable {X Y Z : Over S'}

/-- A morphism of descent data: a morphism over {lean}`S'` which intertwines the actions,
$`f (s \cdot x) = s \cdot f x`. -/
@[ext]
structure Hom (D : DescentDatum p X) (E : DescentDatum p Y) where
  /-- The underlying morphism over {lean}`S'`. -/
  hom : X ⟶ Y
  /-- The morphism intertwines the actions. -/
  map_act : pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') hom.left (𝟙 S) (by simp)
      (by simp) ≫ E.act = D.act ≫ hom.left

attribute [reassoc] Hom.map_act

variable (D : DescentDatum p X) {E : DescentDatum p Y} {F : DescentDatum p Z}

/-- The identity morphism of a descent datum. -/
def Hom.id : Hom D D where
  hom := 𝟙 X
  map_act := by simp

/-- The underlying morphism of the identity of a descent datum is the identity. -/
@[simp]
theorem Hom.id_hom : (Hom.id D).hom = 𝟙 X :=
  (rfl)

/-- The underlying morphism of the identity of a descent datum is an isomorphism. -/
instance Hom.isIso_id_hom : IsIso (Hom.id D).hom := by
  rw [Hom.id_hom]
  infer_instance

variable {D} in
/-- The composite of two morphisms of descent data. -/
def Hom.comp (g : Hom E F) (f : Hom D E) : Hom D F where
  hom := f.hom ≫ g.hom
  map_act := by
    have : pullback.map p (X.hom ≫ p) p (Z.hom ≫ p) (𝟙 S') (f.hom ≫ g.hom).left (𝟙 S) (by simp)
        (by simp) =
        pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') f.hom.left (𝟙 S) (by simp) (by simp) ≫
          pullback.map p (Y.hom ≫ p) p (Z.hom ≫ p) (𝟙 S') g.hom.left (𝟙 S) (by simp)
            (by simp) := by
      ext <;> simp
    rw [this, Category.assoc, g.map_act, f.map_act_assoc, Over.comp_left]

variable {D} in
/-- The underlying morphism of a composite of morphisms of descent data is the composite. -/
@[simp]
theorem Hom.comp_hom (g : Hom E F) (f : Hom D E) : (g.comp f).hom = f.hom ≫ g.hom :=
  (rfl)

variable {D} in
/-- The identity is a left unit for composition of morphisms of descent data. -/
@[simp]
theorem Hom.id_comp (f : Hom D E) : (Hom.id E).comp f = f :=
  Hom.ext (Category.comp_id _)

variable {D} in
/-- The identity is a right unit for composition of morphisms of descent data. -/
@[simp]
theorem Hom.comp_id (f : Hom D E) : f.comp (Hom.id D) = f :=
  Hom.ext (Category.id_comp _)

variable {D} in
/-- Composition of morphisms of descent data is associative. -/
@[simp]
theorem Hom.comp_assoc {W : Over S'} {G : DescentDatum p W} (h : Hom F G) (g : Hom E F)
    (f : Hom D E) : (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext (Category.assoc _ _ _).symm

section Inv

variable {D} (f : Hom D E) [IsIso f.hom]

/-- The inverse of a morphism of descent data whose underlying morphism over {lean}`S'` is an
isomorphism. -/
noncomputable def Hom.inv : Hom E D where
  hom := CategoryTheory.inv f.hom
  map_act := by
    rw [← cancel_mono f.hom.left, Category.assoc, Category.assoc, ← Over.comp_left,
      IsIso.inv_hom_id, Over.id_left, Category.comp_id, ← f.map_act, ← Category.assoc]
    convert Category.id_comp E.act using 2
    ext <;> simp [← Over.comp_left]

/-- The underlying morphism of {lean}`Hom.inv f` is the inverse of the underlying morphism of
{lean}`f`. -/
@[simp]
theorem Hom.inv_hom : f.inv.hom = CategoryTheory.inv f.hom :=
  (rfl)

/-- The underlying morphism of the inverse of a morphism of descent data is an isomorphism. -/
instance Hom.isIso_inv_hom : IsIso f.inv.hom := by
  rw [Hom.inv_hom]
  infer_instance

/-- The inverse of a morphism of descent data is a left inverse. -/
@[simp]
theorem Hom.inv_comp_self : f.inv.comp f = Hom.id D :=
  Hom.ext (IsIso.hom_inv_id _)

/-- The inverse of a morphism of descent data is a right inverse. -/
@[simp]
theorem Hom.comp_inv_self : f.comp f.inv = Hom.id E :=
  Hom.ext (IsIso.inv_hom_id _)

/-- Cancellation of a morphism of descent data against its inverse, reassociated. -/
@[simp]
theorem Hom.inv_comp_self_comp {W : Over S'} {G : DescentDatum p W} (g : Hom G D) :
    f.inv.comp (f.comp g) = g := by
  rw [← Hom.comp_assoc, Hom.inv_comp_self, Hom.id_comp]

/-- Cancellation of the inverse of a morphism of descent data against it, reassociated. -/
@[simp]
theorem Hom.comp_inv_self_comp {W : Over S'} {G : DescentDatum p W} (g : Hom G E) :
    f.comp (f.inv.comp g) = g := by
  rw [← Hom.comp_assoc, Hom.comp_inv_self, Hom.id_comp]

end Inv

/-- The descent datum on {lean}`X` transported from a descent datum on {lean}`Y` along an
isomorphism $`e : X \cong Y` over {lean}`S'`: a point $`s` of {lean}`S'` acts by
$`s \cdot x = e^{-1}(s \cdot e(x))`. -/
noncomputable def transport (e : X ≅ Y) (E : DescentDatum p Y) : DescentDatum p X where
  act := pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') e.hom.left (𝟙 S) (by simp)
      (by simp) ≫ E.act ≫ e.inv.left
  act_hom := by simp
  lift_act := by
    have : pullback.lift X.hom (𝟙 X.left) (by simp) ≫
        pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') e.hom.left (𝟙 S) (by simp) (by simp) =
        e.hom.left ≫ pullback.lift Y.hom (𝟙 Y.left) (by simp) := by
      ext <;> simp
    rw [reassoc_of% this, E.lift_act_assoc, ← Over.comp_left, e.hom_inv_id, Over.id_left]
  act_assoc := by
    have key := pullback.map p (pullback.fst p (X.hom ≫ p) ≫ p) p
      (pullback.fst p (Y.hom ≫ p) ≫ p) (𝟙 S') (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S')
        e.hom.left (𝟙 S) (by simp) (by simp)) (𝟙 S) (by simp) (by simp) ≫= E.act_assoc
    rw [← cancel_mono e.hom.left]
    simp only [Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.comp_id]
    simp only [← Category.assoc] at key ⊢
    convert key using 2 <;> ext <;> simp

/-- The isomorphism $`e : X \cong Y` over {lean}`S'` is a morphism from the transported descent
datum {lean}`transport e E` to {lean}`E`. -/
noncomputable def transportHom (e : X ≅ Y) (E : DescentDatum p Y) : Hom (transport e E) E where
  hom := e.hom
  map_act := by simp [transport, ← Over.comp_left]

/-- The underlying morphism of {lean}`transportHom e E` is {lean}`e.hom`. -/
@[simp]
theorem transportHom_hom (e : X ≅ Y) (E : DescentDatum p Y) : (transportHom e E).hom = e.hom :=
  (rfl)

end Hom

section Pullback

variable {T : C} (q : T ⟶ S) {X Y Z : Over S'}

/-- The object over $`T \times_S S'` obtained by pulling an object over {lean}`S'` back along the
second projection $`T \times_S S' \longrightarrow S'`. This is the carrier on which a base-changed
descent datum acts. -/
noncomputable abbrev pullbackAlongObj (X : Over S') : Over (pullback q p) :=
  (Over.pullback (pullback.snd q p)).obj X

/-- The comparison from the action space of the base-changed datum to the action space of the
original datum. On points it sends $`((t, s_1), (x, (t, s_2)))` to $`(s_1, x)`. -/
noncomputable def pullbackAlongActionComparison (X : Over S') :
    pullback (pullback.fst q p) ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p) ⟶
      pullback p (X.hom ≫ p) :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.snd q p)
    (pullback.snd _ _ ≫ pullback.fst X.hom (pullback.snd q p)) <| by
      simp only [Category.assoc]
      slice_lhs 2 3 => rw [← pullback.condition]
      slice_rhs 2 3 => rw [pullback.condition]
      slice_rhs 3 4 => rw [← pullback.condition]
      simpa only [pullbackAlongObj, Over.pullback_obj_hom, Category.assoc] using
        pullback.condition_assoc
        (f := pullback.fst q p)
        (g := (pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p) q

/-- The action-space comparison preserves the first {lean}`S'`-coordinate. -/
@[reassoc (attr := simp)]
theorem pullbackAlongActionComparison_fst (X : Over S') :
    pullbackAlongActionComparison (p := p) q X ≫ pullback.fst p (X.hom ≫ p) =
      pullback.fst _ _ ≫ pullback.snd q p :=
  pullback.lift_fst _ _ _

/-- The action-space comparison preserves the point of {lean}`X`. -/
@[reassoc (attr := simp)]
theorem pullbackAlongActionComparison_snd (X : Over S') :
    pullbackAlongActionComparison (p := p) q X ≫ pullback.snd p (X.hom ≫ p) =
      pullback.snd _ _ ≫ pullback.fst X.hom (pullback.snd q p) :=
  pullback.lift_snd _ _ _

/-- The comparison from the twice-iterated action space after base change to the original
twice-iterated action space. -/
private noncomputable def pullbackAlongActionAssocComparison (X : Over S') :
    pullback (pullback.fst q p)
        (pullback.fst (pullback.fst q p)
          ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p) ≫ pullback.fst q p) ⟶
      pullback p (pullback.fst p (X.hom ≫ p) ≫ p) :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.snd q p)
    (pullback.snd _ _ ≫ pullbackAlongActionComparison (p := p) q X) <| by
      simp only [Category.assoc]
      slice_lhs 2 3 => rw [← pullback.condition]
      rw [pullbackAlongActionComparison_fst_assoc]
      slice_rhs 3 4 => rw [← pullback.condition]
      simpa only [pullbackAlongObj, Over.pullback_obj_hom, Category.assoc] using
        pullback.condition_assoc
        (f := pullback.fst q p)
        (g := pullback.fst (pullback.fst q p)
          ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p) ≫ pullback.fst q p) q

private theorem pullbackAlongNormalizationComparison (X : Over S') :
    pullback.lift (pullbackAlongObj (p := p) q X).hom (𝟙 _) (by simp) ≫
        pullbackAlongActionComparison (p := p) q X =
      pullback.fst X.hom (pullback.snd q p) ≫
        pullback.lift X.hom (𝟙 X.left) (by simp) := by
  apply pullback.hom_ext
  · simpa [pullbackAlongActionComparison, pullbackAlongObj] using
      (pullback.condition (f := X.hom) (g := pullback.snd q p)).symm
  · simp [pullbackAlongActionComparison, pullbackAlongObj]

private theorem pullbackAlongActionAssocComparison_act (D : DescentDatum p X) :
    pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫
            pullback.lift (pullbackAlongActionComparison (p := p) q X ≫ D.act)
              (pullback.fst _ _) (by simp))
          (by
            simp only [pullbackAlongObj, Over.pullback_obj_hom, Category.assoc,
              pullback.lift_snd_assoc]
            exact pullback.condition) ≫
        pullbackAlongActionComparison (p := p) q X =
      pullbackAlongActionAssocComparison (p := p) q X ≫
        pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
          (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ D.act)
          (by rw [Category.assoc, reassoc_of% D.act_hom]; exact pullback.condition) := by
  apply pullback.hom_ext <;>
    simp [pullbackAlongActionAssocComparison, pullbackAlongActionComparison, pullbackAlongObj]

private theorem pullbackAlongActionAssocComparison_snd (X : Over S') :
    pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ pullback.snd _ _)
          (by
            simp only [pullbackAlongObj, Over.pullback_obj_hom, Category.assoc]
            slice_rhs 2 4 => rw [← pullback.condition]
            exact pullback.condition) ≫
        pullbackAlongActionComparison (p := p) q X =
      pullbackAlongActionAssocComparison (p := p) q X ≫
        pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
          (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫
            pullback.snd p (X.hom ≫ p))
          (by
            rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
            exact pullback.condition) := by
  apply pullback.hom_ext <;>
    simp [pullbackAlongActionAssocComparison, pullbackAlongActionComparison, pullbackAlongObj]

private theorem pullbackAlongActionComparison_naturality (f : X ⟶ Y) :
    pullback.map (pullback.fst q p) _ (pullback.fst q p) _ (𝟙 _)
          ((Over.pullback (pullback.snd q p)).map f).left (𝟙 _) (by simp) (by simp) ≫
        pullbackAlongActionComparison (p := p) q Y =
      pullbackAlongActionComparison (p := p) q X ≫
        pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') f.left (𝟙 S)
          (by simp) (by simp) := by
  apply pullback.hom_ext <;>
    simp [pullbackAlongActionComparison, pullbackAlongObj, Over.pullback_map_left]

/-- Base change of a descent datum along an arbitrary morphism $`q : T \longrightarrow S`. If
{lean}`D` acts on $`X \longrightarrow S'` relative to $`p : S' \longrightarrow S`, then
{lean}`D.pullbackAlong q` acts on $`X \times_{S'} (T \times_S S') \longrightarrow T \times_S S'`
relative to the base change of {lean}`p` to {lean}`T`. -/
noncomputable def pullbackAlong (D : DescentDatum p X) :
    DescentDatum (pullback.fst q p) (pullbackAlongObj (p := p) q X) where
  act := pullback.lift (pullbackAlongActionComparison (p := p) q X ≫ D.act)
    (pullback.fst _ _) <| by simp
  act_hom := by simp
  lift_act := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullbackAlongNormalizationComparison, Category.assoc, D.lift_act,
        Category.comp_id, Category.id_comp]
    · simp
  act_assoc := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      -- Compare both sides with the original twice-iterated action space, where `D.act_assoc`
      -- applies directly.
      rw [← Category.assoc, pullbackAlongActionAssocComparison_act, Category.assoc, D.act_assoc,
        ← Category.assoc, ← pullbackAlongActionAssocComparison_snd, Category.assoc]
    · simp

/-- The underlying map of the base-changed action, followed by the projection to {lean}`X`, is the
original action applied after forgetting the base-change coordinates. -/
@[reassoc (attr := simp)]
theorem pullbackAlong_act_fst (D : DescentDatum p X) :
    (D.pullbackAlong q).act ≫ pullback.fst X.hom (pullback.snd q p) =
      pullbackAlongActionComparison (p := p) q X ≫ D.act :=
  pullback.lift_fst _ _ _

/-- The base-changed action moves a point into the fibre over its first
$`T \times_S S'`-coordinate. -/
@[reassoc (attr := simp)]
theorem pullbackAlong_act_snd (D : DescentDatum p X) :
    (D.pullbackAlong q).act ≫ pullback.snd X.hom (pullback.snd q p) = pullback.fst _ _ :=
  pullback.lift_snd _ _ _

/-- The carrier $`X \times_{S'} (T \times_S S')` of the base-changed datum is the base change of
{lean}`X` along $`q : T \longrightarrow S`, through its projection to {lean}`X`. -/
theorem isPullback_pullbackAlongObj (X : Over S') :
    IsPullback (pullback.fst X.hom (pullback.snd q p))
      ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p) (X.hom ≫ p) q :=
  (IsPullback.of_hasPullback X.hom (pullback.snd q p)).paste_vert
    (IsPullback.of_hasPullback q p).flip

/-- The action space of the base-changed datum is the base change of the action space
$`S' \times_S X` along $`q : T \longrightarrow S`, through {name}`pullbackAlongActionComparison`. -/
theorem isPullback_pullbackAlongActionComparison (X : Over S') :
    IsPullback (pullbackAlongActionComparison (p := p) q X)
      (pullback.snd _ _ ≫ (pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p)
      (pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p) q := by
  -- Writing `S'_T = T ×_S S'` and `X_T` for the carrier, the action space is `S'_T ×_T X_T`. Its
  -- projections to `S'` and `X_T` exhibit it as `S' ×_S X_T`, and hence as the base change of
  -- `S' ×_S X ⟶ X` along `X_T ⟶ X`.
  have hout : IsPullback
      (pullback.fst (pullback.fst q p) ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p) ≫
        pullback.snd q p)
      (pullback.snd (pullback.fst q p) ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p))
      p (pullback.fst X.hom (pullback.snd q p) ≫ X.hom ≫ p) := by
    have := (IsPullback.of_hasPullback (pullback.fst q p)
      ((pullbackAlongObj (p := p) q X).hom ≫ pullback.fst q p)).paste_horiz
        (IsPullback.of_hasPullback q p).flip
    rwa [← (isPullback_pullbackAlongObj q X).w] at this
  have hleft := IsPullback.of_right (by rwa [← pullbackAlongActionComparison_fst] at hout)
    (pullbackAlongActionComparison_snd q X) (IsPullback.of_hasPullback p (X.hom ≫ p))
  simpa only [Category.assoc] using hleft.paste_vert (isPullback_pullbackAlongObj q X)

variable {q}

/-- Base change of a morphism of descent data. -/
noncomputable def Hom.pullbackAlong {D : DescentDatum p X} {E : DescentDatum p Y} (f : Hom D E)
    (q : T ⟶ S) : Hom (D.pullbackAlong q) (E.pullbackAlong q) where
  hom := (Over.pullback (pullback.snd q p)).map f.hom
  map_act := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackAlong_act_fst]
      rw [← Category.assoc, pullbackAlongActionComparison_naturality, Category.assoc, f.map_act]
      have hm : ((Over.pullback (pullback.snd q p)).map f.hom).left ≫
          pullback.fst Y.hom (pullback.snd q p) =
          pullback.fst X.hom (pullback.snd q p) ≫ f.hom.left := by simp
      rw [hm, pullbackAlong_act_fst_assoc]
    · simp

/-- The underlying morphism of the base-changed morphism is obtained by pullback in {name}`Over`. -/
@[simp]
theorem Hom.pullbackAlong_hom {D : DescentDatum p X} {E : DescentDatum p Y} (f : Hom D E)
    (q : T ⟶ S) : (f.pullbackAlong q).hom = (Over.pullback (pullback.snd q p)).map f.hom :=
  (rfl)

/-- Base change preserves morphisms of descent data whose underlying morphism is an isomorphism. -/
instance Hom.isIso_pullbackAlong_hom {D : DescentDatum p X} {E : DescentDatum p Y} (f : Hom D E)
    [IsIso f.hom] (q : T ⟶ S) : IsIso (f.pullbackAlong q).hom := by
  rw [Hom.pullbackAlong_hom]
  infer_instance

/-- Base change preserves identity morphisms of descent data. -/
@[simp]
theorem Hom.pullbackAlong_id (D : DescentDatum p X) (q : T ⟶ S) :
    (Hom.id D).pullbackAlong q = Hom.id (D.pullbackAlong q) :=
  Hom.ext ((Over.pullback (pullback.snd q p)).map_id X)

/-- Base change preserves composition of morphisms of descent data. -/
@[simp]
theorem Hom.pullbackAlong_comp {D : DescentDatum p X} {E : DescentDatum p Y}
    {F : DescentDatum p Z} (g : Hom E F) (f : Hom D E) (q : T ⟶ S) :
    (g.comp f).pullbackAlong q = (g.pullbackAlong q).comp (f.pullbackAlong q) :=
  Hom.ext ((Over.pullback (pullback.snd q p)).map_comp f.hom g.hom)

end Pullback

variable (p) in
/-- The canonical descent datum on the base change $`X \times_S S'` of an object {lean}`X` over
{lean}`S`: a point $`s` of {lean}`S'` acts by $`s \cdot (x, s_0) = (x, s)`. -/
noncomputable def baseChange (X : Over S) : DescentDatum p ((Over.pullback p).obj X) where
  act := pullback.lift (pullback.snd _ _ ≫ pullback.fst X.hom p) (pullback.fst _ _) <| by
    simp [pullback.condition]
  act_hom := by simp
  lift_act := by refine pullback.hom_ext ?_ ?_ <;> simp
  act_assoc := by refine pullback.hom_ext ?_ ?_ <;> simp

variable (p) in
/-- The canonical action keeps the point of {lean}`X`: $`s \cdot (x, s_0)` has first coordinate
$`x`. -/
@[reassoc (attr := simp)]
theorem baseChange_act_fst (X : Over S) :
    (baseChange p X).act ≫ pullback.fst X.hom p =
      pullback.snd _ _ ≫ pullback.fst X.hom p := by
  simp [baseChange]

variable (p) in
/-- The canonical action moves into the fibre over $`s`: $`s \cdot (x, s_0)` has second coordinate
$`s`. -/
@[reassoc (attr := simp)]
theorem baseChange_act_snd (X : Over S) :
    (baseChange p X).act ≫ pullback.snd X.hom p = pullback.fst _ _ := by
  simp [baseChange]

/-- A morphism {lean}`f` of descent data from the canonical descent datum on $`X_0 \times_S S'`
intertwines the actions: for a point $`y = (x, s_0)` of $`X_0 \times_S S'` and a point {lean}`c` of
{lean}`S'`, $`c \cdot f y = f (x, c)`. -/
theorem Hom.lift_comp_act {X : Over S'} {X₀ : Over S} {D : DescentDatum p X}
    (f : Hom (baseChange p X₀) D) {Z : C} (c : Z ⟶ S') (y : Z ⟶ pullback X₀.hom p)
    (h : c ≫ p = (y ≫ f.hom.left) ≫ X.hom ≫ p) :
    pullback.lift c (y ≫ f.hom.left) h ≫ D.act =
      pullback.lift (y ≫ pullback.fst X₀.hom p) c
        (by rw [Category.assoc, pullback.condition, h]; simp) ≫ f.hom.left := by
  have : pullback.lift c (y ≫ f.hom.left) h =
      pullback.lift c y (by simpa using h) ≫
        pullback.map p (((Over.pullback p).obj X₀).hom ≫ p) p (X.hom ≫ p) (𝟙 S') f.hom.left
          (𝟙 S) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [this, Category.assoc, f.map_act, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- A morphism {lean}`f` of descent data to the canonical descent datum on $`X_0 \times_S S'`,
followed by the projection to {lean}`X₀`, is invariant under the action: $`f (c \cdot y)` and
$`f(y)` have the same image in {lean}`X₀`. -/
theorem Hom.lift_act_comp_fst {X : Over S'} {X₀ : Over S} {D : DescentDatum p X}
    (f : Hom D (baseChange p X₀)) {Z : C} (c : Z ⟶ S') (y : Z ⟶ X.left)
    (h : c ≫ p = y ≫ X.hom ≫ p) :
    pullback.lift c y h ≫ D.act ≫ f.hom.left ≫ pullback.fst X₀.hom p =
      y ≫ f.hom.left ≫ pullback.fst X₀.hom p := by
  rw [← f.map_act_assoc, baseChange_act_fst]
  simp

variable (p) in
/-- The morphism of canonical descent data induced by a morphism $`f : X \longrightarrow Y` over
{lean}`S`: its underlying morphism over {lean}`S'` is the base change $`(x, s) \mapsto (f x, s)`. -/
noncomputable def baseChangeHom {X Y : Over S} (f : X ⟶ Y) :
    Hom (baseChange p X) (baseChange p Y) where
  hom := (Over.pullback p).map f
  map_act := by refine pullback.hom_ext ?_ ?_ <;> simp

variable (p) in
/-- The underlying morphism of {lean}`baseChangeHom p f` is the base change of {lean}`f`. -/
@[simp]
theorem baseChangeHom_hom {X Y : Over S} (f : X ⟶ Y) :
    (baseChangeHom p f).hom = (Over.pullback p).map f :=
  (rfl)

variable (p) in
/-- {name}`baseChangeHom` preserves identities. -/
@[simp]
theorem baseChangeHom_id (X : Over S) : baseChangeHom p (𝟙 X) = Hom.id (baseChange p X) :=
  Hom.ext ((Over.pullback p).map_id X)

variable (p) in
/-- {name}`baseChangeHom` preserves composition of morphisms. -/
@[simp]
theorem baseChangeHom_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseChangeHom p (f ≫ g) = (baseChangeHom p g).comp (baseChangeHom p f) :=
  Hom.ext ((Over.pullback p).map_comp f g)

variable (p) in
/-- The base change $`X \times_S S' \longrightarrow Y \times_S S'` of a morphism
$`f : X \longrightarrow Y` over {lean}`S` is the pullback of {lean}`f` along the projection
$`Y \times_S S' \longrightarrow Y`. -/
theorem isPullback_baseChangeHom {X Y : Over S} (f : X ⟶ Y) :
    IsPullback (baseChangeHom p f).hom.left (pullback.fst X.hom p) (pullback.fst Y.hom p)
      f.left :=
  IsPullback.of_right (by simpa using (IsPullback.of_hasPullback X.hom p).flip) (by simp)
    (IsPullback.of_hasPullback Y.hom p).flip

section OverMapActionComparison

variable {T : C} (q : T ⟶ S) (W : Over T)

/-- The comparison from the action space of $`W \times_S S'`, for {lean}`W` over {lean}`T` viewed
over {lean}`S` through {lean}`q`, to the action space of $`W \times_T (T \times_S S')`. On points it
sends $`(s, (w, s_0))` to $`((\pi w, s), (w, (\pi w, s_0)))`, where $`\pi : W \longrightarrow T`. -/
private noncomputable def overMapActionComparison :
    pullback p (((Over.pullback p).obj ((Over.map q).obj W)).hom ≫ p) ⟶
      pullback (pullback.fst q p)
        (((Over.pullback (pullback.fst q p)).obj W).hom ≫ pullback.fst q p) :=
  pullback.lift
    (pullback.lift (pullback.snd _ _ ≫ pullback.fst _ _ ≫ W.hom) (pullback.fst _ _) (by
      simp only [Over.pullback_obj_left, Over.map_obj_left, Over.pullback_obj_hom,
        Over.map_obj_hom, Category.assoc]
      rw [pullback.condition (f := W.hom ≫ q) (g := p)]
      exact pullback.condition.symm))
    (pullback.snd _ _ ≫ (pullbackRightPullbackFstIso q p W.hom).inv) (by simp)

/-- The comparison {name}`overMapActionComparison` intertwines the canonical actions on
$`W \times_S S'` and on $`W \times_T (T \times_S S')`, through the identification of these two
objects. -/
private theorem overMapActionComparison_act :
    overMapActionComparison (p := p) q W ≫ (baseChange (pullback.fst q p) W).act =
      (baseChange p ((Over.map q).obj W)).act ≫ (pullbackRightPullbackFstIso q p W.hom).inv := by
  refine pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_) <;>
    simp [overMapActionComparison, baseChange]

end OverMapActionComparison

section OfPullbackAlong

variable {T : C} {q : T ⟶ S} {X : Over S'} {D : DescentDatum p X} {Y₀ : Over T}

/-- A morphism of descent data after base change along $`q : T \longrightarrow S` gives one before
base change. If {lean}`f` is a morphism from the canonical descent datum on
$`Y_0 \times_T (T \times_S S')` to the base change {lean}`D.pullbackAlong q`, then
$`Y_0 \times_S S' \cong Y_0 \times_T (T \times_S S')`, followed by {lean}`f` and the projection of
$`X \times_{S'} (T \times_S S')` to {lean}`X`, is a morphism of descent data relative to {lean}`p`
from the canonical descent datum on $`Y_0 \times_S S'`, with {lean}`Y₀` viewed over {lean}`S`
through {lean}`q`, to {lean}`D`. -/
noncomputable def Hom.ofPullbackAlong
    (f : Hom (baseChange (pullback.fst q p) Y₀) (D.pullbackAlong q)) :
    Hom (baseChange p ((Over.map q).obj Y₀)) D where
  hom := Over.homMk ((pullbackRightPullbackFstIso q p Y₀.hom).inv ≫ f.hom.left ≫
    pullback.fst X.hom (pullback.snd q p)) (by
      simp [pullback.condition, dsimp% Over.w_assoc f.hom])
  map_act := by
    -- The action space of `Y₀ ×_S S'` maps to that of `Y₀ ×_T (T ×_S S')`, compatibly with the
    -- canonical actions; `f` intertwines the latter with the action of `D.pullbackAlong q`, which
    -- is the action of `D` after projecting to `X`.
    have key₂ : overMapActionComparison (p := p) q Y₀ ≫
        pullback.map _ _ _ _ (𝟙 _) f.hom.left (𝟙 _) (by simp)
          (by simp [dsimp% Over.w_assoc f.hom]) ≫ pullbackAlongActionComparison q X =
        pullback.map p _ p (X.hom ≫ p) (𝟙 S') ((pullbackRightPullbackFstIso q p Y₀.hom).inv ≫
          f.hom.left ≫ pullback.fst X.hom (pullback.snd q p)) (𝟙 S) (by simp)
          (by simp [pullback.condition_assoc, dsimp% Over.w_assoc f.hom]) := by
      refine pullback.hom_ext ?_ ?_ <;>
        simp [overMapActionComparison, pullbackAlongActionComparison]
    simp only [Over.homMk_left]
    rw [reassoc_of% (overMapActionComparison_act (p := p) q Y₀).symm, ← f.map_act_assoc,
      pullbackAlong_act_fst, ← key₂]
    simp only [Category.assoc]

/-- The left component of the underlying morphism of {lean}`Hom.ofPullbackAlong f`. -/
@[simp]
theorem Hom.ofPullbackAlong_hom_left
    (f : Hom (baseChange (pullback.fst q p) Y₀) (D.pullbackAlong q)) :
    f.ofPullbackAlong.hom.left = (pullbackRightPullbackFstIso q p Y₀.hom).inv ≫ f.hom.left ≫
      pullback.fst X.hom (pullback.snd q p) :=
  (rfl)

end OfPullbackAlong

section ArrowIso

variable {T T' : C} {q : T' ⟶ T} (e : Arrow.mk p ≅ Arrow.mk q) {X Y : Over S'}

/-- The comparison from the action space of a datum transported along
{lean}`e : Arrow.mk p ≅ Arrow.mk q` to the original action space. On points it sends $`(t, x)` to
$`(e^{-1} t, x)`. -/
noncomputable def transportArrowActionComparison (X : Over S') :
    pullback q (((Over.map e.hom.left).obj X).hom ≫ q) ⟶ pullback p (X.hom ≫ p) :=
  pullback.map q (((Over.map e.hom.left).obj X).hom ≫ q) p (X.hom ≫ p) e.inv.left (𝟙 X.left)
    e.inv.right (Arrow.w_mk_right e.inv).symm (by simp)

/-- The action-space comparison for transport moves the point of {lean}`T'` to {lean}`S'` along
$`e^{-1}`. -/
@[reassoc (attr := simp)]
theorem transportArrowActionComparison_fst (X : Over S') :
    transportArrowActionComparison e X ≫ pullback.fst p (X.hom ≫ p) =
      pullback.fst _ _ ≫ e.inv.left :=
  pullback.lift_fst _ _ _

/-- The action-space comparison for transport preserves the point of {lean}`X`. -/
@[reassoc (attr := simp)]
theorem transportArrowActionComparison_snd (X : Over S') :
    transportArrowActionComparison e X ≫ pullback.snd p (X.hom ≫ p) = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The action-space comparison for transport is an isomorphism, being the map of pullbacks
induced by isomorphisms. -/
instance isIso_transportArrowActionComparison (X : Over S') :
    IsIso (transportArrowActionComparison e X) := by
  -- The identity of `X.left` appears with the source `((Over.map e.hom.left).obj X).left`, which
  -- instance search does not unfold.
  have : IsIso (𝟙 X.left : ((Over.map e.hom.left).obj X).left ⟶ X.left) := IsIso.id _
  unfold transportArrowActionComparison
  infer_instance

/-- The transport of a descent datum along an isomorphism of arrows
{lean}`e : Arrow.mk p ≅ Arrow.mk q`. If {lean}`D` acts on $`X \longrightarrow S'` relative to
$`p : S' \longrightarrow S`, then {lean}`D.transportArrow e` acts on
$`X \longrightarrow S' \cong T'` relative to $`q : T' \longrightarrow T`, by
$`t \cdot x = e^{-1} t \cdot x`. -/
noncomputable def transportArrow (D : DescentDatum p X) :
    DescentDatum q ((Over.map e.hom.left).obj X) where
  act := transportArrowActionComparison e X ≫ D.act
  act_hom := by simp
  lift_act := by
    refine Eq.trans ?_ D.lift_act
    rw [← Category.assoc]
    congr 1
    ext <;> simp
  act_assoc := by
    dsimp only [Over.map_obj_left, Over.map_obj_hom]
    -- Compare both sides with the original twice-iterated action space, where `D.act_assoc`
    -- applies directly.
    have key := pullback.map q (pullback.fst q ((X.hom ≫ e.hom.left) ≫ q) ≫ q)
      p (pullback.fst p (X.hom ≫ p) ≫ p) e.inv.left (transportArrowActionComparison e X)
      e.inv.right (Arrow.w_mk_right e.inv).symm (by simp) ≫= D.act_assoc
    simp only [← Category.assoc] at key ⊢
    convert key using 2 <;> refine pullback.hom_ext ?_ ?_ <;> simp

/-- The transported action is the original action after moving the point of {lean}`T'` to {lean}`S'`
along $`e^{-1}`: $`t \cdot x = e^{-1} t \cdot x`. -/
theorem transportArrow_act (D : DescentDatum p X) :
    (D.transportArrow e).act = transportArrowActionComparison e X ≫ D.act :=
  (rfl)

/-- The transport of a morphism of descent data along an isomorphism of arrows. -/
noncomputable def Hom.transportArrow {D : DescentDatum p X} {E : DescentDatum p Y} (f : Hom D E) :
    Hom (D.transportArrow e) (E.transportArrow e) where
  hom := (Over.map e.hom.left).map f.hom
  map_act := by
    rw [transportArrow_act, transportArrow_act, Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) f.map_act)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext <;> simp

/-- The underlying morphism of the transport of a morphism of descent data along an isomorphism of
arrows. -/
@[simp]
theorem Hom.transportArrow_hom {D : DescentDatum p X} {E : DescentDatum p Y} (f : Hom D E) :
    (f.transportArrow e).hom = (Over.map e.hom.left).map f.hom :=
  (rfl)

/-- Transport along an isomorphism of arrows preserves identity morphisms of descent data. -/
@[simp]
theorem Hom.transportArrow_id (D : DescentDatum p X) :
    (Hom.id D).transportArrow e = Hom.id (D.transportArrow e) :=
  Hom.ext ((Over.map e.hom.left).map_id X)

/-- Transport along an isomorphism of arrows preserves composition of morphisms of descent
data. -/
@[simp]
theorem Hom.transportArrow_comp {Z : Over S'} {D : DescentDatum p X} {E : DescentDatum p Y}
    {F : DescentDatum p Z} (g : Hom E F) (f : Hom D E) :
    (g.comp f).transportArrow e = (g.transportArrow e).comp (f.transportArrow e) :=
  Hom.ext ((Over.map e.hom.left).map_comp f.hom g.hom)

/-- Transport along an isomorphism of arrows preserves isomorphisms of descent data. -/
instance Hom.isIso_transportArrow_hom {D : DescentDatum p X} {E : DescentDatum p Y}
    (f : Hom D E) [IsIso f.hom] : IsIso (f.transportArrow e).hom := by
  rw [Hom.transportArrow_hom]
  infer_instance

/-- Transporting a descent datum along {lean}`e` and back along {lean}`e.symm` gives back the
original datum: the identity of {lean}`X` is an isomorphism of descent data. -/
noncomputable def transportArrowSymmHom (D : DescentDatum p X) :
    Hom ((D.transportArrow e).transportArrow e.symm) D where
  hom := (Over.isoMk (f := (Over.map e.symm.hom.left).obj ((Over.map e.hom.left).obj X)) (g := X)
    (Iso.refl X.left) (by simp)).hom
  map_act := by
    rw [transportArrow_act, transportArrow_act]
    simp only [Over.isoMk_hom_left, Iso.refl_hom]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (Category.comp_id _).symm)
    congr 1
    ext <;> simp [transportArrowActionComparison]

/-- The left component of {name}`transportArrowSymmHom` is the identity. -/
@[simp]
theorem transportArrowSymmHom_hom_left (D : DescentDatum p X) :
    (transportArrowSymmHom e D).hom.left = 𝟙 X.left :=
  (rfl)

/-- The round-trip comparison {name}`transportArrowSymmHom` is an isomorphism of descent data. -/
instance isIso_transportArrowSymmHom_hom (D : DescentDatum p X) :
    IsIso (transportArrowSymmHom e D).hom := by
  rw [transportArrowSymmHom]
  infer_instance

/-- Transport along an isomorphism of arrows {lean}`e : Arrow.mk p ≅ Arrow.mk q` takes canonical
descent data to canonical descent data: for {lean}`Y₀` over {lean}`S`, the base change of
$`Y_0 \longrightarrow S \cong T` along {lean}`q` is isomorphic, as a descent datum, to the transport
of the base change of {lean}`Y₀` along {lean}`p`. -/
noncomputable def baseChangeTransportArrowHom (Y₀ : Over S) :
    Hom (baseChange q ((Over.map e.hom.right).obj Y₀)) ((baseChange p Y₀).transportArrow e) where
  hom := (Over.isoMk (asIso (pullback.map (Y₀.hom ≫ e.hom.right) q Y₀.hom p (𝟙 Y₀.left)
    e.inv.left e.inv.right (by simp) (Arrow.w_mk_right e.inv).symm)) (by simp)).hom
  map_act := by
    rw [transportArrow_act]
    refine pullback.hom_ext ?_ ?_ <;> simp [baseChange, transportArrowActionComparison]

/-- The left component of {name}`baseChangeTransportArrowHom` is the induced map of pullbacks. -/
@[simp]
theorem baseChangeTransportArrowHom_hom_left (Y₀ : Over S) :
    (baseChangeTransportArrowHom e Y₀).hom.left =
      pullback.map (Y₀.hom ≫ e.hom.right) q Y₀.hom p (𝟙 Y₀.left) e.inv.left e.inv.right
        (by simp) (Arrow.w_mk_right e.inv).symm :=
  (rfl)

/-- The comparison {name}`baseChangeTransportArrowHom` is an isomorphism of descent data. -/
instance isIso_baseChangeTransportArrowHom_hom (Y₀ : Over S) :
    IsIso (baseChangeTransportArrowHom e Y₀).hom := by
  rw [baseChangeTransportArrowHom]
  infer_instance

/-- *Effectivity is invariant under isomorphisms of arrows.* If the transport of {lean}`D` along
{lean}`e : Arrow.mk p ≅ Arrow.mk q` is isomorphic to the canonical descent datum on the base change
of {lean}`Y₀` along {lean}`q`, then {lean}`D` is isomorphic to the canonical descent datum on the
base change of $`Y_0 \longrightarrow T \cong S` along {lean}`p`. -/
theorem exists_baseChange_hom_isIso_of_transportArrow (D : DescentDatum p X) {Y₀ : Over T}
    (f : Hom (baseChange q Y₀) (D.transportArrow e)) [IsIso f.hom] :
    ∃ g : Hom (baseChange p ((Over.map e.inv.right).obj Y₀)) D, IsIso g.hom :=
  ⟨(transportArrowSymmHom e D).comp ((f.transportArrow e.symm).comp
    (baseChangeTransportArrowHom e.symm Y₀)), by simp only [Hom.comp_hom]; infer_instance⟩

end ArrowIso

section OverBaseChange

variable {X₀ : Over S} {Z : Over S'} {D : DescentDatum p Z} (f : Hom D (baseChange p X₀))

/-- A morphism of descent data to a canonical descent datum lies over {lean}`S'`. -/
@[reassoc (attr := simp)]
theorem Hom.hom_left_snd : f.hom.left ≫ pullback.snd X₀.hom p = Z.hom :=
  Over.w f.hom

/-- The comparison from the action space of {lean}`D.overBaseChange f` to the action space of
{lean}`D`. On points it sends $`((x_0, s), z)`, with $`x_0` the image of $`z` in {lean}`X₀`, to
$`(s, z)`. -/
noncomputable def overBaseChangeActionComparison :
    pullback (pullback.fst X₀.hom p) (f.hom.left ≫ pullback.fst X₀.hom p) ⟶
      pullback p (Z.hom ≫ p) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd X₀.hom p) (pullback.snd _ _) <| by
    rw [Category.assoc, ← pullback.condition, pullback.condition_assoc, Category.assoc,
      ← f.hom_left_snd]
    simp [pullback.condition]

/-- The comparison keeps the {lean}`S'`-coordinate of the point $`(x_0, s)` of $`X_0 \times_S S'`.
-/
@[reassoc (attr := simp)]
theorem overBaseChangeActionComparison_fst :
    overBaseChangeActionComparison f ≫ pullback.fst p (Z.hom ≫ p) =
      pullback.fst _ _ ≫ pullback.snd X₀.hom p :=
  pullback.lift_fst _ _ _

/-- The comparison keeps the point of {lean}`Z`. -/
@[reassoc (attr := simp)]
theorem overBaseChangeActionComparison_snd :
    overBaseChangeActionComparison f ≫ pullback.snd p (Z.hom ≫ p) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- A descent datum {lean}`D` relative to $`p : S' \longrightarrow S`, together with a morphism
{lean}`f` of descent data to the canonical descent datum on a base change $`X_0 \times_S S'`, is a
descent datum on {lean}`Z` over $`X_0 \times_S S'` relative to the base change
$`X_0 \times_S S' \longrightarrow X_0` of {lean}`p`. A point $`(x_0, s)` acts on a point $`z` over
$`(x_0, s_0)` by $`(x_0, s) \cdot z = s \cdot z`. -/
noncomputable def overBaseChange : DescentDatum (pullback.fst X₀.hom p) (Over.mk f.hom.left) where
  act := overBaseChangeActionComparison f ≫ D.act
  act_hom := by
    dsimp only [Over.mk_hom]
    rw [Category.assoc, ← f.map_act]
    refine pullback.hom_ext ?_ ?_
    · simp [pullback.condition]
    · simp
  lift_act := by
    refine Eq.trans ?_ D.lift_act
    rw [← Category.assoc]
    congr 1
    ext <;> simp
  act_assoc := by
    dsimp only [Over.mk_hom, Over.mk_left]
    -- Compare both sides with the twice-iterated action space of `D`, where `D.act_assoc`
    -- applies directly.
    have key := pullback.lift
      (pullback.fst (pullback.fst X₀.hom p)
        (pullback.fst (pullback.fst X₀.hom p) (f.hom.left ≫ pullback.fst X₀.hom p) ≫
          pullback.fst X₀.hom p) ≫ pullback.snd X₀.hom p)
      (pullback.snd _ _ ≫ overBaseChangeActionComparison f) (by
        simp only [Category.assoc, overBaseChangeActionComparison_fst_assoc,
          ← pullback.condition]
        simpa only [Category.assoc] using pullback.condition_assoc (f := pullback.fst X₀.hom p)
          (g := pullback.fst (pullback.fst X₀.hom p) (f.hom.left ≫ pullback.fst X₀.hom p) ≫
            pullback.fst X₀.hom p) X₀.hom) ≫= D.act_assoc
    simp only [← Category.assoc] at key ⊢
    convert key using 2 <;> refine pullback.hom_ext ?_ ?_ <;> simp

/-- The action of {lean}`D.overBaseChange f` is the action of {lean}`D` after forgetting the
{lean}`X₀`-coordinate: $`(x_0, s) \cdot z = s \cdot z`. -/
theorem overBaseChange_act :
    (D.overBaseChange f).act = overBaseChangeActionComparison f ≫ D.act :=
  (rfl)

variable {f}

/-- A morphism of descent data from a canonical descent datum to {lean}`D.overBaseChange f`,
relative to $`X_0 \times_S S' \longrightarrow X_0`, gives a morphism of descent data from a
canonical descent datum to {lean}`D`, relative to {lean}`p`: if {lean}`W` lies over {lean}`X₀`, then
$`W \times_{X_0} (X_0 \times_S S') = W \times_S S'`. -/
noncomputable def Hom.ofOverBaseChange {W : Over X₀.left}
    (h : Hom (baseChange (pullback.fst X₀.hom p) W) (D.overBaseChange f)) :
    Hom (baseChange p (Over.mk (W.hom ≫ X₀.hom))) D where
  hom := Over.homMk ((pullbackRightPullbackFstIso X₀.hom p W.hom).inv ≫ h.hom.left) <| by
    have hh : h.hom.left ≫ f.hom.left = pullback.snd W.hom (pullback.fst X₀.hom p) := Over.w h.hom
    rw [← f.hom_left_snd, Category.assoc, reassoc_of% hh]
    simp
  map_act := by
    have h1 := congrArg (overMapActionComparison (p := p) X₀.hom W ≫ ·) h.map_act
    rw [overBaseChange_act, reassoc_of% overMapActionComparison_act, Category.assoc] at h1
    -- `Over.mk (W.hom ≫ X₀.hom)` is `(Over.map X₀.hom).obj W` up to definitional unfolding.
    refine Eq.trans ?_ h1
    simp only [← Category.assoc]
    congr 1
    refine pullback.hom_ext ?_ ?_ <;> simp [overMapActionComparison]

/-- The underlying morphism of {lean}`Hom.ofOverBaseChange h` is that of {lean}`h`, through the
identification $`W \times_S S' = W \times_{X_0} (X_0 \times_S S')`. -/
@[simp]
theorem Hom.ofOverBaseChange_hom_left {W : Over X₀.left}
    (h : Hom (baseChange (pullback.fst X₀.hom p) W) (D.overBaseChange f)) :
    (Hom.ofOverBaseChange h).hom.left =
      (pullbackRightPullbackFstIso X₀.hom p W.hom).inv ≫ h.hom.left :=
  (rfl)

/-- {name}`Hom.ofOverBaseChange` preserves isomorphisms of descent data. -/
instance Hom.isIso_ofOverBaseChange_hom {W : Over X₀.left}
    (h : Hom (baseChange (pullback.fst X₀.hom p) W) (D.overBaseChange f)) [IsIso h.hom] :
    IsIso (Hom.ofOverBaseChange h).hom := by
  suffices IsIso ((Over.forget S').map (Hom.ofOverBaseChange h).hom) from
    isIso_of_reflects_iso _ (Over.forget S')
  rw [Over.forget_map, Hom.ofOverBaseChange_hom_left]
  infer_instance

/-- The morphism {lean}`Hom.ofOverBaseChange h` lies over $`X_0 \times_S S'`: followed by {lean}`f`,
it is the base change of the structure morphism $`W \longrightarrow X_0`. -/
theorem Hom.comp_ofOverBaseChange {W : Over X₀.left}
    (h : Hom (baseChange (pullback.fst X₀.hom p) W) (D.overBaseChange f)) :
    f.comp (Hom.ofOverBaseChange h) =
      baseChangeHom p (Over.homMk W.hom : Over.mk (W.hom ≫ X₀.hom) ⟶ X₀) := by
  have hh : h.hom.left ≫ f.hom.left = pullback.snd W.hom (pullback.fst X₀.hom p) := Over.w h.hom
  ext
  refine pullback.hom_ext ?_ ?_ <;> simp [-Hom.hom_left_snd, reassoc_of% hh, ← pullback.condition]

end OverBaseChange

section Map

variable {D : Type*} [Category* D] [HasPullbacks D] (L : C ⥤ D)
  [PreservesLimitsOfShape WalkingCospan L] {X Y : Over S'}

/-- Action-space comparison isomorphism for a pullback-preserving functor {lean}`L : C ⥤ D`. -/
noncomputable def mapActionIso (p : S' ⟶ S) (X : Over S') :
    pullback (L.map p) (L.map X.hom ≫ L.map p) ≅ L.obj (pullback p (X.hom ≫ p)) :=
  (pullback.congrHom rfl (L.map_comp X.hom p)).symm ≪≫
    (PreservesPullback.iso L p (X.hom ≫ p)).symm

/-- The action-space comparison for {lean}`L` commutes with the first projection. -/
@[reassoc (attr := simp)]
theorem mapActionIso_hom_fst (p : S' ⟶ S) (X : Over S') :
    (mapActionIso L p X).hom ≫ L.map (pullback.fst p (X.hom ≫ p)) =
      pullback.fst (L.map p) (L.map X.hom ≫ L.map p) := by
  simp [mapActionIso]

/-- The action-space comparison for {lean}`L` commutes with the second projection. -/
@[reassoc (attr := simp)]
theorem mapActionIso_hom_snd (p : S' ⟶ S) (X : Over S') :
    (mapActionIso L p X).hom ≫ L.map (pullback.snd p (X.hom ≫ p)) =
      pullback.snd (L.map p) (L.map X.hom ≫ L.map p) := by
  simp [mapActionIso]

/-- The inverse action-space comparison for {lean}`L` commutes with the first projection. -/
@[reassoc (attr := simp)]
theorem mapActionIso_inv_fst (p : S' ⟶ S) (X : Over S') :
    (mapActionIso L p X).inv ≫ pullback.fst (L.map p) (L.map X.hom ≫ L.map p) =
      L.map (pullback.fst p (X.hom ≫ p)) := by
  simp [mapActionIso]

/-- The inverse action-space comparison for {lean}`L` commutes with the second projection. -/
@[reassoc (attr := simp)]
theorem mapActionIso_inv_snd (p : S' ⟶ S) (X : Over S') :
    (mapActionIso L p X).inv ≫ pullback.snd (L.map p) (L.map X.hom ≫ L.map p) =
      L.map (pullback.snd p (X.hom ≫ p)) := by
  simp [mapActionIso]

/-- Naturality of {lean}`(mapActionIso L p _).inv` in morphisms $`g : X \longrightarrow Y` over
{lean}`S'`. -/
@[reassoc]
theorem mapActionIso_inv_naturality (p : S' ⟶ S) (g : X ⟶ Y) :
    L.map (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') g.left (𝟙 S) (by simp) (by simp)) ≫
        (mapActionIso L p Y).inv =
      (mapActionIso L p X).inv ≫
        pullback.map (L.map p) (L.map X.hom ≫ L.map p) (L.map p) (L.map Y.hom ≫ L.map p)
          (𝟙 (L.obj S')) (L.map g.left) (𝟙 (L.obj S)) (by simp)
          (by rw [Category.comp_id, ← L.map_comp_assoc, Over.w]) := by
  refine pullback.hom_ext ?_ ?_ <;>
    · simp only [Category.assoc, mapActionIso_inv_fst, mapActionIso_inv_snd, ← L.map_comp]
      simp

/-- Naturality of {lean}`(mapActionIso L p _).hom` in morphisms $`g : X \longrightarrow Y` over
{lean}`S'`. -/
@[reassoc]
theorem mapActionIso_hom_naturality (p : S' ⟶ S) (g : X ⟶ Y) :
    pullback.map (L.map p) (L.map X.hom ≫ L.map p) (L.map p) (L.map Y.hom ≫ L.map p)
        (𝟙 (L.obj S')) (L.map g.left) (𝟙 (L.obj S)) (by simp)
        (by rw [Category.comp_id, ← L.map_comp_assoc, Over.w]) ≫
      (mapActionIso L p Y).hom =
    (mapActionIso L p X).hom ≫
      L.map (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') g.left (𝟙 S) (by simp) (by simp)) := by
  refine (cancel_mono (mapActionIso L p Y).inv).mp ?_
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, mapActionIso_inv_naturality,
    Iso.hom_inv_id_assoc]

/-- Comparison isomorphism for the iterated pullback used in {forward}`DescentDatum.map`'s
associativity check. -/
private noncomputable def mapIteratedActionIso (p : S' ⟶ S) (X : Over S') :
    pullback (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p) ≅
      L.obj (pullback p (pullback.fst p (X.hom ≫ p) ≫ p)) :=
  asIso (pullback.map _ _ _ _ (𝟙 (L.obj S')) (mapActionIso L p X).hom (𝟙 (L.obj S))
      (by simp) (by rw [Category.comp_id, L.map_comp, mapActionIso_hom_fst_assoc])) ≪≫
    (PreservesPullback.iso L _ _).symm

@[reassoc (attr := simp)]
private lemma mapIteratedActionIso_hom_fst (p : S' ⟶ S) (X : Over S') :
    (mapIteratedActionIso L p X).hom ≫ L.map (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p)) =
      pullback.fst (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p) := by
  simp [mapIteratedActionIso]

@[reassoc (attr := simp)]
private lemma mapIteratedActionIso_hom_snd (p : S' ⟶ S) (X : Over S') :
    (mapIteratedActionIso L p X).hom ≫ L.map (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p)) =
      pullback.snd (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p) ≫
        (mapActionIso L p X).hom := by
  simp [mapIteratedActionIso]

private lemma map_act_assoc_lhs (p : S' ⟶ S) (D₀ : DescentDatum p X) :
    pullback.lift
        (pullback.fst (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p))
        (pullback.snd (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p) ≫
          (mapActionIso L p X).hom ≫ L.map D₀.act)
        (by
          have hact_p : L.map D₀.act ≫ L.map X.hom ≫ L.map p =
              L.map (pullback.fst p (X.hom ≫ p)) ≫ L.map p := by
            rw [← Category.assoc, ← L.map_comp, D₀.act_hom]
          rw [Category.assoc, Category.assoc, hact_p, mapActionIso_hom_fst_assoc]
          exact pullback.condition) =
      (mapIteratedActionIso L p X).hom ≫
        L.map (pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
          (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ D₀.act)
          (by rw [Category.assoc, D₀.act_hom_assoc]; exact pullback.condition)) ≫
        (mapActionIso L p X).inv := by
  refine pullback.hom_ext ?_ ?_ <;>
    · simp only [Category.assoc, mapActionIso_inv_fst, mapActionIso_inv_snd, ← L.map_comp]
      simp

private lemma map_act_assoc_rhs (p : S' ⟶ S) (X : Over S') :
    pullback.lift
        (pullback.fst (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p))
        (pullback.snd (L.map p) (pullback.fst (L.map p) (L.map X.hom ≫ L.map p) ≫ L.map p) ≫
          pullback.snd (L.map p) (L.map X.hom ≫ L.map p))
        (by
          rw [Category.assoc, ← pullback.condition (f := L.map p) (g := L.map X.hom ≫ L.map p)]
          exact pullback.condition) =
      (mapIteratedActionIso L p X).hom ≫
        L.map (pullback.lift (pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p))
          (pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p) ≫ pullback.snd p (X.hom ≫ p))
          (by
            rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
            exact pullback.condition)) ≫
        (mapActionIso L p X).inv := by
  refine pullback.hom_ext ?_ ?_ <;>
    · simp only [Category.assoc, mapActionIso_inv_fst, mapActionIso_inv_snd, ← L.map_comp]
      simp

/-- Transport a descent datum along a pullback-preserving functor {lean}`L : C ⥤ D`. -/
noncomputable def map (D₀ : DescentDatum p X) :
    DescentDatum (L.map p) (Over.mk (L.map X.hom)) where
  act := (mapActionIso L p X).hom ≫ L.map D₀.act
  act_hom := by
    dsimp only [Over.mk_hom]
    rw [Category.assoc, ← L.map_comp D₀.act X.hom, D₀.act_hom]
    exact mapActionIso_hom_fst L p X
  lift_act := by
    dsimp only [Over.mk_left, Over.mk_hom]
    have hlift : pullback.lift (L.map X.hom) (𝟙 (L.obj X.left)) (by simp) =
        L.map (pullback.lift X.hom (𝟙 X.left) (by simp)) ≫ (mapActionIso L p X).inv := by
      refine pullback.hom_ext ?_ ?_ <;>
        · simp only [Category.assoc, mapActionIso_inv_fst, mapActionIso_inv_snd, ← L.map_comp]
          simp
    rw [hlift, Category.assoc, Iso.inv_hom_id_assoc, ← L.map_comp, D₀.lift_act, L.map_id]
  act_assoc := by
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [map_act_assoc_lhs, map_act_assoc_rhs]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← L.map_comp]
    exact congrArg ((mapIteratedActionIso L p X).hom ≫ L.map ·) D₀.act_assoc

/-- The action of the transported descent datum {lean}`D₀.map L`. -/
@[simp]
theorem map_act (D₀ : DescentDatum p X) :
    (D₀.map L).act = (mapActionIso L p X).hom ≫ L.map D₀.act :=
  (rfl)

/-- Transport a morphism of descent data along a pullback-preserving functor {lean}`L : C ⥤ D`. -/
noncomputable def Hom.map {D₀ : DescentDatum p X} {E₀ : DescentDatum p Y} (f : Hom D₀ E₀) :
    Hom (D₀.map L) (E₀.map L) where
  hom := Over.homMk (L.map f.hom.left) (by simp only [Over.mk_hom]; rw [← L.map_comp, Over.w])
  map_act := by
    simp only [Over.mk_left, Over.mk_hom, Over.homMk_left, DescentDatum.map_act]
    rw [mapActionIso_hom_naturality_assoc, ← L.map_comp _ E₀.act, f.map_act,
      L.map_comp D₀.act f.hom.left, Category.assoc]

/-- The underlying morphism of {lean}`f.map L` is {lean}`L.map f.hom.left`. -/
@[simp]
theorem Hom.map_hom_left {D₀ : DescentDatum p X} {E₀ : DescentDatum p Y} (f : Hom D₀ E₀) :
    (f.map L).hom.left = L.map f.hom.left :=
  (rfl)

/-- Transport along a pullback-preserving functor preserves identity morphisms of descent data. -/
@[simp]
theorem Hom.map_id (D₀ : DescentDatum p X) :
    (Hom.id D₀).map L = Hom.id (D₀.map L) :=
  Hom.ext (Over.OverMorphism.ext (by simp))

/-- Transport along a pullback-preserving functor preserves composition of morphisms of descent
data. -/
@[simp]
theorem Hom.map_comp {Z : Over S'} {D₀ : DescentDatum p X} {E₀ : DescentDatum p Y}
    {F₀ : DescentDatum p Z} (g : Hom E₀ F₀) (f : Hom D₀ E₀) :
    (g.comp f).map L = (g.map L).comp (f.map L) :=
  Hom.ext (Over.OverMorphism.ext (by simp))

/-- Reflect a morphism of descent data along a faithful pullback-preserving functor {lean}`L`. -/
def Hom.ofMap [L.Faithful] {D₀ : DescentDatum p X} {E₀ : DescentDatum p Y} (g : X ⟶ Y)
    (h : Hom (D₀.map L) (E₀.map L)) (hg : h.hom.left = L.map g.left) : Hom D₀ E₀ where
  hom := g
  map_act := L.map_injective <| by
    have hact := h.map_act
    simp only [Over.mk_left, Over.mk_hom, hg, DescentDatum.map_act] at hact
    rw [mapActionIso_hom_naturality_assoc] at hact
    have hact' := (cancel_epi (mapActionIso L p X).hom).mp (hact.trans (Category.assoc _ _ _))
    rw [← L.map_comp, ← L.map_comp] at hact'
    exact hact'

/-- The underlying morphism of {lean}`Hom.ofMap L g h hg` is {lean}`g`. -/
@[simp]
theorem Hom.ofMap_hom [L.Faithful] {D₀ : DescentDatum p X} {E₀ : DescentDatum p Y} (g : X ⟶ Y)
    (h : Hom (D₀.map L) (E₀.map L)) (hg : h.hom.left = L.map g.left) :
    (Hom.ofMap L g h hg).hom = g :=
  (rfl)

/-- Transporting a canonical base-change descent datum along a pullback-preserving functor {lean}`L`
identifies with the canonical base-change descent datum of the image. -/
noncomputable def baseChangeMapHom (p : S' ⟶ S) (X₀ : Over S) :
    Hom ((baseChange p X₀).map L) (baseChange (L.map p) (Over.mk (L.map X₀.hom))) where
  hom := Over.homMk (PreservesPullback.iso L X₀.hom p).hom
    (PreservesPullback.iso_hom_snd L X₀.hom p)
  map_act := by
    have hfst := baseChange_act_fst (L.map p) (Over.mk (L.map X₀.hom))
    have hsnd := baseChange_act_snd (L.map p) (Over.mk (L.map X₀.hom))
    simp only [Over.mk_left, Over.mk_hom, Over.pullback_obj_left, Over.homMk_left,
      DescentDatum.map_act] at hfst hsnd ⊢
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst]
      simp only [Category.assoc, PreservesPullback.iso_hom_fst, pullback.lift_snd_assoc]
      rw [← L.map_comp (baseChange p X₀).act, baseChange_act_fst, L.map_comp,
        mapActionIso_hom_snd_assoc]
    · rw [Category.assoc, hsnd]
      simp only [Category.assoc, PreservesPullback.iso_hom_snd, pullback.lift_fst, Category.comp_id]
      rw [← L.map_comp (baseChange p X₀).act, baseChange_act_snd, mapActionIso_hom_fst]

/-- The underlying morphism of {lean}`baseChangeMapHom L p X₀` is
{lean}`PreservesPullback.iso L X₀.hom p`. -/
@[simp]
theorem baseChangeMapHom_hom_left (p : S' ⟶ S) (X₀ : Over S) :
    (baseChangeMapHom L p X₀).hom.left = (PreservesPullback.iso L X₀.hom p).hom :=
  (rfl)

/-- The canonical base-change comparison {lean}`baseChangeMapHom L p X₀` is an isomorphism of
descent data. -/
instance isIso_baseChangeMapHom_hom (p : S' ⟶ S) (X₀ : Over S) :
    IsIso (baseChangeMapHom L p X₀).hom :=
  have : IsIso (baseChangeMapHom L p X₀).hom.left := by
    rw [baseChangeMapHom_hom_left]; infer_instance
  Over.isIso_of_isIso_left _

end Map

end DescentDatum

end TauCeti
