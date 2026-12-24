/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Action
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.EndpointTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of the self-morphism sheaves along isomorphisms of objects

Let $`b` be an $`A`-banding of a prestack a pseudofunctor $`F` from
$`\operatorname{LocallyDiscrete}(C^{\mathrm{op}})` to $`\mathrm{Cat}`, and let
$`X : F \longrightarrow F` be a band-preserving self-transformation. For an object $`x` of the fibre
over $`U`, write $`H_x(X) = \operatorname{sheafHom}(F, J, x, X_U(x))` for the sheaf on
$`(\operatorname{Over}(U), \operatorname{over}(J, U))` of local morphisms from $`x` to $`X_U x`
(the value at $`X` of
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor)}`BandedMorphism.fiberHomSheafFunctor`
with both bandings $`b` and both objects $`x`). An isomorphism $`e : x \cong x'` transports
$`H_x(X)` to $`H_{x'}(X)`: a section $`p` over $`t : T \longrightarrow U` goes to
$`t^* e^{-1} \gg p \gg t^* (X_U(e))`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport)}`BandedMorphism.selfHomSheafTransport`).
This is an isomorphism of sheaves with inverse the transport along $`e^{-1}`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso)}`BandedMorphism.selfHomSheafTransportIso`),
compatible with identities and composition of isomorphisms, with the action of the band on sections
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_equivariant)}`BandedMorphism.selfHomSheafTransport_equivariant`),
and with modifications, so that it is a natural isomorphism of functors of $`X`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso)}`BandedMorphism.selfHomSheafTransportNatIso`).
Together these make $`x \mapsto (X \mapsto H_x(X))` a functor on the core of the fibre
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafObjectFunctor)}`BandedMorphism.selfHomSheafObjectFunctor`)
(Olsson, Remark 31.5; Groechenig, Wyss and Ziegler, §2.2.1).

The self transport is the diagonal case $`F = G`, $`y = x`, $`d = e` of the endpoint transport
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomEndpointTransportIso)}`BandedMorphism.fiberHomEndpointTransportIso`,
and its properties are specializations of those of the endpoint transport.

When the fibres are groupoids, a section of $`H_x(X)` over $`t` is an isomorphism
$`F(t) x \cong X_T (F(t) x)`
({name (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomTransportIsoEquiv)}`BandedMorphism.fiberHomTransportIsoEquiv`),
and under this identification $`T_e` is the fibre transport
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfTransportActionIso)}`BandedMorphism.selfTransportActionIso`
along $`F(t)(e)`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_transport)}`BandedMorphism.selfHomSheafTransport_transport`).
Since the fibre transport does not depend on the isomorphism, neither does $`T_e`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_independent)}`BandedMorphism.selfHomSheafTransport_independent`),
so the functor on the core sends parallel arrows to the same natural transformation
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafObjectFunctor_map_eq)}`BandedMorphism.selfHomSheafObjectFunctor_map_eq`).

## Main declarations

In the namespace CategoryTheory.Pseudofunctor.BandedMorphism:

* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso)}`selfHomSheafTransportIso`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport)}`selfHomSheafTransport`
  of $`X` and $`e`, with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomEndpointTransportIso_self)}`fiberHomEndpointTransportIso_self`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_hom_app)}`selfHomSheafTransport_hom_app`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_hom)}`selfHomSheafTransport_hom`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso_inv)}`selfHomSheafTransportIso_inv`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso_refl)}`selfHomSheafTransportIso_refl`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso_trans)}`selfHomSheafTransportIso_trans`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_id)}`selfHomSheafTransport_id`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_comp)}`selfHomSheafTransport_comp`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_equivariant)}`selfHomSheafTransport_equivariant`.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso)}`selfHomSheafTransportNatIso`
  of $`e`, with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso_app)}`selfHomSheafTransportNatIso_app`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso_refl)}`selfHomSheafTransportNatIso_refl`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso_trans)}`selfHomSheafTransportNatIso_trans`.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafObjectFunctor)}`selfHomSheafObjectFunctor`
  of $`b` and $`U`, with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafObjectFunctor_obj)}`selfHomSheafObjectFunctor_obj`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafObjectFunctor_map)}`selfHomSheafObjectFunctor_map`.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_transport)}`selfHomSheafTransport_transport`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_independent)}`selfHomSheafTransport_independent`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso_independent)}`selfHomSheafTransportIso_independent`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso_independent)}`selfHomSheafTransportNatIso_independent`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransport_self)}`selfHomSheafTransport_self`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportIso_self)}`selfHomSheafTransportIso_self`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafTransportNatIso_self)}`selfHomSheafTransportNatIso_self`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomSheafObjectFunctor_map_eq)}`selfHomSheafObjectFunctor_map_eq`,
  for groupoid fibres.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Remark 31.5
* [Michael Groechenig, Dimitri Wyss and Paul
  Ziegler](https://link.springer.com/content/pdf/10.1007/s00222-020-00957-8.pdf), §2.2.1
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {b : F.AbelianBanding J A} [F.IsPrestack J] {U : C}

/-- *Transport of the self-morphism sheaf along an isomorphism of objects*: for $`e : x \cong x'`,
the isomorphism $`H_x(X) \cong H_{x'}(X)` sending a section $`p` over $`t : T \longrightarrow U` to
$`t^* e^{-1} \gg p \gg t^* (X_U(e))`; the endpoint transport along {lean}`e` at both endpoints. -/
noncomputable def selfHomSheafTransportIso (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') :
    (fiberHomSheafFunctor b b J U x x).obj X ≅ (fiberHomSheafFunctor b b J U x' x').obj X :=
  fiberHomEndpointTransportIso X e e

/-- *On the diagonal*, endpoint transport is the self transport. -/
theorem fiberHomEndpointTransportIso_self (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') : fiberHomEndpointTransportIso X e e = selfHomSheafTransportIso X e :=
  (rfl)

/-- The forward map of {lean}`selfHomSheafTransportIso X e`, the transport
$`T_e : H_x(X) \longrightarrow H_{x'}(X)`. -/
noncomputable abbrev selfHomSheafTransport (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') :
    (fiberHomSheafFunctor b b J U x x).obj X ⟶ (fiberHomSheafFunctor b b J U x' x').obj X :=
  (selfHomSheafTransportIso X e).hom

/-- The underlying morphism of presheaves of $`T_e` is
$`\operatorname{presheafHomMap}(e^{-1}, X_U(e))`. -/
theorem selfHomSheafTransport_hom (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') :
    (selfHomSheafTransport X e).hom =
      F.presheafHomMap e.inv ((X.obj.app (.mk (op U))).toFunctor.map e.hom) :=
  fiberHomEndpointTransport_hom X e e

/-- $`T_e` sends a section {lean}`p` over $`t` to $`t^* e^{-1} \gg p \gg t^* (X_U(e))`. -/
theorem selfHomSheafTransport_hom_app (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') (T : (Over U)ᵒᵖ)
    (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj T) :
    (selfHomSheafTransport X e).hom.app T p =
      (F.map T.unop.hom.op.toLoc).toFunctor.map e.inv ≫ p ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map
          ((X.obj.app (.mk (op U))).toFunctor.map e.hom) :=
  fiberHomEndpointTransport_hom_app X e e T p

/-- The inverse of the transport along {lean}`e` is the transport along $`e^{-1}`. -/
@[simp]
theorem selfHomSheafTransportIso_inv (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') : (selfHomSheafTransportIso X e).inv = selfHomSheafTransport X e.symm :=
  fiberHomEndpointTransportIso_inv X e e

/-- *Transport along the identity* is the identity isomorphism. -/
@[simp]
theorem selfHomSheafTransportIso_refl (X : HomCategory b b) (x : F.obj (.mk (op U))) :
    selfHomSheafTransportIso X (Iso.refl x) = Iso.refl _ :=
  fiberHomEndpointTransportIso_refl X x x

/-- *Transport along a composite* is the composite of the transport isomorphisms. -/
theorem selfHomSheafTransportIso_trans (X : HomCategory b b) {x x' x'' : F.obj (.mk (op U))}
    (e : x ≅ x') (f : x' ≅ x'') :
    selfHomSheafTransportIso X (e ≪≫ f) =
      selfHomSheafTransportIso X e ≪≫ selfHomSheafTransportIso X f :=
  fiberHomEndpointTransportIso_trans X e f e f

/-- *Transport along the identity* is the identity. -/
@[simp]
theorem selfHomSheafTransport_id (X : HomCategory b b) (x : F.obj (.mk (op U))) :
    selfHomSheafTransport X (Iso.refl x) = 𝟙 _ :=
  fiberHomEndpointTransport_id X x x

/-- *Transport along a composite* is the composite of the transports. -/
theorem selfHomSheafTransport_comp (X : HomCategory b b) {x x' x'' : F.obj (.mk (op U))}
    (e : x ≅ x') (f : x' ≅ x'') :
    selfHomSheafTransport X (e ≪≫ f) = selfHomSheafTransport X e ≫ selfHomSheafTransport X f :=
  fiberHomEndpointTransport_comp X e f e f

/-- *Transport commutes with the action of the band*: for a section {lean}`p` over
$`t : T \longrightarrow U`, transporting {lean}`p` acted on by $`a \in A(T)` is acting by {lean}`a`
on the transport of {lean}`p`. -/
theorem selfHomSheafTransport_equivariant (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') (T : (Over U)ᵒᵖ)
    (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj x ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj ((componentFunctor b b U x).obj X))
    (a : Multiplicative (A.obj.obj (op T.unop.left))) :
    (selfHomSheafTransport X e).hom.app T (b.homAct p a) =
      b.homAct ((selfHomSheafTransport X e).hom.app T p) a :=
  fiberHomEndpointTransport_equivariant X e e T p a

/-- *Transport is natural in the band-preserving transformation*: for a modification
$`m : X \longrightarrow Y`, acting by {lean}`m` and then transporting along {lean}`e` is
transporting and then acting by {lean}`m`. -/
theorem selfHomSheafTransport_naturality {X Y : HomCategory b b} (m : X ⟶ Y)
    {x x' : F.obj (.mk (op U))} (e : x ≅ x') :
    (fiberHomSheafFunctor b b J U x x).map m ≫ selfHomSheafTransport Y e =
      selfHomSheafTransport X e ≫ (fiberHomSheafFunctor b b J U x' x').map m :=
  fiberHomEndpointTransport_modification m e e

/-- *The transports form a natural isomorphism*
{lean}`fiberHomSheafFunctor b b J U x x ≅ fiberHomSheafFunctor b b J U x' x'` of functors of the
band-preserving transformation; the endpoint transport natural isomorphism along {lean}`e` at both
endpoints. -/
noncomputable def selfHomSheafTransportNatIso {x x' : F.obj (.mk (op U))} (e : x ≅ x') :
    fiberHomSheafFunctor b b J U x x ≅ fiberHomSheafFunctor b b J U x' x' :=
  fiberHomEndpointTransportNatIso e e

@[simp]
theorem selfHomSheafTransportNatIso_app {x x' : F.obj (.mk (op U))} (e : x ≅ x')
    (X : HomCategory b b) :
    (selfHomSheafTransportNatIso e).app X = selfHomSheafTransportIso X e :=
  fiberHomEndpointTransportNatIso_app e e X

@[simp]
theorem selfHomSheafTransportNatIso_refl (x : F.obj (.mk (op U))) :
    selfHomSheafTransportNatIso (b := b) (J := J) (Iso.refl x) = Iso.refl _ :=
  fiberHomEndpointTransportNatIso_refl x x

theorem selfHomSheafTransportNatIso_trans {x x' x'' : F.obj (.mk (op U))} (e : x ≅ x')
    (f : x' ≅ x'') :
    selfHomSheafTransportNatIso (b := b) (J := J) (e ≪≫ f) =
      selfHomSheafTransportNatIso e ≪≫ selfHomSheafTransportNatIso f :=
  fiberHomEndpointTransportNatIso_trans e f e f

variable (b U) in
/-- *The self-morphism sheaves as a functor of the object*: on the core of the fibre over {lean}`U`,
the functor sending $`x` to $`X \mapsto H_x(X)` and an isomorphism $`e` to the transport natural
isomorphism. -/
@[expose]
noncomputable def selfHomSheafObjectFunctor :
    Core (F.obj (.mk (op U))) ⥤ HomCategory b b ⥤ Sheaf (J.over U) (Type v') where
  obj x := fiberHomSheafFunctor b b J U x.of x.of
  map e := (selfHomSheafTransportNatIso e.iso).hom
  map_id x := by
    rw [coreCategory_id_iso, selfHomSheafTransportNatIso_refl, Iso.refl_hom]
  map_comp e f := by
    rw [coreCategory_comp_iso, selfHomSheafTransportNatIso_trans, Iso.trans_hom]

@[simp]
theorem selfHomSheafObjectFunctor_obj (x : Core (F.obj (.mk (op U)))) :
    (selfHomSheafObjectFunctor b U).obj x = fiberHomSheafFunctor b b J U x.of x.of :=
  (rfl)

@[simp]
theorem selfHomSheafObjectFunctor_map {x y : Core (F.obj (.mk (op U)))} (e : x ⟶ y) :
    (selfHomSheafObjectFunctor b U).map e = (selfHomSheafTransportNatIso e.iso).hom :=
  (rfl)

section Groupoid

variable [∀ V : C, IsGroupoid (F.obj (.mk (op V)))]

/-- *The sheaf transport is the fibre transport*: over $`t : T \longrightarrow U`, the isomorphism
$`F(t) x' \cong X_T (F(t) x')` of the transported section $`T_e(p)` is the fibre transport
{name}`selfTransportActionIso` along $`F(t)(e)` of the isomorphism of {lean}`p`. -/
theorem selfHomSheafTransport_transport (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e : x ≅ x') (T : Over U) (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj (op T)) :
    fiberHomTransportIsoEquiv x' x' X T ((selfHomSheafTransport X e).hom.app (op T) p) =
      (selfTransportActionIso X ((F.map T.hom.op.toLoc).toFunctor.mapIso e)).hom.hom
        (fiberHomTransportIsoEquiv x x X T p) := by
  ext
  rw [fiberHomTransportIsoEquiv_apply_hom, selfTransportActionIso_hom_hom, Iso.trans_hom,
    Iso.trans_hom, fiberHomTransportIsoEquiv_apply_hom, selfHomSheafTransport_hom_app]
  simp only [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom]
  -- Term mode: `p` is a morphism only after unfolding `presheafHom`, so `rw` cannot reassociate
  -- around it; the naturality of the restriction comparison closes the tail.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (p ≫ ·) (restrictionIso_hom_naturality T.hom X.obj e.hom)).trans
      (Category.assoc _ _ _).symm)))

/-- *Independence of the sheaf transport*: for a band-preserving {lean}`X`, the transport
$`T_e : H_x(X) \longrightarrow H_{x'}(X)` does not depend on the isomorphism $`e : x \cong x'`. -/
theorem selfHomSheafTransport_independent (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e f : x ≅ x') : selfHomSheafTransport X e = selfHomSheafTransport X f := by
  apply Sheaf.hom_ext
  ext T p
  apply (fiberHomTransportIsoEquiv x' x' X T.unop).injective
  refine (selfHomSheafTransport_transport X e T.unop p).trans ?_
  rw [selfTransportActionIso_independent X _ ((F.map T.unop.hom.op.toLoc).toFunctor.mapIso f)]
  exact (selfHomSheafTransport_transport X f T.unop p).symm

/-- The transport isomorphism $`H_x(X) \cong H_{x'}(X)` does not depend on $`e : x \cong x'`. -/
theorem selfHomSheafTransportIso_independent (X : HomCategory b b) {x x' : F.obj (.mk (op U))}
    (e f : x ≅ x') : selfHomSheafTransportIso X e = selfHomSheafTransportIso X f :=
  Iso.ext (selfHomSheafTransport_independent X e f)

/-- The transport natural isomorphism does not depend on $`e : x \cong x'`. -/
theorem selfHomSheafTransportNatIso_independent {x x' : F.obj (.mk (op U))} (e f : x ≅ x') :
    selfHomSheafTransportNatIso (b := b) (J := J) e = selfHomSheafTransportNatIso f := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  rw [← Iso.app_hom, ← Iso.app_hom, selfHomSheafTransportNatIso_app,
    selfHomSheafTransportNatIso_app, selfHomSheafTransportIso_independent X e f]

/-- *Transport around an automorphism is the identity*: for every $`e : x \cong x`, the transport
$`T_e : H_x(X) \longrightarrow H_x(X)` is the identity. -/
@[simp]
theorem selfHomSheafTransport_self (X : HomCategory b b) {x : F.obj (.mk (op U))} (e : x ≅ x) :
    selfHomSheafTransport X e = 𝟙 _ := by
  rw [selfHomSheafTransport_independent X e (Iso.refl x), selfHomSheafTransport_id]

/-- The transport isomorphism around an automorphism $`e : x \cong x` is the identity isomorphism.
-/
@[simp]
theorem selfHomSheafTransportIso_self (X : HomCategory b b) {x : F.obj (.mk (op U))}
    (e : x ≅ x) : selfHomSheafTransportIso X e = Iso.refl _ := by
  rw [selfHomSheafTransportIso_independent X e (Iso.refl x), selfHomSheafTransportIso_refl]

/-- The transport natural isomorphism around an automorphism $`e : x \cong x` is the identity. -/
@[simp]
theorem selfHomSheafTransportNatIso_self {x : F.obj (.mk (op U))} (e : x ≅ x) :
    selfHomSheafTransportNatIso (b := b) (J := J) e = Iso.refl _ := by
  rw [selfHomSheafTransportNatIso_independent e (Iso.refl x), selfHomSheafTransportNatIso_refl]

/-- The functor on the core sends any two parallel arrows to the same natural transformation. -/
theorem selfHomSheafObjectFunctor_map_eq {x y : Core (F.obj (.mk (op U)))} (e f : x ⟶ y) :
    (selfHomSheafObjectFunctor (J := J) b U).map e = (selfHomSheafObjectFunctor b U).map f := by
  rw [selfHomSheafObjectFunctor_map, selfHomSheafObjectFunctor_map,
    selfHomSheafTransportNatIso_independent e.iso f.iso]

end Groupoid

end CategoryTheory.Pseudofunctor.BandedMorphism
