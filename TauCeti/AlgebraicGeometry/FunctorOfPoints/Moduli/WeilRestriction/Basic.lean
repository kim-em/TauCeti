/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.Algebra.DualNumber.TensorProduct
public import TauCeti.Algebra.MvPolynomial.Lift
public import TauCeti.RingTheory.WeilRestriction.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# Weil restriction of presheaves on algebraic affine sites

Let $`B` be an $`A`-algebra. A presheaf $`F` on the algebraic affine site
$`(\operatorname{CommAlgCat}(B))^{\mathrm{op}}` is a functor
$`(\operatorname{CommAlgCat}(B))^{\mathrm{op}\,\mathrm{op}} \to \operatorname{Type}_u`; its *Weil
restriction* along $`A \to B` is the presheaf on $`(\operatorname{CommAlgCat}(A))^{\mathrm{op}}`
sending an $`A`-algebra $`T` to $`F(B \otimes_{A} T)`. It is precomposition with the base-change
functor {name}`CommAlgCat.extendScalars` applied to $`A` and $`B`, so it is functorial in $`F`.

When $`B` is finite projective over $`A`, the Weil restriction of the representable presheaf
$`h_C = \operatorname{yoneda}(\operatorname{op}(C))` of a $`B`-algebra $`C` is represented by Tau
Ceti's algebraic Weil restriction {name}`TauCeti.Algebra.WeilRestriction` applied to $`A`, $`B` and
$`C`; this is a repackaging of its universal property
{name}`TauCeti.Algebra.WeilRestriction.homEquiv`.

## Main declarations

* {forward}`TauCeti.FunctorOfPoints.weilRestrictionFunctor`: Weil restriction as a functor from
  presheaves on $`(\operatorname{CommAlgCat}(B))^{\mathrm{op}}` to presheaves on
  $`(\operatorname{CommAlgCat}(A))^{\mathrm{op}}`.
* {forward}`TauCeti.FunctorOfPoints.weilRestriction`: the Weil restriction of one presheaf.
* {forward}`TauCeti.FunctorOfPoints.weilRestrictionRepresentableByOfHomEquiv`: the Weil restriction
  of $`h_C` is represented by an $`A`-algebra $`R` given bijections between $`A`-algebra maps
  $`R \to T` and $`B`-algebra maps $`C \to B \otimes_{A} T` natural in $`T`.
* {forward}`TauCeti.FunctorOfPoints.weilRestrictionYonedaIsoFunctor`: the Weil restriction of $`h_C`
  is Tau Ceti's point functor {name}`TauCeti.Algebra.WeilRestriction.functor` applied to $`A`, $`B`
  and $`C`.
* {forward}`TauCeti.FunctorOfPoints.weilRestrictionCorepresentableIso`: for $`B` finite projective
  over $`A`, the Weil restriction of $`h_C` is represented by
  {name}`TauCeti.Algebra.WeilRestriction` applied to $`A`, $`B` and $`C`, through
  {name}`TauCeti.Algebra.WeilRestriction.coyonedaIsoFunctor`.
* {forward}`TauCeti.FunctorOfPoints.weilRestrictionBasePointsEquiv`: the $`A`-points of the Weil
  restriction of $`F` are the $`B`-points of $`F`.
* {forward}`TauCeti.FunctorOfPoints.weilRestrictionDualNumberAffineLineIso`: along
  $`A \to A[\varepsilon]`, the Weil restriction of the affine line $`h_{A[\varepsilon][X]}` is the
  affine plane $`h_{A[X_0, X_1]}`, a point $`t = t_0 + t_1\varepsilon` corresponding to
  $`(t_0, t_1)`. The coordinates come from Tau Ceti's
  {name}`TauCeti.dualNumberAlgebraTensorAlgEquiv`.

## References

* [Stacks §97.11, 05Y8](https://stacks.math.columbia.edu/tag/05Y8)
* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, §7.6.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct DualNumber Polynomial

universe u

namespace TauCeti.FunctorOfPoints

section Functor

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- *Weil restriction* of presheaves on algebraic affine sites along $`A \to B`: precomposition with
the base-change functor $`T \mapsto B \otimes_{A} T`, as a functor from presheaves on
{lean}`(CommAlgCat B)ᵒᵖ` to presheaves on {lean}`(CommAlgCat A)ᵒᵖ`. Its body is exposed because the
values of a Weil restriction are, definitionally, values of $`F` at base-changed algebras. -/
@[expose] noncomputable def weilRestrictionFunctor :
    ((CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) ⥤ ((CommAlgCat.{u} A)ᵒᵖᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj (CommAlgCat.extendScalars.{u, u, u} A B).op.op

/-- The *Weil restriction* of a presheaf {lean}`F` on {lean}`(CommAlgCat B)ᵒᵖ` along $`A \to B`: the
presheaf on {lean}`(CommAlgCat A)ᵒᵖ` whose value at the {lean}`A`-algebra $`T` is the value of
{lean}`F` at $`B \otimes_{A} T`. -/
noncomputable abbrev weilRestriction (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) :
    (CommAlgCat.{u} A)ᵒᵖᵒᵖ ⥤ Type u :=
  (weilRestrictionFunctor A B).obj F

variable {A B}

/-- Weil restriction of a presheaf is its precomposition with base change. -/
lemma weilRestrictionFunctor_obj (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) :
    (weilRestrictionFunctor A B).obj F = (CommAlgCat.extendScalars.{u, u, u} A B).op.op ⋙ F :=
  (rfl)

/-- The value of the Weil restriction of {lean}`F` at the {lean}`A`-algebra {lean}`T` is the value
of {lean}`F` at $`B \otimes_{A} T`. -/
lemma weilRestriction_obj (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) (T : CommAlgCat.{u} A) :
    (weilRestriction A B F).obj (op (op T)) =
      F.obj (op (op (CommAlgCat.of B (B ⊗[A] T)))) :=
  (rfl)

/-- An {lean}`A`-algebra map $`g : T \longrightarrow T'` acts on the Weil restriction of {lean}`F`
through the base-changed map $`B \otimes_{A} T \to B \otimes_{A} T'`. -/
@[simp]
lemma weilRestriction_map (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) {T T' : CommAlgCat.{u} A}
    (g : T ⟶ T') :
    (weilRestriction A B F).map g.op.op =
      F.map ((CommAlgCat.extendScalars.{u, u, u} A B).map g).op.op :=
  (rfl)

/-- Weil restriction of a morphism of presheaves is its whiskering by base change. -/
@[simp]
lemma weilRestrictionFunctor_map_app {F G : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (T : (CommAlgCat.{u} A)ᵒᵖᵒᵖ) :
    ((weilRestrictionFunctor A B).map α).app T =
      α.app (op (op ((CommAlgCat.extendScalars.{u, u, u} A B).obj T.unop.unop))) :=
  (rfl)

/-- The {lean}`A`-points of the Weil restriction of {lean}`F` are the {lean}`B`-points of {lean}`F`,
through $`B \otimes_{A} A \cong B`. For example, the $`\mathbb{R}`-points of the Weil restriction of
a presheaf along $`\mathbb{R} \to \mathbb{C}` are its $`\mathbb{C}`-points. -/
noncomputable def weilRestrictionBasePointsEquiv (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u) :
    (weilRestriction A B F).obj (op (op (CommAlgCat.of A A))) ≃
      F.obj (op (op (CommAlgCat.of B B))) :=
  (F.mapIso (CommAlgCat.extendScalarsObjSelfIso A B).op.op).toEquiv

/-- {name}`weilRestrictionBasePointsEquiv` acts through $`B \otimes_{A} A \to B`,
$`b \otimes a \mapsto a \cdot b`. -/
@[simp]
lemma weilRestrictionBasePointsEquiv_apply (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u)
    (x : (weilRestriction A B F).obj (op (op (CommAlgCat.of A A)))) :
    weilRestrictionBasePointsEquiv F x =
      F.map (CommAlgCat.extendScalarsObjSelfIso A B).hom.op.op x :=
  (rfl)

/-- The inverse of {name}`weilRestrictionBasePointsEquiv` acts through $`B \to B \otimes_{A} A`,
$`b \mapsto b \otimes 1`. -/
@[simp]
lemma weilRestrictionBasePointsEquiv_symm_apply (F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u)
    (y : F.obj (op (op (CommAlgCat.of B B)))) :
    (weilRestrictionBasePointsEquiv F).symm y =
      F.map (CommAlgCat.extendScalarsObjSelfIso A B).inv.op.op y :=
  (rfl)

end Functor

section RepresentableBy

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The Weil restriction of $`h_C` is represented by an {lean}`A`-algebra {lean}`R` as soon as there
are bijections between $`A`-algebra maps $`R \to T` and $`B`-algebra maps $`C \to B \otimes_{A} T`
natural in the {lean}`A`-algebra $`T`. -/
noncomputable def weilRestrictionRepresentableByOfHomEquiv {C : CommAlgCat.{u} B}
    {R : Type u} [CommRing R] [Algebra A R]
    (e : ∀ T : CommAlgCat.{u} A, (R →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T))
    (he : ∀ {T T' : CommAlgCat.{u} A} (g : R →ₐ[A] T) (h : T ⟶ T'),
      e T' (h.hom.comp g) = (Algebra.TensorProduct.map (AlgHom.id B B) h.hom).comp (e T g)) :
    (weilRestriction A B (yoneda.obj (op C))).RepresentableBy (op (CommAlgCat.of A R)) where
  homEquiv {T} :=
    ((opEquiv T (op (CommAlgCat.of A R))).trans ConcreteCategory.homEquiv).trans <|
      (e T.unop).trans <| ConcreteCategory.homEquiv.symm.trans
        (opEquiv (op ((CommAlgCat.extendScalars.{u, u, u} A B).obj T.unop)) (op C)).symm
  homEquiv_comp {T T'} f g := by
    apply Quiver.Hom.unop_inj
    ext : 1
    exact he g.unop.hom f.unop

variable {C : CommAlgCat.{u} B} {R : Type u} [CommRing R] [Algebra A R]
  {e : ∀ T : CommAlgCat.{u} A, (R →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T)}
  {he : ∀ {T T' : CommAlgCat.{u} A} (g : R →ₐ[A] T) (h : T ⟶ T'),
    e T' (h.hom.comp g) = (Algebra.TensorProduct.map (AlgHom.id B B) h.hom).comp (e T g)}

/-- The point of the Weil restriction of $`h_C` attached to an $`A`-algebra map $`g : R \to T` is
{lean}`e T.unop g.unop.hom`. -/
@[simp]
lemma weilRestrictionRepresentableByOfHomEquiv_homEquiv_apply {T : (CommAlgCat.{u} A)ᵒᵖ}
    (g : T ⟶ op (CommAlgCat.of A R)) :
    ((weilRestrictionRepresentableByOfHomEquiv e he).homEquiv g).unop.hom = e T.unop g.unop.hom :=
  (rfl)

/-- The map {lean}`R →ₐ[A] T.unop` attached to a point {lean}`f` of the Weil restriction of $`h_C`
is {lean}`(e T.unop).symm f.unop.hom`. -/
@[simp]
lemma weilRestrictionRepresentableByOfHomEquiv_homEquiv_symm_apply {T : (CommAlgCat.{u} A)ᵒᵖ}
    (f : (weilRestriction A B (yoneda.obj (op C))).obj (op T)) :
    ((weilRestrictionRepresentableByOfHomEquiv e he).homEquiv.symm f).unop.hom =
      (e T.unop).symm f.unop.hom :=
  (rfl)

end RepresentableBy

section Representable

open TauCeti.Algebra

section PointFunctor

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The Weil restriction of $`h_C` is Tau Ceti's point functor {lean}`WeilRestriction.functor A B C`
of the coordinate algebra {lean}`C`, after {lean}`(CommAlgCat A)ᵒᵖᵒᵖ ≌ CommAlgCat A`: both send $`T`
to $`C \to B \otimes_{A} T` of $`B`-algebras. -/
noncomputable def weilRestrictionYonedaIsoFunctor (C : CommAlgCat.{u} B) :
    weilRestriction A B (yoneda.obj (op C)) ≅
      (opOpEquivalence (CommAlgCat.{u} A)).functor ⋙ WeilRestriction.functor A B C :=
  NatIso.ofComponents
    (fun _ => ((opEquiv _ _).trans
      ((ConcreteCategory.homEquiv).trans (WeilRestriction.functorObjEquiv A B C).symm)).toIso)
    fun f => ConcreteCategory.hom_ext _ _ fun x =>
      (WeilRestriction.functorObjEquiv_symm_map A B C f.unop.unop x.unop.hom).symm

/-- The point of {lean}`WeilRestriction.functor A B C` attached to a point {lean}`f` of the Weil
restriction of $`h_C` is {lean}`f` itself, read as a map $`C \to B \otimes_{A} T` of $`B`-algebras.
-/
lemma weilRestrictionYonedaIsoFunctor_hom_app (C : CommAlgCat.{u} B) (T : (CommAlgCat.{u} A)ᵒᵖ)
    (f : (weilRestriction A B (yoneda.obj (op C))).obj (op T)) :
    WeilRestriction.functorObjEquiv A B C (R := T.unop)
      ((weilRestrictionYonedaIsoFunctor A B C).hom.app (op T) f) = f.unop.hom :=
  (WeilRestriction.functorObjEquiv A B C).apply_symm_apply f.unop.hom

/-- Conversely, a point {lean}`x` of {lean}`WeilRestriction.functor A B C` is the point of the Weil
restriction of $`h_C` given by the map $`C \to B \otimes_{A} T` of $`B`-algebras that {lean}`x` is.

Neither this lemma nor {name}`weilRestrictionYonedaIsoFunctor_hom_app` is {attr}`@[simp]`: the
implicit types in their left-hand sides contain objects such as
{lean}`(opOpEquivalence (CommAlgCat.{u} A)).functor ⋙ WeilRestriction.functor A B C` that
{tactic}`simp` rewrites, so the simp-normal-form linter rejects them. Simp reaches points
through the {attr}`@[simp]` lemmas {forward}`weilRestrictionCorepresentableIso_hom_app` and
{forward}`weilRestrictionCorepresentableIso_inv_app`, which use these two. -/
lemma weilRestrictionYonedaIsoFunctor_inv_app (C : CommAlgCat.{u} B) (T : (CommAlgCat.{u} A)ᵒᵖ)
    (x : (WeilRestriction.functor A B C).obj T.unop) :
    CommAlgCat.Hom.hom (A := C) (B := CommAlgCat.of B (B ⊗[A] T.unop))
      ((weilRestrictionYonedaIsoFunctor A B C).inv.app (op T) x).unop =
      WeilRestriction.functorObjEquiv A B C x :=
  (rfl)

end PointFunctor

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

/-- For {lean}`B` finite projective over {lean}`A`, the Weil restriction of $`h_C` is isomorphic to
the representable presheaf of the algebraic Weil restriction {lean}`WeilRestriction A B C`. It is
{name}`weilRestrictionYonedaIsoFunctor` followed by the corepresentability
{name}`WeilRestriction.coyonedaIsoFunctor` of the point functor. -/
noncomputable def weilRestrictionCorepresentableIso (C : CommAlgCat.{u} B) :
    weilRestriction A B (yoneda.obj (op C)) ≅
      yoneda.obj (op (CommAlgCat.of A (WeilRestriction A B C))) :=
  weilRestrictionYonedaIsoFunctor A B C ≪≫
    Functor.isoWhiskerLeft _ (WeilRestriction.coyonedaIsoFunctor A B C).symm ≪≫
      NatIso.ofComponents (fun _ => (opEquiv _ _).symm.toIso) fun _ => rfl

/-- The forward map of {name}`weilRestrictionCorepresentableIso` is the inverse of
{name}`WeilRestriction.homEquiv`. -/
@[simp]
lemma weilRestrictionCorepresentableIso_hom_app (C : CommAlgCat.{u} B)
    (T : (CommAlgCat.{u} A)ᵒᵖ) (f : (weilRestriction A B (yoneda.obj (op C))).obj (op T)) :
    ((weilRestrictionCorepresentableIso A B C).hom.app (op T) f).unop.hom =
      (WeilRestriction.homEquiv A B C T.unop).symm f.unop.hom := by
  -- `change` unfolds the composite `weilRestrictionCorepresentableIso` and its `opEquiv`/`unop`
  -- wrappers: `simp` cannot reach the inverse of the non-exposed
  -- `WeilRestriction.coyonedaIsoFunctor` inside the `NatIso.ofComponents` of `Equiv.toIso`s,
  -- so its `coyonedaIsoFunctor_inv_app_apply` would not fire
  change ((WeilRestriction.coyonedaIsoFunctor A B C).inv.app T.unop
    ((weilRestrictionYonedaIsoFunctor A B C).hom.app (op T) f)).hom = _
  rw [WeilRestriction.coyonedaIsoFunctor_inv_app_apply, CommAlgCat.hom_ofHom,
    weilRestrictionYonedaIsoFunctor_hom_app]

/-- The inverse map of {name}`weilRestrictionCorepresentableIso` is
{name}`WeilRestriction.homEquiv`. -/
@[simp]
lemma weilRestrictionCorepresentableIso_inv_app (C : CommAlgCat.{u} B)
    (T : (CommAlgCat.{u} A)ᵒᵖ) (g : T ⟶ op (CommAlgCat.of A (WeilRestriction A B C))) :
    ((weilRestrictionCorepresentableIso A B C).inv.app (op T) g).unop.hom =
      WeilRestriction.homEquiv A B C T.unop g.unop.hom := by
  -- as in `weilRestrictionCorepresentableIso_hom_app`, `change` unfolds the composite and its
  -- `opEquiv`/`unop` wrappers, since `simp` cannot reach the non-exposed
  -- `WeilRestriction.coyonedaIsoFunctor` inside them
  change WeilRestriction.functorObjEquiv A B C (R := T.unop)
    ((WeilRestriction.coyonedaIsoFunctor A B C).hom.app T.unop g.unop) = _
  exact WeilRestriction.coyonedaIsoFunctor_hom_app_apply A B C

instance weilRestriction_isRepresentable (C : CommAlgCat.{u} B) :
    (weilRestriction A B (yoneda.obj (op C))).IsRepresentable :=
  (Functor.representableByEquiv.symm (weilRestrictionCorepresentableIso A B C).symm).isRepresentable

end Representable

section DualNumber

/-! # Along $`A \to A[\varepsilon]`, the affine line restricts to the affine plane -/

variable (A : Type u) [CommRing A]

/-- For an {lean}`A`-algebra {lean}`T`, the {lean}`T`-points of the affine plane $`h_{A[X_0, X_1]}`
are the {lean}`T`-points of the Weil restriction of the affine line $`h_{A[\varepsilon][X]}` along
$`A \to A[\varepsilon]`: the pair $`(t_0, t_1)` corresponds to the point $`t = t_0 + t_1\varepsilon`
of $`A[\varepsilon] \otimes_{A} T`. -/
noncomputable def dualNumberAffineLineHomEquiv (T : Type*) [CommRing T] [Algebra A T] :
    (MvPolynomial (Fin 2) A →ₐ[A] T) ≃ (A[ε][X] →ₐ[A[ε]] A[ε] ⊗[A] T) :=
  (MvPolynomial.aevalEquiv (Fin 2) A T).symm.trans <| (piFinTwoEquiv fun _ => T).trans <|
    ({ toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
       invFun x := (x.fst, x.snd)
       left_inv p := by simp
       right_inv x := by ext <;> simp } : T × T ≃ T[ε]).trans <|
      ((Algebra.TensorProduct.comm A A[ε] T).trans
        (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T)).symm.toEquiv.trans <|
          Polynomial.aevalEquiv A[ε] (A[ε] ⊗[A] T)

/-- The point of the Weil restriction of the affine line corresponding to $`(t_0, t_1)` is
$`t = t_0 + t_1\varepsilon`. -/
@[simp]
lemma dualNumberAffineLineHomEquiv_apply_X (T : Type*) [CommRing T] [Algebra A T]
    (g : MvPolynomial (Fin 2) A →ₐ[A] T) :
    dualNumberAffineLineHomEquiv A T g Polynomial.X =
      (1 : A[ε]) ⊗ₜ g (MvPolynomial.X 0) + ε ⊗ₜ g (MvPolynomial.X 1) := by
  refine (Polynomial.aeval_X (R := A[ε]) _).trans ((AlgEquiv.symm_apply_eq _).2 ?_)
  ext <;> simp

/-- Conversely, the first coordinate $`t_0` of the pair attached to a point {lean}`f` of the Weil
restriction of the affine line is the constant term of {lean}`f Polynomial.X` under
$`A[\varepsilon] \otimes_{A} T \simeq T[\varepsilon]`. -/
@[simp]
lemma dualNumberAffineLineHomEquiv_symm_apply_X_zero (T : Type*) [CommRing T] [Algebra A T]
    (f : A[ε][X] →ₐ[A[ε]] A[ε] ⊗[A] T) :
    (dualNumberAffineLineHomEquiv A T).symm f (MvPolynomial.X 0) =
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T
        (Algebra.TensorProduct.comm A A[ε] T (f Polynomial.X))).fst := by
  simp [dualNumberAffineLineHomEquiv]

/-- Conversely, the second coordinate $`t_1` of the pair attached to a point {lean}`f` of the Weil
restriction of the affine line is the $`\varepsilon`-coefficient of {lean}`f Polynomial.X` under
$`A[\varepsilon] \otimes_{A} T \simeq T[\varepsilon]`. -/
@[simp]
lemma dualNumberAffineLineHomEquiv_symm_apply_X_one (T : Type*) [CommRing T] [Algebra A T]
    (f : A[ε][X] →ₐ[A[ε]] A[ε] ⊗[A] T) :
    (dualNumberAffineLineHomEquiv A T).symm f (MvPolynomial.X 1) =
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T
        (Algebra.TensorProduct.comm A A[ε] T (f Polynomial.X))).snd := by
  simp [dualNumberAffineLineHomEquiv]

/-- A point $`t = t_0 + t_1\varepsilon` of the Weil restriction of the affine line is a unit exactly
when $`t_0` is. -/
lemma isUnit_dualNumberAffineLineHomEquiv_apply_X_iff (T : Type*) [CommRing T] [Algebra A T]
    (g : MvPolynomial (Fin 2) A →ₐ[A] T) :
    IsUnit (dualNumberAffineLineHomEquiv A T g Polynomial.X) ↔
      IsUnit (g (MvPolynomial.X 0)) := by
  rw [dualNumberAffineLineHomEquiv_apply_X, ← (MulEquiv.isUnit_map
    ((Algebra.TensorProduct.comm A A[ε] T).trans
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T)).toMulEquiv),
    TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp

variable {A} in
/-- {name}`dualNumberAffineLineHomEquiv` is natural in the {lean}`A`-algebra {lean}`T`. -/
lemma dualNumberAffineLineHomEquiv_comp {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (g : MvPolynomial (Fin 2) A →ₐ[A] T) (h : T →ₐ[A] T') :
    dualNumberAffineLineHomEquiv A T' (h.comp g) =
      (Algebra.TensorProduct.map (AlgHom.id A[ε] A[ε]) h).comp
        (dualNumberAffineLineHomEquiv A T g) := by
  ext
  simp

/-- Along $`A \to A[\varepsilon]`, the Weil restriction of the affine line
$`\mathbb{A}^1 = h_{A[\varepsilon][X]}` is the affine plane $`\mathbb{A}^2 = h_{A[X_0, X_1]}`,
writing $`t = t_0 + t_1\varepsilon`. -/
noncomputable def weilRestrictionDualNumberAffineLineIso :
    weilRestriction A A[ε] (yoneda.obj (op (CommAlgCat.of A[ε] A[ε][X]))) ≅
      yoneda.obj (op (CommAlgCat.of A (MvPolynomial (Fin 2) A))) :=
  (weilRestrictionRepresentableByOfHomEquiv (fun T => dualNumberAffineLineHomEquiv A T)
    fun g h => dualNumberAffineLineHomEquiv_comp g h.hom).toIso.symm

/-- The forward map of {name}`weilRestrictionDualNumberAffineLineIso` is the inverse of
{name}`dualNumberAffineLineHomEquiv`. -/
@[simp]
lemma weilRestrictionDualNumberAffineLineIso_hom_app (T : (CommAlgCat.{u} A)ᵒᵖ)
    (f : (weilRestriction A A[ε] (yoneda.obj (op (CommAlgCat.of A[ε] A[ε][X])))).obj (op T)) :
    ((weilRestrictionDualNumberAffineLineIso A).hom.app (op T) f).unop.hom =
      (dualNumberAffineLineHomEquiv A T.unop).symm f.unop.hom :=
  (rfl)

/-- The inverse map of {name}`weilRestrictionDualNumberAffineLineIso` is
{name}`dualNumberAffineLineHomEquiv`. -/
@[simp]
lemma weilRestrictionDualNumberAffineLineIso_inv_app (T : (CommAlgCat.{u} A)ᵒᵖ)
    (g : T ⟶ op (CommAlgCat.of A (MvPolynomial (Fin 2) A))) :
    ((weilRestrictionDualNumberAffineLineIso A).inv.app (op T) g).unop.hom =
      dualNumberAffineLineHomEquiv A T.unop g.unop.hom :=
  (rfl)

end DualNumber

end TauCeti.FunctorOfPoints
