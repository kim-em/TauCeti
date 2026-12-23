/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import scripts.DocRoles

set_option doc.verso true

/-!
# Tangent spaces of functors of points via dual numbers

For a presheaf
$`F : (\operatorname{CommAlgCat} R)^{\mathrm{op}\,\mathrm{op}} \to \operatorname{Type} u` on the
algebraic affine site, an $`R`-algebra $`A` and a point $`x : F(A)`, the tangent space of $`F` at
$`x` is the fibre over $`x` of the map $`F(A[\varepsilon]) \to F(A)` induced by the projection
$`\pi_A : A[\varepsilon] \to A`, $`\varepsilon \mapsto 0`. Here $`A[\varepsilon]` is Mathlib's
{forward_lean}`DualNumber A` and $`\pi_A` is {name}`TrivSqZeroExt.fstHom`, packaged in
{name}`CommAlgCat` of $`R` as {name}`CommAlgCat.sqZeroExtFst` applied to $`A` and $`A`.

## Main declarations

* {forward}`TauCeti.FunctorOfPoints.tangentSpace` of $`F` at $`x`: the tangent space of $`F` at
  $`x`, with the constructor
  {forward (full := TauCeti.FunctorOfPoints.tangentSpace.mk)}`tangentSpace.mk` and the underlying
  point {forward (full := TauCeti.FunctorOfPoints.tangentSpace.val)}`tangentSpace.val`.
* {forward}`TauCeti.FunctorOfPoints.tangentMap` of α at $`x`: the differential of a natural
  transformation $`\alpha : F \longrightarrow G` at $`x`, with
  {forward (full := TauCeti.FunctorOfPoints.tangentMap_id)}`tangentMap_id` and
  {forward (full := TauCeti.FunctorOfPoints.tangentMap_comp)}`tangentMap_comp`.
* {forward}`TauCeti.FunctorOfPoints.tangentSpaceCorepresentableEquiv`: for the affine functor
  $`h_B = \operatorname{yoneda}(\operatorname{op}(B))` and a point $`x`, an $`R`-algebra
  homomorphism from $`B` to $`A`, tangent vectors at $`x` are the $`R`-derivations $`B \to A`, where
  $`A` is a $`B`-module through $`x`.
* {forward}`TauCeti.FunctorOfPoints.tangentSpaceCorepresentableEquivKaehler`: the same tangent space
  is equivalent to the $`B`-linear maps $`\Omega_{B/R} \to A`, by the universal property of Kähler
  differentials.
* {forward}`TauCeti.FunctorOfPoints.tangentSpaceCorepresentableModule`: the $`A`-module structure on
  the affine tangent space transported from derivations, together with the linear versions
  {forward (full := TauCeti.FunctorOfPoints.tangentSpaceCorepresentableLinearEquiv)}`tangentSpaceCorepresentableLinearEquiv`
  and
  {forward (full := TauCeti.FunctorOfPoints.tangentSpaceCorepresentableLinearEquivKaehler)}`tangentSpaceCorepresentableLinearEquivKaehler`.

The transported module structure is a definition rather than an instance: the intrinsic module
structure on the tangent space of an infinitesimally linear functor is the general structure,
and it is compared with this one on representable functors.

## References

* M. Demazure and P. Gabriel, _Groupes algébriques_, Tome I, Chapitre II, §4.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt CommAlgCat

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R]

-- `@[expose]` is required by the compiler: without it, `mk`, `val` and `tangentMap` fail with
-- a mismatch between the locally inferred compilation type and the exported one.
/-- The tangent space of a presheaf {lean}`F` on the algebraic affine site at a point $`x : F(A)`:
the elements of $`F(A[\varepsilon])` lying over {lean}`x` along $`\pi_A : A[\varepsilon] \to A`,
which is {lean}`CommAlgCat.sqZeroExtFst A A`, that is, {name}`TrivSqZeroExt.fstHom` on
{lean}`DualNumber A`. -/
@[expose] def tangentSpace (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : Type u :=
  {v : F.obj (op (op (CommAlgCat.of R (DualNumber A)))) // F.map (sqZeroExtFst A A).op.op v = x}

namespace tangentSpace

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}

/-- The tangent vector given by a point of $`F(A[\varepsilon])` lying over {lean}`x`. -/
def mk (v : F.obj (op (op (sqZeroExt A A)))) (h : F.map (sqZeroExtFst A A).op.op v = x) :
    tangentSpace F x :=
  ⟨v, h⟩

/-- The underlying point of $`F(A[\varepsilon])` of a tangent vector. -/
def val (v : tangentSpace F x) : F.obj (op (op (sqZeroExt A A))) :=
  Subtype.val v

/-- A tangent vector lies over its base point. -/
lemma map_val (v : tangentSpace F x) : F.map (sqZeroExtFst A A).op.op v.val = x :=
  Subtype.property v

@[simp]
lemma mk_val (v : F.obj (op (op (sqZeroExt A A)))) (h : F.map (sqZeroExtFst A A).op.op v = x) :
    (mk v h).val = v :=
  (rfl)

@[simp]
lemma mk_val_map_val (v : tangentSpace F x) : mk v.val v.map_val = v :=
  (rfl)

@[ext]
lemma ext {v w : tangentSpace F x} (h : v.val = w.val) : v = w :=
  Subtype.ext h

end tangentSpace

section tangentMap

variable {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A : CommAlgCat.{u} R}

/-- The differential of a natural transformation $`\alpha : F \longrightarrow G` at a point
$`x : F(A)`: apply {lean}`α` at $`A[\varepsilon]`. -/
def tangentMap (α : F ⟶ G) (x : F.obj (op (op A))) :
    tangentSpace F x → tangentSpace G (α.app _ x) :=
  fun v ↦ .mk (α.app _ v.val) (by rw [← NatTrans.naturality_apply, v.map_val])

@[simp]
lemma tangentMap_val (α : F ⟶ G) (x : F.obj (op (op A))) (v : tangentSpace F x) :
    (tangentMap α x v).val = α.app _ v.val :=
  (rfl)

/-- The differential of the identity is the identity. -/
@[simp]
lemma tangentMap_id (x : F.obj (op (op A))) (v : tangentSpace F x) :
    tangentMap (𝟙 F) x v = v :=
  (rfl)

/-- The differential of a composite is the composite of the differentials. -/
@[simp]
lemma tangentMap_comp (α : F ⟶ G) (β : G ⟶ H) (x : F.obj (op (op A))) (v : tangentSpace F x) :
    tangentMap (α ≫ β) x v = tangentMap β (α.app _ x) (tangentMap α x v) :=
  (rfl)

end tangentMap

section Corepresentable

variable {B A : CommAlgCat.{u} R}

/-- An {lean}`A`-point of $`h_B` is a morphism $`B \longrightarrow A` of {lean}`R`-algebras. -/
abbrev corepresentablePoint (x : (yoneda.obj (op B)).obj (op (op A))) : B →ₐ[R] A :=
  x.unop.hom

/-- The {lean}`A`-points of $`h_B` are the {lean}`R`-algebra maps $`B \to A`. -/
@[expose] def corepresentablePointEquiv : (yoneda.obj (op B)).obj (op (op A)) ≃ (B →ₐ[R] A) where
  toFun x := corepresentablePoint x
  invFun f := (CommAlgCat.ofHom f).op
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma corepresentablePointEquiv_apply (x : (yoneda.obj (op B)).obj (op (op A))) :
    corepresentablePointEquiv x = x.unop.hom :=
  (rfl)

@[simp]
lemma corepresentablePointEquiv_symm_apply_unop_hom (f : B →ₐ[R] A) :
    (corepresentablePointEquiv.symm f : (yoneda.obj (op B)).obj (op (op A))).unop.hom = f :=
  (rfl)

/-- The action of an algebra map {lean}`f` on points of $`h_B` is postcomposition with {lean}`f`. -/
@[simp]
lemma yoneda_map_op_op_unop {X Y : CommAlgCat.{u} R} (f : X ⟶ Y)
    (ψ : (yoneda.obj (op B)).obj (op (op X))) :
    ((yoneda.obj (op B)).map f.op.op ψ).unop = ψ.unop ≫ f :=
  (rfl)

/-- The tangent vectors at {lean}`x` of the affine functor $`h_B` are the {lean}`R`-algebra maps
$`B \to A[\varepsilon]` lifting {lean}`x` along $`\pi_A`. -/
def tangentSpaceCorepresentableEquivLift (x : (yoneda.obj (op B)).obj (op (op A))) :
    tangentSpace (yoneda.obj (op B)) x ≃
      {ψ : B →ₐ[R] DualNumber A // (fstHom R A A).comp ψ = corepresentablePoint x} where
  toFun v := ⟨v.val.unop.hom, congrArg (fun y : op A ⟶ op B ↦ y.unop.hom) v.map_val⟩
  invFun ψ := .mk (CommAlgCat.ofHom ψ.val).op
    (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ψ.property))
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma tangentSpaceCorepresentableEquivLift_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op B)) x) :
    (tangentSpaceCorepresentableEquivLift x v).val = v.val.unop.hom :=
  (rfl)

/-- The {lean}`B`-algebra structure on {lean}`A` through the point {lean}`x : B →ₐ[R] A`. Not an
instance: it depends on the point. -/
abbrev corepresentablePointAlgebra (x : (yoneda.obj (op B)).obj (op (op A))) : Algebra B A :=
  (corepresentablePoint x).toRingHom.toAlgebra

/-- The algebra structure through a point of $`h_B` makes $`R \to B \to A` a scalar tower. -/
lemma corepresentablePoint_isScalarTower (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    IsScalarTower R B A :=
  letI := corepresentablePointAlgebra x
  IsScalarTower.of_algHom (corepresentablePoint x)

/-- *The affine case.* Tangent vectors of the affine functor
$`h_B = \operatorname{yoneda}(\operatorname{op}(B))` at a point {lean}`x : B →ₐ[R] A` are the
{lean}`R`-derivations $`B \to A`, for the {lean}`B`-module structure on {lean}`A` through {lean}`x`.
-/
noncomputable def tangentSpaceCorepresentableEquiv (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    tangentSpace (yoneda.obj (op B)) x ≃ Derivation R B A :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  (tangentSpaceCorepresentableEquivLift x).trans
    (derivationToTrivSqZeroExtEquivLift R B A).symm

@[simp]
lemma tangentSpaceCorepresentableEquiv_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op B)) x) (b : B) :
    tangentSpaceCorepresentableEquiv x v b = snd (v.val.unop.hom b) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  derivationToTrivSqZeroExtEquivLift_symm_apply _ b

@[simp]
lemma tangentSpaceCorepresentableEquiv_symm_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (d : letI := corepresentablePointAlgebra x; Derivation R B A) (b : B) :
    ((tangentSpaceCorepresentableEquiv x).symm d).val.unop.hom b =
      inl (corepresentablePoint x b) + inr (d b) := by
  let := corepresentablePointAlgebra x
  have := corepresentablePoint_isScalarTower x
  ext
  · rw [fst_add, fst_inl, fst_inr, add_zero]
    exact derivationToTrivSqZeroExtEquivLift_apply_fst (B := A) d b
  · rw [snd_add, snd_inl, snd_inr, zero_add]
    exact derivationToTrivSqZeroExtEquivLift_apply_snd (B := A) d b

/-- The universal property of Kähler differentials, {lean}`A`-linearly: for {lean}`A` a
{lean}`B`-algebra through the point {lean}`x`, derivations $`B \to A` are {lean}`B`-linear maps
{lean}`Ω[B⁄R] → A`. -/
noncomputable def corepresentableDerivationLinearEquivKaehler
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    Derivation R B A ≃ₗ[A] (Ω[B⁄R] →ₗ[B] A) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  { (KaehlerDifferential.linearMapEquivDerivation R B).symm with
    map_smul' a d := (KaehlerDifferential.linearMapEquivDerivation R B).injective <| by
      ext b
      simp }

@[simp]
lemma corepresentableDerivationLinearEquivKaehler_apply_D
    (x : (yoneda.obj (op B)).obj (op (op A)))
    (d : letI := corepresentablePointAlgebra x; Derivation R B A) (b : B) :
    corepresentableDerivationLinearEquivKaehler x d (KaehlerDifferential.D R B b) = d b := by
  let := corepresentablePointAlgebra x
  have := corepresentablePoint_isScalarTower x
  exact Derivation.liftKaehlerDifferential_comp_D _ b

/-- The tangent space of $`h_B` at {lean}`x : B →ₐ[R] A` is the $`B`-linear maps from $`\Omega[B/R]`
to $`A`, by the universal property of Kähler differentials. -/
noncomputable def tangentSpaceCorepresentableEquivKaehler
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    tangentSpace (yoneda.obj (op B)) x ≃ (Ω[B⁄R] →ₗ[B] A) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableEquiv x).trans
    (corepresentableDerivationLinearEquivKaehler x).toEquiv

@[simp]
lemma tangentSpaceCorepresentableEquivKaehler_apply_D
    (x : (yoneda.obj (op B)).obj (op (op A))) (v : tangentSpace (yoneda.obj (op B)) x) (b : B) :
    tangentSpaceCorepresentableEquivKaehler x v (KaehlerDifferential.D R B b) =
      snd (v.val.unop.hom b) :=
  (corepresentableDerivationLinearEquivKaehler_apply_D x _ b).trans
    (tangentSpaceCorepresentableEquiv_apply x v b)

/-- The additive group structure on the tangent space of the affine functor $`h_B` at {lean}`x`,
transported from the $`R`-derivations {name}`Derivation` from $`B` to $`A` along
{name}`tangentSpaceCorepresentableEquiv`. -/
noncomputable abbrev tangentSpaceCorepresentableAddCommGroup
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    AddCommGroup (tangentSpace (yoneda.obj (op B)) x) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableEquiv x).addCommGroup

/-- The {lean}`A`-module structure on the tangent space of the affine functor $`h_B` at {lean}`x`,
transported from the {lean}`A`-module {name}`Derivation` (the $`R`-derivations from $`B` to $`A`)
along {name}`tangentSpaceCorepresentableEquiv`. -/
noncomputable abbrev tangentSpaceCorepresentableModule
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := tangentSpaceCorepresentableAddCommGroup x
    Module A (tangentSpace (yoneda.obj (op B)) x) :=
  letI := corepresentablePointAlgebra x
  letI := tangentSpaceCorepresentableAddCommGroup x
  (tangentSpaceCorepresentableEquiv x).addEquiv.module A

/-- {name}`tangentSpaceCorepresentableEquiv` is {lean}`A`-linear for the transported module
structure. -/
noncomputable def tangentSpaceCorepresentableLinearEquiv
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    letI := tangentSpaceCorepresentableAddCommGroup x
    letI := tangentSpaceCorepresentableModule x
    tangentSpace (yoneda.obj (op B)) x ≃ₗ[A] Derivation R B A :=
  letI := corepresentablePointAlgebra x
  letI := tangentSpaceCorepresentableAddCommGroup x
  (tangentSpaceCorepresentableEquiv x).addEquiv.linearEquiv A

@[simp]
lemma tangentSpaceCorepresentableLinearEquiv_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op B)) x) :
    tangentSpaceCorepresentableLinearEquiv x v = tangentSpaceCorepresentableEquiv x v :=
  (rfl)

/-- The tangent space of $`h_B` at {lean}`x` is {lean}`A`-linearly equivalent to the $`B`-linear
maps $`\Omega_{B/R} \to A`, for the transported module structure
{name}`tangentSpaceCorepresentableModule`. -/
noncomputable def tangentSpaceCorepresentableLinearEquivKaehler
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    letI := tangentSpaceCorepresentableAddCommGroup x
    letI := tangentSpaceCorepresentableModule x
    tangentSpace (yoneda.obj (op B)) x ≃ₗ[A] (Ω[B⁄R] →ₗ[B] A) :=
  letI := corepresentablePointAlgebra x
  letI := tangentSpaceCorepresentableAddCommGroup x
  letI := tangentSpaceCorepresentableModule x
  (tangentSpaceCorepresentableLinearEquiv x).trans (corepresentableDerivationLinearEquivKaehler x)

@[simp]
lemma tangentSpaceCorepresentableLinearEquivKaehler_apply
    (x : (yoneda.obj (op B)).obj (op (op A))) (v : tangentSpace (yoneda.obj (op B)) x) :
    tangentSpaceCorepresentableLinearEquivKaehler x v =
      tangentSpaceCorepresentableEquivKaehler x v :=
  (rfl)

end Corepresentable

end TauCeti.FunctorOfPoints
