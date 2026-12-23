/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.MvPolynomial
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The tangent-bundle functor

For a presheaf $`F` on the algebraic affine site, the tangent-bundle functor is
$`\operatorname{tangentFunctor}(F) : A \mapsto F(A[\varepsilon])`, obtained by precomposing $`F`
with the dual-number functor $`A \mapsto A[\varepsilon]` on test algebras. The projections
$`\pi_A : A[\varepsilon] \to A` give a natural transformation
{forward}`TauCeti.FunctorOfPoints.tangentFunctorπ`
$`F : \operatorname{tangentFunctor}(F) \longrightarrow F`, whose fibre over $`x : F(A)` is the
tangent space $`\operatorname{tangentSpace}(F, x)`.

For affine space,
$`\operatorname{tangentFunctor}(\mathbb{A}^{\sigma}) \cong \mathbb{A}^{\sigma \oplus \sigma}`: an
$`A[\varepsilon]`-point $`X_i \mapsto a_i + b_i \varepsilon` of $`\mathbb{A}^{\sigma}` is the
$`A`-point $`(a, b)` of $`\mathbb{A}^{\sigma \oplus \sigma}`, and the projection to
$`\mathbb{A}^{\sigma}` forgets $`b`.

## Main declarations

* {forward}`TauCeti.FunctorOfPoints.tangentFunctor` $`F` and
  {forward}`TauCeti.FunctorOfPoints.tangentFunctorπ` $`F`.
* {forward}`TauCeti.FunctorOfPoints.tangentFunctorFiberEquiv`: the fibre of
  {forward (full := TauCeti.FunctorOfPoints.tangentFunctorπ)}`tangentFunctorπ` $`F` over $`x` is
  $`\operatorname{tangentSpace}(F, x)`.
* {forward}`TauCeti.FunctorOfPoints.tangentFunctorAffineSpaceIso`:
  $`\operatorname{tangentFunctor}(\mathbb{A}^{\sigma}) \cong \mathbb{A}^{\sigma \oplus \sigma}`,
  with
  {forward (full := TauCeti.FunctorOfPoints.tangentFunctorAffineSpaceIso_inv_comp_π)}`tangentFunctorAffineSpaceIso_inv_comp_π`
  identifying the projection.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt CommAlgCat MvPolynomial

universe u

variable {R : Type u} [CommRing R]

namespace TauCeti.FunctorOfPoints

/-- The tangent-bundle functor $`A \mapsto F(A[\varepsilon])` of a presheaf {lean}`F` on the
algebraic affine site. Exposed so that its values are $`F(A[\varepsilon])` definitionally. -/
@[expose] noncomputable def tangentFunctor (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u :=
  (dualNumberFunctor R).op.op ⋙ F

lemma tangentFunctor_obj (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (A : CommAlgCat.{u} R) :
    (tangentFunctor F).obj (op (op A)) = F.obj (op (op (sqZeroExt A A))) :=
  (rfl)

@[simp]
lemma tangentFunctor_map (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) {A A' : CommAlgCat.{u} R}
    (φ : A ⟶ A') : (tangentFunctor F).map φ.op.op = F.map (dualNumberBaseChange φ).op.op :=
  (rfl)

/-- The projection {lean}`tangentFunctor F ⟶ F` induced by $`\pi_A : A[\varepsilon] \to A`: the
image under {lean}`F` of the natural projection {name}`CommAlgCat.dualNumberFunctorFst`. -/
noncomputable def tangentFunctorπ (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    tangentFunctor F ⟶ F :=
  Functor.whiskerRight (NatTrans.op (NatTrans.op (dualNumberFunctorFst R))) F

@[simp]
lemma tangentFunctorπ_app (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (A : CommAlgCat.{u} R) :
    (tangentFunctorπ F).app (op (op A)) = F.map (sqZeroExtFst A A).op.op :=
  (rfl)

/-- The tangent-bundle functor is functorial in the presheaf. -/
noncomputable def tangentFunctorMap {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    tangentFunctor F ⟶ tangentFunctor G :=
  Functor.whiskerLeft _ α

@[simp]
lemma tangentFunctorMap_app {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (A : CommAlgCat.{u} R) :
    (tangentFunctorMap α).app (op (op A)) = α.app (op (op (sqZeroExt A A))) :=
  (rfl)

@[simp]
lemma tangentFunctorMap_id (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    tangentFunctorMap (𝟙 F) = 𝟙 (tangentFunctor F) :=
  (rfl)

@[simp]
lemma tangentFunctorMap_comp {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G) (β : G ⟶ H) :
    tangentFunctorMap (α ≫ β) = tangentFunctorMap α ≫ tangentFunctorMap β :=
  (rfl)

/-- The induced map of tangent-bundle functors lies over the original map. -/
@[reassoc (attr := simp)]
lemma tangentFunctorMap_π {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    tangentFunctorMap α ≫ tangentFunctorπ G = tangentFunctorπ F ≫ α := by
  ext X : 2
  exact (α.naturality _).symm

/-- The fiber of {lean}`tangentFunctorπ F` over $`x : F(A)` is the tangent space of {lean}`F` at
{lean}`x`. -/
noncomputable def tangentFunctorFiberEquiv (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    {v : (tangentFunctor F).obj (op (op A)) // (tangentFunctorπ F).app _ v = x} ≃
      tangentSpace F x where
  toFun v := .mk v.val v.property
  invFun v := ⟨v.val, v.map_val⟩
  left_inv _ := Subtype.ext (tangentSpace.mk_val _ _)
  right_inv v := tangentSpace.mk_val_map_val v

@[simp]
lemma tangentFunctorFiberEquiv_apply_val (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))
    (v : {v : (tangentFunctor F).obj (op (op A)) // (tangentFunctorπ F).app _ v = x}) :
    (tangentFunctorFiberEquiv F x v).val = v.val :=
  tangentSpace.mk_val _ _

@[simp]
lemma tangentFunctorFiberEquiv_symm_apply_coe (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) (v : tangentSpace F x) :
    ((tangentFunctorFiberEquiv F x).symm v : (tangentFunctor F).obj (op (op A))) = v.val :=
  (rfl)

section AffineSpace

variable {σ : Type u}

/-- An $`A[\varepsilon]`-point $`X_i \mapsto a_i + b_i \varepsilon` of $`\mathbb{A}^{\sigma}` is the
{lean}`A`-point $`(a, b)` of $`\mathbb{A}^{\sigma \oplus \sigma}`. -/
private noncomputable def tangentFunctorAffineSpaceEquiv (A : CommAlgCat.{u} R) :
    (tangentFunctor (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R))))).obj (op (op A)) ≃
      (yoneda.obj (op (CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)))).obj (op (op A)) :=
  (corepresentablePointEquiv (B := CommAlgCat.of R (MvPolynomial σ R)) (A := sqZeroExt A A)).trans
    (dualNumberAlgHomEquiv.trans (corepresentablePointEquiv
      (B := CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)) (A := A)).symm)

/-- *The tangent bundle of affine space.*
$`\operatorname{tangentFunctor}(\mathbb{A}^{\sigma}) \cong \mathbb{A}^{\sigma \oplus \sigma}`: an
$`A[\varepsilon]`-point $`X_i \mapsto a_i + b_i \varepsilon` of $`\mathbb{A}^{\sigma}` corresponds
to the $`A`-point $`(a, b)`. -/
noncomputable def tangentFunctorAffineSpaceIso :
    tangentFunctor (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) ≅
      yoneda.obj (op (CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R))) :=
  NatIso.ofComponents (fun X ↦ (tangentFunctorAffineSpaceEquiv X.unop.unop).toIso)
    fun {X Y} f ↦ by
      obtain ⟨⟨A⟩⟩ := X
      obtain ⟨⟨A'⟩⟩ := Y
      obtain ⟨⟨φ⟩⟩ := f
      ext ψ
      -- Both sides are points of `𝔸^(σ ⊕ σ)`. On underlying algebra maps the square is the
      -- naturality of `dualNumberAlgHomEquiv` in the coefficient algebra: the components of the
      -- iso are `corepresentablePointEquiv` conjugates of `dualNumberAlgHomEquiv`, the action
      -- of `tangentFunctor` on `φ` is postcomposition with `dualNumberBaseChange φ`, which is
      -- `ofHom φ.hom.dualNumberMap`, and these unfold definitionally.
      exact Quiver.Hom.unop_inj <| CommAlgCat.hom_ext <|
        dualNumberAlgHomEquiv_dualNumberMap φ.hom ψ.unop.hom

/-- The {lean}`A`-point of $`\mathbb{A}^{\sigma \oplus \sigma}` attached to an
$`A[\varepsilon]`-point {lean}`ψ` of $`\mathbb{A}^{\sigma}` has coordinates
$`\operatorname{fst}(\psi(X(i)))` on the first copy of the variables. -/
@[simp]
lemma tangentFunctorAffineSpaceIso_hom_app_X_inl (A : CommAlgCat.{u} R)
    (ψ : (tangentFunctor (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R))))).obj (op (op A)))
    (i : σ) :
    ((tangentFunctorAffineSpaceIso.hom.app (op (op A)) ψ).unop.hom (X (Sum.inl i)) : A) =
      fst (ψ.unop.hom (X i)) :=
  dualNumberAlgHomEquiv_apply_X_inl _ i

/-- The {lean}`A`-point of $`\mathbb{A}^{\sigma \oplus \sigma}` attached to an
$`A[\varepsilon]`-point {lean}`ψ` of $`\mathbb{A}^{\sigma}` has coordinates
$`\operatorname{snd}(\psi(X(i)))` on the second copy of the variables. -/
@[simp]
lemma tangentFunctorAffineSpaceIso_hom_app_X_inr (A : CommAlgCat.{u} R)
    (ψ : (tangentFunctor (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R))))).obj (op (op A)))
    (i : σ) :
    ((tangentFunctorAffineSpaceIso.hom.app (op (op A)) ψ).unop.hom (X (Sum.inr i)) : A) =
      snd (ψ.unop.hom (X i)) :=
  dualNumberAlgHomEquiv_apply_X_inr _ i

/-- The $`A[\varepsilon]`-point of $`\mathbb{A}^{\sigma}` attached to an {lean}`A`-point {lean}`ψ`
of $`\mathbb{A}^{\sigma \oplus \sigma}` is
$`X_i \mapsto \psi(X(\operatorname{inl}(i))) + \psi(X(\operatorname{inr}(i)))\,\varepsilon`. -/
-- Not a simp lemma: its left-hand side is not in simp normal form, because the codomain of the
-- algebra map is `(dualNumberFunctor R).op.op.obj _`, which `simp` reduces first.
lemma tangentFunctorAffineSpaceIso_inv_app_X (A : CommAlgCat.{u} R)
    (ψ : (yoneda.obj (op (CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)))).obj (op (op A))) (i : σ) :
    (tangentFunctorAffineSpaceIso.inv.app (op (op A)) ψ).unop.hom (X i) =
      inl (ψ.unop.hom (X (Sum.inl i))) + inr (ψ.unop.hom (X (Sum.inr i))) :=
  dualNumberAlgHomEquiv_symm_apply_X _ i

/-- Under {name}`tangentFunctorAffineSpaceIso`, the projection to $`\mathbb{A}^{\sigma}` is renaming
along {name}`Sum.inl`. -/
@[reassoc (attr := simp)]
lemma tangentFunctorAffineSpaceIso_inv_comp_π :
    (tangentFunctorAffineSpaceIso (R := R) (σ := σ)).inv ≫
        tangentFunctorπ (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) =
      yoneda.map (CommAlgCat.ofHom (rename (R := R) (Sum.inl : σ → σ ⊕ σ)) :
        CommAlgCat.of R (MvPolynomial σ R) ⟶ CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)).op := by
  ext ⟨⟨A⟩⟩ ψ
  -- On underlying algebra maps, `π` is postcomposition with `fstHom R A A` (the definition of
  -- `sqZeroExtFst A A` is `ofHom (fstHom R A A)`), the inverse of the iso is
  -- `dualNumberAlgHomEquiv.symm`, and the square is `fstHom_comp_dualNumberAlgHomEquiv_symm`.
  exact Quiver.Hom.unop_inj <| CommAlgCat.hom_ext <|
    fstHom_comp_dualNumberAlgHomEquiv_symm ψ.unop.hom

end AffineSpace

end TauCeti.FunctorOfPoints
