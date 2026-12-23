/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.Tilde
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative spectrum of the symmetric algebra of $`\widetilde{M}`

For a commutative ring $`R` and an $`R`-module $`M`, the relative spectrum
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` of the symmetric
algebra of the associated quasicoherent sheaf $`\widetilde{M}` is the spectrum
$`\operatorname{Spec}(\operatorname{Sym}_R M)` of the symmetric algebra of $`M`, as schemes over
$`\operatorname{Spec} R`
({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeIso)}`relativeSpecSymmetricAlgebraTildeIso`).
No finiteness, freeness or projectivity assumption on $`M` is needed.

Both schemes represent $`R`-linear maps from $`M` to global functions. For a scheme
$`q : T \longrightarrow \operatorname{Spec} R`, regard $`\Gamma(T, \top)` as an $`R`-module through
$`R \cong \Gamma(\operatorname{Spec} R, \top) \longrightarrow \Gamma(T, \top)`. Then:

* module maps $`\widetilde{M} \longrightarrow q_* \mathcal{O}_T` are the $`R`-linear maps
  $`M \to \Gamma(T, \top)`, by the adjunction between $`\widetilde{(-)}` and global sections
  ({name (full := AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv)}`Scheme.Hom.tildeHomPushforwardEquiv`),
  naturally in $`T`
  ({name (full := AlgebraicGeometry.Scheme.Hom.tildeHomPushforwardEquiv_comp)}`Scheme.Hom.tildeHomPushforwardEquiv_comp`).
  Combined with the universal property of $`\operatorname{Spec}_X(\operatorname{Sym} F)`, the points
  $`T \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`
  over $`\operatorname{Spec} R` are these linear maps
  ({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeHomEquiv)}`relativeSpecSymmetricAlgebraTildeHomEquiv`),
  and the morphism induced by $`f : N \longrightarrow M` precomposes them with $`f`
  ({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpec_map)}`relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpec_map`);
* morphisms $`T \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R M)` over
  $`\operatorname{Spec} R` are the $`R`-algebra maps $`\operatorname{Sym}_R M \to \Gamma(T, \top)`,
  hence again these linear maps, by the adjunction between $`\operatorname{Spec}` and global
  sections and the universal property of $`\operatorname{Sym}_R M`.

The isomorphism is built from these two descriptions. Its forward map corresponds to the
$`R`-algebra map
$`\operatorname{Sym}_R M \to \Gamma(\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}), \top)`
extending the tautological linear map
({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeIso_hom_left_appTop_ι)}`relativeSpecSymmetricAlgebraTildeIso_hom_left_appTop_ι`),
and its inverse is the point of
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` over
$`\operatorname{Spec}(\operatorname{Sym}_R M)` given by the generators
$`m \in \operatorname{Sym}_R M`
({forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeHomEquiv_forget_map_inv_apply)}`relativeSpecSymmetricAlgebraTildeHomEquiv_forget_map_inv_apply`).

This is the affine computation of $`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)`
through the equivalence {name (full := AlgebraicGeometry.tildeEquiv)}`tildeEquiv` between
$`R`-modules and quasicoherent sheaves on $`\operatorname{Spec} R`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeHomEquiv`: points of
  $`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` over
  $`\operatorname{Spec} R` are $`R`-linear maps $`M \to \Gamma(T, \top)`;
* {forward_lean}`TauCeti.AlgebraicGeometry.specSymmetricAlgebraOver M`: the scheme
  $`\operatorname{Spec}(\operatorname{Sym}_R M)` as an affine scheme over $`\operatorname{Spec} R`;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeIso`: the isomorphism
  $`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`
  of affine schemes over $`\operatorname{Spec} R`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {R : CommRingCat.{u}}

variable (M : ModuleCat.{u} R)

/-- *Points of $`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`.*
For an {lean}`R`-module {lean}`M` and a scheme $`q : T \longrightarrow \operatorname{Spec} R`,
morphisms
$`T \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`
over {lean}`Spec R` correspond to {lean}`R`-linear maps $`M \to \Gamma(T, \top)`, where {lean}`R`
acts on $`\Gamma(T, \top)` through
$`R \cong \Gamma(\operatorname{Spec} R, \top) \longrightarrow \Gamma(T, \top)`. It is
{name}`relativeSpecSymmetricAlgebraHomEquiv` followed by
{name}`Scheme.Hom.tildeHomPushforwardEquiv`. -/
def relativeSpecSymmetricAlgebraTildeHomEquiv (T : Over (Spec R)) :
    (T ⟶ (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))))) ≃
      (M →ₛₗ[((Scheme.ΓSpecIso R).inv ≫ T.hom.appTop).hom] Γ(T.left, ⊤)) :=
  (relativeSpecSymmetricAlgebraHomEquiv _ T).trans (T.hom.tildeHomPushforwardEquiv M)

/-- The linear map of a point
$`t : T \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`
over {lean}`Spec R` is that of its module map $`\widetilde{M} \longrightarrow q_* \mathcal{O}_T`. -/
lemma relativeSpecSymmetricAlgebraTildeHomEquiv_apply (T : Over (Spec R))
    (t : T ⟶ (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
      (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))))) :
    relativeSpecSymmetricAlgebraTildeHomEquiv M T t =
      T.hom.tildeHomPushforwardEquiv M (relativeSpecSymmetricAlgebraHomEquiv _ T t) :=
  (rfl)

/-- The bijection {name}`relativeSpecSymmetricAlgebraTildeHomEquiv` is natural in the scheme over
{lean}`Spec R`: composing a point with $`g : T' \longrightarrow T` over {lean}`Spec R` composes its
linear map with pullback of global functions along {lean}`g`. -/
lemma relativeSpecSymmetricAlgebraTildeHomEquiv_comp {T' T : Over (Spec R)} (g : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
      (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))))) (m : M) :
    relativeSpecSymmetricAlgebraTildeHomEquiv M T' (g ≫ t) m =
      g.left.appTop (relativeSpecSymmetricAlgebraTildeHomEquiv M T t m) := by
  rw [relativeSpecSymmetricAlgebraTildeHomEquiv_apply, relativeSpecSymmetricAlgebraHomEquiv_comp]
  exact Scheme.Hom.tildeHomPushforwardEquiv_comp g.left (Over.w g) M _ m

variable {M} in
/-- The bijection {name}`relativeSpecSymmetricAlgebraTildeHomEquiv` is natural in the module:
composing a point with the morphism
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{N})`
induced by $`f : N \longrightarrow M` precomposes its linear map with {lean}`f`. -/
lemma relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpec_map {N : ModuleCat.{u} R}
    (f : N ⟶ M) (T : Over (Spec R))
    (t : T ⟶ (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
      (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))))) (n : N) :
    relativeSpecSymmetricAlgebraTildeHomEquiv N T (t ≫ (MorphismProperty.Over.forget _ _ _).map
        ((relativeSpec (Spec R)).map
          ((symmetricAlgebra (Spec R)).map ((tildeEquiv (R := R)).functor.map f)).op)) n =
      relativeSpecSymmetricAlgebraTildeHomEquiv M T t (f n) := by
  rw [relativeSpecSymmetricAlgebraTildeHomEquiv_apply,
    relativeSpecSymmetricAlgebraTildeHomEquiv_apply,
    relativeSpecSymmetricAlgebraHomEquiv_comp_relativeSpec_map]
  exact T.hom.tildeHomPushforwardEquiv_tilde_map_comp f _ n

-- The body is exposed so that the underlying scheme and structure morphism compute, as for
-- `affineSpaceOver`.
/-- The spectrum $`\operatorname{Spec}(\operatorname{Sym}_R M)` of the symmetric algebra of an
{lean}`R`-module {lean}`M`, as an affine scheme over {lean}`Spec R`. -/
@[expose]
def specSymmetricAlgebraOver : AffineSchemeOver (Spec R) :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M))))
    inferInstance

/-- The underlying scheme of {lean}`specSymmetricAlgebraOver M` is
$`\operatorname{Spec}(\operatorname{Sym}_R M)`. -/
@[simp]
lemma specSymmetricAlgebraOver_left :
    (specSymmetricAlgebraOver M).left = Spec (.of (SymmetricAlgebra R M)) :=
  (rfl)

/-- The structure morphism of {lean}`specSymmetricAlgebraOver M` is {name}`Spec` of
$`R \to \operatorname{Sym}_R M`. -/
@[simp]
lemma specSymmetricAlgebraOver_hom :
    (specSymmetricAlgebraOver M).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M))) :=
  (rfl)

variable {M} in
/-- A linear equivalence $`e : M \simeq N` of {lean}`R`-modules induces an isomorphism
$`\operatorname{Spec}(\operatorname{Sym}_R M) \cong \operatorname{Spec}(\operatorname{Sym}_R N)`
over {lean}`Spec R`: the spectrum of the inverse of the algebra equivalence
$`\operatorname{Sym}_R M \simeq \operatorname{Sym}_R N` induced by {lean}`e`. -/
def specSymmetricAlgebraOverIso {N : ModuleCat.{u} R} (e : M ≃ₗ[R] N) :
    specSymmetricAlgebraOver M ≅ specSymmetricAlgebraOver N :=
  MorphismProperty.Over.isoMk
    (Scheme.Spec.mapIso
      (SymmetricAlgebra.mapEquiv R e).symm.toRingEquiv.toCommRingCatIso.op)
    (by
      -- The structure morphisms are `Spec` of the algebra maps, by `specSymmetricAlgebraOver_hom`;
      -- the comma-category presentation of the goal hides them from `rw`.
      change Spec.map
            (CommRingCat.ofHom (SymmetricAlgebra.mapEquiv R e).symm.toRingEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R N))) =
        Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)))
      rw [← Spec.map_comp]
      congr 1
      ext r
      exact (SymmetricAlgebra.mapEquiv R e).symm.commutes r)

variable {M} in
/-- The isomorphism {lean}`specSymmetricAlgebraOverIso e` is the spectrum of the inverse of the
algebra equivalence of symmetric algebras induced by {lean}`e`. -/
@[simp]
lemma specSymmetricAlgebraOverIso_hom_left {N : ModuleCat.{u} R} (e : M ≃ₗ[R] N) :
    (specSymmetricAlgebraOverIso e).hom.left =
      Spec.map (CommRingCat.ofHom (SymmetricAlgebra.mapEquiv R e).symm.toRingEquiv.toRingHom) :=
  (rfl)

variable {M} in
/-- The inverse of {lean}`specSymmetricAlgebraOverIso e` is the spectrum of the algebra equivalence
of symmetric algebras induced by {lean}`e`. -/
@[simp]
lemma specSymmetricAlgebraOverIso_inv_left {N : ModuleCat.{u} R} (e : M ≃ₗ[R] N) :
    (specSymmetricAlgebraOverIso e).inv.left =
      Spec.map (CommRingCat.ofHom (SymmetricAlgebra.mapEquiv R e).toRingEquiv.toRingHom) :=
  (rfl)

/-- The identity linear equivalence induces the identity of
$`\operatorname{Spec}(\operatorname{Sym}_R M)`. -/
@[simp]
lemma specSymmetricAlgebraOverIso_refl :
    specSymmetricAlgebraOverIso (LinearEquiv.refl R M) = Iso.refl _ := by
  ext : 1
  apply MorphismProperty.Over.Hom.ext
  rw [specSymmetricAlgebraOverIso_hom_left, SymmetricAlgebra.mapEquiv_refl]
  exact Spec.map_id _

variable {M} in
/-- Composition of linear equivalences becomes composition of the induced isomorphisms of
spectra of symmetric algebras. -/
@[simp]
lemma specSymmetricAlgebraOverIso_trans {N P : ModuleCat.{u} R} (e : M ≃ₗ[R] N)
    (d : N ≃ₗ[R] P) :
    specSymmetricAlgebraOverIso e ≪≫ specSymmetricAlgebraOverIso d =
      specSymmetricAlgebraOverIso (e.trans d) := by
  ext : 1
  apply MorphismProperty.Over.Hom.ext
  -- The underlying morphism of a composite in `AffineSchemeOver` is the composite of the
  -- underlying morphisms by definition; `Comma.comp_left` does not rewrite through this
  -- specialization of the morphism-property comma category.
  exact ((Spec.map_comp
      (CommRingCat.ofHom (SymmetricAlgebra.mapEquiv R d).symm.toRingEquiv.toRingHom)
      (CommRingCat.ofHom (SymmetricAlgebra.mapEquiv R e).symm.toRingEquiv.toRingHom)).symm.trans
    (congrArg (fun φ : SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R P ↦
      Spec.map (CommRingCat.ofHom φ.symm.toRingEquiv.toRingHom))
        (SymmetricAlgebra.mapEquiv_trans R e d)))

variable {M} in
/-- The inverse of the isomorphism induced by {lean}`e` is induced by the inverse linear
equivalence. -/
@[simp]
lemma specSymmetricAlgebraOverIso_symm {N : ModuleCat.{u} R} (e : M ≃ₗ[R] N) :
    (specSymmetricAlgebraOverIso e).symm = specSymmetricAlgebraOverIso e.symm := by
  ext : 1
  apply MorphismProperty.Over.Hom.ext
  rw [Iso.symm_hom, specSymmetricAlgebraOverIso_hom_left, specSymmetricAlgebraOverIso_inv_left,
    ← SymmetricAlgebra.mapEquiv_symm, AlgEquiv.symm_symm]

/-- The relative spectrum
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`. -/
private abbrev relSpec : AffineSchemeOver (Spec R) :=
  (relativeSpec (Spec R)).obj
    (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M)))

/-- The linear map
$`M \to \Gamma(\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}), \top)`
of the identity point. -/
private abbrev tautological :=
  relativeSpecSymmetricAlgebraTildeHomEquiv M ((MorphismProperty.Over.forget _ _ _).obj (relSpec M))
    (𝟙 _)

/-- The ring map
$`\operatorname{Sym}_R M \to \Gamma(\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}), \top)`
extending the tautological linear map, which is semilinear over
$`R \cong \Gamma(\operatorname{Spec} R, \top) \longrightarrow \Gamma(\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}), \top)`.
-/
private def toSpecRingHom :
    CommRingCat.of (SymmetricAlgebra R M) ⟶ Γ((relSpec M).left, ⊤) :=
  letI : Algebra R Γ((relSpec M).left, ⊤) :=
    ((Scheme.ΓSpecIso R).inv ≫ (relSpec M).hom.appTop).hom.toAlgebra
  CommRingCat.ofHom (SymmetricAlgebra.lift (R := R) (M := M) (A := Γ((relSpec M).left, ⊤))
    { toFun := tautological M, map_add' := (tautological M).map_add,
      map_smul' := (tautological M).map_smulₛₗ }).toRingHom

private lemma toSpecRingHom_ι (m : M) :
    toSpecRingHom M (SymmetricAlgebra.ι R M m) = tautological M m := by
  let _ : Algebra R Γ((relSpec M).left, ⊤) :=
    ((Scheme.ΓSpecIso R).inv ≫ (relSpec M).hom.appTop).hom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply (A := Γ((relSpec M).left, ⊤)) _ m

private lemma algebraMap_comp_toSpecRingHom :
    CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫ toSpecRingHom M =
      (Scheme.ΓSpecIso R).inv ≫ (relSpec M).hom.appTop := by
  let _ : Algebra R Γ((relSpec M).left, ⊤) :=
    ((Scheme.ΓSpecIso R).inv ≫ (relSpec M).hom.appTop).hom.toAlgebra
  ext r
  exact AlgHom.commutes (SymmetricAlgebra.lift (R := R) (M := M) (A := Γ((relSpec M).left, ⊤))
    { toFun := tautological M, map_add' := (tautological M).map_add,
      map_smul' := (tautological M).map_smulₛₗ }) r

/-- The forward map
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R M)`.
-/
private def toSpecLeft : (relSpec M).left ⟶ Spec (.of (SymmetricAlgebra R M)) :=
  (relSpec M).left.toSpecΓ ≫ Spec.map (toSpecRingHom M)

private lemma toSpecLeft_comp :
    toSpecLeft M ≫ (specSymmetricAlgebraOver M).hom = (relSpec M).hom := by
  rw [toSpecLeft, specSymmetricAlgebraOver_hom, Category.assoc, ← Spec.map_comp,
    algebraMap_comp_toSpecRingHom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  exact (congrArg _ (toSpecΓ_SpecMap_ΓSpecIso_inv R)).trans (Category.comp_id _)

/-- The linear map $`M \to \Gamma(\operatorname{Spec}(\operatorname{Sym}_R M), \top)` given by the
generators of $`\operatorname{Sym}_R M`. -/
private def ofSpecLinear :
    M →ₛₗ[((Scheme.ΓSpecIso R).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)))).appTop).hom]
      Γ(Spec (.of (SymmetricAlgebra R M)), ⊤) where
  toFun m := (Scheme.ΓSpecIso _).inv (SymmetricAlgebra.ι R M m)
  map_add' m n := by rw [map_add, map_add]
  map_smul' r m := by
    rw [map_smul, Algebra.smul_def, map_mul, smul_eq_mul, ← Scheme.ΓSpecIso_inv_naturality]
    -- Both sides are the product of `R → Γ(Spec (Sym_R M), ⊤)` at `r` with the generator.
    rfl

/-- The inverse point of
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` over
$`\operatorname{Spec}(\operatorname{Sym}_R M)`. -/
private def ofSpec :
    (MorphismProperty.Over.forget _ _ (Spec R)).obj (specSymmetricAlgebraOver M) ⟶
      (MorphismProperty.Over.forget _ _ (Spec R)).obj (relSpec M) :=
  (relativeSpecSymmetricAlgebraTildeHomEquiv M _).symm (ofSpecLinear M)

-- A separate name for the underlying morphism keeps the `Over` category of the source, whose
-- morphism property is only definitionally a `MorphismProperty`, out of rewriting motives.
/-- The underlying morphism
$`\operatorname{Spec}(\operatorname{Sym}_R M) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`
of {name}`ofSpec`. -/
private def ofSpecLeft : Spec (.of (SymmetricAlgebra R M)) ⟶ (relSpec M).left :=
  (ofSpec M).left

private lemma relativeSpecSymmetricAlgebraTildeHomEquiv_ofSpec :
    relativeSpecSymmetricAlgebraTildeHomEquiv M _ (ofSpec M) = ofSpecLinear M :=
  Equiv.apply_symm_apply _ _

/-- $`\Gamma` of {name}`toSpecLeft` sends the generator $`m` to the tautological linear map at $`m`.
-/
private lemma ΓSpecIso_inv_comp_toSpecLeft_appTop :
    (Scheme.ΓSpecIso _).inv ≫ (toSpecLeft M).appTop = toSpecRingHom M := by
  rw [toSpecLeft, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

private lemma homMk_toSpecLeft_comp_ofSpec :
    (Over.homMk (V := (MorphismProperty.Over.forget _ _ (Spec R)).obj (specSymmetricAlgebraOver M))
      (toSpecLeft M) (toSpecLeft_comp M)) ≫ ofSpec M = 𝟙 _ := by
  apply (relativeSpecSymmetricAlgebraTildeHomEquiv M _).injective
  ext m
  refine (relativeSpecSymmetricAlgebraTildeHomEquiv_comp M _ _ m).trans ?_
  rw [relativeSpecSymmetricAlgebraTildeHomEquiv_ofSpec]
  exact (ConcreteCategory.congr_hom (ΓSpecIso_inv_comp_toSpecLeft_appTop M)
    (SymmetricAlgebra.ι R M m)).trans (toSpecRingHom_ι M m)

private lemma toSpecRingHom_comp_ofSpecLeft_appTop :
    toSpecRingHom M ≫ (ofSpecLeft M).appTop = (Scheme.ΓSpecIso _).inv := by
  ext : 1
  refine SymmetricAlgebra.ringHom_ext ?_ fun m ↦ ?_
  · -- On scalars both maps are `R ⟶ Γ(Spec R, ⊤) ⟶ Γ(Spec (Sym_R M), ⊤)`, since `ofSpec` lies over
    -- `Spec R`.
    have h : CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫ toSpecRingHom M ≫
        (ofSpecLeft M).appTop =
          CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫ (Scheme.ΓSpecIso _).inv := by
      -- `Over.w (ofSpec M)` is stated in the `Over` category of the source, so it needs `erw`.
      erw [← Category.assoc, algebraMap_comp_toSpecRingHom, Category.assoc,
        ← Scheme.Hom.comp_appTop, Over.w (ofSpec M)]
      exact (Scheme.ΓSpecIso_inv_naturality _).symm
    exact congrArg CommRingCat.Hom.hom h
  · refine (congrArg (ofSpec M).left.appTop (toSpecRingHom_ι M m)).trans ?_
    refine (relativeSpecSymmetricAlgebraTildeHomEquiv_comp M (ofSpec M) (𝟙 _) m).symm.trans ?_
    rw [Category.comp_id, relativeSpecSymmetricAlgebraTildeHomEquiv_ofSpec]
    -- `ofSpecLinear M m` is the generator `m`, by definition.
    rfl

private lemma ofSpecLeft_comp_toSpecLeft : ofSpecLeft M ≫ toSpecLeft M = 𝟙 _ := by
  have h := Scheme.toSpecΓ_naturality (ofSpecLeft M)
  have h' : Spec.map ((ofSpecLeft M).appTop) ≫ Spec.map (toSpecRingHom M) =
      Spec.map (Scheme.ΓSpecIso _).inv := by
    rw [← Spec.map_comp, toSpecRingHom_comp_ofSpecLeft_appTop]
  rw [toSpecLeft, ← Category.assoc, h, Category.assoc, h']
  exact toSpecΓ_SpecMap_ΓSpecIso_inv _

/-- *$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` is
$`\operatorname{Spec}(\operatorname{Sym}_R M)`.* For an {lean}`R`-module {lean}`M`, the relative
spectrum of the symmetric algebra of the associated quasicoherent sheaf $`\widetilde{M}` on
{lean}`Spec R` is isomorphic over {lean}`Spec R` to the spectrum of the symmetric algebra of
{lean}`M`. The forward map is characterised by
{forward}`relativeSpecSymmetricAlgebraTildeIso_hom_left_appTop_ι` and the inverse by
{forward}`relativeSpecSymmetricAlgebraTildeHomEquiv_forget_map_inv_apply`. -/
def relativeSpecSymmetricAlgebraTildeIso :
    (relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))) ≅
      specSymmetricAlgebraOver M :=
  MorphismProperty.Over.isoMk
    { hom := toSpecLeft M
      inv := ofSpecLeft M
      hom_inv_id := congrArg CommaMorphism.left (homMk_toSpecLeft_comp_ofSpec M)
      inv_hom_id := ofSpecLeft_comp_toSpecLeft M }
    (toSpecLeft_comp M)

-- Not a simp lemma: simp unfolds `symmetricAlgebra` in the type of its left-hand side.
/-- The forward isomorphism
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R M)`
pulls the generator $`m \in \operatorname{Sym}_R M` back to the global function at {lean}`m` of the
tautological linear map, that is of the identity point of
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`. -/
lemma relativeSpecSymmetricAlgebraTildeIso_hom_left_appTop_ι (m : M) :
    (relativeSpecSymmetricAlgebraTildeIso M).hom.left.appTop
        ((Scheme.ΓSpecIso _).inv (SymmetricAlgebra.ι R M m)) =
      relativeSpecSymmetricAlgebraTildeHomEquiv M _ (𝟙 _) m :=
  (ConcreteCategory.congr_hom (ΓSpecIso_inv_comp_toSpecLeft_appTop M)
    (SymmetricAlgebra.ι R M m)).trans (toSpecRingHom_ι M m)

/-- The linear functional of a point of
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` is obtained by
pulling back the generators of $`\operatorname{Sym}_R M` through the affine comparison. -/
theorem relativeSpecSymmetricAlgebraTildeHomEquiv_eq_appTop {T : Over (Spec R)}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ _).obj ((relativeSpec (Spec R)).obj
      (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))))) (m : M) :
    relativeSpecSymmetricAlgebraTildeHomEquiv M T t m =
      (t.left ≫ (relativeSpecSymmetricAlgebraTildeIso M).hom.left).appTop
        ((Scheme.ΓSpecIso _).inv (SymmetricAlgebra.ι R M m)) := by
  have ht := relativeSpecSymmetricAlgebraTildeHomEquiv_comp M t (𝟙 _) m
  have hi := congrArg (fun s ↦ relativeSpecSymmetricAlgebraTildeHomEquiv M T s m)
    (Category.comp_id t)
  exact hi.symm.trans (ht.trans ((congrArg t.left.appTop
    (relativeSpecSymmetricAlgebraTildeIso_hom_left_appTop_ι M m)).symm.trans
      (ConcreteCategory.congr_hom
        (Scheme.Hom.comp_appTop t.left (relativeSpecSymmetricAlgebraTildeIso M).hom.left) _).symm))

/-- The inverse isomorphism
$`\operatorname{Spec}(\operatorname{Sym}_R M) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})`,
as a point of $`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` over
{lean}`Spec R`, is the linear map sending {lean}`m` to the generator {lean}`m` of
$`\operatorname{Sym}_R M`, viewed as a global function on
$`\operatorname{Spec}(\operatorname{Sym}_R M)`. -/
lemma relativeSpecSymmetricAlgebraTildeHomEquiv_forget_map_inv_apply (m : M) :
    relativeSpecSymmetricAlgebraTildeHomEquiv M _
        ((MorphismProperty.Over.forget _ _ (Spec R)).map
          (relativeSpecSymmetricAlgebraTildeIso M).inv) m =
      (Scheme.ΓSpecIso _).inv (SymmetricAlgebra.ι R M m) :=
  DFunLike.congr_fun (relativeSpecSymmetricAlgebraTildeHomEquiv_ofSpec M) m

end TauCeti.AlgebraicGeometry

end
