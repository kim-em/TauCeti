/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Tilde
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of affine linear spectra

For a module $`M` over a commutative ring $`R`, the points of
$`\operatorname{Spec}(\operatorname{Sym}_R M)` over $`\operatorname{Spec} S`, for a commutative
$`R`-algebra $`S`, are the $`R`-linear maps $`M \to S`
({forward (full := TauCeti.AlgebraicGeometry.specSymmetricAlgebraHomEquiv)}`specSymmetricAlgebraHomEquiv`),
naturally in $`S`, and a linear map $`f : N \to M` induces the morphism
$`\operatorname{Spec}(\operatorname{Sym}_R M) \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R N)`
that precomposes these functionals with $`f`
({forward (full := TauCeti.AlgebraicGeometry.specSymmetricAlgebraMap)}`specSymmetricAlgebraMap`).

The comparison
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraTildeIso`) identifies
these coordinates with the linear maps $`M \to \Gamma(\operatorname{Spec} S, \top)` describing the
points of the relative spectrum
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraTildeHomEquiv`),
through $`S \cong \Gamma(\operatorname{Spec} S, \top)`, and it is natural in $`M`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.specSymmetricAlgebraHomEquiv`: points of
  $`\operatorname{Spec}(\operatorname{Sym}_R M)` over $`\operatorname{Spec} S` are $`R`-linear maps
  $`M \to S`;
* {forward}`TauCeti.AlgebraicGeometry.specSymmetricAlgebraMap`: the morphism
  $`\operatorname{Spec}(\operatorname{Sym}_R M) \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R N)`
  induced by a linear map $`N \to M`;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeIsoSpec`: the comparison
  $`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`
  as an isomorphism of schemes over $`\operatorname{Spec} R`;
* {forward (full := TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_inv)}`relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_inv`
  and
  {forward (full := TauCeti.AlgebraicGeometry.specSymmetricAlgebraHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom)}`specSymmetricAlgebraHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom`:
  the comparison on points;
* {forward (full := TauCeti.AlgebraicGeometry.relativeSpec_map_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom)}`relativeSpec_map_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom`:
  its naturality in $`M`.

## References

* The Stacks Project, Tag 01M1 (vector bundles).
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §1.7.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {R : CommRingCat.{u}} (M : Type u) [AddCommMonoid M] [Module R M]

/-- Points of $`\operatorname{Spec}(\operatorname{Sym}_R M)` over an affine test scheme
$`\operatorname{Spec} S` are {lean}`R`-linear functionals $`M \to S`. -/
def specSymmetricAlgebraHomEquiv (S : CommAlgCat.{u} R) :
    ((algSpec R).obj (op S) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))) ≃ (M →ₗ[R] S) :=
  (algSpecHomEquivAlgHom (CommAlgCat.of R (SymmetricAlgebra R M)) S).trans
    SymmetricAlgebra.lift.symm

/-- The point corresponding to a functional is the spectrum of its symmetric-algebra lift. -/
@[simp]
theorem specSymmetricAlgebraHomEquiv_symm_apply (S : CommAlgCat.{u} R) (g : M →ₗ[R] S) :
    (specSymmetricAlgebraHomEquiv M S).symm g =
      (algSpec R).map (CommAlgCat.ofHom (SymmetricAlgebra.lift g)).op := by
  simp [specSymmetricAlgebraHomEquiv, algSpecHomEquivAlgHom_symm_apply (R := R)]

/-- The spectrum of the lift of a functional has that functional as its point coordinates. -/
@[simp]
theorem specSymmetricAlgebraHomEquiv_map_lift (S : CommAlgCat.{u} R) (g : M →ₗ[R] S) :
    specSymmetricAlgebraHomEquiv M S
      ((algSpec R).map (CommAlgCat.ofHom (SymmetricAlgebra.lift g)).op) = g := by
  rw [← specSymmetricAlgebraHomEquiv_symm_apply, Equiv.apply_symm_apply]

/-- The coordinates of a point are obtained by restricting its algebra homomorphism to
symmetric-algebra generators. -/
theorem specSymmetricAlgebraHomEquiv_apply (S : CommAlgCat.{u} R)
    (p : (algSpec R).obj (op S) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))) (m : M) :
    specSymmetricAlgebraHomEquiv M S p m =
      algSpecHomEquivAlgHom (CommAlgCat.of R (SymmetricAlgebra R M)) S p
        (SymmetricAlgebra.ι R M m) := by
  rw [specSymmetricAlgebraHomEquiv, Equiv.trans_apply,
    ← SymmetricAlgebra.lift_ι_apply, Equiv.apply_symm_apply]

/-- The coordinates of an arbitrary point are its pullbacks of the symmetric-algebra
generators, transported from global functions to the test algebra. -/
theorem specSymmetricAlgebraHomEquiv_eq_appTop (S : CommAlgCat.{u} R)
    (p : (algSpec R).obj (op S) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))) (m : M) :
    specSymmetricAlgebraHomEquiv M S p m =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom
        (p.left.appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (SymmetricAlgebra R M))).inv
            (SymmetricAlgebra.ι R M m))) := by
  rw [specSymmetricAlgebraHomEquiv_apply, algSpecHomEquivAlgHom_eq_appTop]

/-- Changing the test algebra postcomposes the linear functional with its algebra map. -/
@[simp]
theorem specSymmetricAlgebraHomEquiv_map_comp {S T : CommAlgCat.{u} R} (h : S ⟶ T)
    (p : (algSpec R).obj (op S) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))) :
    specSymmetricAlgebraHomEquiv M T ((algSpec R).map h.op ≫ p) =
      h.hom.toLinearMap.comp (specSymmetricAlgebraHomEquiv M S p) := by
  ext m
  simp only [specSymmetricAlgebraHomEquiv_apply,
    algSpecHomEquivAlgHom_map_comp (R := R), AlgHom.comp_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]

/-- The point of a postcomposed functional is obtained by changing its test algebra. -/
theorem specSymmetricAlgebraHomEquiv_symm_comp {S T : CommAlgCat.{u} R} (h : S ⟶ T)
    (g : M →ₗ[R] S) :
    (specSymmetricAlgebraHomEquiv M T).symm (h.hom.toLinearMap.comp g) =
      (algSpec R).map h.op ≫ (specSymmetricAlgebraHomEquiv M S).symm g := by
  apply (specSymmetricAlgebraHomEquiv M T).injective
  simp

variable {M} {N : Type u} [AddCommMonoid N] [Module R N]

/-- A linear map induces the contravariant morphism of affine linear spectra. -/
def specSymmetricAlgebraMap (f : N →ₗ[R] M) :
    (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M))) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R N))) :=
  (algSpec R).map (CommAlgCat.ofHom (SymmetricAlgebra.map R f)).op

/-- The underlying scheme morphism is {name}`Spec` of the induced symmetric-algebra map. -/
@[simp]
theorem specSymmetricAlgebraMap_left (f : N →ₗ[R] M) :
    (specSymmetricAlgebraMap f).left =
      Spec.map (CommRingCat.ofHom (SymmetricAlgebra.map R f).toRingHom) :=
  algSpec_map_left_ofAlgHom R (SymmetricAlgebra.map R f)

/-- The identity linear map induces the identity scheme morphism. -/
@[simp]
theorem specSymmetricAlgebraMap_id :
    specSymmetricAlgebraMap (LinearMap.id : M →ₗ[R] M) = 𝟙 _ := by
  simp [specSymmetricAlgebraMap]

/-- Composing linear maps reverses the order of the induced scheme morphisms. -/
@[simp]
theorem specSymmetricAlgebraMap_comp {P : Type u} [AddCommMonoid P] [Module R P]
    (f : N →ₗ[R] M) (g : P →ₗ[R] N) :
    specSymmetricAlgebraMap (f.comp g) =
      specSymmetricAlgebraMap f ≫ specSymmetricAlgebraMap g := by
  simp only [specSymmetricAlgebraMap, ← SymmetricAlgebra.map_comp_map,
    CommAlgCat.ofHom_comp, op_comp, Functor.map_comp]

/-- On points, the morphism induced by {lean}`f` precomposes linear functionals with {lean}`f`. -/
@[simp]
theorem specSymmetricAlgebraHomEquiv_comp_specSymmetricAlgebraMap (f : N →ₗ[R] M)
    (S : CommAlgCat.{u} R) (p : (algSpec R).obj (op S) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))) :
    specSymmetricAlgebraHomEquiv N S (p ≫ specSymmetricAlgebraMap f) =
      (specSymmetricAlgebraHomEquiv M S p).comp f := by
  ext n
  rw [specSymmetricAlgebraHomEquiv_apply, specSymmetricAlgebraMap,
    algSpecHomEquivAlgHom_comp (R := R)]
  simp [specSymmetricAlgebraHomEquiv_apply]

/-- The affine linear spectrum used by relative Spec is the symmetric-algebra object of
{name}`algSpec` after forgetting its affine-morphism property. -/
@[simp]
theorem specSymmetricAlgebraOver_forget (M : ModuleCat.{u} R) :
    (MorphismProperty.Over.forget _ _ (Spec R)).obj (specSymmetricAlgebraOver M) =
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M))) :=
  -- Forgetting the affine-morphism property leaves `Over.mk` of `Spec.map` of the
  -- algebra map, exactly the defining object of `algSpec`. Its public object lemma
  -- computes only the structure morphism, so this bundled identification is definitional.
  (rfl)

/-- The affine-spectrum isomorphism induced by a linear equivalence agrees with the
contravariant morphism induced by its inverse linear map. -/
@[simp]
theorem specSymmetricAlgebraOverIso_forget_map_hom {M N : ModuleCat.{u} R}
    (e : M ≃ₗ[R] N) :
    (MorphismProperty.Over.forget _ _ (Spec R)).map (specSymmetricAlgebraOverIso e).hom =
      specSymmetricAlgebraMap e.symm.toLinearMap := by
  apply Over.OverMorphism.ext
  rw [← Over.forget_map, ← Functor.comp_map]
  -- Across the `MorphismProperty.Over.forget` wrapper, `@IsAffineHom` has implicit scheme
  -- binders; plain `rw` cannot typecheck it as `MorphismProperty Scheme` at implicit
  -- transparency. `erw` unfolds it so the composite-forget lemma applies.
  erw [MorphismProperty.Over.forget_comp_forget_map]
  rw [specSymmetricAlgebraOverIso_hom_left, specSymmetricAlgebraMap_left,
    SymmetricAlgebra.mapEquiv_symm]
  congr 2
  exact congrArg (fun f ↦ f.toRingHom) (SymmetricAlgebra.mapEquiv_toAlgHom R e.symm)

end

/-! ### Comparison with the relative spectrum of $`\widetilde{M}` -/

noncomputable section

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- The comparison
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`,
that is {name}`relativeSpecSymmetricAlgebraTildeIso` as an isomorphism of schemes over
{lean}`Spec R`, with target the {name}`algSpec` object on which the point coordinates
{name}`specSymmetricAlgebraHomEquiv` are stated. -/
def relativeSpecSymmetricAlgebraTildeIsoSpec :
    (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M)))) ≅
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M))) :=
  -- the target is the forgotten `specSymmetricAlgebraOver M` by `specSymmetricAlgebraOver_forget`
  (MorphismProperty.Over.forget _ _ (Spec R)).mapIso (relativeSpecSymmetricAlgebraTildeIso M)

/-- Under
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`,
a point {lean}`p` of $`\operatorname{Spec}(\operatorname{Sym}_R M)` over $`\operatorname{Spec} S`
becomes the point of
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` whose linear map
$`M \to \Gamma(\operatorname{Spec} S, \top)` is the linear functional $`M \to S` of {lean}`p`
followed by $`S \cong \Gamma(\operatorname{Spec} S, \top)`. -/
theorem relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_inv
    (S : CommAlgCat.{u} R)
    (p : (algSpec R).obj (op S) ⟶
      (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))) (m : M) :
    relativeSpecSymmetricAlgebraTildeHomEquiv M _
        (p ≫ (relativeSpecSymmetricAlgebraTildeIsoSpec M).inv) m =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv (specSymmetricAlgebraHomEquiv M S p m) := by
  rw [relativeSpecSymmetricAlgebraTildeHomEquiv_eq_appTop, specSymmetricAlgebraHomEquiv_eq_appTop]
  -- the cancellation is a term: rewriting cannot build motives across `MorphismProperty.Over`
  have h : (p ≫ (relativeSpecSymmetricAlgebraTildeIsoSpec M).inv).left ≫
      (relativeSpecSymmetricAlgebraTildeIso M).hom.left = p.left :=
    (Over.comp_left _ _).symm.trans (congrArg Over.Hom.left
      (((relativeSpecSymmetricAlgebraTildeIsoSpec M).comp_inv_eq (f := p)).1 rfl)).symm
  rw [h]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _).symm

/-- Under
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`,
a point {lean}`t` of
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M})` over
$`\operatorname{Spec} S` becomes the point of $`\operatorname{Spec}(\operatorname{Sym}_R M)` whose
linear functional $`M \to S` is the linear map $`M \to \Gamma(\operatorname{Spec} S, \top)` of
{lean}`t` followed by $`\Gamma(\operatorname{Spec} S, \top) \cong S`. -/
theorem specSymmetricAlgebraHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom
    (S : CommAlgCat.{u} R)
    (t : (algSpec R).obj (op S) ⟶ (MorphismProperty.Over.forget _ _ (Spec R)).obj
      ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M))))) (m : M) :
    specSymmetricAlgebraHomEquiv M S (t ≫ (relativeSpecSymmetricAlgebraTildeIsoSpec M).hom) m =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom
        (relativeSpecSymmetricAlgebraTildeHomEquiv M _ t m) := by
  -- the cancellation is a term: rewriting cannot build motives across `MorphismProperty.Over`
  have h := (congrArg (fun x ↦ relativeSpecSymmetricAlgebraTildeHomEquiv M _ x m)
    (((relativeSpecSymmetricAlgebraTildeIsoSpec M).symm.comp_inv_eq (f := t)).1 rfl)).trans
      (relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_inv
        M S _ m)
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).inv_hom_id _).symm.trans
    (congrArg (Scheme.ΓSpecIso _).hom h.symm)

variable {M} {N : ModuleCat.{u} R}

/-- The comparison
$`\operatorname{Spec}_{\operatorname{Spec} R}(\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec}(\operatorname{Sym}_R M)`
is natural in {lean}`M`: it identifies the relative spectrum of $`\operatorname{Sym} \widetilde{f}`
with the spectrum of $`\operatorname{Sym}_R f`, for $`f : N \longrightarrow M`. -/
theorem relativeSpec_map_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom (f : N ⟶ M) :
    (MorphismProperty.Over.forget _ _ (Spec R)).map ((relativeSpec (Spec R)).map
        ((symmetricAlgebra (Spec R)).map ((tildeEquiv (R := R)).functor.map f)).op) ≫
      (relativeSpecSymmetricAlgebraTildeIsoSpec N).hom =
    (relativeSpecSymmetricAlgebraTildeIsoSpec M).hom ≫ specSymmetricAlgebraMap f.hom := by
  -- both sides are compared on the points of the identity of `Spec (Sym_R M)`
  rw [← Iso.inv_comp_eq]
  apply (specSymmetricAlgebraHomEquiv N (CommAlgCat.of R (SymmetricAlgebra R M))).injective
  ext n
  rw [← Category.assoc,
    specSymmetricAlgebraHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom,
    relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpec_map,
    ← Category.id_comp (relativeSpecSymmetricAlgebraTildeIsoSpec M).inv,
    relativeSpecSymmetricAlgebraTildeHomEquiv_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_inv,
    Iso.inv_hom_id_apply, ← Category.id_comp (specSymmetricAlgebraMap f.hom),
    specSymmetricAlgebraHomEquiv_comp_specSymmetricAlgebraMap, LinearMap.comp_apply]

end

end TauCeti.AlgebraicGeometry
