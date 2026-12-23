/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ModuleSheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# The stalk of the étale sheaf of a Galois representation

Let $`\Omega` be a separably closed field, finite and Galois over $`K` (as $`\mathbb{C}` over
$`\mathbb{R}`), and $`\rho` a representation of $`\operatorname{Gal}(\Omega/K)` on a
$`\Lambda`-module $`M`. The geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` is then finite étale, so the
stalk there of an étale sheaf is its module of sections over $`\operatorname{Spec} \Omega`. For
$`\operatorname{galoisModuleSheaf}(K, \Omega, \rho)` these sections are the
$`\operatorname{Gal}(\Omega/K)`-maps into $`\rho` from the Galois set of
$`\operatorname{Spec} \Omega`, the $`K`-embeddings $`\Omega \to \Omega`, on which
$`\operatorname{Gal}(\Omega/K)` acts simply transitively; evaluation at the identity identifies them
with $`M` ({forward}`TauCeti.FiniteEtaleScheme.etaleStalkGaloisModuleSheafEquiv`). Under this
identification the Galois action on the stalk
({name}`TauCeti.AlgebraicGeometry.Scheme.galoisStalkMap`) is $`\rho`
({forward}`TauCeti.FiniteEtaleScheme.etaleStalkGaloisModuleSheafEquiv_galoisStalkMap`): $`\sigma`
acts on the stalk through $`\operatorname{Spec} \sigma`, which acts on the Galois set by
$`\varphi \mapsto \varphi \circ \sigma`.

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.etaleStalkGaloisModuleSheafEquiv`: the stalk of
  $`\operatorname{galoisModuleSheaf}(K, \Omega, \rho)` at
  $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` is $`M`.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.galoisStalkMap_comp_pointSmallEtaleSheafFiberIso`: on sections
  over $`\operatorname{Spec} \Omega`, the Galois action on the stalk is restriction along
  $`\operatorname{Spec} \sigma`.
* {forward}`TauCeti.FiniteEtaleScheme.etaleStalkGaloisModuleSheafEquiv_galoisStalkMap`: the Galois
  action on the stalk is $`\rho`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé VIII, §2.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry FintypeCatDiscrete

namespace TauCeti.FiniteEtaleScheme

open TauCeti.AlgebraicGeometry.Scheme

section FiniteSeparable

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

/-- {lean}`L`, finite and separable over {lean}`K`, as a finite étale {lean}`K`-algebra. -/
noncomputable abbrev finiteEtaleField : CommAlgCat.FiniteEtale.{u} K :=
  haveI : Algebra.Etale K L := Algebra.Etale.of_isSeparable K L
  CommAlgCat.FiniteEtale.of K L

/-- {lean}`σ` as an endomorphism of the finite étale {lean}`K`-algebra {lean}`L`. -/
noncomputable abbrev finiteEtaleFieldHom (σ : Gal(L/K)) :
    finiteEtaleField K L ⟶ finiteEtaleField K L :=
  haveI : Algebra.Etale K L := Algebra.Etale.of_isSeparable K L
  CommAlgCat.FiniteEtale.ofHom (σ : L →ₐ[K] L)

end FiniteSeparable

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [IsGalois K Ω]
  [FiniteDimensional K Ω]

variable {Λ : Type u} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ Gal(Ω/K) M)

/-- *The stalk of the étale sheaf of a Galois representation.* For {lean}`Ω` finite over {lean}`K`,
the stalk of {lean}`galoisModuleSheaf K Ω ρ` at the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` is {lean}`M`: the point is
étale, so the stalk is the module of sections over $`\operatorname{Spec} \Omega`, which are the
$`\operatorname{Gal}(\Omega/K)`-maps from the {lean}`K`-embeddings $`\Omega \to \Omega` into
{lean}`ρ`, and these are determined by their value at the identity. -/
noncomputable def etaleStalkGaloisModuleSheafEquiv :
    (etaleStalk Λ (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj
      (galoisModuleSheaf K Ω ρ) ≃ₗ[Λ] M :=
  ((Scheme.pointSmallEtaleSheafFiberIso _).app _ ≪≫
    (galoisModuleSheaf K Ω ρ).obj.mapIso (toEtaleSpecObjIso (.of K) (finiteEtaleField K Ω)).op ≪≫
    galoisModuleSheafObjIso K Ω ρ _ ≪≫
    (ContAction.modulePresheaf ρ).mapIso
      ((specCompGaloisEquivalenceFunctorIso K Ω).app (op (finiteEtaleField K Ω))).symm.op
    ).toLinearEquiv ≪≫ₗ
    -- `σ • AlgHom.id K Ω` is `σ` as an algebra map, so `Gal(Ω/K)` acts simply transitively on
    -- the `K`-embeddings `Ω → Ω` because every such embedding is an automorphism.
    ContAction.modulePresheafObjEquivOfBijective ρ
      (S := (galoisFiber K Ω).obj (op (finiteEtaleField K Ω)))
      (AlgHom.id K Ω) (Algebra.IsAlgebraic.algEquivEquivAlgHom K Ω).bijective

/-- {name}`etaleStalkGaloisModuleSheafEquiv` sends an element of the stalk, viewed as a section over
$`\operatorname{Spec} \Omega`, to the value at the identity embedding of the corresponding
$`\operatorname{Gal}(\Omega/K)`-map. -/
theorem etaleStalkGaloisModuleSheafEquiv_apply
    (x : (etaleStalk Λ (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj
      (galoisModuleSheaf K Ω ρ)) :
    etaleStalkGaloisModuleSheafEquiv K Ω ρ x =
      (ContAction.modulePresheafObjEquiv ρ _
        ((galoisModuleSheafObjIso K Ω ρ ((spec (.of K)).obj (op (finiteEtaleField K Ω)))).hom
          ((galoisModuleSheaf K Ω ρ).obj.map
            (toEtaleSpecObjIso (.of K) (finiteEtaleField K Ω)).hom.op
            ((Scheme.pointSmallEtaleSheafFiberIso (A := ModuleCat.{u} Λ)
              (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).hom.app
                (galoisModuleSheaf K Ω ρ) x)))).val
        ((ContAction.fiberFunctor Gal(Ω/K)).map
          ((specCompGaloisEquivalenceFunctorIso K Ω).app (op (finiteEtaleField K Ω))).inv
          (AlgHom.id K Ω)) :=
  (ContAction.modulePresheafObjEquivOfBijective_apply ρ _ _ _).trans
    (ContAction.modulePresheafObjEquiv_map_apply ρ _ _ _)

/-- On sections over $`\operatorname{Spec} \Omega`, the Galois action on the stalk is restriction
along $`\operatorname{Spec} \sigma`. The stalk is identified with these sections through
{name (full := AlgebraicGeometry.Scheme.pointSmallEtaleSheafFiberIso)}`pointSmallEtaleSheafFiberIso`
and {name}`toEtaleSpecObjIso`. -/
theorem galoisStalkMap_comp_pointSmallEtaleSheafFiberIso (σ : Gal(Ω/K)) :
    (galoisStalkMap K Ω (ModuleCat.{u} Λ) σ).app (galoisModuleSheaf K Ω ρ) ≫
        (Scheme.pointSmallEtaleSheafFiberIso
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).hom.app (galoisModuleSheaf K Ω ρ) ≫
          (galoisModuleSheaf K Ω ρ).obj.map
            (toEtaleSpecObjIso (.of K) (finiteEtaleField K Ω)).hom.op =
      (Scheme.pointSmallEtaleSheafFiberIso
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).hom.app (galoisModuleSheaf K Ω ρ) ≫
        (galoisModuleSheaf K Ω ρ).obj.map
          (toEtaleSpecObjIso (.of K) (finiteEtaleField K Ω)).hom.op ≫
          (galoisModuleSheaf K Ω ρ).obj.map
            ((toEtale _).map ((spec (.of K)).map (finiteEtaleFieldHom K Ω σ).op)).op := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun Y y ↦ ?_
  -- `presheafFiber_hom_ext` takes germs of `(sheafToPresheaf _ _).obj F`, which is `F.obj` only
  -- after unfolding `sheafToPresheaf`, so the germ lemmas below need `erw` to match.
  erw [toPresheafFiber_galoisStalkMap_app_assoc, ← Category.assoc,
    Scheme.toPresheafFiber_pointSmallEtaleSheafFiberIso_hom_app]
  rw [← Functor.map_comp, ← Functor.map_comp]
  erw [← Category.assoc, Scheme.toPresheafFiber_pointSmallEtaleSheafFiberIso_hom_app]
  rw [← Functor.map_comp, ← op_comp, ← op_comp, ← op_comp]
  refine congrArg _ (congrArg Quiver.Hom.op ((Scheme.Etale.forget _).map_injective ?_))
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Scheme.forget_map_pointSmallEtaleFiberCorepresentableBy_homEquiv_symm]
  -- The Galois-translated lift is a lift of `(galoisGeometricPoint K Ω).hom`, which is
  -- `Spec.map (CommRingCat.ofHom (algebraMap K Ω))` only after unfolding the abbreviation.
  erw [Scheme.forget_map_pointSmallEtaleFiberCorepresentableBy_homEquiv_symm]
  rw [forget_map_toEtale_map, forget_map_toEtaleSpecObjIso_hom]
  -- The composite passes through `(Scheme.Etale.forget _).obj ((toEtale _).obj X)`, which is
  -- `X.obj` only after unfolding `toEtale`.
  erw [spec_map_hom_comp_specObjObjIso_hom]
  refine (congrArg (_ ≫ ·) (Over.OverMorphism.ext ?_)).trans (Category.assoc _ _ _).symm
  -- The lift `y` is an element of the fibre functor, a morphism over `Spec K` only after
  -- unfolding `pointSmallEtale`.
  erw [GeometricPoint.toPointFunctor_map_hom_app_left, galoisGeometricPointIso_hom_hom]
  -- `finiteEtaleFieldHom K Ω σ` is `σ` as a `K`-algebra map, so both sides are `Spec σ ≫ y.left`.
  rfl

/-- The map of Galois sets induced by $`\operatorname{Spec} \sigma` sends the point corresponding to
the identity embedding to its translate by {lean}`σ`. -/
private theorem fiberFunctor_map_galoisEquivalence_map_spec_map (σ : Gal(Ω/K)) :
    (ContAction.fiberFunctor Gal(Ω/K)).map
        ((galoisEquivalence K Ω).functor.map ((spec (.of K)).map (finiteEtaleFieldHom K Ω σ).op))
        ((ContAction.fiberFunctor Gal(Ω/K)).map
          ((specCompGaloisEquivalenceFunctorIso K Ω).app (op (finiteEtaleField K Ω))).inv
          (AlgHom.id K Ω)) =
      σ • (ContAction.fiberFunctor Gal(Ω/K)).map
          ((specCompGaloisEquivalenceFunctorIso K Ω).app (op (finiteEtaleField K Ω))).inv
          (AlgHom.id K Ω) := by
  have h := congr(ConcreteCategory.hom ((ContAction.fiberFunctor Gal(Ω/K)).map
    $((specCompGaloisEquivalenceFunctorIso K Ω).inv.naturality (finiteEtaleFieldHom K Ω σ).op))
      (AlgHom.id K Ω))
  simp only [Functor.map_comp] at h
  refine h.symm.trans ?_
  -- `galoisFiber` acts on morphisms by precomposition, and `σ • φ` is postcomposition with `σ`:
  -- applied to the identity embedding, both give `σ`.
  have hσ : (ContAction.fiberFunctor Gal(Ω/K)).map
      ((galoisFiber K Ω).map (finiteEtaleFieldHom K Ω σ).op) (AlgHom.id K Ω) =
        σ • (AlgHom.id K Ω : (ContAction.fiberFunctor Gal(Ω/K)).obj
          ((galoisFiber K Ω).obj (op (finiteEtaleField K Ω)))) :=
    (galoisFiber_map_hom_apply K Ω _ _).trans (AlgHom.ext fun _ ↦ rfl)
  -- Evaluate the composite of maps of Galois sets in `h` pointwise; `rw` and `simp` with
  -- `ConcreteCategory.comp_apply` do not see through the composite of functions here.
  change (ContAction.fiberFunctor Gal(Ω/K)).map
      ((specCompGaloisEquivalenceFunctorIso K Ω).app (op (finiteEtaleField K Ω))).inv
      ((ContAction.fiberFunctor Gal(Ω/K)).map
        ((galoisFiber K Ω).map (finiteEtaleFieldHom K Ω σ).op) (AlgHom.id K Ω)) = _
  rw [hσ]
  exact ContAction.fiberFunctor_map_smul _ σ _

/-- *The stalk is {lean}`ρ` as a Galois representation.* Under
{name}`etaleStalkGaloisModuleSheafEquiv`, the action of $`\sigma \in \operatorname{Gal}(\Omega/K)`
on the stalk ({name}`galoisStalkMap`) is {lean}`ρ σ`. -/
theorem etaleStalkGaloisModuleSheafEquiv_galoisStalkMap (σ : Gal(Ω/K))
    (x : (etaleStalk Λ (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj
      (galoisModuleSheaf K Ω ρ)) :
    etaleStalkGaloisModuleSheafEquiv K Ω ρ
        ((galoisStalkMap K Ω (ModuleCat.{u} Λ) σ).app _ x) =
      ρ σ (etaleStalkGaloisModuleSheafEquiv K Ω ρ x) := by
  rw [etaleStalkGaloisModuleSheafEquiv_apply, etaleStalkGaloisModuleSheafEquiv_apply]
  have h := congr(ConcreteCategory.hom
    $(galoisStalkMap_comp_pointSmallEtaleSheafFiberIso K Ω ρ σ) x)
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  have h' := congr(ConcreteCategory.hom
    $(galoisModuleSheafObjIso_hom_naturality K Ω ρ
      ((spec (.of K)).map (finiteEtaleFieldHom K Ω σ).op))
      ((galoisModuleSheaf K Ω ρ).obj.map (toEtaleSpecObjIso (.of K) (finiteEtaleField K Ω)).hom.op
        ((Scheme.pointSmallEtaleSheafFiberIso (A := ModuleCat.{u} Λ)
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).hom.app (galoisModuleSheaf K Ω ρ) x)))
  simp only [ConcreteCategory.comp_apply] at h'
  rw [h', ContAction.modulePresheafObjEquiv_map_apply,
    fiberFunctor_map_galoisEquivalence_map_spec_map]
  exact (ContAction.mem_equivariantMaps ρ _).1 (Subtype.property _) σ _

end TauCeti.FiniteEtaleScheme
