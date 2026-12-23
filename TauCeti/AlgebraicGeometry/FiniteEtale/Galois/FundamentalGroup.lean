/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.AlgebraicGeometry.FiniteEtale.AffineFiber
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Galois.ContAction
public import TauCeti.CategoryTheory.Galois.Topology
public import TauCeti.CategoryTheory.Galois.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# The étale fundamental group of a field

Let $`K` be a field, $`\Omega` a separable closure of $`K`, and
$`x : \operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` the geometric point given by
the inclusion $`K \to \Omega`. The étale fundamental group $`\pi_1(\operatorname{Spec} K, x)` is the
automorphism group $`\operatorname{Aut}(\operatorname{fiber}(x))` of the geometric fibre functor at
$`x`, a profinite group. This file identifies it with the absolute Galois group
$`\operatorname{Gal}(\Omega/K)`, as topological groups: $`\operatorname{Gal}(\Omega/K)` is a
fundamental group of the fibre functor
({forward}`TauCeti.FiniteEtaleScheme.instIsFundamentalGroupFiber`), so
$`\operatorname{toAutContinuousMulEquiv}(\operatorname{fiber}(x), \operatorname{Gal}(\Omega/K))` is
an isomorphism of topological groups
$`\operatorname{Gal}(\Omega/K) \simeq_{t*} \pi_1(\operatorname{Spec} K, x)`.

The identification is compatible with Grothendieck's Galois theory for $`K`. The geometric fibre
functor at $`x` is isomorphic to the functor sending a finite étale $`K`-scheme with coordinate
algebra $`A` to the finite set $`\operatorname{Hom}_{K\text{-alg}}(A, \Omega)` of its
$`\Omega`-valued points ({forward}`TauCeti.FiniteEtaleScheme.fiberIsoFiniteEtaleFiber`): a lift of
$`x` to a finite étale $`K`-scheme is the spectrum of a $`K`-algebra map from its coordinate algebra
to $`\Omega`. With its action of $`\operatorname{Gal}(\Omega/K)` by postcomposition, this set of
points is {name}`TauCeti.FiniteEtaleScheme.galoisEquivalence`
({name (full := TauCeti.FiniteEtaleScheme.galoisEquivalence_functor)}`galoisEquivalence_functor`,
{name}`TauCeti.galoisFiber_comp_forget₂`). Transporting the Galois action along the isomorphism
makes $`\operatorname{Gal}(\Omega/K)` act on every geometric fibre, and
$`\operatorname{Gal}(\Omega/K)` is then a fundamental group of the fibre functor in the sense of
{name}`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`. The latter holds because
$`\operatorname{Gal}(\Omega/K)` is profinite, hence a fundamental group of the forgetful functor on
its finite continuous actions ({name}`ContAction.instIsFundamentalGroup`), and fundamental groups
transfer along equivalences of Galois categories and isomorphisms of fibre functors.

On lifts of the geometric point, $`\sigma \in \operatorname{Gal}(\Omega/K)` acts by precomposition
with $`\operatorname{Spec} \sigma`
({forward (full := TauCeti.FiniteEtaleScheme.fiberCompInclIso_hom_app_smul_left)}`fiberCompInclIso_hom_app_smul_left`).
Consequently, for a tower $`K \to L \to \Omega`, the homomorphism
$`\pi_1(\operatorname{Spec} L, x) \to \pi_1(\operatorname{Spec} K, x)` induced by
$`\operatorname{Spec} L \longrightarrow \operatorname{Spec} K` is the restriction
$`\operatorname{Gal}(\Omega/L) \to \operatorname{Gal}(\Omega/K)`
({forward (full := TauCeti.FiniteEtaleScheme.mapAutFiber_toAutContinuousMulEquiv)}`mapAutFiber_toAutContinuousMulEquiv`).

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.fiberIsoFiniteEtaleFiber`: the geometric fibre functor at $`x`
  is the functor of $`\Omega`-valued points of coordinate algebras.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.algSpec_map_fiberIsoFiniteEtaleFiber_hom_app`: the
  $`K`-algebra map attached to a point of the geometric fibre has the corresponding lift of $`x` as
  spectrum.
* {forward}`TauCeti.FiniteEtaleScheme.instIsFundamentalGroupFiber`: $`\operatorname{Gal}(\Omega/K)`
  is a fundamental group of the geometric fibre functor at $`x`.
* {forward}`TauCeti.FiniteEtaleScheme.fiberCompInclIso_hom_app_smul_left`: $`\sigma` acts on lifts
  of the geometric point by precomposition with $`\operatorname{Spec} \sigma`.
* {forward}`TauCeti.FiniteEtaleScheme.mapAutFiber_toAutContinuousMulEquiv`: for fields
  $`K \to L \to \Omega`, the homomorphism of fundamental groups induced by
  $`\operatorname{Spec} L \longrightarrow \operatorname{Spec} K` is restriction of scalars
  $`\operatorname{Gal}(\Omega/L) \to \operatorname{Gal}(\Omega/K)`.

## References

* A. Grothendieck, _SGA 1_, Exposé V, Proposition 8.1.
* H. W. Lenstra, _Galois theory for schemes_, Section 5.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

/-- The forward functor of the finite étale anti-equivalence, followed by the inclusion, is
Mathlib's {name}`algSpec` on finite étale algebras. The definitions involved are not exposed, so
this is an equation of functors obtained by rewriting with
{name}`finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor` and {name}`spec_comp_ι`. -/
private theorem functor_comp_ι :
    (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).functor ⋙
        (finiteEtaleSchemeProperty (Spec (.of K))).ι =
      (CommAlgCat.finiteEtale (CommRingCat.of K)).ι.op ⋙ algSpec (CommRingCat.of K) := by
  rw [finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor, spec_comp_ι]

variable [IsSepClosed Ω]

/-- The comparison {forward}`fiberIsoFiniteEtaleFiber` on underlying types: a lift of the geometric
point to $`X \cong \operatorname{Spec} A` is a {lean}`K`-algebra map
$`\operatorname{Hom}_{K\text{-alg}}(A, \Omega)`. -/
private noncomputable def fiberCompInclIsoFiniteEtaleFiber :
    fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⋙ FintypeCat.incl ≅
      ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse ⋙
        CommAlgCat.FiniteEtale.fiber K Ω) ⋙ FintypeCat.incl :=
  fiberCompInclIso _ ≪≫ (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).counitIso.symm
      _ ≪≫
    Functor.isoWhiskerLeft (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse
      (Functor.isoWhiskerRight (eqToIso (functor_comp_ι K)) _ ≪≫ Functor.associator _ _ _ ≪≫
        algSpecCompCoyonedaIso (.of K) Ω)

/-- *The geometric fibre of a finite étale scheme over a field is its set of {lean}`Ω`-points.* The
geometric fibre functor of finite étale {lean}`K`-schemes at
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` is isomorphic to taking the
coordinate algebra $`A` and then the finite set $`\operatorname{Hom}_{K\text{-alg}}(A, \Omega)`. A
point of the fibre of $`X`, that is a lift of
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` to $`X`, goes to the
{lean}`K`-algebra map whose spectrum is that lift
({forward}`algSpec_map_fiberIsoFiniteEtaleFiber_hom_app`). -/
noncomputable def fiberIsoFiniteEtaleFiber :
    fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ≅
      (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse ⋙
        CommAlgCat.FiniteEtale.fiber K Ω :=
  Functor.fullyFaithfulCancelRight FintypeCat.incl (fiberCompInclIsoFiniteEtaleFiber K Ω)

/-- A point {lean}`y` of the geometric fibre of {lean}`X`, as a lift of
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` to {lean}`X`, goes to the
{lean}`K`-algebra map of that lift transported to the spectrum of the coordinate algebra. -/
private theorem fiberCompInclIsoFiniteEtaleFiber_hom_app_apply
    (X : FiniteEtaleScheme (Spec (.of K)))
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X) :
    (fiberCompInclIsoFiniteEtaleFiber K Ω).hom.app X y =
      AlgebraicGeometry.algSpecHomEquivAlgHom _ (.of K Ω) ((fiberCompInclIso _).hom.app X y ≫
        ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).counitIso.inv.app X).hom ≫
          eqToHom (Functor.congr_obj (functor_comp_ι K) _)) := by
  refine (?_ : _ = (algSpecCompCoyonedaIso (.of K) Ω).hom.app _ _).trans
    (algSpecCompCoyonedaIso_hom_app_apply (.of K) Ω _ _)
  simp [fiberCompInclIsoFiniteEtaleFiber]
  -- The two sides differ only in how the types of the morphisms of types are written: `simp`
  -- unfolds composites of functors on one side only.
  rfl

/-- The {lean}`K`-algebra map that {lean}`fiberIsoFiniteEtaleFiber K Ω` attaches to a point
{lean}`y` of the geometric fibre of a finite étale {lean}`K`-scheme {lean}`X` has as spectrum the
lift of $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` to {lean}`X` given by
{lean}`y`, transported to the spectrum of the coordinate algebra of {lean}`X`. That spectrum is the
target of the counit of {name}`finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme` by
{name}`finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor` and {name}`spec_obj_obj`. -/
theorem algSpec_map_fiberIsoFiniteEtaleFiber_hom_app (X : FiniteEtaleScheme (Spec (.of K)))
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X) :
    (algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom ((fiberIsoFiniteEtaleFiber K Ω).hom.app X y)).op =
      (fiberCompInclIso _).hom.app X y ≫
        ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).counitIso.inv.app X).hom ≫
          eqToHom (by
            rw [finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor, Functor.comp_obj,
              spec_obj_obj]
            -- `CommAlgCat.ofHom` writes the coordinate algebra `A` as `CommAlgCat.of K A`.
            rfl) := by
  have h : (fiberIsoFiniteEtaleFiber K Ω).hom.app X y =
      (fiberCompInclIsoFiniteEtaleFiber K Ω).hom.app X y := by
    have := FintypeCat.incl.map_preimage ((fiberCompInclIsoFiniteEtaleFiber K Ω).hom.app X)
    rw [ObjectProperty.ι_map] at this
    rw [fiberIsoFiniteEtaleFiber, Functor.fullyFaithfulCancelRight_hom_app, ← FintypeCat.hom_apply,
      this]
  rw [h, fiberCompInclIsoFiniteEtaleFiber_hom_app_apply,
    AlgebraicGeometry.algSpec_map_algSpecHomEquivAlgHom]
  -- Both casts are `eqToHom`s to the same object, written as `A` and as `CommAlgCat.of K A`.
  rfl

/-- $`\operatorname{Gal}(\Omega/K)` acts on the geometric fibre at
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` of a finite étale
{lean}`K`-scheme through its action on the {lean}`Ω`-points of the coordinate algebra
({forward}`fiberIsoFiniteEtaleFiber_hom_app_smul`). -/
noncomputable instance (X : FiniteEtaleScheme (Spec (.of K))) :
    MulAction Gal(Ω/K) ((fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X) :=
  letI e : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ≃
      (((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse.obj X).unop →ₐ[K] Ω) :=
    FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber K Ω).app X)
  e.mulAction Gal(Ω/K)

/-- The identification of the geometric fibre with the {lean}`Ω`-points of the coordinate algebra is
$`\operatorname{Gal}(\Omega/K)`-equivariant. -/
theorem fiberIsoFiniteEtaleFiber_hom_app_smul (X : FiniteEtaleScheme (Spec (.of K)))
    (σ : Gal(Ω/K)) (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X) :
    (fiberIsoFiniteEtaleFiber K Ω).hom.app X (σ • y) =
      (σ : Ω →ₐ[K] Ω).comp ((fiberIsoFiniteEtaleFiber K Ω).hom.app X y) :=
  ((FintypeCat.equivEquivIso.symm ((fiberIsoFiniteEtaleFiber K Ω).app X)).apply_symm_apply _).trans
    (AlgEquiv.smul_algHom_def σ _)

/-- *$`\operatorname{Gal}(\Omega/K)` acts on lifts by precomposition.* For
$`\sigma \in \operatorname{Gal}(\Omega/K)` and a point {lean}`y` of the geometric fibre of {lean}`X`
at $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K`, the lift of the geometric
point to {lean}`X` given by $`\sigma \cdot y` is the lift given by {lean}`y` precomposed with
$`\operatorname{Spec} \sigma : \operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} \Omega`.
-/
theorem fiberCompInclIso_hom_app_smul_left (X : FiniteEtaleScheme (Spec (.of K))) (σ : Gal(Ω/K))
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X) :
    ((fiberCompInclIso _).hom.app X (σ • y)).left =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ ((fiberCompInclIso _).hom.app X y).left := by
  have h₁ := congrArg CommaMorphism.left
    (algSpec_map_fiberIsoFiniteEtaleFiber_hom_app K Ω X (σ • y))
  have h₂ := congrArg CommaMorphism.left (algSpec_map_fiberIsoFiniteEtaleFiber_hom_app K Ω X y)
  -- On spectra, postcomposing a `K`-algebra map to `Ω` with `σ` precomposes with `Spec σ`.
  have key {A : CommAlgCat.{u} K} (φ ψ : A →ₐ[K] Ω) (h : ψ = (σ : Ω →ₐ[K] Ω).comp φ) :
      ((algSpec (.of K)).map (CommAlgCat.ofHom ψ).op).left =
        Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
          ((algSpec (.of K)).map (CommAlgCat.ofHom φ).op).left := by
    subst h
    rw [CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, Over.comp_left, algSpec_map_left]
    -- `commAlgCatEquivUnder` has no computation lemma for `Under.Hom.right`; by definition it
    -- sends `CommAlgCat.ofHom σ` to `CommRingCat.ofHom σ`.
    rfl
  have h₃ := key _ _ (fiberIsoFiniteEtaleFiber_hom_app_smul K Ω X σ y)
  have h₄ := h₁.symm.trans (h₃.trans (congrArg (_ ≫ ·) h₂))
  have : IsIso ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).counitIso.inv.app
      X).hom.left :=
    ((finiteEtaleSchemeProperty _).ι ⋙ Over.forget _).map_isIso _
  simp only [Over.comp_left, Over.eqToHom_left, ← Category.assoc] at h₄
  exact (cancel_mono _).1 ((cancel_mono _).1 h₄)

variable [IsGalois K Ω]

attribute [local instance] Functor.mulActionComp in
/-- *The absolute Galois group is a fundamental group of the geometric fibre functor.* For a
separable closure {lean}`Ω` of {lean}`K`, $`\operatorname{Gal}(\Omega/K)` acting on geometric fibres
at $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` is a fundamental group of the
Galois category of finite étale {lean}`K`-schemes. -/
instance instIsFundamentalGroupFiber :
    IsFundamentalGroup (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) Gal(Ω/K) :=
  have : T2Space Gal(Ω/K) := krullTopology_t2
  have : IsFundamentalGroup
      (((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse ⋙ galoisFiber K Ω) ⋙
        forget₂ (ContAction FintypeCat.{u} Gal(Ω/K)) FintypeCat.{u}) Gal(Ω/K) :=
    Functor.isFundamentalGroup_comp _ _ _
  Iso.isFundamentalGroup
    (F' := ((finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of K)).inverse ⋙ galoisFiber K Ω) ⋙
      forget₂ (ContAction FintypeCat.{u} Gal(Ω/K)) FintypeCat.{u})
    (fiberIsoFiniteEtaleFiber K Ω) fun X σ y ↦
      -- `σ` acts on `A →ₐ[K] Ω` by postcomposition, and on the underlying finite set of a finite
      -- continuous `Gal(Ω/K)`-set through `ρ`.
      ((fiberIsoFiniteEtaleFiber_hom_app_smul K Ω X σ y).trans
        (AlgEquiv.smul_algHom_def σ _).symm).trans <|
        (galoisFiber_obj_ρ_apply K Ω _ σ _).symm.trans (Action.ρ_apply_eq_smul _ σ _)

/-- Over a separably closed field {lean}`K`, the étale fundamental group at the geometric point
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} K` is trivial. -/
instance [IsSepClosed K] :
    Subsingleton (Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap K K))))) :=
  (toAutContinuousMulEquiv _ Gal(K/K)).toEquiv.symm.subsingleton

section Restriction

variable (L : Type u) [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω] [IsGalois L Ω]

/-- *Functoriality of the étale fundamental group of a field is restriction of Galois
automorphisms.* For fields $`K \to L \to \Omega` with {lean}`Ω` separably closed and Galois over
{lean}`K`, the homomorphism $`\pi_1(\operatorname{Spec} L, x) \to \pi_1(\operatorname{Spec} K, x)`
induced by $`\operatorname{Spec} L \longrightarrow \operatorname{Spec} K` sends the loop of
$`\sigma \in \operatorname{Gal}(\Omega/L)` to the loop of {lean}`σ` viewed in
$`\operatorname{Gal}(\Omega/K)`. -/
theorem mapAutFiber_toAutContinuousMulEquiv
    (h : Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (σ : Gal(Ω/L)) :
    mapAutFiber (Spec.map (CommRingCat.ofHom (algebraMap K L))) h
        (toAutContinuousMulEquiv _ Gal(Ω/L) σ) =
      toAutContinuousMulEquiv _ Gal(Ω/K) (σ.restrictScalars K) := by
  refine mapAutFiber_eq_of_fiberCompInclIso_left _ h _ _
    (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (fun Z z ↦ ?_) (fun X w ↦ ?_)
  · rw [toAutContinuousMulEquiv_apply, toAut_hom_app_apply, fiberCompInclIso_hom_app_smul_left]
  · rw [toAutContinuousMulEquiv_apply, toAut_hom_app_apply, fiberCompInclIso_hom_app_smul_left]
    -- `σ` and its restriction of scalars have the same underlying ring map.
    rfl

end Restriction

end TauCeti.FiniteEtaleScheme
