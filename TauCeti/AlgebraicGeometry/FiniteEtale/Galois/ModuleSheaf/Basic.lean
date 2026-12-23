/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SmoothSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.SepClosed
public import TauCeti.CategoryTheory.Galois.ModuleSheaf
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.RingTheory.Etale.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale sheaves of modules on a field from Galois representations

Let $`K` be a field with separable closure $`\Omega`, and let $`\rho` be a representation of
$`\operatorname{Gal}(\Omega/K)` on a $`\Lambda`-module $`M`. On finite continuous
$`\operatorname{Gal}(\Omega/K)`-sets, $`\operatorname{Gal}(\Omega/K)`-maps into $`M` form a sheaf of
$`\Lambda`-modules for the jointly surjective topology ({name}`ContAction.isSheaf_modulePresheaf`).
The equivalence {name}`TauCeti.FiniteEtaleScheme.jointlySurjectiveSheafEquiv` between étale sheaves
on $`\operatorname{Spec} K` and sheaves for the jointly surjective topology turns $`\rho` into an
étale sheaf of $`\Lambda`-modules on $`\operatorname{Spec} K`
({forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheaf`), whose sections over a finite étale
$`K`-scheme $`X` are the $`\operatorname{Gal}(\Omega/K)`-maps from the $`\Omega`-points of $`X` into
$`M`, naturally in $`X` ({forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafObjIso`). In
particular its sections over $`\operatorname{Spec} K` are the invariants of $`\rho`
({forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafObjOfHomIdEquivInvariants`).

When $`\Omega` is finite over $`K`, as $`\mathbb{C}` is over $`\mathbb{R}`, the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K` is surjective and étale, so the
sheaf of a finitely generated module over a Noetherian ring is finite lisse
({forward}`TauCeti.FiniteEtaleScheme.isFiniteLisse_galoisModuleSheaf`). The constant sheaf on a
module $`N` maps to a sheaf exactly as $`N` maps to its sections over the terminal object
$`\operatorname{Spec} K` ({name}`CategoryTheory.Sheaf.isZero_of_isConstant_of_isZero_obj`), so if
$`M \ne 0` has no nonzero invariants, the sheaf is not constant
({forward}`TauCeti.FiniteEtaleScheme.not_isConstant_galoisModuleSheaf`).

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheaf` (applied to $`K`, $`\Omega`, $`\rho`):
  the étale sheaf of $`\Lambda`-modules on $`\operatorname{Spec} K` attached to a representation
  $`\rho` of $`\operatorname{Gal}(\Omega/K)`.
* {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafObjIso`,
  {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafInverseObjIso`: sections over finite étale
  $`K`-schemes, and over the finite étale $`K`-scheme of a finite Galois set; the latter is a
  component of the natural isomorphism
  {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafInverseIso`.
* {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafObjOfHomIdEquivInvariants`: sections over
  $`\operatorname{Spec} K` are the invariants.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafObjIso_hom_naturality`,
  {forward}`TauCeti.FiniteEtaleScheme.galoisModuleSheafInverseObjIso_hom_naturality`: restriction of
  sections is precomposition of $`\operatorname{Gal}(\Omega/K)`-maps.
* {forward}`TauCeti.FiniteEtaleScheme.isFiniteLisse_galoisModuleSheaf`: finite lisse when $`\Omega`
  is finite over $`K`.
* {forward}`TauCeti.FiniteEtaleScheme.not_isConstant_galoisModuleSheaf`: not constant when $`\Omega`
  is finite over $`K` and $`\rho` is nonzero without nonzero invariants.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé VIII, §2.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [IsGalois K Ω]

variable {Λ : Type u} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ Gal(Ω/K) M)

/-- *The étale sheaf of a Galois representation.* For a representation {lean}`ρ` of
$`\operatorname{Gal}(\Omega/K)` on a {lean}`Λ`-module, the étale sheaf of {lean}`Λ`-modules on
$`\operatorname{Spec} K` corresponding under {name}`jointlySurjectiveSheafEquiv` to the sheaf of
$`\operatorname{Gal}(\Omega/K)`-maps into {lean}`ρ`. -/
noncomputable def galoisModuleSheaf :
    Sheaf (Scheme.smallEtaleTopology (Spec (.of K))) (ModuleCat.{u} Λ) :=
  (jointlySurjectiveSheafEquiv K Ω (ModuleCat.{u} Λ)).inverse.obj (ContAction.moduleSheaf ρ)

/-- *Sections of the étale sheaf of a Galois representation over Galois sets.* Over the finite étale
{lean}`K`-scheme corresponding to a finite continuous $`\operatorname{Gal}(\Omega/K)`-set, the
sections of {lean}`galoisModuleSheaf K Ω ρ` are the $`\operatorname{Gal}(\Omega/K)`-maps from it
into {lean}`ρ`, naturally. -/
noncomputable def galoisModuleSheafInverseIso :
    (galoisEquivalence K Ω).inverse.op ⋙ (toEtale _).op ⋙ (galoisModuleSheaf K Ω ρ).obj ≅
      ContAction.modulePresheaf ρ :=
  -- This is the counit of `jointlySurjectiveSheafEquiv`.
  eqToIso (jointlySurjectiveSheafEquiv_functor_obj_obj K Ω _ _).symm ≪≫
    (sheafToPresheaf _ _).mapIso ((jointlySurjectiveSheafEquiv K Ω (ModuleCat.{u} Λ)).counitIso.app
      (ContAction.moduleSheaf ρ)) ≪≫ eqToIso (ContAction.moduleSheaf_obj ρ)

/-- *Sections of the étale sheaf of a Galois representation over a Galois set.* Over the finite
étale {lean}`K`-scheme corresponding to a finite continuous $`\operatorname{Gal}(\Omega/K)`-set
{lean}`X`, the sections of {lean}`galoisModuleSheaf K Ω ρ` are the
$`\operatorname{Gal}(\Omega/K)`-maps from {lean}`X` into {lean}`ρ`. -/
noncomputable def galoisModuleSheafInverseObjIso (X : ContAction FintypeCat.{u} Gal(Ω/K)) :
    (galoisModuleSheaf K Ω ρ).obj.obj
        (op ((toEtale _).obj ((galoisEquivalence K Ω).inverse.obj X))) ≅
      (ContAction.modulePresheaf ρ).obj (op X) :=
  (galoisModuleSheafInverseIso K Ω ρ).app (op X)

/-- Under {name}`galoisModuleSheafInverseObjIso`, restriction of sections of
{lean}`galoisModuleSheaf K Ω ρ` along a map of finite Galois sets is precomposition of
$`\operatorname{Gal}(\Omega/K)`-maps. -/
@[reassoc]
theorem galoisModuleSheafInverseObjIso_hom_naturality
    {X Y : ContAction FintypeCat.{u} Gal(Ω/K)} (f : X ⟶ Y) :
    (galoisModuleSheaf K Ω ρ).obj.map ((toEtale _).map ((galoisEquivalence K Ω).inverse.map f)).op ≫
        (galoisModuleSheafInverseObjIso K Ω ρ X).hom =
      (galoisModuleSheafInverseObjIso K Ω ρ Y).hom ≫ (ContAction.modulePresheaf ρ).map f.op :=
  (galoisModuleSheafInverseIso K Ω ρ).hom.naturality f.op

/-- *Sections of the étale sheaf of a Galois representation.* Over a finite étale {lean}`K`-scheme
{lean}`X`, the sections of {lean}`galoisModuleSheaf K Ω ρ` are the
$`\operatorname{Gal}(\Omega/K)`-maps from the corresponding finite Galois set into {lean}`ρ`. -/
noncomputable def galoisModuleSheafObjIso (X : FiniteEtaleScheme (Spec (.of K))) :
    (galoisModuleSheaf K Ω ρ).obj.obj (op ((toEtale _).obj X)) ≅
      (ContAction.modulePresheaf ρ).obj (op ((galoisEquivalence K Ω).functor.obj X)) :=
  (galoisModuleSheaf K Ω ρ).obj.mapIso
      ((toEtale _).mapIso ((galoisEquivalence K Ω).unitIso.app X)).symm.op ≪≫
    galoisModuleSheafInverseObjIso K Ω ρ ((galoisEquivalence K Ω).functor.obj X)

/-- Under {name}`galoisModuleSheafObjIso`, restriction of sections of
{lean}`galoisModuleSheaf K Ω ρ` along a map of finite étale {lean}`K`-schemes is precomposition with
the corresponding map of Galois sets. -/
@[reassoc]
theorem galoisModuleSheafObjIso_hom_naturality {X Y : FiniteEtaleScheme (Spec (.of K))}
    (f : X ⟶ Y) :
    (galoisModuleSheaf K Ω ρ).obj.map ((toEtale _).map f).op ≫
        (galoisModuleSheafObjIso K Ω ρ X).hom =
      (galoisModuleSheafObjIso K Ω ρ Y).hom ≫
        (ContAction.modulePresheaf ρ).map ((galoisEquivalence K Ω).functor.map f).op := by
  simp only [galoisModuleSheafObjIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Iso.symm_hom, Functor.mapIso_inv, Iso.app_inv, Category.assoc,
    ← galoisModuleSheafInverseObjIso_hom_naturality, ← Functor.map_comp_assoc, ← op_comp,
    ← Functor.map_comp]
  have h := (galoisEquivalence K Ω).unitIso.inv.naturality f
  simp only [Functor.comp_map, Functor.id_map] at h
  rw [h]

/-- Over a finite étale {lean}`K`-scheme, the sections of the sheaf of a finitely generated module
over a Noetherian ring are finitely generated. -/
instance instModuleFiniteGaloisModuleSheafObj [IsNoetherianRing Λ] [Module.Finite Λ M]
    (X : FiniteEtaleScheme (Spec (.of K))) :
    Module.Finite Λ ((galoisModuleSheaf K Ω ρ).obj.obj (op ((toEtale _).obj X))) :=
  Module.Finite.equiv (galoisModuleSheafObjIso K Ω ρ X).toLinearEquiv.symm

/-- *The sheaf of a Galois representation is finite lisse when {lean}`Ω` is finite over {lean}`K`.*
For a representation {lean}`ρ` of $`\operatorname{Gal}(\Omega/K)` on a finitely generated module
over a Noetherian ring, {lean}`galoisModuleSheaf K Ω ρ` is finite lisse. -/
theorem isFiniteLisse_galoisModuleSheaf [FiniteDimensional K Ω] [IsNoetherianRing Λ]
    [Module.Finite Λ M] : (galoisModuleSheaf K Ω ρ).IsFiniteLisse := by
  let s : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  -- The geometric point `s : Spec Ω ⟶ Spec K` is finite étale and surjective.
  have : Surjective s := ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  -- The stalk at the étale point `s` is the module of sections over `s`.
  have : Module.Finite Λ
      ((TauCeti.AlgebraicGeometry.Scheme.etaleStalk Λ s).obj (galoisModuleSheaf K Ω ρ)) :=
    Module.Finite.equiv (((Scheme.pointSmallEtaleSheafFiberIso s).app _ ≪≫
      (galoisModuleSheaf K Ω ρ).obj.mapIso (toEtaleObjOfHomIso _ s).op).toLinearEquiv.symm)
  exact .of_etale_of_surjective_of_isSepClosed _ s

variable {K Ω} in
/-- *Sections over $`\operatorname{Spec} K` are the invariants.* The sections of
{lean}`galoisModuleSheaf K Ω ρ` over the terminal object $`\operatorname{Spec} K` are the invariants
of {lean}`ρ`. -/
noncomputable def galoisModuleSheafObjOfHomIdEquivInvariants :
    (galoisModuleSheaf K Ω ρ).obj.obj (op ((toEtale _).obj (ofHom (𝟙 (Spec (.of K)))))) ≃ₗ[Λ]
      Representation.invariants ρ :=
  -- The corresponding Galois set is a point, and a `Gal(Ω/K)`-map from a point is its value.
  (galoisModuleSheafObjIso K Ω ρ _).toLinearEquiv ≪≫ₗ
    ContAction.modulePresheafObjEquivInvariants ρ
      ((isTerminalOfHomId (Spec (.of K))).isTerminalObj (galoisEquivalence K Ω).functor)

variable {K Ω} in
/-- Under {name}`galoisModuleSheafObjOfHomIdEquivInvariants`, a section over
$`\operatorname{Spec} K` is sent to the value, at any point, of the
$`\operatorname{Gal}(\Omega/K)`-map that {name}`galoisModuleSheafObjIso` assigns to it. -/
theorem coe_galoisModuleSheafObjOfHomIdEquivInvariants_apply
    (φ : (galoisModuleSheaf K Ω ρ).obj.obj (op ((toEtale _).obj (ofHom (𝟙 (Spec (.of K)))))))
    (s : (ContAction.fiberFunctor Gal(Ω/K)).obj
      ((galoisEquivalence K Ω).functor.obj (ofHom (𝟙 (Spec (.of K)))))) :
    (galoisModuleSheafObjOfHomIdEquivInvariants ρ φ : M) =
      (ContAction.modulePresheafObjEquiv ρ _ ((galoisModuleSheafObjIso K Ω ρ _).hom φ)).val s :=
  ContAction.coe_modulePresheafObjEquivInvariants_apply ρ _ _ s

variable {K Ω} in
/-- If {lean}`ρ` has no nonzero invariants, the sheaf {lean}`galoisModuleSheaf K Ω ρ` has no nonzero
sections over $`\operatorname{Spec} K`. -/
theorem subsingleton_galoisModuleSheaf_obj_ofHom_id (hρ : Representation.invariants ρ = ⊥) :
    Subsingleton ((galoisModuleSheaf K Ω ρ).obj.obj
      (op ((toEtale _).obj (ofHom (𝟙 (Spec (.of K))))))) := by
  rw [(galoisModuleSheafObjOfHomIdEquivInvariants ρ).subsingleton_congr, hρ]
  infer_instance

variable {K Ω} in
/-- For {lean}`Ω` finite over {lean}`K` and $`M \ne 0`, the sheaf {lean}`galoisModuleSheaf K Ω ρ`
has a nonzero section over the finite étale {lean}`K`-scheme of the left regular
$`\operatorname{Gal}(\Omega/K)`-set: the orbit map $`g \mapsto \rho g m` of a nonzero $`m`. -/
theorem nontrivial_galoisModuleSheaf_obj_leftRegular [FiniteDimensional K Ω] [Nontrivial M] :
    Nontrivial ((galoisModuleSheaf K Ω ρ).obj.obj
      (op ((toEtale _).obj
        ((galoisEquivalence K Ω).inverse.obj (ContAction.leftRegular Gal(Ω/K)))))) :=
  have := ContAction.nontrivial_modulePresheaf_obj_leftRegular ρ
  (galoisModuleSheafInverseObjIso K Ω ρ _).toLinearEquiv.nontrivial_congr.2 this

variable {K Ω} in
/-- *Galois representations without invariants give nonconstant étale sheaves.* Let {lean}`Ω` be
finite over {lean}`K`, and let {lean}`ρ` be a nonzero representation of
$`\operatorname{Gal}(\Omega/K)` with no nonzero invariants. Then the étale sheaf
{lean}`galoisModuleSheaf K Ω ρ` on $`\operatorname{Spec} K` is not constant. -/
theorem not_isConstant_galoisModuleSheaf [FiniteDimensional K Ω] [Nontrivial M]
    (hρ : Representation.invariants ρ = ⊥) :
    ¬ (galoisModuleSheaf K Ω ρ).IsConstant (Scheme.smallEtaleTopology (Spec (.of K))) := by
  -- A constant such sheaf is zero, since its sections over the terminal object `Spec K` vanish;
  -- but it has a nonzero section over the finite étale `K`-scheme of the left regular Galois set.
  intro _
  have hT : IsTerminal ((toEtale _).obj (ofHom (𝟙 (Spec (.of K))))) :=
    (Scheme.Etale.mkIdTerminal _).ofIso (toEtaleObjOfHomIso _ (𝟙 _)).symm
  have := subsingleton_galoisModuleSheaf_obj_ofHom_id ρ hρ
  have hz := Sheaf.isZero_of_isConstant_of_isZero_obj _ hT (galoisModuleSheaf K Ω ρ)
    (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨a, b, hab⟩ :=
    (nontrivial_galoisModuleSheaf_obj_leftRegular (K := K) (Ω := Ω) ρ).exists_pair_ne
  exact hab (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
    (((sheafSections _ _).obj (op ((toEtale _).obj
      ((galoisEquivalence K Ω).inverse.obj (ContAction.leftRegular Gal(Ω/K)))))).map_isZero hz))
    a b)

end TauCeti.FiniteEtaleScheme
