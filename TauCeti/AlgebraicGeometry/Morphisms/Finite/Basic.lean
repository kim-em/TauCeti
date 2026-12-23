/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.QuasiFinite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of finite morphisms

For a finite morphism $`f : X \longrightarrow \operatorname{Spec} R`, the global sections
$`\Gamma(X, \top)` form a finite $`R`-module.
{forward}`AlgebraicGeometry.Scheme.Hom.moduleFinite_appTop` states this for an existing $`R`-algebra
structure compatible with the map of global sections. It transports Mathlib's
{name (full := AlgebraicGeometry.Scheme.Hom.finite_appTop)}`Scheme.Hom.finite_appTop` across the
canonical isomorphism $`R \cong \Gamma(\operatorname{Spec} R, \top)`. When $`R` has finitely many
maximal ideals, $`\Gamma(X, \top)` therefore also has finitely many maximal ideals
({forward}`AlgebraicGeometry.Scheme.Hom.finite_maximalSpectrum_appTop`).

This finiteness is used to compute the rank of a finite morphism over a field as the dimension
of its global sections.

A scheme finite over $`\operatorname{Spec} R` is the spectrum of a finite $`R`-algebra, flat over
$`R` when the morphism is flat
({forward}`AlgebraicGeometry.Scheme.Hom.exists_iso_Spec_of_isFinite`). So is the fibre
$`X \times_Y \operatorname{Spec} R` of a finite morphism $`X \longrightarrow Y` over any
$`\operatorname{Spec} R \longrightarrow Y`
({forward}`AlgebraicGeometry.Scheme.Hom.exists_iso_Spec_pullback_of_isFinite`), for instance over
the identity section of a group scheme over $`\operatorname{Spec} R`.

For a finite flat morphism $`g : Z \longrightarrow Y` over an affine scheme $`Y` whose global
sections form a local ring, $`\Gamma(Z, \top)` is free over $`\Gamma(Y, \top)`
({forward}`AlgebraicGeometry.Scheme.Hom.free_appTop`), with no finite-presentation assumption. If
$`g : Y \longrightarrow S` is finite, flat and locally of finite presentation (finite locally free),
its sections $`\Gamma(Y, g^{-1} U)` over an affine open $`U` of $`S` form a projective
$`\Gamma(S, U)`-module ({forward}`AlgebraicGeometry.Scheme.Hom.projective_app`).

Finite, locally finite type and locally finitely presented morphisms each respect isomorphisms
({forward}`TauCeti.isFinite_respectsIso`, {forward}`TauCeti.locallyOfFiniteType_respectsIso` and
{forward}`TauCeti.locallyOfFinitePresentation_respectsIso`; for flat morphisms this is
{name}`TauCeti.flat_respectsIso` in {module}`TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic`), and
hence transfer from a closed immersion composite $`i \gg f` to
{name}`AlgebraicGeometry.Scheme.IdealSheafData.subschemeι` of
{name}`AlgebraicGeometry.Scheme.Hom.ker` of $`i`, composed with $`f`
({forward}`AlgebraicGeometry.Scheme.Hom.isFinite_ker_subschemeι_comp`,
{forward}`AlgebraicGeometry.Scheme.Hom.flat_ker_subschemeι_comp`,
{forward}`AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_ker_subschemeι_comp`). When the
composite is finite and flat, the rank is preserved as well
({forward}`AlgebraicGeometry.Scheme.Hom.finrank_ker_subschemeι_comp`).

The instance stating that finiteness of a morphism is local on the target
({name}`AlgebraicGeometry.isZariskiLocalAtTarget_isFinite`) is in
{module}`TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal`.

## References

* The statement of {forward}`AlgebraicGeometry.Scheme.Hom.exists_iso_Spec_pullback_of_isFinite`
  follows the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (the
  source's lemma on the finite kernel ring of a variety).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The spectrum of a module-finite {lean}`R`-algebra is finite over $`\operatorname{Spec} R`. -/
instance isFinite_SpecMap_algebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- A finite morphism to the spectrum of a commutative ring has module-finite global sections,
for any {lean}`R`-algebra structure on $`\Gamma(X, \top)` given by the map of global sections. -/
theorem Scheme.Hom.moduleFinite_appTop {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsFinite f] [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    Module.Finite R Γ(X, ⊤) := by
  rw [← RingHom.finite_algebraMap, hf]
  exact (RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr f.finite_appTop

/-- A scheme finite over {lean}`Spec R` is the spectrum of a finite {lean}`R`-algebra, which is flat
over {lean}`R` when the morphism is flat: there are a finite ring homomorphism
$`\varphi : R \longrightarrow A` and an isomorphism $`X \cong \operatorname{Spec} A` under which
{lean}`g` becomes {forward_lean}`Spec.map φ`. -/
theorem Scheme.Hom.exists_iso_Spec_of_isFinite {R : CommRingCat.{u}} {X : Scheme.{u}}
    (g : X ⟶ Spec R) [IsFinite g] :
    ∃ (A : CommRingCat.{u}) (φ : R ⟶ A) (e : X ≅ Spec A),
      e.hom ≫ Spec.map φ = g ∧ φ.hom.Finite ∧ (Flat g → φ.hom.Flat) := by
  have : IsAffine X := isAffine_of_isAffineHom g
  refine ⟨Γ(X, ⊤), (Scheme.ΓSpecIso R).inv ≫ g.appTop, X.isoSpec, ?_,
    (RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr g.finite_appTop,
    fun _ ↦ (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mpr g.flat_appTop⟩
  -- Naturality of `isoSpec` turns the goal into `Spec.map` of `Γ(Spec R, ⊤) ≅ R` and back.
  rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom]
  simp

/-- *The fibre of a finite morphism over an affine point.* For a finite morphism
$`f : X \longrightarrow Y` and any {lean}`s : Spec R ⟶ Y`, the fibre
$`X \times_Y \operatorname{Spec} R` is $`\operatorname{Spec} A` for a finite {lean}`R`-algebra $`A`,
compatibly with the projection to {lean}`Spec R`, and $`A` is flat over {lean}`R` if {lean}`f` is
flat. For {lean}`s` the identity section $`\eta_B` of a group scheme $`B` over {lean}`Spec R` and
{lean}`f` a homomorphism, this fibre is the kernel of {lean}`f`
({name (scope := "TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic")}`TauCeti.GroupScheme.isPullback_kernel_left`).
-/
theorem Scheme.Hom.exists_iso_Spec_pullback_of_isFinite {R : CommRingCat.{u}} {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (s : Spec R ⟶ Y) :
    ∃ (A : CommRingCat.{u}) (φ : R ⟶ A) (e : Limits.pullback f s ≅ Spec A),
      e.hom ≫ Spec.map φ = Limits.pullback.snd f s ∧ φ.hom.Finite ∧ (Flat f → φ.hom.Flat) := by
  obtain ⟨A, φ, e, he, hfin, hflat⟩ := (Limits.pullback.snd f s).exists_iso_Spec_of_isFinite
  exact ⟨A, φ, e, he, hfin, fun _ ↦ hflat inferInstance⟩

/-- For a finite morphism $`g : Z \longrightarrow \operatorname{Spec} R` over a ring {lean}`R` with
finitely many maximal ideals, the coordinate ring $`\Gamma(Z, \top)` has finitely many maximal
ideals. -/
theorem Scheme.Hom.finite_maximalSpectrum_appTop {R : Type u} [CommRing R]
    [Finite (MaximalSpectrum R)] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of R)) [IsFinite g] :
    Finite (MaximalSpectrum Γ(Z, ⊤)) := by
  let : Algebra R Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
  have : Module.Finite R Γ(Z, ⊤) := g.moduleFinite_appTop rfl
  exact TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite R

/-- For a finite flat morphism $`g : Z \longrightarrow Y` over an affine scheme {lean}`Y` with
$`\Gamma(Y, \top)` local, $`\Gamma(Z, \top)` is a free $`\Gamma(Y, \top)`-module. -/
theorem Scheme.Hom.free_appTop {Z Y : Scheme.{u}} (g : Z ⟶ Y) [IsAffine Y] [IsFinite g] [Flat g]
    [IsLocalRing Γ(Y, ⊤)] : letI := g.appTop.hom.toAlgebra; Module.Free Γ(Y, ⊤) Γ(Z, ⊤) := by
  have : IsAffine Z := isAffine_of_isAffineHom g
  have := g.finite_appTop; have := g.flat_appTop; algebraize [g.appTop.hom]
  exact Module.free_of_flat_of_isLocalRing

/-- The sections of a finite, flat, locally finitely presented morphism $`g : Y \longrightarrow S`
over an affine open {lean}`U` of {lean}`S` form a projective module over $`\Gamma(S, U)`. -/
theorem Scheme.Hom.projective_app {Y S : Scheme.{u}} (g : Y ⟶ S) [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] (U : S.affineOpens) :
    letI := (g.app U).hom.toAlgebra
    Module.Projective Γ(S, U) Γ(Y, g ⁻¹ᵁ U) := by
  have hflat := g.flat_appLE U.property (U.property.preimage g) le_rfl
  have hfp := g.finitePresentation_appLE U.property (U.property.preimage g) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hflat hfp
  have hfin := g.finite_app U U.property
  algebraize [(g.app U).hom]
  have := Module.FinitePresentation.of_finite_of_finitePresentation (R := Γ(S, U))
    (S := Γ(Y, g ⁻¹ᵁ U))
  exact Module.Flat.projective_of_finitePresentation

end AlgebraicGeometry

namespace TauCeti

open AlgebraicGeometry

universe u

/-- Finite morphisms of schemes respect isomorphisms. -/
instance isFinite_respectsIso :
    MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

/-- Morphisms of schemes locally of finite type respect isomorphisms. -/
instance locallyOfFiniteType_respectsIso :
    MorphismProperty.RespectsIso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

/-- Morphisms of schemes locally of finite presentation respect isomorphisms. -/
instance locallyOfFinitePresentation_respectsIso :
    MorphismProperty.RespectsIso
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {Z X S : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ S) [IsClosedImmersion i]

/-- If $`i : Z \longrightarrow X` is a closed immersion with $`i \gg f` finite, then
$`V(\ker i) \longrightarrow S` is finite. -/
instance isFinite_ker_subschemeι_comp [IsFinite (i ≫ f)] : IsFinite (i.ker.subschemeι ≫ f) := by
  rw [← (Iso.inv_comp_eq (asIso i.toImage)).mpr (i.toImage_imageι_assoc f).symm]; infer_instance

/-- If $`i : Z \longrightarrow X` is a closed immersion with $`i \gg f` flat, then
$`V(\ker i) \longrightarrow S` is flat. -/
instance flat_ker_subschemeι_comp [Flat (i ≫ f)] : Flat (i.ker.subschemeι ≫ f) := by
  rw [← (Iso.inv_comp_eq (asIso i.toImage)).mpr (i.toImage_imageι_assoc f).symm]; infer_instance

/-- For a closed immersion {lean}`i` with $`i \gg f` finite and flat, the closed subscheme cut out
by {lean}`i.ker` has the same rank over the base. -/
lemma finrank_ker_subschemeι_comp [Flat (i ≫ f)] [IsFinite (i ≫ f)] :
    (i.ker.subschemeι ≫ f).finrank = (i ≫ f).finrank := by
  calc
    (i.ker.subschemeι ≫ f).finrank =
        (i.toImage ≫ i.ker.subschemeι ≫ f).finrank :=
      (finrank_comp_left_of_isIso i.toImage (i.ker.subschemeι ≫ f)).symm
    _ = (i ≫ f).finrank := congrArg Scheme.Hom.finrank (i.toImage_imageι_assoc f)

/-- If $`i : Z \longrightarrow X` is a closed immersion with $`i \gg f` locally of finite
presentation, then $`V(\ker i) \longrightarrow S` is locally of finite presentation. -/
instance locallyOfFinitePresentation_ker_subschemeι_comp [LocallyOfFinitePresentation (i ≫ f)] :
    LocallyOfFinitePresentation (i.ker.subschemeι ≫ f) := by
  rw [← (Iso.inv_comp_eq (asIso i.toImage)).mpr (i.toImage_imageι_assoc f).symm]; infer_instance

end AlgebraicGeometry.Scheme.Hom
