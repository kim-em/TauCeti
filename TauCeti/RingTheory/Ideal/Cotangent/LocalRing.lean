/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.LinearAlgebra.Basis.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotangent spaces of local rings under local homomorphisms

A local ring homomorphism $`f : R \to_{+*} S` induces a semilinear map
{forward}`IsLocalRing.cotangentSpaceMap` of $`f` between the cotangent spaces
({name}`IsLocalRing.CotangentSpace`) of $`R` and $`S`, over the induced map of residue fields
{name}`IsLocalRing.ResidueField.map` of $`f` ({forward}`IsLocalRing.mapCotangent_residue_smul`). In
particular, a ring isomorphism $`\sigma : R \simeq_{+*} S` between local rings induces a semilinear
equivalence {forward}`IsLocalRing.cotangentSpaceEquiv` of $`\sigma` between their cotangent spaces
over the induced isomorphism of residue fields {name}`IsLocalRing.ResidueField.mapEquiv` of
$`\sigma`; this semilinear
equivalence preserves cardinal-valued dimension ({name}`Module.rank`) and yields equality of
{name}`Module.finrank` over the residue field (which agrees with dimension in the finite-dimensional
case).

## Main declarations

* {forward}`IsLocalRing.mapCotangent_residue_smul`: {name}`Ideal.mapCotangent` is compatible with
  scalar multiplication by {name}`IsLocalRing.residue`.
* {forward}`IsLocalRing.cotangentSpaceMap`: a local ring homomorphism induces a semilinear map
  between cotangent spaces over {name}`IsLocalRing.ResidueField.map`, respecting identity and
  composition.
* {forward}`IsLocalRing.cotangentSpaceMap_surjective`: a surjective local ring homomorphism induces
  a surjective map of cotangent spaces.
* {forward}`IsLocalRing.cotangentSpaceEquiv`: a ring isomorphism between local rings induces a
  semilinear equivalence between their cotangent spaces over
  {name}`IsLocalRing.ResidueField.mapEquiv`, respecting identity, composition, and inversion.
* {forward}`IsLocalRing.finrank_cotangentSpace_eq_of_ringEquiv`: a ring isomorphism between local
  rings preserves {name}`Module.finrank` of the cotangent space over the residue field (which equals
  dimension in the finite-dimensional case).
-/

public section

namespace IsLocalRing

/-- The cotangent map induced by a local ring homomorphism is compatible with scalar
multiplication by residues. -/
@[simp]
theorem mapCotangent_residue_smul {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S)
    (h : maximalIdeal R ≤ (maximalIdeal S).comap f.toIntAlgHom)
    (r : R) (v : CotangentSpace R) :
    Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom h (residue R r • v) =
      residue S (f r) •
        Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom h v := by
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp only [← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul, ← map_smul,
    Ideal.mapCotangent_toCotangent]
  exact congrArg (Ideal.toCotangent _) (Subtype.ext (map_mul f r m))

/-- A local ring homomorphism between local rings induces a semilinear map between their
cotangent spaces over {lean}`ResidueField.map f`. -/
def cotangentSpaceMap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    CotangentSpace R →ₛₗ[ResidueField.map f] CotangentSpace S where
  toFun := Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom
    (maximalIdeal_comap f).symm.le
  map_add' := map_add _
  map_smul' r v := by
    obtain ⟨r, rfl⟩ := residue_surjective r
    exact mapCotangent_residue_smul f _ r v

/-- On {name}`Ideal.toCotangent` representatives, {name}`cotangentSpaceMap` acts by applying
{lean}`f`. -/
@[simp]
theorem cotangentSpaceMap_toCotangent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (x : maximalIdeal R) :
    cotangentSpaceMap f (Ideal.toCotangent (maximalIdeal R) x) =
      Ideal.toCotangent (maximalIdeal S) ⟨f x, map_nonunit f x x.property⟩ :=
  Ideal.mapCotangent_toCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom _ x

/-- {lean}`cotangentSpaceMap f` agrees with {name}`Ideal.mapCotangent` on arbitrary cotangent
vectors. -/
theorem cotangentSpaceMap_apply {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (v : CotangentSpace R) :
    cotangentSpaceMap f v =
      Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom
        (maximalIdeal_comap f).symm.le v := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  exact (cotangentSpaceMap_toCotangent f x).trans
    (Ideal.mapCotangent_toCotangent (maximalIdeal R) (maximalIdeal S) f.toIntAlgHom _ x).symm

/-- A surjective local ring homomorphism induces a surjective map of cotangent spaces: every element
of the maximal ideal of {lean}`S` is the image of an element of the maximal ideal of {lean}`R`. -/
theorem cotangentSpaceMap_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (cotangentSpaceMap f) := by
  intro v
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ maximalIdeal R := fun hu ↦ hy (hu.map f)
  exact ⟨Ideal.toCotangent _ ⟨x, hx⟩, cotangentSpaceMap_toCotangent f ⟨x, hx⟩⟩

/-- The cotangent map induced by the identity ring homomorphism is {name}`LinearMap.id'`. -/
theorem cotangentSpaceMap_id {R : Type*} [CommRing R] [IsLocalRing R] :
    cotangentSpaceMap (RingHom.id R) =
      (LinearMap.id' : CotangentSpace R →ₛₗ[ResidueField.map (RingHom.id R)] CotangentSpace R) := by
  ext v
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- Equal local ring homomorphisms have the same pointwise action under {name}`cotangentSpaceMap`.
-/
theorem cotangentSpaceMap_congr_apply {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] {f g : R →+* S} [IsLocalHom f] [IsLocalHom g]
    (h : f = g) (m : CotangentSpace R) :
    cotangentSpaceMap f m = cotangentSpaceMap g m := by
  subst g
  rfl

/-- Applying {name}`cotangentSpaceMap` to the identity ring homomorphism is the identity on the
cotangent space. -/
@[simp]
theorem cotangentSpaceMap_id_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (v : CotangentSpace R) :
    cotangentSpaceMap (RingHom.id R) v = v := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- {name}`cotangentSpaceMap` respects composition of local ring homomorphisms. -/
theorem cotangentSpaceMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (g : S →+* T) (f : R →+* S)
    [IsLocalHom g] [IsLocalHom f] :
    cotangentSpaceMap (g.comp f) = (cotangentSpaceMap g).comp (cotangentSpaceMap f) := by
  ext v
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- Pointwise, {name}`cotangentSpaceMap` respects composition of local ring homomorphisms. -/
@[simp]
theorem cotangentSpaceMap_comp_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (g : S →+* T) (f : R →+* S)
    [IsLocalHom g] [IsLocalHom f] (v : CotangentSpace R) :
    cotangentSpaceMap (g.comp f) v = cotangentSpaceMap g (cotangentSpaceMap f v) :=
  DFunLike.congr_fun (cotangentSpaceMap_comp g f) v

/-- A ring isomorphism between local rings induces a semilinear equivalence between their
cotangent spaces over {lean}`ResidueField.mapEquiv σ`. -/
noncomputable def cotangentSpaceEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    CotangentSpace R ≃ₛₗ[(ResidueField.mapEquiv σ : ResidueField R →+* ResidueField S)]
      CotangentSpace S :=
  LinearEquiv.ofLinearMap
    (cotangentSpaceMap (σ : R →+* S))
    (cotangentSpaceMap (σ.symm : S →+* R))
    (by
      ext v
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
      exact (LinearMap.comp_apply _ _ _).trans
        ((cotangentSpaceMap_comp_apply (σ : R →+* S) (σ.symm : S →+* R) _).symm.trans
          (by simp)))
    (by
      ext v
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
      exact (LinearMap.comp_apply _ _ _).trans
        ((cotangentSpaceMap_comp_apply (σ.symm : S →+* R) (σ : R →+* S) _).symm.trans
          (by simp)))

/-- The underlying semilinear map of {lean}`cotangentSpaceEquiv σ` is
{lean}`cotangentSpaceMap (σ : R →+* S)`. -/
@[simp]
theorem cotangentSpaceEquiv_toLinearMap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    (cotangentSpaceEquiv σ).toLinearMap = cotangentSpaceMap (σ : R →+* S) :=
  LinearEquiv.toLinearMap_ofLinearMap _ _ _ _

/-- On {name}`Ideal.toCotangent` representatives, {name}`cotangentSpaceEquiv` acts by applying
{lean}`σ`. -/
@[simp]
theorem cotangentSpaceEquiv_toCotangent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) (x : maximalIdeal R) :
    cotangentSpaceEquiv σ (Ideal.toCotangent (maximalIdeal R) x) =
      Ideal.toCotangent (maximalIdeal S) ⟨σ x, map_nonunit (σ : R →+* S) x x.property⟩ :=
  cotangentSpaceMap_toCotangent (σ : R →+* S) x

/-- On {name}`Ideal.toCotangent` representatives, {lean}`(cotangentSpaceEquiv σ).symm` acts by
applying {lean}`σ.symm`. -/
@[simp]
theorem cotangentSpaceEquiv_symm_toCotangent {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) (y : maximalIdeal S) :
    (cotangentSpaceEquiv σ).symm (Ideal.toCotangent (maximalIdeal S) y) =
      Ideal.toCotangent (maximalIdeal R)
        ⟨σ.symm y, map_nonunit (σ.symm : S →+* R) y y.property⟩ :=
  cotangentSpaceMap_toCotangent (σ.symm : S →+* R) y

/-- The inverse of {lean}`cotangentSpaceEquiv σ` is {lean}`cotangentSpaceEquiv σ.symm`. -/
theorem cotangentSpaceEquiv_symm {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    (cotangentSpaceEquiv σ).symm = cotangentSpaceEquiv σ.symm := by
  ext v
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
  exact (cotangentSpaceEquiv_symm_toCotangent σ y).trans
    (cotangentSpaceEquiv_toCotangent σ.symm y).symm

/-- Applying {name}`cotangentSpaceEquiv` to the identity ring equivalence is the identity on the
cotangent space. -/
@[simp]
theorem cotangentSpaceEquiv_refl_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (v : CotangentSpace R) :
    cotangentSpaceEquiv (RingEquiv.refl R) v = v := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp only [cotangentSpaceEquiv_toCotangent]
  simp

/-- As a semilinear map, {lean}`cotangentSpaceEquiv (RingEquiv.refl R)` is {name}`LinearMap.id'`. -/
theorem cotangentSpaceEquiv_refl_toLinearMap {R : Type*} [CommRing R] [IsLocalRing R] :
    (cotangentSpaceEquiv (RingEquiv.refl R)).toLinearMap = LinearMap.id' := by
  ext v
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.id'_apply, cotangentSpaceEquiv_refl_apply]

/-- Pointwise, {name}`cotangentSpaceEquiv` respects composition of ring equivalences. -/
@[simp]
theorem cotangentSpaceEquiv_trans_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (σ : R ≃+* S) (τ : S ≃+* T)
    (v : CotangentSpace R) :
    cotangentSpaceEquiv (σ.trans τ) v = cotangentSpaceEquiv τ (cotangentSpaceEquiv σ v) := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp

/-- {name}`cotangentSpaceEquiv` respects composition of ring equivalences. -/
theorem cotangentSpaceEquiv_trans {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] (σ : R ≃+* S) (τ : S ≃+* T) :
    cotangentSpaceEquiv (σ.trans τ) =
      (cotangentSpaceEquiv σ).trans (cotangentSpaceEquiv τ) := by
  ext v
  exact (cotangentSpaceEquiv_trans_apply σ τ v).trans (LinearEquiv.trans_apply v).symm

/-- A ring isomorphism between local rings preserves {name}`Module.finrank` of the cotangent space
over the residue field (which equals dimension in the finite-dimensional case); cardinal-valued
dimension is preserved by the semilinear equivalence {name}`IsLocalRing.cotangentSpaceEquiv`. -/
theorem finrank_cotangentSpace_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (σ : R ≃+* S) :
    Module.finrank (ResidueField R) (CotangentSpace R) =
      Module.finrank (ResidueField S) (CotangentSpace S) :=
  (cotangentSpaceEquiv σ).finrank_eqₛₗ

end IsLocalRing
