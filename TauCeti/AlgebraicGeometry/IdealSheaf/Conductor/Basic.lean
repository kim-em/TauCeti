/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.RingTheory.Conductor
import scripts.DocRoles

set_option doc.verso true

/-!
# The conductor of a finite morphism

Let $`f : X \longrightarrow Y` be a finite morphism of schemes. Over an affine open $`U` of $`Y`,
the ring $`\Gamma(X, f^{-1} U)` is a finite $`\Gamma(Y, U)`-algebra, and its conductor
{name}`TauCeti.Algebra.conductor` is the ideal of $`a \in \Gamma(Y, U)` with
$`a \cdot \Gamma(X, f^{-1} U) \subseteq \Gamma(Y, U)`, the annihilator of the cokernel of
$`\mathcal{O}_Y \to f_* \mathcal{O}_X` over $`U`. Because the conductor of a finite algebra commutes
with localization, these ideals glue to the *conductor ideal sheaf* of $`Y`,
{forward}`AlgebraicGeometry.Scheme.Hom.conductor` of $`f`.

For the normalization $`\nu : X' \longrightarrow X` of a reduced curve,
{forward}`AlgebraicGeometry.Scheme.Hom.conductor` of ν is the classical conductor, whose zero locus
is the set of non-normal points; for a nodal curve these are the nodes. In general the conductor
measures the failure of $`f` to be a closed immersion:
{forward}`AlgebraicGeometry.Scheme.Hom.conductor` of $`f` equals $`\top` exactly when $`f` is a
closed immersion ({forward}`AlgebraicGeometry.Scheme.Hom.conductor_eq_top_iff`), and a point $`y` of
$`Y` lies outside the support of {forward}`AlgebraicGeometry.Scheme.Hom.conductor` of $`f` exactly
when $`\mathcal{O}_Y \to f_* \mathcal{O}_X` is surjective over some affine neighbourhood of $`y`
({forward}`AlgebraicGeometry.Scheme.Hom.notMem_support_conductor_iff`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.conductor` $`f`: the conductor ideal sheaf of a finite
  morphism $`f`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.conductor_ideal`: over an affine open $`U`, it is the
  conductor of $`\Gamma(X, f^{-1} U)` over $`\Gamma(Y, U)`.
* {forward}`AlgebraicGeometry.Scheme.Hom.conductor_of_isAffine`: over an affine target it is the
  ideal sheaf of the conductor of the global sections.
* {forward}`AlgebraicGeometry.Scheme.Hom.conductor_SpecMap`: for a ring map
  $`f : A \longrightarrow B` with {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`Spec.map f`
  finite, the conductor of {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`Spec.map f` is the
  ideal sheaf of the conductor of $`A \to B`.
* {forward}`AlgebraicGeometry.Scheme.Hom.conductor_Spec_algebraMap`: the same formula for
  {name (full := AlgebraicGeometry.Spec.algebraMap)}`Spec.algebraMap`, using the given $`A`-algebra
  structure on $`B`.
* {forward}`AlgebraicGeometry.Scheme.Hom.ker_le_conductor`: the kernel ideal sheaf of $`f` is
  contained in the conductor.
* {forward}`AlgebraicGeometry.Scheme.Hom.conductor_eq_top_iff`: the conductor is the unit ideal
  sheaf exactly when $`f` is a closed immersion.
* {forward}`AlgebraicGeometry.Scheme.Hom.notMem_support_conductor_iff`: the complement of the
  support of the conductor is the set of points over a neighbourhood of which $`f` is surjective on
  sections.

## References

* J.-P. Serre, _Algebraic Groups and Class Fields_, Chapter IV, §1, for the conductor of the
  normalization of a singular curve.
* The gluing of the local conductors to an ideal sheaf follows the construction of
  {name (scope := "TauCeti.AlgebraicGeometry.Modules.Annihilator")}`AlgebraicGeometry.Scheme.Modules.annihilator`
  ({module -checked}`TauCeti.AlgebraicGeometry.Modules.Annihilator`) and
  {name (scope := "TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic")}`AlgebraicGeometry.Scheme.Modules.fittingIdeal`
  ({module -checked}`TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic`).

The statement of {forward}`AlgebraicGeometry.Scheme.Hom.conductor_SpecMap` is adapted from
[QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Conductor.lean
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]

/-- Over a basic open $`D(g)` of an affine open {lean}`U` of the target of a finite morphism
{lean}`f`, the conductor of $`\Gamma(X, f^{-1} D(g))` over $`\Gamma(Y, D(g))` is the extension of
the conductor of $`\Gamma(X, f^{-1} U)` over $`\Gamma(Y, U)`. -/
private theorem map_conductor_basicOpen (U : Y.affineOpens) (g : Γ(Y, U)) :
    letI := (f.app U).hom.toAlgebra
    letI := (f.app (Y.basicOpen g)).hom.toAlgebra
    (TauCeti.Algebra.conductor Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).map
        (Y.presheaf.map (homOfLE <| Y.basicOpen_le g).op).hom =
      TauCeti.Algebra.conductor Γ(Y, Y.basicOpen g) Γ(X, f ⁻¹ᵁ Y.basicOpen g) := by
  let := (f.app U).hom.toAlgebra
  let := (f.app (Y.basicOpen g)).hom.toAlgebra
  have hle : f ⁻¹ᵁ Y.basicOpen g ≤ f ⁻¹ᵁ U.val := f.preimage_mono (Y.basicOpen_le g)
  let : Algebra Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ Y.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ Y.basicOpen g) :=
    ((Y.presheaf.map (homOfLE <| Y.basicOpen_le g).op) ≫ f.app (Y.basicOpen g)).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(Y, Y.basicOpen g) Γ(X, f ⁻¹ᵁ Y.basicOpen g) :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ Y.basicOpen g) :=
    .of_algebraMap_eq' (by
      simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.naturality]
      rfl)
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := IsFinite.finite_app f U U.property
  have := U.property.isLocalization_basicOpen g
  -- `Γ(X, f⁻¹ D(g)) = Γ(X, D(f g))` is the localization of `Γ(X, f⁻¹ U)` at the image of `g`.
  have : IsLocalization.Away (algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) g)
      Γ(X, f ⁻¹ᵁ Y.basicOpen g) :=
    (U.property.preimage f).isLocalization_of_eq_basicOpen _ (homOfLE hle) (f.preimage_basicOpen g)
  have : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U) (.powers g))
      Γ(X, f ⁻¹ᵁ Y.basicOpen g) := by
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  exact (TauCeti.Algebra.conductor_eq_map (.powers g) Γ(Y, Y.basicOpen g)
    Γ(X, f ⁻¹ᵁ Y.basicOpen g)).symm

/-- The *conductor* of a finite morphism $`f : X \longrightarrow Y`, an ideal sheaf on {lean}`Y`:
over an affine open $`U` it is the conductor of $`\Gamma(X, f^{-1} U)` over $`\Gamma(Y, U)`, the
ideal of $`a \in \Gamma(Y, U)` with $`a \cdot \Gamma(X, f^{-1} U) \subseteq \Gamma(Y, U)`, that is,
the annihilator of the cokernel of $`\mathcal{O}_Y \to f_* \mathcal{O}_X`. -/
def conductor : Y.IdealSheafData where
  ideal U := letI := (f.app U).hom.toAlgebra; TauCeti.Algebra.conductor Γ(Y, U) Γ(X, f ⁻¹ᵁ U)
  map_ideal_basicOpen U g := map_conductor_basicOpen f U g

/-- Over an affine open {lean}`U`, the conductor of {lean}`f` is the conductor of
$`\Gamma(X, f^{-1} U)` over $`\Gamma(Y, U)`. -/
theorem conductor_ideal (U : Y.affineOpens) :
    f.conductor.ideal U =
      letI := (f.app U).hom.toAlgebra; TauCeti.Algebra.conductor Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
  (rfl)

/-- Over an affine target, the conductor of {lean}`f` is the ideal sheaf associated to the conductor
of $`\Gamma(X, \top)` over $`\Gamma(Y, \top)`. -/
theorem conductor_of_isAffine [IsAffine Y] :
    f.conductor = Scheme.IdealSheafData.ofIdealTop
      (letI := f.appTop.hom.toAlgebra; TauCeti.Algebra.conductor Γ(Y, ⊤) Γ(X, ⊤)) :=
  -- On an affine scheme an ideal sheaf is determined by its global sections, and over `⊤` the
  -- conductor of `f` is by definition that of `Γ(X, f⁻¹ ⊤) = Γ(X, ⊤)` over `Γ(Y, ⊤)`.
  (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply f.conductor).symm

/-- A section {lean}`a` over an affine open {lean}`U` lies in the conductor of {lean}`f` exactly
when multiplication by its image carries every section of $`\mathcal{O}_X` over $`f^{-1} U` into the
image of $`\Gamma(Y, U)`. -/
@[simp]
theorem mem_conductor_ideal_iff {U : Y.affineOpens} {a : Γ(Y, U)} :
    a ∈ f.conductor.ideal U ↔ ∀ b : Γ(X, f ⁻¹ᵁ U), ∃ c : Γ(Y, U), f.app U c = f.app U a * b := by
  let := (f.app U).hom.toAlgebra
  exact TauCeti.Algebra.mem_conductor_iff

/-- The conductor of {lean}`f` is the unit ideal over an affine open {lean}`U` exactly when
$`\Gamma(Y, U) \to \Gamma(X, f^{-1} U)` is surjective. -/
@[simp]
theorem conductor_ideal_eq_top_iff {U : Y.affineOpens} :
    f.conductor.ideal U = ⊤ ↔ Function.Surjective (f.app U) := by
  let := (f.app U).hom.toAlgebra
  exact TauCeti.Algebra.conductor_eq_top_iff

/-- The kernel ideal sheaf of a finite morphism is contained in its conductor. -/
theorem ker_le_conductor : f.ker ≤ f.conductor := fun U ↦ by
  let := (f.app U).hom.toAlgebra
  rw [f.ker_apply U]
  exact TauCeti.Algebra.ker_algebraMap_le_conductor

/-- *The conductor detects closed immersions.* The conductor of a finite morphism is the unit
ideal sheaf exactly when the morphism is a closed immersion. -/
@[simp]
theorem conductor_eq_top_iff : f.conductor = ⊤ ↔ IsClosedImmersion f := by
  rw [isClosedImmersion_iff_isAffineHom, and_iff_right (inferInstance : IsAffineHom f),
    Scheme.IdealSheafData.ext_iff, funext_iff]
  simp only [Scheme.IdealSheafData.ideal_top, Pi.top_apply, conductor_ideal_eq_top_iff]
  exact ⟨fun h U hU ↦ h ⟨U, hU⟩, fun h U ↦ h U U.property⟩

/-- The conductor of a closed immersion is the unit ideal sheaf. -/
@[simp]
theorem conductor_eq_top [IsClosedImmersion f] : f.conductor = ⊤ :=
  (conductor_eq_top_iff f).mpr inferInstance

/-- *The support of the conductor.* A point {lean}`y` of {lean}`Y` lies outside the support of the
conductor of {lean}`f` exactly when it has an affine neighbourhood $`U` over which
$`\Gamma(Y, U) \to \Gamma(X, f^{-1} U)` is surjective. -/
theorem notMem_support_conductor_iff {y : Y} :
    y ∉ f.conductor.support ↔
      ∃ U : Y.affineOpens, y ∈ U.val ∧ Function.Surjective (f.app U) := by
  refine ⟨fun hy ↦ ?_, fun ⟨U, hyU, hU⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
    -- Some section `a` of the conductor over `U` does not vanish at `y`; over `D(a)` the
    -- conductor contains the unit `a`, so it is the unit ideal there.
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU] at hy
    obtain ⟨a, ha, hya⟩ : ∃ a ∈ f.conductor.ideal ⟨U, hU⟩, y ∈ Y.basicOpen a := by
      simpa [Scheme.mem_zeroLocus_iff] using hy
    refine ⟨Y.affineBasicOpen a, hya, (f.conductor_ideal_eq_top_iff).mp
      ((f.conductor.map_ideal_basicOpen ⟨U, hU⟩ a).symm.trans ?_)⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
      (Y.toRingedSpace.isUnit_res_basicOpen a)
  · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU,
      (f.conductor_ideal_eq_top_iff).mpr hU]
    simp [hyU]

end

/-- The conductor ideal sheaf of a finite morphism of spectra {lean}`Spec.map f` is the ideal sheaf
of the conductor of the ring map {lean}`f`. -/
theorem conductor_SpecMap {A B : CommRingCat.{u}} (f : A ⟶ B) [IsFinite (Spec.map f)] :
    (Spec.map f).conductor = IdealSheafData.ofIdealTop
      (letI := f.hom.toAlgebra
       (TauCeti.Algebra.conductor A B).map (Scheme.ΓSpecIso A).inv.hom) := by
  let := f.hom.toAlgebra
  let := (Spec.map f).appTop.hom.toAlgebra
  rw [conductor_of_isAffine]
  congr 1
  refine TauCeti.Algebra.conductor_eq_map_of_ringEquiv
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm
    (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.symm (fun a ↦ ?_)
  exact (congrArg (fun g : A ⟶ Γ(Spec B, ⊤) ↦ g a) (Scheme.ΓSpecIso_inv_naturality f)).symm

/-- The conductor of the finite morphism {lean}`Spec.algebraMap A B` is the ideal sheaf associated
to the conductor of the given {lean}`A`-algebra {lean}`B`. -/
theorem conductor_Spec_algebraMap {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsFinite (Spec.algebraMap A B)] :
    (Spec.algebraMap A B).conductor = IdealSheafData.ofIdealTop
      ((TauCeti.Algebra.conductor A B).map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
  unfold Spec.algebraMap
  rw [conductor_SpecMap, CommRingCat.hom_ofHom, toAlgebra_algebraMap]

end AlgebraicGeometry.Scheme.Hom
