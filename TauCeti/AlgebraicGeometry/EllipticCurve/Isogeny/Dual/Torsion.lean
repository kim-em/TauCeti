/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of dual isogenies and degree torsion

For an isogeny $`\varphi : W_1 \to W_2`, the identity
$`\hat{\varphi} \circ \varphi = [\deg \varphi]` gives an exact sequence
$`\ker \varphi \to W_1[\deg \varphi] \to \ker \hat{\varphi}`. The first map is inclusion and the
second is induced by $`\varphi`. Over a separably closed field, if $`\varphi` is separable, the
second map is surjective. If $`\hat{\varphi}` is separable, applying this to the dual lifts every
point of $`\ker \varphi` through $`\hat{\varphi}` on degree torsion.

These are the native-point counterparts of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion")}`TauCeti.Isogeny.kerCoeffToTorsionCoeff`
and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion")}`TauCeti.Isogeny.torsionCoeffToDualKerCoeff`
in {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion`.
There
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion")}`TauCeti.Isogeny.torsionShortExact`
packages the same sequence over a separable closure as discrete Galois modules. Here the maps are
defined over any field, without coefficient or cohomology imports; surjectivity only needs
separability of the relevant isogeny.

For any multiple $`n` of $`\deg \varphi`,
{forward (full := TauCeti.Isogeny.kerToTorsionOfDegreeDvd)}`kerToTorsionOfDegreeDvd` embeds
$`\ker \varphi` in $`W_1[n]` over any field. It preserves the underlying point and agrees with
{forward (full := TauCeti.Isogeny.kerToTorsion)}`kerToTorsion` at $`n = \deg \varphi`. Its image
consists exactly of the $`n`-torsion points killed by $`\varphi`
({forward (full := TauCeti.Isogeny.mem_range_kerToTorsionOfDegreeDvd_iff)}`mem_range_kerToTorsionOfDegreeDvd_iff`).

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, III.6 and III.8.
-/

public section

noncomputable section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂)

/-- A point killed by an isogeny is killed by its degree. -/
theorem nsmul_eq_zero_of_mem_ker_pointMapHom {P : W₁.Point}
    (hP : P ∈ (Hom.ofIsogeny φ).pointMapHom.ker) : φ.degree • P = 0 := by
  rw [← φ.pointMap_dual_pointMap, (Hom.mem_ker_pointMapHom_iff _ _).mp hP]
  exact (Hom.ofIsogeny φ.dual).pointMap_zero

/-- The inclusion of the kernel into {lean}`n`-torsion when the degree divides {lean}`n`. -/
def kerToTorsionOfDegreeDvd {n : ℕ} (hd : φ.degree ∣ n) :
    (Hom.ofIsogeny φ).pointMapHom.ker →+ Submodule.torsionBy ℤ W₁.Point (n : ℤ) :=
  AddSubgroup.inclusion (K := (Submodule.torsionBy ℤ W₁.Point (n : ℤ)).toAddSubgroup)
    fun _ hP ↦ (Submodule.mem_toAddSubgroup _).mpr <|
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (Int.natCast_dvd_natCast.mpr hd) <| by
        simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul] using
          φ.nsmul_eq_zero_of_mem_ker_pointMapHom hP

/-- The inclusion of an isogeny's kernel in the torsion subgroup at its degree. -/
def kerToTorsion : (Hom.ofIsogeny φ).pointMapHom.ker →+
    Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ) :=
  φ.kerToTorsionOfDegreeDvd dvd_rfl

-- Simplify the projection before a numeral cast in the torsion index is normalized.
/-- The inclusion at a specified level preserves the underlying point. -/
@[simp↓]
theorem coe_kerToTorsionOfDegreeDvd {n : ℕ} (hd : φ.degree ∣ n)
    (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (φ.kerToTorsionOfDegreeDvd hd P : W₁.Point) = P := by
  rw [kerToTorsionOfDegreeDvd, AddSubgroup.coe_inclusion]

/-- Inclusion in degree torsion does not change the underlying point. -/
@[simp]
theorem coe_kerToTorsion (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (φ.kerToTorsion P : W₁.Point) = P :=
  φ.coe_kerToTorsionOfDegreeDvd dvd_rfl P

-- Check vanishing before projecting a kernel element such as ⟨P, hP⟩ to P.
/-- The isogeny kills the image of its kernel in torsion at a multiple of the degree. -/
@[simp↓]
theorem pointMap_kerToTorsionOfDegreeDvd {n : ℕ} (hd : φ.degree ∣ n)
    (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (Hom.ofIsogeny φ).pointMap (φ.kerToTorsionOfDegreeDvd hd P) = 0 := by
  rw [coe_kerToTorsionOfDegreeDvd, Hom.pointMap_coe_ker]

/-- The isogeny kills every point in the image of its kernel inclusion. -/
@[simp↓]
theorem pointMap_kerToTorsion (P : (Hom.ofIsogeny φ).pointMapHom.ker) :
    (Hom.ofIsogeny φ).pointMap (φ.kerToTorsion P) = 0 :=
  φ.pointMap_kerToTorsionOfDegreeDvd dvd_rfl P

/-- Inclusion into torsion at a multiple of the degree is injective. -/
theorem kerToTorsionOfDegreeDvd_injective {n : ℕ} (hd : φ.degree ∣ n) :
    Function.Injective (φ.kerToTorsionOfDegreeDvd hd) :=
  AddSubgroup.inclusion_injective _

/-- The map from the kernel to degree torsion is injective. -/
theorem kerToTorsion_injective : Function.Injective φ.kerToTorsion :=
  φ.kerToTorsionOfDegreeDvd_injective dvd_rfl

/-- The map from degree torsion to the dual kernel, $`R \mapsto \varphi R`. -/
def torsionToDualKer :
    Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ) →+
      (Hom.ofIsogeny φ.dual).pointMapHom.ker where
  toFun R := ⟨(Hom.ofIsogeny φ).pointMap R, by
    rw [Hom.mem_ker_pointMapHom_iff, φ.pointMap_dual_pointMap]
    simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul] using R.property⟩
  map_zero' := Subtype.ext ((Hom.ofIsogeny φ).pointMap_zero)
  map_add' R S := Subtype.ext ((Hom.ofIsogeny φ).pointMap_add R S)

/-- The map to the dual kernel is the original isogeny on underlying points. -/
@[simp]
theorem coe_torsionToDualKer (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    (φ.torsionToDualKer R : W₂.Point) = (Hom.ofIsogeny φ).pointMap R :=
  (rfl)

/-- The dual sends degree torsion into the original kernel. -/
theorem dual_pointMap_mem_ker_pointMapHom
    (S : Submodule.torsionBy ℤ W₂.Point (φ.degree : ℤ)) :
    (Hom.ofIsogeny φ.dual).pointMap S ∈ (Hom.ofIsogeny φ).pointMapHom.ker := by
  rw [Hom.mem_ker_pointMapHom_iff, φ.pointMap_pointMap_dual]
  simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul] using S.property

/-- The kernel of the map from degree torsion consists exactly of the points killed by {lean}`φ`. -/
@[simp]
theorem torsionToDualKer_eq_zero_iff
    (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    φ.torsionToDualKer R = 0 ↔ (Hom.ofIsogeny φ).pointMap R = 0 :=
  Subtype.ext_iff

/-- At any multiple of the degree, the image consists of the torsion points killed by {lean}`φ`. -/
@[simp↓]
theorem mem_range_kerToTorsionOfDegreeDvd_iff {n : ℕ} (hd : φ.degree ∣ n)
    (R : Submodule.torsionBy ℤ W₁.Point (n : ℤ)) :
    R ∈ (φ.kerToTorsionOfDegreeDvd hd).range ↔ (Hom.ofIsogeny φ).pointMap R = 0 := by
  rw [kerToTorsionOfDegreeDvd, AddSubgroup.inclusion_range, AddSubgroup.mem_addSubgroupOf,
    Hom.mem_ker_pointMapHom_iff]

/-- The image of the kernel inclusion is exactly the degree-torsion points killed by {lean}`φ`.
Together with {name}`torsionToDualKer_eq_zero_iff`, this expresses exactness at degree
torsion. -/
@[simp↓]
theorem mem_range_kerToTorsion_iff
    (R : Submodule.torsionBy ℤ W₁.Point (φ.degree : ℤ)) :
    R ∈ φ.kerToTorsion.range ↔ (Hom.ofIsogeny φ).pointMap R = 0 :=
  φ.mem_range_kerToTorsionOfDegreeDvd_iff dvd_rfl R

variable [IsSepClosed F]

/-- For a separable isogeny, every point of the dual kernel is the image under {lean}`φ` of a
degree-torsion point. -/
theorem torsionToDualKer_surjective
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Function.Surjective φ.torsionToDualKer := by
  intro Q
  obtain ⟨R, hR⟩ := φ.toPointHom_surjective (Q : W₂.Point)
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom] at hR
  refine ⟨⟨R, ?_⟩, Subtype.ext hR⟩
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← φ.pointMap_dual_pointMap, hR]
  exact Hom.pointMap_coe_ker _ Q

/-- If the dual is separable, every point killed by {lean}`φ` lifts through $`\hat{\varphi}` on
degree torsion. -/
theorem exists_dual_pointMap_eq_of_mem_ker
    [Algebra.IsSeparable φ.dual.fieldPullback.fieldRange W₂.FunctionField] {P : W₁.Point}
    (hP : P ∈ (Hom.ofIsogeny φ).pointMapHom.ker) :
    ∃ S : Submodule.torsionBy ℤ W₂.Point (φ.degree : ℤ),
      (Hom.ofIsogeny φ.dual).pointMap S = P := by
  obtain ⟨S, hS⟩ := φ.dual.toPointHom_surjective P
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom] at hS
  refine ⟨⟨S, ?_⟩, hS⟩
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← φ.pointMap_pointMap_dual, hS]
  exact (Hom.mem_ker_pointMapHom_iff _ _).mp hP

end TauCeti.Isogeny
