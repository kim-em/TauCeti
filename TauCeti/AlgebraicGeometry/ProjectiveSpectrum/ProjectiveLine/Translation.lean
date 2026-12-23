/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Map
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations of the projective line

Over a commutative ring $`R`, the transvection $`(m_0, m_1) \mapsto (m_0, m_1 + c m_0)` of $`R^2`
defines an automorphism $`[x_0 : x_1] \mapsto [x_0 + c x_1 : x_1]` of the projective line
$`\mathbb{P}^1_R = \operatorname{Proj}(\operatorname{Sym} R^2)` (in the coordinates
$`x_0 = \operatorname{coord}(R, 0)`, $`x_1 = \operatorname{coord}(R, 1)`). In the affine coordinate
$`t` of the second polynomial chart, where the point $`\operatorname{polynomialPoint}(R, f, 1, a)`
has $`t = a`, it is the translation $`t \mapsto t + c`.

When $`c^p = 0` in a ring of characteristic $`p`, the translation by $`c` commutes with the
coordinate power of exponent $`p`: in the affine coordinate, $`(t + c)^p = t^p + c^p = t^p`. Over
the dual numbers $`R[\varepsilon]` of a ring of prime characteristic $`p` and for
$`c = \varepsilon`, this is the first-order flow of the vector field $`\partial/\partial t`, an
infinitesimal automorphism of $`\mathbb{P}^1_R` that commutes with the relative Frobenius.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.transvection)}`projectiveLine.transvection`:
  the transvection $`(m_0, m_1) \mapsto (m_0, m_1 + c m_0)` of $`R^2`.
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.translationBy)}`projectiveLine.translationBy`:
  the automorphism $`[x_0 : x_1] \mapsto [x_0 + c x_1 : x_1]` of $`\mathbb{P}^1_R`.
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_comp_translationBy)}`projectiveLine.polynomialPoint_comp_translationBy`:
  in the affine coordinate of the second chart it is $`t \mapsto t + c`.
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.translationBy_hom_ne_id)}`projectiveLine.translationBy_hom_ne_id`:
  it is not the identity for $`c \ne 0`.
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.comp_translationBy_eq_self)}`projectiveLine.comp_translationBy_eq_self`:
  a translation by an element with residue $`0` under a retraction $`S \to R` fixes the special
  fibre $`\mathbb{P}^1_R \longrightarrow \mathbb{P}^1_S`.
* {forward (full := TauCeti.AlgebraicGeometry.projectiveLine.translationBy_hom_comp_coordinatePower)}`projectiveLine.translationBy_hom_comp_coordinatePower`:
  in characteristic $`p`, the translation by an element with $`c^p = 0` commutes with the coordinate
  power of exponent $`p`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Polynomial

universe u

section Transvection

variable (R : Type u) [CommRing R]

/-- The transvection $`(m_0, m_1) \mapsto (m_0, m_1 + c m_0)` of $`R^2`: Mathlib's
{name}`LinearEquiv.transvection` for the linear form $`m \mapsto m_0` and the vector $`(0, c)`. -/
noncomputable def transvection (c : R) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  LinearEquiv.transvection (f := LinearMap.proj 0) (v := Pi.single 1 c) (by simp)

/-- The transvection fixes the first coordinate. -/
@[simp]
lemma transvection_apply_zero (c : R) (m : Fin 2 → R) : transvection R c m 0 = m 0 := by
  simp [transvection, LinearMap.transvection.apply]

/-- The transvection by {lean}`c` adds {lean}`c` times the first coordinate to the second. -/
@[simp]
lemma transvection_apply_one (c : R) (m : Fin 2 → R) :
    transvection R c m 1 = m 1 + c * m 0 := by
  simp [transvection, LinearMap.transvection.apply, mul_comm]

end Transvection

variable (R : Type u) [CommRing R]

local notation "𝒜" => homogeneousSubmodule R (Fin 2 → R)

/-- The translation $`[x_0 : x_1] \mapsto [x_0 + c x_1 : x_1]` of the projective line; in the affine
coordinate of the second polynomial chart it is $`t \mapsto t + c`
({forward}`TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_comp_translationBy`). -/
noncomputable def translationBy (c : R) : projectiveLine R ≅ projectiveLine R :=
  Proj.symmetricAlgebraMapIso R (transvection R c)

/-- A translation preserves the structure morphism to the coefficient scheme. -/
@[reassoc]
lemma translationBy_hom_over (c : R) :
    (translationBy R c).hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) := by
  simpa only [translationBy, SymmetricAlgebra.over_eq_projToSpec] using
    Proj.symmetricAlgebraMapIso_hom_projToSpec R (transvection R c)

instance (c : R) : (translationBy R c).hom.IsOver (Spec (.of R)) :=
  ⟨translationBy_hom_over R c⟩

variable {A : Type u} [CommRing A]

/-- The transvection by {lean}`c` moves the normalized coordinates of the point $`[a : 1]` of the
second chart to those of $`[a + f(c) : 1]`. -/
lemma pointCoordinates_comp_transvection (f : R →+* A) (a : A) (c : R) :
    (pointCoordinates R f 1 a).comp
        (_root_.SymmetricAlgebra.gradedMap R (transvection R c).toLinearMap).toRingHom =
      pointCoordinates R f 1 (a + f c) := by
  have hcoord (b : A) : pointCoordinates R f 1 b (coord R 0) = b := by
    simpa using pointCoordinates_coord_rev R f 1 b
  ext r
  · simp
  · simp only [RingHom.comp_apply, _root_.SymmetricAlgebra.gradedMap_toRingHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.SymmetricAlgebra.map_apply_ι]
    rw [ι_eq_smul_coord_add_smul_coord R 1, ι_eq_smul_coord_add_smul_coord R 1]
    suffices f (r 1 + c * r 0) + f (r 0) * a = f (r 1) + f (r 0) * (a + f c) by
      simpa [Algebra.smul_def, hcoord] using this
    simp only [map_add, map_mul]
    ring

/-- *A translation moves the affine coordinate of the second chart*: $`t \mapsto t + c`. -/
@[reassoc]
lemma polynomialPoint_comp_translationBy (f : R →+* A) (a : A) (c : R) :
    polynomialPoint R f 1 a ≫ (translationBy R c).hom = polynomialPoint R f 1 (a + f c) := by
  rw [translationBy, Proj.symmetricAlgebraMapIso_hom, polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]
  simp only [RingHom.comp_assoc, pointCoordinates_comp_transvection]
  exact (polynomialPoint_eq_fromGlobalSections R _ 1 _).symm

/-- The translation by {lean}`c` on the second polynomial chart, $`t \mapsto t + c`. -/
@[reassoc]
lemma polynomialChartι_comp_translationBy (c : R) :
    polynomialChartι R 1 ≫ (translationBy R c).hom =
      polynomialPoint R Polynomial.C 1 (Polynomial.X + Polynomial.C c) := by
  rw [← polynomialPoint_X, polynomialPoint_comp_translationBy]

/-- A translation by a nonzero element is not the identity: it moves the point $`[0 : 1]`. -/
lemma translationBy_hom_ne_id {c : R} (hc : c ≠ 0) : (translationBy R c).hom ≠ 𝟙 _ := by
  intro h
  have h' := polynomialPoint_comp_translationBy R (RingHom.id R) 0 c
  rw [h, Category.comp_id, zero_add] at h'
  exact hc (polynomialPoint_injective R _ 1 h').symm

/-- *A translation by an element with residue zero is trivial on the special fibre.* Let
$`\rho : S \to R` be a retraction of $`R \to S` and {lean}`c` an element of {lean}`S` with
{lean}`ρ c = 0`. A morphism $`j : \mathbb{P}^1_R \longrightarrow \mathbb{P}^1_S` over
$`\operatorname{Spec} \rho` that is a section of the projection
$`\mathbb{P}^1_S \longrightarrow \mathbb{P}^1_R`, the inclusion of the fibre over
$`\operatorname{Spec} \rho`, is fixed by the translation by {lean}`c`. -/
lemma comp_translationBy_eq_self {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →+* R) (hρ : ρ.comp (algebraMap R S) = RingHom.id R)
    (c : S) (hc : ρ c = 0) (j : projectiveLine R ⟶ projectiveLine S)
    (hj : j ≫ baseChangeProjection R S = 𝟙 _)
    (hj' : j ≫ (projectiveLine S ↘ Spec (.of S)) =
      (projectiveLine R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom ρ)) :
    j ≫ (translationBy S c).hom = j := by
  refine comp_eq_self_of_polynomialPoint_comp_eq ρ hρ j hj hj' _ (by simp) ?_
  rw [polynomialPoint_comp_translationBy, RingHom.comp_apply, hc, map_zero, add_zero]

/-- *In characteristic {lean}`p`, a translation by an element with $`c^p = 0` commutes with the
coordinate power of exponent {lean}`p`*: in the affine coordinate, $`(t + c)^p = t^p + c^p = t^p`.
Over the dual numbers $`R[\varepsilon]` and for $`c = \varepsilon`, the first-order flow of
$`\partial/\partial t` commutes with the relative Frobenius. -/
@[reassoc]
theorem translationBy_hom_comp_coordinatePower (p : ℕ) [ExpChar R p] {c : R} (hc : c ^ p = 0) :
    (translationBy R c).hom ≫ coordinatePower R p = coordinatePower R p := by
  apply ext_of_isSchemeTheoreticallyDominant (polynomialChartι R 1)
    (projectiveLine R ↘ Spec (.of R))
  · simp [comp_over]
  · rw [polynomialChartι_comp_translationBy_assoc, polynomialPoint_comp_coordinatePower,
      ← polynomialPoint_X, polynomialPoint_comp_coordinatePower, add_pow_expChar, ← map_pow, hc,
      map_zero, add_zero]

end TauCeti.AlgebraicGeometry.projectiveLine
