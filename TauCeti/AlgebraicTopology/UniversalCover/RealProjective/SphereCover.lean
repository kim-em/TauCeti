/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Signs
public import TauCeti.LinearAlgebra.Projectivization.Signs
import scripts.DocRoles

set_option doc.verso true

/-!
# The double cover of the real projectivization by the sphere

The unit sphere double covers the projectivization, $`S^n \to \mathbb{P}(\mathbb{R}^{n+1})`,
$`v \mapsto [v]` ({forward}`TauCeti.RealProjectiveSpace.sphereProjectivizationCover`): it is the
antipodal quotient {name}`TauCeti.RealProjectiveSpace.mk` followed by the identification
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Its fibre over a line is the pair of
unit vectors spanning it, swapped by the antipode {forward}`TauCeti.RealProjectiveSpace.fiberNeg`.
It is the quotient covering of the action of $`\mathbb{Z}^x`, the antipode is the action of $`-1`,
and so monodromy commutes with the antipode
({forward}`TauCeti.RealProjectiveSpace.monodromy_fiberNeg`).

Negating a coordinate of the unit vectors ({forward}`TauCeti.RealProjectiveSpace.sphereReflection`)
lifts the reflection of the projectivization negating that homogeneous coordinate
({forward}`TauCeti.RealProjectiveSpace.sphereProjectivizationCover_sphereReflection`). It fixes the
unit vectors on the other coordinate lines and negates those on its own.

## Main definitions

* {forward}`TauCeti.RealProjectiveSpace.sphereProjectivizationCover`: the double cover
  $`S^n \to \mathbb{P}(\mathbb{R}^{n+1})`.
* {forward}`TauCeti.RealProjectiveSpace.fiberNeg`: the antipode of its fibres.
* {forward}`TauCeti.RealProjectiveSpace.sphereReflection`: negating a coordinate of a unit vector.

## Main results

* {forward}`TauCeti.RealProjectiveSpace.isQuotientCoveringMap_sphereProjectivizationCover`: it is
  the quotient covering of the antipodal action of $`\mathbb{Z}^x`.
* {forward}`TauCeti.RealProjectiveSpace.eq_or_eq_fiberNeg`: its fibre over a line is a unit vector
  and its antipode.
* {forward}`TauCeti.RealProjectiveSpace.eq_single_add_single_fiberNeg`,
  {forward}`TauCeti.RealProjectiveSpace.single_add_single_fiberNeg_eq_zero_iff`: a chain on that
  fibre is a combination of a unit vector and its antipode, with unique coefficients.
* {forward}`TauCeti.RealProjectiveSpace.monodromy_fiberNeg`: its monodromy commutes with the
  antipode.
* {forward}`TauCeti.RealProjectiveSpace.sphereReflection_eq_self_of_ne`,
  {forward}`TauCeti.RealProjectiveSpace.sphereReflection_eq_neg`: the sphere reflection on the unit
  vectors spanning a coordinate line.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §1.3 (the two-sheeted
  cover $`S^n \to \mathbb{RP}^n`).
-/

public section

open Function Metric
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- The double cover $`S^n \to \mathbb{P}(\mathbb{R}^{n+1})` of the projectivization by the unit
sphere, sending a unit vector to its line: the antipodal quotient
{name}`TauCeti.RealProjectiveSpace.mk` followed by
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
noncomputable def sphereProjectivizationCover :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ⟶
      TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)) :=
  TopCat.ofHom ((homeomorphProjectivization n).toContinuousMap.comp ⟨mk n, continuous_mk n⟩)

/-- The double cover is the antipodal quotient followed by the identification of the quotient
with the projectivization. -/
theorem coe_sphereProjectivizationCover :
    ⇑(sphereProjectivizationCover n) = homeomorphProjectivization n ∘ mk n :=
  (rfl)

/-- The double cover sends a unit vector to the line of its coordinates. -/
@[simp]
theorem sphereProjectivizationCover_apply (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n v =
      Projectivization.mk ℝ (WithLp.ofLp v.val) (by
        simpa using (ne_zero_of_mem_unit_sphere v : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0)) :=
  homeomorphProjectivization_mk n v

/-- The double cover is the quotient covering of the antipodal action of $`\mathbb{Z}^x` on the
sphere. -/
theorem isQuotientCoveringMap_sphereProjectivizationCover :
    IsQuotientCoveringMap (sphereProjectivizationCover n) ℤˣ := by
  rw [coe_sphereProjectivizationCover]
  exact (isQuotientCoveringMap_mk n).homeomorph_comp (homeomorphProjectivization n)

/-- The sphere is a covering space of the projectivization. -/
theorem isCoveringMap_sphereProjectivizationCover :
    IsCoveringMap (sphereProjectivizationCover n) :=
  (isQuotientCoveringMap_sphereProjectivizationCover n).isCoveringMap

/-- Antipodal unit vectors span the same line. -/
@[simp]
theorem sphereProjectivizationCover_neg (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n (-v) = sphereProjectivizationCover n v := by
  rw [coe_sphereProjectivizationCover, comp_apply, comp_apply, mk_neg]

variable {n}

/-- The antipode $`v \mapsto -v` on the fibre of the double cover over a line. -/
noncomputable def fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    sphereProjectivizationCover n ⁻¹' {x} :=
  ⟨-e, (sphereProjectivizationCover_neg n e).trans e.property⟩

@[simp]
theorem coe_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    (fiberNeg e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = -e :=
  (rfl)

@[simp]
theorem fiberNeg_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    fiberNeg (fiberNeg e) = e :=
  Subtype.ext (neg_neg _)

/-- The antipode of the fibres is the action of $`-1 : \mathbb{Z}^x` on the fibres of the quotient
covering. -/
theorem fiberNeg_eq_neg_one_smul {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (e : sphereProjectivizationCover n ⁻¹' {x}) :
    letI := (isQuotientCoveringMap_sphereProjectivizationCover n).mulActionFiber x
    fiberNeg e = (-1 : ℤˣ) • e :=
  Subtype.ext (by simp)

/-- The antipode moves every point of a fibre of the double cover. -/
theorem fiberNeg_ne {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    fiberNeg e ≠ e :=
  fun h ↦ ne_neg_of_mem_unit_sphere ℝ e.val (congrArg Subtype.val h).symm

/-- No point of a fibre of the double cover is its own antipode. -/
theorem ne_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    e ≠ fiberNeg e :=
  (fiberNeg_ne e).symm

/-- *The fibre of the double cover is a unit vector and its antipode*: every point of the fibre
over a line is {lean}`e` or $`-e`, for any point {lean}`e` of that fibre. -/
theorem eq_or_eq_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (e e' : sphereProjectivizationCover n ⁻¹' {x}) : e' = e ∨ e' = fiberNeg e := by
  have h := (isQuotientCoveringMap_sphereProjectivizationCover n).fiberEquivGroup_smul_self e
    (e' := e')
  rcases Int.units_eq_one_or
    ((isQuotientCoveringMap_sphereProjectivizationCover n).fiberEquivGroup e e') with h₁ | h₁
  · rw [h₁, one_smul] at h
    exact Or.inl (Subtype.ext h.symm)
  · rw [h₁] at h
    refine Or.inr (Subtype.ext (h.symm.trans ?_))
    rw [fiberNeg_eq_neg_one_smul]
    rfl

/-- A chain on the fibre of the double cover over a line is a combination of a unit vector {lean}`e`
spanning the line and of its antipode. -/
theorem eq_single_add_single_fiberNeg {R : Type*} [AddCommMonoid R] {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (e : sphereProjectivizationCover n ⁻¹' {x}) (v : sphereProjectivizationCover n ⁻¹' {x} →₀ R) :
    v = Finsupp.single e (v e) + Finsupp.single (fiberNeg e) (v (fiberNeg e)) := by
  ext e'
  rcases eq_or_eq_fiberNeg e e' with rfl | rfl
  · simp [fiberNeg_ne e']
  · simp [ne_fiberNeg e]

/-- A combination of a unit vector and of its antipode vanishes only when both coefficients do. -/
theorem single_add_single_fiberNeg_eq_zero_iff {R : Type*} [AddCommMonoid R]
    {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) (a b : R) :
    Finsupp.single e a + Finsupp.single (fiberNeg e) b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by simp [h.1, h.2]⟩
  · simpa [Finsupp.single_apply, fiberNeg_ne e] using congrArg (· e) h
  · simpa [Finsupp.single_apply, ne_fiberNeg e] using congrArg (· (fiberNeg e)) h

/-- *Monodromy of the double cover commutes with the antipode*: the lift of a path from $`-v` is the
negative of its lift from $`v`. This is {name}`IsQuotientCoveringMap.monodromy_smul` for
$`-1 : \mathbb{Z}^x`. -/
theorem monodromy_fiberNeg {x y : ℙ ℝ (Fin (n + 1) → ℝ)} (γ : Path.Homotopic.Quotient x y)
    (e : sphereProjectivizationCover n ⁻¹' {x}) :
    (isCoveringMap_sphereProjectivizationCover n).monodromy γ (fiberNeg e) =
      fiberNeg ((isCoveringMap_sphereProjectivizationCover n).monodromy γ e) := by
  rw [fiberNeg_eq_neg_one_smul, fiberNeg_eq_neg_one_smul]
  exact (isQuotientCoveringMap_sphereProjectivizationCover n).monodromy_smul γ (-1) e

/-- Negating the {lean}`b`-th coordinate of a unit vector, the lift to the sphere of the reflection
$`[v] \mapsto \sigma_b [v]` of the projectivization. -/
noncomputable def sphereReflection (b : Fin (n + 1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    where
  toFun v := ⟨WithLp.toLp 2 ((Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • WithLp.ofLp v.val),
    EuclideanSpace.toLp_signs_smul_mem_sphere_zero_iff.2 v.property⟩
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    ((continuous_const_smul _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _

@[simp]
theorem ofLp_sphereReflection (b : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    WithLp.ofLp (sphereReflection b v).val =
      (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • WithLp.ofLp v.val :=
  (rfl)

/-- The sphere reflection covers the reflection of the projectivization. -/
theorem sphereProjectivizationCover_sphereReflection (b : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n (sphereReflection b v) =
      (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • sphereProjectivizationCover n v := by
  rw [sphereProjectivizationCover_apply, sphereProjectivizationCover_apply,
    Projectivization.smul_mk]
  simp only [ofLp_sphereReflection]

/-- A unit vector spanning a coordinate line is a multiple of the coordinate vector. -/
private theorem exists_ofLp_eq_smul_single {a : Fin (n + 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) :
    ∃ t : ℝ, WithLp.ofLp v.val = t • (Pi.single a 1 : Fin (n + 1) → ℝ) := by
  rw [sphereProjectivizationCover_apply, Projectivization.mk_eq_mk_iff] at hv
  obtain ⟨t, ht⟩ := hv
  exact ⟨t, ht.symm⟩

/-- The reflection negating the {lean}`b`-th coordinate fixes the unit vectors spanning another
coordinate line. -/
theorem sphereReflection_eq_self_of_ne {a b : Fin (n + 1)} (hab : a ≠ b)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) :
    sphereReflection b v = v := by
  obtain ⟨t, ht⟩ := exists_ofLp_eq_smul_single hv
  refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
  rw [ofLp_sphereReflection, ht]
  funext i
  rcases eq_or_ne i a with rfl | hia
  · simp [hab]
  · simp [hia]

/-- The reflection negating the {lean}`b`-th coordinate negates the unit vectors spanning that
coordinate line. -/
theorem sphereReflection_eq_neg {b : Fin (n + 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)) :
    sphereReflection b v = -v := by
  obtain ⟨t, ht⟩ := exists_ofLp_eq_smul_single hv
  refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
  rw [ofLp_sphereReflection, coe_neg_sphere, WithLp.ofLp_neg, ht]
  funext i
  rcases eq_or_ne i b with rfl | hib
  · simp [Units.smul_def]
  · simp [hib]

end TauCeti.RealProjectiveSpace
