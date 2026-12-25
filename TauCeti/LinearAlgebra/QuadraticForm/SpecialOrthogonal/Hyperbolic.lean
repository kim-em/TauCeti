/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The special orthogonal group of the hyperbolic plane

The hyperbolic plane $`\operatorname{hyperbolicPlane}(R)`, the form $`x_0^2 - x_1^2` on
{forward_lean}`Fin 2 → R`, factors as $`(x_0 + x_1) (x_0 - x_1)`, so {lean}`![1, 1]` and
{lean}`![1, -1]` span two distinguished isotropic rank-one submodules (over a field, these are its
only two isotropic lines). For a unit $`t`, the linear automorphism scaling {lean}`![1, 1]` by $`t`
and {lean}`![1, -1]` by $`t^{-1}` is a proper isometry: it is the diagonal torus
$`\operatorname{diag}(t, t^{-1})` of the $`xy`-model written in the diagonal coordinates, and we
construct it as the torus {name}`TauCeti.QuadraticMap.hyperbolicPairTorus` of the hyperbolic pair
{lean}`![1, 1]`, $`\frac{1}{4} \cdot (1, -1)`.

These are all the proper isometries, so the torus is an isomorphism
$`R^\times \simeq_{*} \operatorname{SO}(H)` over any commutative ring in which two is invertible: an
isometry sends {lean}`![1, 1]` and {lean}`![1, -1]` to isotropic vectors with polar pairing $`4`,
and determinant $`1` then forces it to preserve both of these distinguished submodules.

## Main definitions

* {forward}`TauCeti.hyperbolicTorus`: the homomorphism from $`R^\times` to $`\operatorname{SO}(H)`,
  $`t \mapsto \operatorname{diag}(t, t^{-1})` in the isotropic basis {lean}`![1, 1]`,
  {lean}`![1, -1]`.
* {forward}`TauCeti.hyperbolicTorusEquiv`: the isomorphism
  $`R^\times \simeq_{*} \operatorname{SO}(H)` it induces.

## Main results

* {forward}`TauCeti.hyperbolicTorus_apply_one_one`,
  {forward}`TauCeti.hyperbolicTorus_apply_one_neg_one`: the torus acts on the isotropic vectors by
  $`t` and $`t^{-1}`.
* {forward}`TauCeti.hyperbolicTorus_injective`, {forward}`TauCeti.hyperbolicTorus_surjective`: the
  torus is injective, and every proper isometry of the hyperbolic plane lies on it.
-/

public section

namespace TauCeti

open _root_.TauCeti.QuadraticMap
open _root_.QuadraticMap (polar)

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- {lean}`![1, 1]` is isotropic for the hyperbolic plane. -/
private theorem hyperbolicPlane_one_one : hyperbolicPlane R ![1, 1] = 0 := by
  simp [hyperbolicPlane_apply]

/-- $`\frac{1}{4} \cdot (1, -1)` is isotropic for the hyperbolic plane. -/
private theorem hyperbolicPlane_smul_one_neg_one :
    hyperbolicPlane R ((⅟2 * ⅟2 : R) • ![1, -1]) = 0 := by
  simp [hyperbolicPlane_apply]

/-- {lean}`![1, 1]` and $`\frac{1}{4} \cdot (1, -1)` form a hyperbolic pair in the hyperbolic plane.
-/
private theorem polar_hyperbolicPlane_one_one_smul_one_neg_one :
    polar (hyperbolicPlane R) ![1, 1] ((⅟2 * ⅟2 : R) • ![1, -1]) = 1 := by
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  simp [polar_hyperbolicPlane]
  linear_combination (1 + 2 * ⅟2 : R) * h2

/-- The diagonal torus of the hyperbolic plane: the proper isometry
$`\operatorname{diag}(t, t^{-1})` in the isotropic basis {lean}`![1, 1]`, {lean}`![1, -1]`, which
scales {lean}`![1, 1]` by $`t` and {lean}`![1, -1]` by $`t^{-1}`
({forward}`hyperbolicTorus_apply_one_one`, {forward}`hyperbolicTorus_apply_one_neg_one`). It is the
torus {name}`hyperbolicPairTorus` of the hyperbolic pair {lean}`![1, 1]`,
$`\frac{1}{4} \cdot (1, -1)`. -/
noncomputable def hyperbolicTorus : Rˣ →* specialOrthogonalGroup (hyperbolicPlane R) :=
  hyperbolicPairSpecialTorus (hyperbolicPlane R) (hyperbolicPlane_one_one R)
    (hyperbolicPlane_smul_one_neg_one R) (polar_hyperbolicPlane_one_one_smul_one_neg_one R)

variable {R}

/-- The diagonal torus of the hyperbolic plane is the torus of the hyperbolic pair {lean}`![1, 1]`,
$`\frac{1}{4} \cdot (1, -1)`. -/
private theorem coe_hyperbolicTorus (t : Rˣ) :
    (hyperbolicTorus R t : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) =
      hyperbolicPairTorus (hyperbolicPlane R) (hyperbolicPlane_one_one R)
        (hyperbolicPlane_smul_one_neg_one R)
        (polar_hyperbolicPlane_one_one_smul_one_neg_one R) t :=
  coe_hyperbolicPairSpecialTorus _ _ _ t

/-- The diagonal torus in the coordinates of the hyperbolic plane. -/
theorem hyperbolicTorus_apply (t : Rˣ) (x : Fin 2 → R) :
    (hyperbolicTorus R t : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) x =
      ![⅟2 * ((t + ↑t⁻¹) * x 0 + (t - ↑t⁻¹) * x 1),
        ⅟2 * ((t - ↑t⁻¹) * x 0 + (t + ↑t⁻¹) * x 1)] := by
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  rw [coe_hyperbolicTorus, hyperbolicPairTorus_apply]
  ext i
  fin_cases i <;> simp [polar_hyperbolicPlane, Matrix.vecHead, Matrix.vecTail]
  · linear_combination (⅟2 * (t * (x 0 + x 1) + ↑t⁻¹ * (x 0 - x 1)) - x 0 * (2 * ⅟2 + 1) : R) * h2
  · linear_combination (⅟2 * (t * (x 0 + x 1) - ↑t⁻¹ * (x 0 - x 1)) - x 1 * (2 * ⅟2 + 1) : R) * h2

/-- The diagonal torus scales the isotropic vector {lean}`![1, 1]` by {lean}`t`. -/
@[simp]
theorem hyperbolicTorus_apply_one_one (t : Rˣ) :
    (hyperbolicTorus R t : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) ![1, 1] = (t : R) • ![1, 1] := by
  rw [coe_hyperbolicTorus, hyperbolicPairTorus_apply_left]

/-- The diagonal torus scales the isotropic vector {lean}`![1, -1]` by $`t^{-1}`. -/
@[simp]
theorem hyperbolicTorus_apply_one_neg_one (t : Rˣ) :
    (hyperbolicTorus R t : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) ![1, -1] = (↑t⁻¹ : R) • ![1, -1] := by
  have h4 : (2 * 2 : R) * (⅟2 * ⅟2) = 1 := by rw [mul_mul_mul_comm, mul_invOf_self, one_mul]
  have h := congrArg ((2 * 2 : R) • ·) (hyperbolicPairTorus_apply_right
    (hyperbolicPlane_one_one R) (hyperbolicPlane_smul_one_neg_one R)
    (polar_hyperbolicPlane_one_one_smul_one_neg_one R) t)
  simp only [map_smul, smul_smul, smul_comm (↑t⁻¹ : R), h4, one_smul] at h
  rw [← mul_assoc, h4, one_mul] at h
  rw [coe_hyperbolicTorus, h]

/-- The diagonal torus of the hyperbolic plane is injective. -/
theorem hyperbolicTorus_injective : Function.Injective (hyperbolicTorus R) := by
  intro s t h
  refine hyperbolicPairTorus_injective (hyperbolicPlane_one_one R)
    (hyperbolicPlane_smul_one_neg_one R) (polar_hyperbolicPlane_one_one_smul_one_neg_one R) ?_
  rw [Subtype.ext_iff, ← coe_hyperbolicTorus, ← coe_hyperbolicTorus, h]

/-- Every vector of the hyperbolic plane in the isotropic basis {lean}`![1, 1]`, {lean}`![1, -1]`.
-/
private theorem eq_smul_add_smul_isotropic (x : Fin 2 → R) :
    x = (⅟2 * (x 0 + x 1)) • ![1, 1] + (⅟2 * (x 0 - x 1)) • ![1, -1] := by
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  ext i
  fin_cases i <;> simp
  · linear_combination -(x 0) * h2
  · linear_combination -(x 1) * h2

/-- A linear endomorphism of the hyperbolic plane is determined by its values on the isotropic
vectors {lean}`![1, 1]` and {lean}`![1, -1]`. -/
private theorem linearMap_ext_isotropic {f g : (Fin 2 → R) →ₗ[R] (Fin 2 → R)}
    (h₁ : f ![1, 1] = g ![1, 1]) (h₂ : f ![1, -1] = g ![1, -1]) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [eq_smul_add_smul_isotropic x]
  simp only [map_add, map_smul, h₁, h₂]

/-- The determinant of a linear endomorphism of the hyperbolic plane, from its values on the
isotropic vectors {lean}`![1, 1]` and {lean}`![1, -1]`. -/
private theorem det_eq_of_isotropic (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) :
    LinearMap.det f = ⅟2 * (f ![1, -1] 0 * f ![1, 1] 1 - f ![1, 1] 0 * f ![1, -1] 1) := by
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  rw [eq_smul_add_smul_isotropic (Pi.single 0 1), eq_smul_add_smul_isotropic (Pi.single 1 1)]
  simp only [map_add, map_smul]
  simp
  linear_combination ⅟2 * (f ![1, -1] 0 * f ![1, 1] 1 - f ![1, 1] 0 * f ![1, -1] 1) * h2

/-- Every proper isometry of the hyperbolic plane lies on the diagonal torus. An isometry sends the
isotropic vectors {lean}`![1, 1]` and {lean}`![1, -1]` to isotropic vectors with polar pairing $`4`;
together with determinant $`1` this forces it to scale {lean}`![1, 1]` by a unit $`t` and
{lean}`![1, -1]` by $`t^{-1}`. -/
theorem hyperbolicTorus_surjective : Function.Surjective (hyperbolicTorus R) := by
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  rintro ⟨g, hg⟩
  obtain ⟨hO, hdet⟩ := mem_specialOrthogonalGroup_iff.mp hg
  obtain ⟨p, hp_def⟩ : ∃ p, g ![1, 1] = p := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q, g ![1, -1] = q := ⟨_, rfl⟩
  -- The images of the isotropic vectors are isotropic, and pair to `polar H ![1, 1] ![1, -1] = 4`.
  have hp : (p 0 - p 1) * (p 0 + p 1) = 0 := by
    have h := map_app_of_mem_orthogonalGroup hO ![1, 1]
    simp only [hyperbolicPlane_apply] at h
    simp [hp_def] at h
    linear_combination h
  have hq : (q 0 - q 1) * (q 0 + q 1) = 0 := by
    have h := map_app_of_mem_orthogonalGroup hO ![1, -1]
    simp only [hyperbolicPlane_apply] at h
    simp [hq_def] at h
    linear_combination h
  have hpq : p 0 * q 0 - p 1 * q 1 = 2 := by
    have h := polar_apply_of_mem_orthogonalGroup hO ![1, 1] ![1, -1]
    simp only [hp_def, hq_def, polar_hyperbolicPlane, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    linear_combination ⅟2 * h - (p 0 * q 0 - p 1 * q 1 - 2) * h2
  have hdet' : ⅟2 * (q 0 * p 1 - p 0 * q 1) = 1 := by
    rw [← hp_def, ← hq_def, ← LinearEquiv.coe_toLinearMap,
      ← det_eq_of_isotropic, ← LinearEquiv.coe_det, hdet, Units.val_one]
  -- The pairing and the determinant give `(p 0 + p 1) (q 0 - q 1) = 4`, so both factors are
  -- units, and isotropy puts `g ![1, 1]` on the line of `![1, 1]` and `g ![1, -1]` on that of
  -- `![1, -1]`.
  have h4 : (p 0 + p 1) * (q 0 - q 1) = 4 := by
    linear_combination hpq + 2 * hdet' - (q 0 * p 1 - p 0 * q 1) * h2
  have hp1 : p 1 = p 0 := by
    linear_combination -⅟2 ^ 2 * (q 0 - q 1) * hp + ⅟2 ^ 2 * (p 0 - p 1) * h4 +
      (p 0 - p 1) * (⅟2 * 2 + 1) * h2
  have hq1 : q 1 = -q 0 := by
    linear_combination ⅟2 ^ 2 * (p 0 + p 1) * hq - ⅟2 ^ 2 * (q 0 + q 1) * h4 -
      (q 0 + q 1) * (⅟2 * 2 + 1) * h2
  rw [hp1, hq1] at h4
  have ht : p 0 * q 0 = 1 := by
    linear_combination ⅟2 ^ 2 * h4 + (1 - p 0 * q 0) * (⅟2 * 2 + 1) * h2
  refine ⟨⟨p 0, q 0, ht, by rw [mul_comm, ht]⟩,
    Subtype.ext <| LinearEquiv.toLinearMap_injective <| linearMap_ext_isotropic ?_ ?_⟩
  · simp only [LinearEquiv.coe_toLinearMap, hyperbolicTorus_apply_one_one, hp_def]
    ext i
    fin_cases i <;> simp [hp1]
  · simp only [LinearEquiv.coe_toLinearMap, hyperbolicTorus_apply_one_neg_one, hq_def]
    ext i
    fin_cases i <;> simp [hq1]

variable (R) in
/-- The diagonal torus identifies the units with the special orthogonal group of the hyperbolic
plane. -/
noncomputable def hyperbolicTorusEquiv : Rˣ ≃* specialOrthogonalGroup (hyperbolicPlane R) :=
  MulEquiv.ofBijective (hyperbolicTorus R) ⟨hyperbolicTorus_injective, hyperbolicTorus_surjective⟩

/-- The isomorphism {lean}`hyperbolicTorusEquiv R` is the diagonal torus. -/
@[simp]
theorem hyperbolicTorusEquiv_apply (t : Rˣ) : hyperbolicTorusEquiv R t = hyperbolicTorus R t :=
  (rfl)

/-- The parameter of a proper isometry of the hyperbolic plane is the first coordinate of the image
of the isotropic vector {lean}`![1, 1]`. -/
theorem coe_hyperbolicTorusEquiv_symm_apply (g : specialOrthogonalGroup (hyperbolicPlane R)) :
    (((hyperbolicTorusEquiv R).symm g : Rˣ) : R) =
      (g : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) ![1, 1] 0 := by
  obtain ⟨t, rfl⟩ := (hyperbolicTorusEquiv R).surjective g
  rw [MulEquiv.symm_apply_apply, hyperbolicTorusEquiv_apply, hyperbolicTorus_apply_one_one]
  simp

end TauCeti
