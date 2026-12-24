/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Compatible
public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# The doubled inner product space as a cotangent space

Let $`V` be a finite-dimensional real inner product space. Identifying the second factor of
$`V \times V` with the continuous dual by the Riesz map $`y \mapsto \langle y, \cdot \rangle` gives
the continuous linear equivalence

$`(x, y) \mapsto (x, \langle y, \cdot \rangle)` ({forward}`TauCeti.cotangentInnerEquiv`)

of $`V \times V` with the continuous-dual cotangent space $`V \times V^*`, in which $`x` is the
position $`q` and $`\langle y, \cdot \rangle` the momentum $`p`. It carries the standard symplectic
form $`\langle x_1, y_2 \rangle - \langle y_1, x_2 \rangle` of $`V \times V` to the canonical form
$`\omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}}` of the cotangent space
({forward}`TauCeti.isSymplectomorphism_cotangentInnerEquiv`), where
$`\lambda_{\mathrm{can}} = p\, dq` is the Liouville form {name}`TauCeti.cotangentLiouvilleForm`. For
$`V = \mathbb{R}^n` with coordinates $`q = x`, $`p = y`, this is
$`\omega_0 = \sum_j dx_j \wedge dy_j = \omega_{\mathrm{can}}`; composed with
$`(x, y) \mapsto x + i y`, it identifies $`\mathbb{C}^n` with the cotangent space of $`\mathbb{R}^n`
in the sign convention of the cotangent theory.

The two natural primitives of the standard form differ by an exact form. The radial primitive
$`\alpha_z(v) = \omega_0(z, v) / 2 = (\langle x, v_y \rangle - \langle y, v_x \rangle) / 2` of
$`V \times V` ({name}`TauCeti.SymplecticForm.radialPrimitive`), which on
$`\mathbb{R}^n \times \mathbb{R}^n` is $`(1/2) \sum_j (x_j\, dy_j - y_j\, dx_j)`, is

$`\alpha = -\lambda_{\mathrm{can}} + (1/2)\, d\langle x, y \rangle`

after reading $`\lambda_{\mathrm{can}} = \sum_j y_j\, dx_j` on $`V \times V` through the
identification, which is its own differential
({forward}`TauCeti.radialPrimitive_stdSymplecticForm_apply`, stated on each tangent vector). So
$`\alpha` and $`-\lambda_{\mathrm{can}}` have the same periods along closed curves, and a
submanifold is exact for one primitive exactly when it is exact for the other.

## Main declarations

* {forward}`TauCeti.cotangentInnerEquiv`: the identification
  $`(x, y) \mapsto (x, \langle y, \cdot \rangle)` of $`V \times V` with $`V \times V^*`.
* {forward}`TauCeti.isSymplectomorphism_cotangentInnerEquiv`: it is a symplectomorphism from the
  standard form to the canonical cotangent form.
* {forward}`TauCeti.radialPrimitive_stdSymplecticForm_apply`:
  $`\alpha = -\lambda_{\mathrm{can}} + (1/2)\, d\langle x, y \rangle`.
* {forward}`LinearIsometryEquiv.cotangent_cotangentInnerEquiv`: through the identification, the
  linear cotangent lift of a linear isometry equivalence $`R` is $`(x, y) \mapsto (R x, R y)`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017, Sections
  3.1 and 3.2 (the canonical form of a cotangent bundle and the standard form of
  $`\mathbb{R}^{2n}`).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The identification $`(x, y) \mapsto (x, \langle y, \cdot \rangle)` of the doubled inner product
space $`V \times V` with the continuous-dual cotangent space $`V \times V^*`, through the Riesz map
in the second factor. -/
noncomputable def cotangentInnerEquiv : (V × V) ≃L[ℝ] (V × StrongDual ℝ V) :=
  (cotangentModelEquiv.trans strongDualCotangentEquiv.symm).toContinuousLinearEquiv

/-- The identification {name}`TauCeti.cotangentInnerEquiv` keeps the position. -/
@[simp]
theorem cotangentInnerEquiv_apply_fst (z : V × V) : (cotangentInnerEquiv z).1 = z.1 := by
  simp [cotangentInnerEquiv]

/-- The identification {name}`TauCeti.cotangentInnerEquiv` sends $`y` to the momentum
$`\langle y, \cdot \rangle`. -/
@[simp]
theorem cotangentInnerEquiv_apply_snd_apply (z : V × V) (w : V) :
    (cotangentInnerEquiv z).2 w = ⟪z.2, w⟫_ℝ := by
  simp [cotangentInnerEquiv]

/-- *The standard form is the canonical cotangent form.* The identification
$`(x, y) \mapsto (x, \langle y, \cdot \rangle)` is a symplectomorphism from the standard symplectic
form of $`V \times V` to the canonical symplectic form $`-d\lambda_{\mathrm{can}}` of
$`V \times V^*`. -/
theorem isSymplectomorphism_cotangentInnerEquiv :
    SymplecticForm.IsSymplectomorphism (stdSymplecticForm (V := V))
      (strongDualCotangentSymplecticForm (V := V)) cotangentInnerEquiv.toLinearEquiv :=
  isSymplectomorphism_cotangentModelEquiv.trans isSymplectomorphism_strongDualCotangentEquiv.symm

/-- *The radial primitive and the Liouville form.* The radial primitive
$`\alpha = (\langle x, dy \rangle - \langle y, dx \rangle) / 2` of the standard symplectic form of
$`V \times V` is $`-\lambda_{\mathrm{can}} + (1/2)\, d\langle x, y \rangle`, where
$`\lambda_{\mathrm{can}} = \langle y, dx \rangle` is the Liouville form $`p\, dq` read through
$`(x, y) \mapsto (x, \langle y, \cdot \rangle)`: at every point {lean}`z` and on every tangent
vector {lean}`v`,
$`\alpha_z(v) = -\lambda_{\mathrm{can}}(\psi(z))(\psi(v)) + (1/2)\, d\langle x, y \rangle_z(v)` for
$`\psi` being {name}`TauCeti.cotangentInnerEquiv`, which is its own differential. -/
theorem radialPrimitive_stdSymplecticForm_apply (z v : V × V) :
    (stdSymplecticForm (V := V)).radialPrimitive.val z ![v] =
      -cotangentLiouvilleForm (cotangentInnerEquiv z) ![cotangentInnerEquiv v] +
        2⁻¹ * fderiv ℝ (fun z : V × V ↦ ⟪z.1, z.2⟫_ℝ) z v := by
  -- The radial primitive is stated on tangent vectors of the model space, which are the vectors
  -- of `V × V` only up to definitional unfolding; `Eq.trans` bridges the two types.
  have hα : (stdSymplecticForm (V := V)).radialPrimitive.val z ![v] =
      2⁻¹ * (⟪z.1, v.2⟫_ℝ - ⟪z.2, v.1⟫_ℝ) :=
    (SymplecticForm.radialPrimitive_apply _ z v).trans (congrArg _ (stdSymplecticForm_apply z v))
  have hd : fderiv ℝ (fun z : V × V ↦ ⟪z.1, z.2⟫_ℝ) z v = ⟪z.1, v.2⟫_ℝ + ⟪v.1, z.2⟫_ℝ := by
    rw [fderiv_inner_apply ℝ (differentiableAt_fst (𝕜 := ℝ)) (differentiableAt_snd (𝕜 := ℝ)),
      fderiv_fst, fderiv_snd]
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hα, hd, cotangentLiouvilleForm_apply]
  simp only [Matrix.cons_val_zero, cotangentInnerEquiv_apply_fst,
    cotangentInnerEquiv_apply_snd_apply, real_inner_comm v.1]
  ring

end TauCeti

namespace LinearIsometryEquiv

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- *The linear cotangent lift of an isometry moves position and momentum together.* Identify a
covector $`p` with the vector $`y` such that $`p = \langle y, \cdot \rangle`
({name}`TauCeti.cotangentInnerEquiv`). Then the linear cotangent lift
$`(q, p) \mapsto (R q, p \circ R^{-1})` of a linear isometry equivalence {lean}`R` is
$`(x, y) \mapsto (R x, R y)`. -/
@[simp]
theorem cotangent_cotangentInnerEquiv (R : V ≃ₗᵢ[ℝ] W) (z : V × V) :
    R.toContinuousLinearEquiv.cotangent (cotangentInnerEquiv z) =
      cotangentInnerEquiv (Prod.map R R z) := by
  refine Prod.ext (by simp) (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [ContinuousLinearEquiv.cotangent_apply_snd_apply, cotangentInnerEquiv_apply_snd_apply,
    cotangentInnerEquiv_apply_snd_apply, Prod.map_snd, ← R.inner_map_map]
  exact congrArg _ (R.toContinuousLinearEquiv.apply_symm_apply w)

end LinearIsometryEquiv
