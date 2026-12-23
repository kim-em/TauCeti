/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# A smooth quartic surface containing two disjoint lines

In complex projective space $`\mathbb{CP}^3`, with homogeneous coordinates $`z_0, z_1, z_2, z_3`,
consider the two disjoint lines $`L_0 = \{z_2 = z_3 = 0\}` and $`L_1 = \{z_0 = z_1 = 0\}`. The
quartic

$`F_0 = z_0^3 z_2 + z_2^3 z_1 + z_1^3 z_3 + z_3^3 z_0`

({forward}`TauCeti.ellipticQuarticSeedPolynomial`) vanishes on both lines, since each of its
monomials involves a coordinate from each pair $`\{z_0, z_1\}` and $`\{z_2, z_3\}`. This file proves
that the quartic surface $`F_0 = 0` is smooth: no nonzero vector of $`\mathbb{C}^4` is a common zero
of the four partial derivatives of $`F_0`, even off the zero locus. Consequently the derivative of
the evaluation map $`\mathbb{C}^4 \to \mathbb{C}` of $`F_0`
({forward}`TauCeti.ellipticQuarticSeedMap`) is surjective at every nonzero vector, and the cone
Jacobian of $`F_0` has full rank there, which is the hypothesis of the complex manifold structure on
smooth projective zero loci.

A smooth quartic surface containing two disjoint lines $`L_0` and $`L_1` carries an elliptic
fibration: the planes through $`L_0` cut out, besides $`L_0`, a pencil of plane cubics, and $`L_1`
meets each of these planes in one point, giving a section. In this way smooth quartic surfaces, the
K3 surfaces of degree four, are compared with the elliptic surface $`E(2)`. Full rank of the cone
Jacobian at every nonzero common zero is an open condition on the coefficients
({name (scope := "TauCeti.Topology.Algebra.Projectivization.ZeroLocus")}`TauCeti.isOpen_setOfPred_forall_mulVec_surjective_jacobiMatrixAt`),
and $`F_0` satisfies it, so the quartics containing $`L_0` and $`L_1` with coefficients near those
of $`F_0` are smooth as well.

The four partial derivatives are cyclic in the order $`z_0 \to z_2 \to z_1 \to z_3 \to z_0`:

* $`\partial F_0/\partial z_0 = 3 z_0^2 z_2 + z_3^3`,
  $`\partial F_0/\partial z_1 = z_2^3 + 3 z_1^2 z_3`,
* $`\partial F_0/\partial z_2 = z_0^3 + 3 z_2^2 z_1`,
  $`\partial F_0/\partial z_3 = z_1^3 + 3 z_3^2 z_0`.

At a common zero, if some coordinate vanishes then so does the next one in the reversed cycle
$`z_0 \to z_3 \to z_1 \to z_2 \to z_0`, so all coordinates vanish. If none vanishes, multiplying the
four relations $`z_3^3 = -3 z_0^2 z_2`, $`z_2^3 = -3 z_1^2 z_3`, $`z_0^3 = -3 z_2^2 z_1` and
$`z_1^3 = -3 z_3^2 z_0` gives $`(z_0 z_1 z_2 z_3)^3 = 81 (z_0 z_1 z_2 z_3)^3`, which is impossible.

## Main definitions

* {forward}`TauCeti.ellipticQuarticSeedPolynomial`: the quartic
  $`z_0^3 z_2 + z_2^3 z_1 + z_1^3 z_3 + z_3^3 z_0`.
* {forward}`TauCeti.ellipticQuarticSeedMap`: its evaluation map $`\mathbb{C}^4 \to \mathbb{C}`.

## Main results

* {forward}`TauCeti.ellipticQuarticSeedMap_smul`: evaluation scales by the fourth power of a scalar.
* {forward}`TauCeti.ellipticQuarticSeedMap_eq_zero_of_apply_two_eq_zero_of_apply_three_eq_zero` and
  {forward}`TauCeti.ellipticQuarticSeedMap_eq_zero_of_apply_zero_eq_zero_of_apply_one_eq_zero`: the
  quartic vanishes on the cones over $`L_0` and $`L_1`.
* {forward}`TauCeti.mk_mem_complexProjectiveZeroLocus_ellipticQuarticSeedPolynomial_iff`: a
  projective point lies on the quartic surface exactly when the evaluation map vanishes at a
  representative.
* {forward}`TauCeti.exists_eval_pderiv_ellipticQuarticSeedPolynomial_ne_zero`: the partial
  derivatives have no common nonzero zero.
* {forward}`TauCeti.mulVec_surjective_jacobiMatrixAt_ellipticQuarticSeedPolynomial`: the cone
  Jacobian is surjective at every nonzero vector.
* {forward}`TauCeti.ellipticQuarticSeedMap_fderiv_surjective`: the derivative of the evaluation map
  is surjective at every nonzero vector.

## References

* R. E. Gompf and A. I. Stipsicz, _4-Manifolds and Kirby Calculus_, Graduate Studies in
  Mathematics 20, American Mathematical Society, 1999, §3.1, for elliptic surfaces and $`E(2)`.
* M. J. D. Hamilton, _On symplectic 4-manifolds and contact 5-manifolds_, PhD thesis, LMU
  München, 2008, §II.3.4–§II.3.5, for the identification of $`E(2)` with the K3 surface.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace TauCeti

/-- The quartic $`z_0^3 z_2 + z_2^3 z_1 + z_1^3 z_3 + z_3^3 z_0` in four complex variables. It
vanishes on the disjoint coordinate lines $`\{z_2 = z_3 = 0\}` and $`\{z_0 = z_1 = 0\}` of
$`\mathbb{CP}^3`, and its zero locus is a smooth quartic surface. -/
noncomputable def ellipticQuarticSeedPolynomial : MvPolynomial (Fin 4) ℂ :=
  X 0 ^ 3 * X 2 + X 2 ^ 3 * X 1 + X 1 ^ 3 * X 3 + X 3 ^ 3 * X 0

/-- The quartic {name}`ellipticQuarticSeedPolynomial` as an explicit polynomial. -/
theorem ellipticQuarticSeedPolynomial_def :
    ellipticQuarticSeedPolynomial = X 0 ^ 3 * X 2 + X 2 ^ 3 * X 1 + X 1 ^ 3 * X 3 + X 3 ^ 3 * X 0 :=
  (rfl)

/-- The quartic {name}`ellipticQuarticSeedPolynomial` is homogeneous of degree $`4`. -/
theorem isHomogeneous_ellipticQuarticSeedPolynomial :
    ellipticQuarticSeedPolynomial.IsHomogeneous 4 :=
  (((((isHomogeneous_X ℂ 0).pow 3).mul (isHomogeneous_X ℂ 2)).add
    (((isHomogeneous_X ℂ 2).pow 3).mul (isHomogeneous_X ℂ 1))).add
    (((isHomogeneous_X ℂ 1).pow 3).mul (isHomogeneous_X ℂ 3))).add
    (((isHomogeneous_X ℂ 3).pow 3).mul (isHomogeneous_X ℂ 0))

/-- The value of {name}`ellipticQuarticSeedPolynomial` at a vector {lean}`v`. -/
@[simp]
theorem eval_ellipticQuarticSeedPolynomial (v : Fin 4 → ℂ) :
    eval v ellipticQuarticSeedPolynomial =
      v 0 ^ 3 * v 2 + v 2 ^ 3 * v 1 + v 1 ^ 3 * v 3 + v 3 ^ 3 * v 0 := by
  simp [ellipticQuarticSeedPolynomial]

/-- The partial derivative $`\partial/\partial z_0 = 3 z_0^2 z_2 + z_3^3` of
{name}`ellipticQuarticSeedPolynomial` at {lean}`v`. -/
@[simp]
theorem eval_pderiv_zero_ellipticQuarticSeedPolynomial (v : Fin 4 → ℂ) :
    eval v (pderiv 0 ellipticQuarticSeedPolynomial) = 3 * v 0 ^ 2 * v 2 + v 3 ^ 3 := by
  simp [ellipticQuarticSeedPolynomial, pderiv_X]
  ring

/-- The partial derivative $`\partial/\partial z_1 = z_2^3 + 3 z_1^2 z_3` of
{name}`ellipticQuarticSeedPolynomial` at {lean}`v`. -/
@[simp]
theorem eval_pderiv_one_ellipticQuarticSeedPolynomial (v : Fin 4 → ℂ) :
    eval v (pderiv 1 ellipticQuarticSeedPolynomial) = v 2 ^ 3 + 3 * v 1 ^ 2 * v 3 := by
  simp [ellipticQuarticSeedPolynomial, pderiv_X]
  ring

/-- The partial derivative $`\partial/\partial z_2 = z_0^3 + 3 z_2^2 z_1` of
{name}`ellipticQuarticSeedPolynomial` at {lean}`v`. -/
@[simp]
theorem eval_pderiv_two_ellipticQuarticSeedPolynomial (v : Fin 4 → ℂ) :
    eval v (pderiv 2 ellipticQuarticSeedPolynomial) = v 0 ^ 3 + 3 * v 2 ^ 2 * v 1 := by
  simp [ellipticQuarticSeedPolynomial, pderiv_X]
  ring

/-- The partial derivative $`\partial/\partial z_3 = z_1^3 + 3 z_3^2 z_0` of
{name}`ellipticQuarticSeedPolynomial` at {lean}`v`. -/
@[simp]
theorem eval_pderiv_three_ellipticQuarticSeedPolynomial (v : Fin 4 → ℂ) :
    eval v (pderiv 3 ellipticQuarticSeedPolynomial) = v 1 ^ 3 + 3 * v 3 ^ 2 * v 0 := by
  simp [ellipticQuarticSeedPolynomial, pderiv_X]
  ring

/-- *The partial derivatives of the seed quartic have no common nonzero zero.* At every nonzero
vector of $`\mathbb{C}^4`, whether or not it lies on the quartic, some partial derivative of
{name}`ellipticQuarticSeedPolynomial` is nonzero. -/
theorem exists_eval_pderiv_ellipticQuarticSeedPolynomial_ne_zero {v : Fin 4 → ℂ} (hv : v ≠ 0) :
    ∃ i, eval v (pderiv i ellipticQuarticSeedPolynomial) ≠ 0 := by
  by_contra! hd
  have h₀ := hd 0
  have h₁ := hd 1
  have h₂ := hd 2
  have h₃ := hd 3
  simp only [eval_pderiv_zero_ellipticQuarticSeedPolynomial,
    eval_pderiv_one_ellipticQuarticSeedPolynomial, eval_pderiv_two_ellipticQuarticSeedPolynomial,
    eval_pderiv_three_ellipticQuarticSeedPolynomial] at h₀ h₁ h₂ h₃
  -- A vanishing coordinate forces the next one in the cycle `z₀ → z₃ → z₁ → z₂ → z₀` to vanish.
  have h03 : v 0 = 0 → v 3 = 0 := fun h ↦ by simpa [h] using h₀
  have h31 : v 3 = 0 → v 1 = 0 := fun h ↦ by simpa [h] using h₃
  have h12 : v 1 = 0 → v 2 = 0 := fun h ↦ by simpa [h] using h₁
  have h20 : v 2 = 0 → v 0 = 0 := fun h ↦ by simpa [h] using h₂
  -- Multiplying the four relations gives `(z₀ z₁ z₂ z₃)³ = 81 (z₀ z₁ z₂ z₃)³`.
  have h80 : 80 * (v 0 * v 1 * v 2 * v 3) ^ 3 = 0 := by
    linear_combination -(v 1 ^ 3 * v 2 ^ 3 * v 3 ^ 3) * h₂ + 3 * v 1 * v 2 ^ 5 * v 3 ^ 3 * h₃ -
      9 * v 0 * v 1 * v 2 ^ 2 * v 3 ^ 5 * h₁ + 27 * v 0 * v 1 ^ 3 * v 2 ^ 2 * v 3 ^ 3 * h₀
  have h0 : v 0 = 0 := by
    rcases mul_eq_zero.mp h80 with h | h
    · norm_num at h
    simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_eq_zero] at h
    rcases h with ((h | h) | h) | h
    exacts [h, h20 (h12 h), h20 h, h20 (h12 (h31 h))]
  refine hv (funext fun i ↦ ?_)
  fin_cases i
  exacts [h0, h31 (h03 h0), h12 (h31 (h03 h0)), h03 h0]

/-- *The seed quartic surface is smooth.* At every nonzero vector of $`\mathbb{C}^4` the cone
Jacobian of {name}`ellipticQuarticSeedPolynomial` is surjective. In particular it is surjective at
every point of its projective zero locus. -/
theorem mulVec_surjective_jacobiMatrixAt_ellipticQuarticSeedPolynomial {v : Fin 4 → ℂ}
    (hv : v ≠ 0) :
    (jacobiMatrixAt (fun _ : Unit ↦ ellipticQuarticSeedPolynomial) v).mulVec.Surjective :=
  mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero.2
    (exists_eval_pderiv_ellipticQuarticSeedPolynomial_ne_zero hv)

/-- The evaluation map $`\mathbb{C}^4 \to \mathbb{C}` of the quartic
{name}`ellipticQuarticSeedPolynomial`, $`v \mapsto v_0^3 v_2 + v_2^3 v_1 + v_1^3 v_3 + v_3^3 v_0`.
-/
noncomputable def ellipticQuarticSeedMap (v : Fin 4 → ℂ) : ℂ :=
  eval v ellipticQuarticSeedPolynomial

/-- The evaluation map {name}`ellipticQuarticSeedMap` is evaluation of
{name}`ellipticQuarticSeedPolynomial`.
-/
theorem ellipticQuarticSeedMap_eq_eval :
    ellipticQuarticSeedMap = fun v ↦ eval v ellipticQuarticSeedPolynomial :=
  (rfl)

/-- The value of {name}`ellipticQuarticSeedMap` at a vector {lean}`v`. -/
@[simp]
theorem ellipticQuarticSeedMap_apply (v : Fin 4 → ℂ) :
    ellipticQuarticSeedMap v = v 0 ^ 3 * v 2 + v 2 ^ 3 * v 1 + v 1 ^ 3 * v 3 + v 3 ^ 3 * v 0 :=
  eval_ellipticQuarticSeedPolynomial v

/-- Scaling a vector by {lean}`t` multiplies the value of {name}`ellipticQuarticSeedMap` by $`t^4`.
-/
theorem ellipticQuarticSeedMap_smul (t : ℂ) (v : Fin 4 → ℂ) :
    ellipticQuarticSeedMap (t • v) = t ^ 4 * ellipticQuarticSeedMap v :=
  isHomogeneous_ellipticQuarticSeedPolynomial.eval_smul t v

/-- The quartic vanishes on the plane $`\{z_2 = z_3 = 0\}` of $`\mathbb{C}^4`, the cone over the
line $`L_0`. -/
theorem ellipticQuarticSeedMap_eq_zero_of_apply_two_eq_zero_of_apply_three_eq_zero
    {v : Fin 4 → ℂ} (h₂ : v 2 = 0) (h₃ : v 3 = 0) : ellipticQuarticSeedMap v = 0 := by
  simp [h₂, h₃]

/-- The quartic vanishes on the plane $`\{z_0 = z_1 = 0\}` of $`\mathbb{C}^4`, the cone over the
line $`L_1`. -/
theorem ellipticQuarticSeedMap_eq_zero_of_apply_zero_eq_zero_of_apply_one_eq_zero
    {v : Fin 4 → ℂ} (h₀ : v 0 = 0) (h₁ : v 1 = 0) : ellipticQuarticSeedMap v = 0 := by
  simp [h₀, h₁]

/-- The class of a nonzero vector {lean}`v` lies on the projective quartic surface of
{name}`ellipticQuarticSeedPolynomial` exactly when {name}`ellipticQuarticSeedMap` vanishes at
{lean}`v`. With {name}`ellipticQuarticSeedMap_eq_zero_of_apply_two_eq_zero_of_apply_three_eq_zero`
and {name}`ellipticQuarticSeedMap_eq_zero_of_apply_zero_eq_zero_of_apply_one_eq_zero`, this puts the
lines $`L_0` and $`L_1` on the surface. -/
theorem mk_mem_complexProjectiveZeroLocus_ellipticQuarticSeedPolynomial_iff {v : Fin 4 → ℂ}
    (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈
        complexProjectiveZeroLocus (fun _ : Unit ↦ ellipticQuarticSeedPolynomial) ↔
      ellipticQuarticSeedMap v = 0 := by
  rw [complexProjectiveZeroLocus_mk_iff (fun _ ↦ isHomogeneous_ellipticQuarticSeedPolynomial),
    ellipticQuarticSeedMap_eq_eval, Unique.forall_iff]

/-- *The seed quartic is regular away from the origin.* The derivative of the evaluation map
{name}`ellipticQuarticSeedMap`, $`\mathbb{C}^4 \to \mathbb{C}`, is surjective at every nonzero
vector, whether or not the vector lies on the quartic. -/
theorem ellipticQuarticSeedMap_fderiv_surjective (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Function.Surjective (fderiv ℂ ellipticQuarticSeedMap v) := by
  rw [ellipticQuarticSeedMap_eq_eval, surjective_fderiv_eval_iff]
  exact exists_eval_pderiv_ellipticQuarticSeedPolynomial_ne_zero hv

end TauCeti
