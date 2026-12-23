/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Meyers.Example
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.WeakDeriv.LinearSurjection
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Meyers' example along a codimension-two subspace

Meyers' planar example ({module}`TauCeti.Analysis.PDE.Regularity.Meyers.Example`), extended to
$`\mathbb{R}^{n+2}` so as to be constant in the last $`n` coordinates. For $`0 < \mu \le 1` let
{forward_lean}`a = TauCeti.PDE.cylindricalMeyersCoefficient μ` be the coefficient field on
$`\mathbb{R}^{n+2}`

$`a(x) = \mu^2 I + (1 - \mu^2) \frac{y y^T}{\|y\|^2}`, where $`y = (x_0, x_1, 0, \ldots, 0)`,

whose eigenvalue in the direction $`y` is $`1` and in every direction orthogonal to it is $`\mu^2`.
It is uniformly elliptic with constants $`\mu^2` and $`1`. The function
$`u(x) = \|(x_0, x_1)\|^{\mu - 1} x_0` ({forward_lean}`TauCeti.PDE.cylindricalMeyersSolution μ`) is
Meyers' planar solution in the first two coordinates. It solves
$`\operatorname{div}(a \nabla u) = 0` weakly on every open set, across the subspace $`x_0 = x_1 = 0`
where it is singular, and its gradient has size comparable to $`\|(x_0, x_1)\|^{\mu - 1}`. Since the
singular set has codimension two, this is $`p`-integrable near the origin exactly for
$`p (1 - \mu) < 2`, in every dimension.

Meyers' example itself is singular at a point, and in $`\mathbb{R}^{n+2}` its gradient is
$`p`-integrable for $`p (1 - \mu) < n + 2`, a range which tends to $`p < n + 2`, not to $`p \le 2`,
as the ellipticity ratio tends to infinity. The extension along the subspace is what shows, in every
dimension, that the higher integrability exponent in Meyers' theorem tends to $`2` as the
ellipticity ratio tends to infinity
({module -checked}`TauCeti.Analysis.PDE.Regularity.Meyers.Exponent`).

## Main declarations

* {forward}`TauCeti.PDE.cylindricalMeyersCoefficient`,
  {forward}`TauCeti.PDE.cylindricalMeyersSolution`: the coefficient field and the solution.
* {forward}`TauCeti.PDE.uniformlyEllipticOn_cylindricalMeyersCoefficient`: for $`0 < \mu \le 1` the
  coefficient is uniformly elliptic with constants $`\mu^2` and $`1`;
  {forward}`TauCeti.PDE.uniformlyEllipticOn_smul_cylindricalMeyersCoefficient`: for
  $`\mu^2 = \lambda / \Lambda`, the field $`\Lambda a` has constants $`\lambda` and $`\Lambda`.
* {forward}`TauCeti.PDE.ae_sq_add_sq_ne_zero`: the singular subspace $`x_0 = x_1 = 0` is a null set.
* {forward}`TauCeti.PDE.hasGradientAt_cylindricalMeyersSolution`,
  {forward}`TauCeti.PDE.gradient_cylindricalMeyersSolution`: the classical gradient off the subspace
  $`x_0 = x_1 = 0`; {forward}`TauCeti.PDE.norm_gradient_cylindricalMeyersSolution_le` and
  {forward}`TauCeti.PDE.mul_rpow_le_norm_gradient_cylindricalMeyersSolution`: it has size comparable
  to $`\|(x_0, x_1)\|^{\mu - 1}`.
* {forward}`TauCeti.PDE.energyFormH1_cylindricalMeyersCoefficient_eq_zero`: an element of
  $`H^1(\Omega)` equal to the solution is a weak solution of $`\operatorname{div}(a \nabla u) = 0`
  on $`\Omega`.
* {forward}`TauCeti.PDE.gradient_ae_eq_gradient_cylindricalMeyersSolution`: the weak gradient of an
  element of $`W^{1,p}(\Omega)` equal to the solution is its classical gradient almost everywhere.
* {forward}`TauCeti.PDE.exists_w1p_value_ae_eq_cylindricalMeyersSolution`: on a bounded open set the
  solution lies in $`W^{1,p}` when $`p (1 - \mu) < 2`.
* {forward}`TauCeti.PDE.toReal_mul_one_sub_lt_two_of_memLp_gradient_cylindricalMeyersSolution`: if
  the weak gradient of the solution is $`p`-integrable near the origin, then $`p (1 - \mu) < 2`.

## The argument

Write $`P x = (x_0, x_1)` and $`R_v(x) = \|P x\|^{\mu - 1} \langle P x, v \rangle` for $`v` in the
plane, so that $`u = R_{e_0}`. Each $`R_v` is a planar function composed with the surjective linear
map $`P`, so it is weakly differentiable with its classical derivative by the weak chain rule along
surjective linear maps ({name}`TauCeti.HasWeakFDerivOn.comp_surjective`). As for Meyers' planar
example, away from the singular subspace the pointwise identity

$`\eta^T a \nabla u = \mu (\eta_0 \partial_1 R_{e_1} - \eta_1 \partial_0 R_{e_1})`

exhibits $`a \nabla u` as $`\mu` times the rotated gradient of the stream function $`R_{e_1}`, so
the weak form $`\int \langle a \nabla u, \nabla \varphi \rangle` vanishes because the mixed
derivatives of the test function $`\varphi` commute. Integrability near the singular subspace is
transferred to and from the plane along $`P`
({name}`MeasureTheory.LocallyIntegrableOn.comp_surjective`,
{name}`MeasureTheory.IntegrableOn.exists_mem_nhds_integrableOn_of_comp_surjective`), where
$`\|y\|^s` is integrable near the origin exactly for $`s > -2`
({name}`TauCeti.integrableOn_norm_rpow_ball_iff`).

## References

* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 189–206, §5 (the planar
  example).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace LineDeriv Filter
open scoped NNReal ENNReal Topology InnerProductSpace Distributions Matrix Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ} {μ : ℝ}

/-! ### The first two coordinates -/

/-- The projection $`x \mapsto (x_0, x_1)` onto the plane of the first two coordinates. -/
private def proj (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }

private theorem proj_apply (x : EuclideanSpace ℝ (Fin (n + 2))) : proj n x = !₂[x 0, x 1] :=
  rfl

/-- The map $`x \mapsto (x_0, x_1, 0, \ldots, 0)`. -/
private def lift (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1)
      map_add' := fun x y => by
        ext i
        simp only [PiLp.add_apply, PiLp.single_apply]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

private theorem lift_apply (x : EuclideanSpace ℝ (Fin (n + 2))) :
    lift n x = EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1) :=
  rfl

private theorem proj_surjective : Function.Surjective (proj n) := fun y =>
  ⟨EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1), by
    ext i
    fin_cases i <;> simp [proj_apply]⟩

private theorem inner_proj (x w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪proj n x, proj n w⟫_ℝ = x 0 * w 0 + x 1 * w 1 := by
  simp [proj_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem inner_proj_single_zero (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪proj n x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = x 0 := by
  simp [proj_apply, EuclideanSpace.inner_single_right]

private theorem inner_proj_single_one (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪proj n x, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = x 1 := by
  simp [proj_apply, EuclideanSpace.inner_single_right]

private theorem proj_apply_zero (x : EuclideanSpace ℝ (Fin (n + 2))) : proj n x 0 = x 0 := by
  simp [proj_apply]

private theorem inner_single_zero_proj (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪EuclideanSpace.single 0 (1 : ℝ), proj n w⟫_ℝ = w 0 := by
  rw [real_inner_comm, inner_proj_single_zero]

private theorem inner_single_one_proj (w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪EuclideanSpace.single 1 (1 : ℝ), proj n w⟫_ℝ = w 1 := by
  rw [real_inner_comm, inner_proj_single_one]

private theorem lift_apply_zero (x : EuclideanSpace ℝ (Fin (n + 2))) : lift n x 0 = x 0 := by
  simp [lift_apply]

private theorem lift_apply_one (x : EuclideanSpace ℝ (Fin (n + 2))) : lift n x 1 = x 1 := by
  simp [lift_apply]

private theorem inner_lift (x w : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪lift n x, w⟫_ℝ = x 0 * w 0 + x 1 * w 1 := by
  simp [lift_apply, inner_add_left, EuclideanSpace.inner_single_left]

private theorem norm_proj_sq (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖proj n x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_proj, sq, sq]

private theorem norm_lift (x : EuclideanSpace ℝ (Fin (n + 2))) : ‖lift n x‖ = ‖proj n x‖ := by
  have h : ‖lift n x‖ ^ 2 = ‖proj n x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_lift, norm_proj_sq]
    simp [lift_apply, sq]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

private theorem norm_proj_le (x : EuclideanSpace ℝ (Fin (n + 2))) : ‖proj n x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_proj_sq, EuclideanSpace.real_norm_sq_eq]
  have : ∑ i ∈ ({0, 1} : Finset (Fin (n + 2))), x i ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => sq_nonneg _
  simpa [Finset.sum_pair (show (0 : Fin (n + 2)) ≠ 1 by simp), sq_abs] using this

private theorem proj_ne_zero {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    proj n x ≠ 0 := fun h => hx (by rw [← norm_proj_sq, h, norm_zero, sq, mul_zero])

/-- Almost every point lies off the subspace $`x_0 = x_1 = 0`. -/
private theorem ae_proj_ne_zero :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))), proj n x ≠ 0 := by
  have h := (ae_comp_linearMap_mem_iff
    ((proj n : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) volume volume proj_surjective
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).compl).2
      (compl_mem_ae_iff.2 (measure_singleton _))
  simpa using h

/-- *The subspace $`x_0 = x_1 = 0` is a null set*: almost every point of $`\mathbb{R}^{n+2}` has
$`x_0^2 + x_1^2 \ne 0`. -/
theorem ae_sq_add_sq_ne_zero :
    ∀ᵐ x : EuclideanSpace ℝ (Fin (n + 2)), x 0 ^ 2 + x 1 ^ 2 ≠ 0 :=
  ae_proj_ne_zero.mono fun x hx h => hx (by rwa [← norm_eq_zero, ← sq_eq_zero_iff, norm_proj_sq])

/-! ### The coefficient field -/

/-- *Meyers' coefficient field along a codimension-two subspace* on $`\mathbb{R}^{n+2}`,
$`a(x) = \mu^2 I + (1 - \mu^2) \frac{y y^T}{\|y\|^2}` with $`y = (x_0, x_1, 0, \ldots, 0)`. Its
eigenvalue in the direction $`y` is $`1` and in the directions orthogonal to $`y` is $`\mu^2`; on
the subspace $`x_0 = x_1 = 0`, where the direction is undefined, it is $`\mu^2 I`. It is the radial
coefficient field {lean}`TauCeti.PDE.radialCoefficient (μ ^ 2) (1 - μ ^ 2)` evaluated at $`y`, and
depends only on $`(x_0, x_1)`. -/
def cylindricalMeyersCoefficient (μ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  radialCoefficient (μ ^ 2) (1 - μ ^ 2)
    (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1))

/-- Unfolding {name}`TauCeti.PDE.cylindricalMeyersCoefficient`. -/
theorem cylindricalMeyersCoefficient_apply (x : EuclideanSpace ℝ (Fin (n + 2))) :
    cylindricalMeyersCoefficient μ x = radialCoefficient (μ ^ 2) (1 - μ ^ 2)
      (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1)) :=
  (rfl)

/-- The bilinear form of the cylindrical Meyers coefficient: with $`y = (x_0, x_1, 0, \ldots, 0)`,
$`\eta^T a(x) \xi = \mu^2 \langle \eta, \xi \rangle + (1 - \mu^2) \langle \eta, y \rangle \langle y, \xi \rangle / \|y\|^2`.
-/
theorem dotProduct_cylindricalMeyersCoefficient_mulVec (x η ξ : EuclideanSpace ℝ (Fin (n + 2))) :
    η ⬝ᵥ (cylindricalMeyersCoefficient μ x *ᵥ ξ) = μ ^ 2 * ⟪η, ξ⟫_ℝ +
      (1 - μ ^ 2) / (x 0 ^ 2 + x 1 ^ 2) * ((η 0 * x 0 + η 1 * x 1) * (x 0 * ξ 0 + x 1 * ξ 1)) := by
  rw [cylindricalMeyersCoefficient_apply, dotProduct_radialCoefficient_mulVec]
  rw [← lift_apply x]
  rw [norm_lift, norm_proj_sq, real_inner_comm (lift n x) η, inner_lift, inner_lift]
  ring

/-- For $`0 < \mu \le 1` the cylindrical Meyers coefficient is uniformly elliptic with constants
$`\mu^2` and $`1`, so its ellipticity ratio is $`1 / \mu^2`. -/
theorem uniformlyEllipticOn_cylindricalMeyersCoefficient (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) :
    UniformlyEllipticOn Ω (cylindricalMeyersCoefficient μ) (μ ^ 2) 1 := by
  have h := uniformlyEllipticOn_radialCoefficient (n := n + 2) (α := μ ^ 2) (β := 1 - μ ^ 2)
    (pow_pos hμ0 2) (sub_nonneg.2 (pow_le_one₀ (n := 2) hμ0.le hμ1)) univ
  rw [add_sub_cancel] at h
  rw [uniformlyEllipticOn_iff] at h ⊢
  exact ⟨h.1, h.2.1, fun x _ => h.2.2 (mem_univ _)⟩

/-- *The cylindrical Meyers coefficient at prescribed ellipticity constants.* Let
$`0 < \lambda \le \Lambda` and let $`\mu > 0` satisfy $`\mu^2 = \lambda / \Lambda`. Then
$`\Lambda a`, for the cylindrical Meyers coefficient $`a`, is uniformly elliptic with constants
$`\lambda` and $`\Lambda`. -/
theorem uniformlyEllipticOn_smul_cylindricalMeyersCoefficient (hμ0 : 0 < μ) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hμ : μ ^ 2 = lam / Lam)
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) :
    UniformlyEllipticOn Ω (Lam • cylindricalMeyersCoefficient μ) lam Lam := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  have hμ1 : μ ≤ 1 := by
    have h1 : μ ^ 2 ≤ 1 := by rw [hμ]; exact (div_le_one hLam0).2 hLam
    nlinarith
  have := (uniformlyEllipticOn_cylindricalMeyersCoefficient hμ0 hμ1 Ω).const_smul hLam0
  rwa [hμ, mul_div_cancel₀ _ hLam0.ne', mul_one] at this

/-- The cylindrical Meyers coefficient is strongly measurable. -/
theorem stronglyMeasurable_cylindricalMeyersCoefficient :
    StronglyMeasurable (cylindricalMeyersCoefficient (n := n) μ) :=
  stronglyMeasurable_radialCoefficient.comp_measurable (lift n).continuous.measurable

/-! ### The solution and its weak derivatives -/

/-- *Meyers' solution along a codimension-two subspace*, $`u(x) = \|(x_0, x_1)\|^{\mu - 1} x_0`:
Meyers' planar solution {name}`TauCeti.PDE.meyersSolution` in the first two coordinates, constant in
the others. It solves $`\operatorname{div}(a \nabla u) = 0` for
{forward_lean}`a = TauCeti.PDE.cylindricalMeyersCoefficient μ`. -/
def cylindricalMeyersSolution (μ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  meyersSolution (n := 0) μ !₂[x 0, x 1]

/-- Unfolding {name}`TauCeti.PDE.cylindricalMeyersSolution`. -/
theorem cylindricalMeyersSolution_apply (x : EuclideanSpace ℝ (Fin (n + 2))) :
    cylindricalMeyersSolution μ x = meyersSolution (n := 0) μ !₂[x 0, x 1] :=
  (rfl)

private theorem cylindricalMeyersSolution_eq_comp :
    cylindricalMeyersSolution (n := n) μ = meyersSolution μ ∘ proj n := by
  funext x
  rw [Function.comp_apply, proj_apply, cylindricalMeyersSolution_apply]

/-- The cylindrical Meyers solution is continuous for $`\mu > 0`. -/
theorem continuous_cylindricalMeyersSolution (hμ : 0 < μ) :
    Continuous (cylindricalMeyersSolution (n := n) μ) := by
  rw [cylindricalMeyersSolution_eq_comp]
  exact (continuous_meyersSolution hμ).comp (proj n).continuous

/-- The function $`R_v(x) = \|P x\|^{\mu - 1} \langle P x, v \rangle`, with $`P x = (x_0, x_1)`. -/
private def cylCoord (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ℝ :=
  ‖proj n x‖ ^ (μ - 1) * ⟪proj n x, v⟫_ℝ

/-- The weak derivative of {name}`TauCeti.PDE.cylCoord`, its classical derivative off
$`x_0 = x_1 = 0`. -/
private def cylCoordDeriv (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ :=
  (‖proj n x‖ ^ (μ - 1) • innerSL ℝ v +
    ((μ - 1) * ‖proj n x‖ ^ (μ - 1 - 2) * ⟪proj n x, v⟫_ℝ) • innerSL ℝ (proj n x)).comp (proj n)

private theorem hasWeakFDerivOn_cylCoord (hμ0 : 0 < μ) (v : EuclideanSpace ℝ (Fin 2))
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))) :
    HasWeakFDerivOn volume Ω (cylCoord μ v) (cylCoordDeriv μ v) := by
  have h := (hasWeakFDerivOn_norm_rpow_mul_inner (μ := volume) (s := μ - 1)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith) v ⊤).comp_surjective
    (μ := volume) (proj_surjective (n := n))
  exact h.mono fun x _ => trivial

/-- The candidate gradient
$`\|P x\|^{\mu - 1} e_0 + (\mu - 1) \|P x\|^{\mu - 3} x_0 (x_0, x_1, 0, \ldots, 0)`. -/
private def cylGrad (μ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  ‖proj n x‖ ^ (μ - 1) • EuclideanSpace.single 0 1 +
    ((μ - 1) * ‖proj n x‖ ^ (μ - 1 - 2) * x 0) • lift n x

private theorem cylCoordDeriv_zero (x : EuclideanSpace ℝ (Fin (n + 2))) :
    cylCoordDeriv μ (EuclideanSpace.single 0 1) x = innerSL ℝ (cylGrad μ x) := by
  ext w
  simp only [cylCoordDeriv, cylGrad, ContinuousLinearMap.coe_comp, Function.comp_apply,
    add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left, inner_proj, inner_lift, inner_proj_single_zero, proj_apply_zero,
    EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem cylCoord_zero :
    cylCoord μ (EuclideanSpace.single 0 1) = cylindricalMeyersSolution (n := n) μ := by
  funext x
  rw [cylCoord, inner_proj_single_zero, cylindricalMeyersSolution_apply, meyersSolution_apply,
    proj_apply]
  simp

private theorem hasWeakFDerivOn_cylindricalMeyersSolution (hμ0 : 0 < μ)
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))) :
    HasWeakFDerivOn volume Ω (cylindricalMeyersSolution μ) fun x => innerSL ℝ (cylGrad μ x) := by
  have h := hasWeakFDerivOn_cylCoord (n := n) hμ0 (EuclideanSpace.single 0 1) Ω
  rwa [cylCoord_zero, show cylCoordDeriv μ (EuclideanSpace.single 0 1) =
    fun x => innerSL ℝ (cylGrad (n := n) μ x) from funext cylCoordDeriv_zero] at h

/-- Off the subspace $`x_0 = x_1 = 0` the candidate gradient is the classical gradient. -/
private theorem hasGradientAt_cylGrad {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : proj n x ≠ 0) : HasGradientAt (cylindricalMeyersSolution μ) (cylGrad μ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, cylindricalMeyersSolution_eq_comp]
  convert (hasGradientAt_meyersSolution (μ := μ) hx).hasFDerivAt.comp x (proj n).hasFDerivAt
    using 1
  ext w
  simp only [cylGrad, ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left, inner_lift,
    EuclideanSpace.inner_single_left, map_one, one_mul, proj_apply_zero,
    show μ - 3 = μ - 1 - 2 by ring]
  rw [inner_proj, proj_apply_zero]

private theorem cylGrad_eq (x : EuclideanSpace ℝ (Fin (n + 2))) :
    cylGrad μ x = ‖!₂[x 0, x 1]‖ ^ (μ - 1) • EuclideanSpace.single 0 1 +
      ((μ - 1) * ‖!₂[x 0, x 1]‖ ^ (μ - 3) * x 0) •
        (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1)) := by
  rw [cylGrad, proj_apply, lift_apply, show μ - 1 - 2 = μ - 3 by ring]

/-- Off the subspace $`x_0 = x_1 = 0`, the cylindrical Meyers solution has gradient
$`\|(x_0, x_1)\|^{\mu - 1} e_0 + (\mu - 1) \|(x_0, x_1)\|^{\mu - 3} x_0 (x_0, x_1, 0, \ldots, 0)`:
the gradient of Meyers' planar solution at $`(x_0, x_1)`, placed in the first two coordinates. -/
theorem hasGradientAt_cylindricalMeyersSolution {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    HasGradientAt (cylindricalMeyersSolution μ)
      (‖!₂[x 0, x 1]‖ ^ (μ - 1) • EuclideanSpace.single 0 1 +
        ((μ - 1) * ‖!₂[x 0, x 1]‖ ^ (μ - 3) * x 0) •
          (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1))) x := by
  rw [← cylGrad_eq]
  exact hasGradientAt_cylGrad (proj_ne_zero hx)

/-- The gradient of the cylindrical Meyers solution off the subspace $`x_0 = x_1 = 0`. -/
theorem gradient_cylindricalMeyersSolution {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    ∇ (cylindricalMeyersSolution μ) x =
      ‖!₂[x 0, x 1]‖ ^ (μ - 1) • EuclideanSpace.single 0 1 +
        ((μ - 1) * ‖!₂[x 0, x 1]‖ ^ (μ - 3) * x 0) •
          (EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1)) :=
  (hasGradientAt_cylindricalMeyersSolution hx).gradient

/-- Off the subspace $`x_0 = x_1 = 0`, the candidate gradient has the length of the gradient of
Meyers' planar solution at $`(x_0, x_1)`. -/
private theorem norm_cylGrad {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : proj n x ≠ 0) :
    ‖cylGrad μ x‖ = ‖∇ (meyersSolution (n := 0) μ) (proj n x)‖ := by
  have hl : ⟪EuclideanSpace.single 0 (1 : ℝ), lift n x⟫_ℝ = x 0 := by
    rw [real_inner_comm, inner_lift]
    simp
  rw [gradient_meyersSolution hx, proj_apply_zero, show μ - 3 = μ - 1 - 2 by ring]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [cylGrad, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hl,
    norm_smul, norm_lift, PiLp.norm_single]
  rw [inner_single_zero_proj]

/-- Off the subspace $`x_0 = x_1 = 0`, the gradient of the cylindrical Meyers solution has length at
most $`(1 + |\mu - 1|) \|(x_0, x_1)\|^{\mu - 1}`. -/
theorem norm_gradient_cylindricalMeyersSolution_le {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    ‖∇ (cylindricalMeyersSolution μ) x‖ ≤ (1 + |μ - 1|) * ‖!₂[x 0, x 1]‖ ^ (μ - 1) := by
  rw [(hasGradientAt_cylGrad (proj_ne_zero hx)).gradient, norm_cylGrad (proj_ne_zero hx),
    ← proj_apply]
  exact norm_gradient_meyersSolution_le (proj_ne_zero hx)

/-- Off the subspace $`x_0 = x_1 = 0`, for $`0 < \mu \le 1`, the gradient of the cylindrical Meyers
solution has length at least $`\mu \|(x_0, x_1)\|^{\mu - 1}`. -/
theorem mul_rpow_le_norm_gradient_cylindricalMeyersSolution (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    μ * ‖!₂[x 0, x 1]‖ ^ (μ - 1) ≤ ‖∇ (cylindricalMeyersSolution μ) x‖ := by
  rw [(hasGradientAt_cylGrad (proj_ne_zero hx)).gradient, norm_cylGrad (proj_ne_zero hx),
    ← proj_apply]
  exact mul_rpow_le_norm_gradient_meyersSolution hμ0 hμ1 (proj_ne_zero hx)

/-- The weak gradient of an element of $`W^{1,p}(\Omega)` equal to the cylindrical solution. -/
private theorem gradient_ae_eq_cylGrad (hμ0 : 0 < μ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (u : W1p volume Ω p)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ) :
    W1p.gradient u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))] cylGrad μ := by
  filter_upwards [((W1p.hasWeakFDerivOn u).congr_ae hu).ae_eq
    (hasWeakFDerivOn_cylindricalMeyersSolution hμ0 Ω)] with x hx
  exact innerSL_inj.1 hx

/-- *The weak gradient of the cylindrical Meyers solution.* For $`\mu > 0`, the weak gradient of an
element of $`W^{1,p}(\Omega)` equal to $`\|(x_0, x_1)\|^{\mu - 1} x_0` almost everywhere on
{lean}`Ω` is its classical gradient almost everywhere on {lean}`Ω`; the classical gradient exists
off the null subspace $`x_0 = x_1 = 0`. -/
theorem gradient_ae_eq_gradient_cylindricalMeyersSolution (hμ0 : 0 < μ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (u : W1p volume Ω p)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ) :
    W1p.gradient u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      ∇ (cylindricalMeyersSolution μ) := by
  filter_upwards [gradient_ae_eq_cylGrad hμ0 u hu, ae_restrict_of_ae ae_proj_ne_zero] with x hx h0
  rw [hx, (hasGradientAt_cylGrad h0).gradient]

/-! ### The weak equation -/

/-- Off the subspace $`x_0 = x_1 = 0` the coefficient maps the gradient of $`u = R_{e_0}` to
{lean}`μ` times the rotated gradient of the stream function $`R_{e_1}`:
$`\eta^T a \nabla u = \mu (\eta_0 \partial_1 R_{e_1} - \eta_1 \partial_0 R_{e_1})`. -/
private theorem dotProduct_coeff_mulVec_cylGrad {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : proj n x ≠ 0) (η : EuclideanSpace ℝ (Fin (n + 2))) :
    η ⬝ᵥ (cylindricalMeyersCoefficient μ x *ᵥ cylGrad μ x) =
      μ * (η 0 * cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single 1 1) -
        η 1 * cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single 0 1)) := by
  have hρ : 0 < ‖proj n x‖ := norm_pos_iff.2 hx
  have hab : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rw [← norm_proj_sq]; positivity
  have hs : ‖proj n x‖ ^ (μ - 1) = ‖proj n x‖ ^ (μ - 1 - 2) * (x 0 ^ 2 + x 1 ^ 2) := by
    rw [← norm_proj_sq, ← Real.rpow_natCast, ← Real.rpow_add hρ]
    norm_num
  have hηl : ⟪η, lift n x⟫_ℝ = η 0 * x 0 + η 1 * x 1 := by
    rw [real_inner_comm, inner_lift]
    ring
  have hη0 : ⟪η, EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)⟫_ℝ = η 0 := by
    simp [EuclideanSpace.inner_single_right]
  simp only [dotProduct_cylindricalMeyersCoefficient_mulVec, cylGrad, cylCoordDeriv,
    inner_add_right, real_inner_smul_right, hηl, hη0, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_single_one_proj,
    inner_proj, inner_proj_single_one, PiLp.add_apply, PiLp.smul_apply, lift_apply_zero,
    lift_apply_one, PiLp.single_apply]
  simp only [show (0 : Fin (n + 2)) ≠ 1 by simp, show (1 : Fin (n + 2)) ≠ 0 by simp, ite_true,
    ite_false]
  rw [hs]
  generalize ‖proj n x‖ ^ (μ - 1 - 2) = t
  field_simp
  ring

/-- The mixed derivatives of a test function {lean}`φ` commute, so, by the weak derivative
identities of the stream function $`R_{e_1}`,
$`\int \partial_0 \varphi \, \partial_1 R_{e_1} = \int \partial_1 \varphi \, \partial_0 R_{e_1}`. -/
private theorem integral_lineDeriv_smul_cylCoordDeriv_comm (hμ0 : 0 < μ)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) x (EuclideanSpace.single 0 1) •
        cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single 1 1) =
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) x (EuclideanSpace.single 1 1) •
        cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single 0 1) := by
  have hψ := hasWeakFDerivOn_cylCoord (n := n) hμ0 (EuclideanSpace.single 1 1) Ω
  simpa only [Real.inner_apply, smul_eq_mul] using
    (hψ.hasWeakLineDerivOn (EuclideanSpace.single 1 (1 : ℝ))).integral_inner_lineDeriv_comm
      (hψ.hasWeakLineDerivOn (EuclideanSpace.single 0 (1 : ℝ))) φ

/-- The weak equation against a test function: by the pointwise identity
$`a \nabla u = \mu (\partial_1 R_{e_1}, -\partial_0 R_{e_1}, 0, \ldots, 0)`, the energy form is
$`\mu \int (\partial_0 \varphi \, \partial_1 R_{e_1} - \partial_1 \varphi \, \partial_0 R_{e_1}) = 0`.
-/
private theorem energyFormH1_cylindricalMeyersCoefficient_ofTestFunctionₗ_eq_zero (hμ0 : 0 < μ)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (u : W1p volume Ω 2)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (cylindricalMeyersCoefficient μ) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
  have hloc : ∀ j : Fin (n + 2), LocallyIntegrableOn
      (fun x => cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single j 1)) Ω
      volume := fun j =>
    ((hasWeakFDerivOn_cylCoord hμ0 (EuclideanSpace.single 1 1) Ω).hasWeakLineDerivOn
      (EuclideanSpace.single j (1 : ℝ))).locallyIntegrableOn_deriv
  have hd : ∀ x i, (∇ (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) x) i =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
    intro x i
    rw [gradient_apply_eq_fderiv_apply_single, TestFunction.lineDeriv_eq_fderiv _ le_top]
  -- The two integrands `∂₀φ ∂₁R_{e₁}` and `∂₁φ ∂₀R_{e₁}`, integrable on `Ω`.
  set A : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun x =>
    lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) x (EuclideanSpace.single 0 1) •
      cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single 1 1) with hA
  set B : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun x =>
    lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) x (EuclideanSpace.single 1 1) •
      cylCoordDeriv μ (EuclideanSpace.single 1 1) x (EuclideanSpace.single 0 1) with hB
  have hAi : Integrable A := integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc 1) φ _
  have hBi : Integrable B := integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc 0) φ _
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Ω, matrixBilinearForm (cylindricalMeyersCoefficient μ x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient u x)
      = ∫ x in Ω, μ * (A x - B x) := by
        refine integral_congr_ae ?_
        filter_upwards [gradient_ae_eq_cylGrad hμ0 u hu,
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
          ae_restrict_of_ae ae_proj_ne_zero] with x hx hφ h0
        rw [W1p.gradient_ofTestFunctionₗ, hφ, hx, matrixBilinearForm_apply,
          dotProduct_coeff_mulVec_cylGrad h0]
        simp only [hA, hB, hd, smul_eq_mul]
    _ = μ * ((∫ x, A x) - ∫ x, B x) := by
        rw [integral_const_mul, integral_sub hAi.restrict hBi.restrict, hA, hB,
          setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
          setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    _ = 0 := by
        rw [hA, hB, integral_lineDeriv_smul_cylCoordDeriv_comm hμ0 φ, sub_self, mul_zero]

/-- *The cylindrical Meyers solution is a weak solution.* For $`\mu > 0` and every open
$`\Omega \subseteq \mathbb{R}^{n+2}`, an element $`u \in H^1(\Omega)` equal to
$`\|(x_0, x_1)\|^{\mu - 1} x_0` almost everywhere on {lean}`Ω` is a weak solution of
$`\operatorname{div}(a \nabla u) = 0` for the cylindrical Meyers coefficient $`a`:
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = 0` for every $`v \in H^1_0(\Omega)`. The
equation also holds across the subspace $`x_0 = x_1 = 0`, where, for $`\mu \ne 1`, $`a` is
discontinuous, and for $`\mu < 1` also $`\nabla u` is unbounded. -/
theorem energyFormH1_cylindricalMeyersCoefficient_eq_zero (hμ0 : 0 < μ)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (u : W1p volume Ω 2)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ)
    (v : W1p0 volume Ω 2) :
    energyFormH1 (cylindricalMeyersCoefficient μ) 0 0 u (v : W1p volume Ω 2) = 0 := by
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := Ω) (mu := volume)
    (b := 0) (c := 0) (Lam := |μ ^ 2| + |1 - μ ^ 2|) (beta := 0) (gamma := 0) (by positivity)
    stronglyMeasurable_cylindricalMeyersCoefficient.aestronglyMeasurable
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ η ξ => by
      rw [cylindricalMeyersCoefficient_apply]
      exact abs_dotProduct_radialCoefficient_mulVec_le (α := μ ^ 2) (β := 1 - μ ^ 2) _ η ξ)
    (fun _ _ => by simp) (fun _ _ => by simp)
  exact forall_energyFormH1_eq_zero_of_forall_testFunction hcoeff
    (energyFormH1_cylindricalMeyersCoefficient_ofTestFunctionₗ_eq_zero hμ0 u hu) v

/-- *The cylindrical Meyers solution solves the equation of every multiple of the coefficient.* For
$`\mu > 0`, every {lean}`c` and every open $`\Omega \subseteq \mathbb{R}^{n+2}`, an element
$`u \in H^1(\Omega)` equal to $`\|(x_0, x_1)\|^{\mu - 1} x_0` almost everywhere on {lean}`Ω`
satisfies $`\int_{\Omega} \langle c a \nabla u, \nabla v\rangle = 0` for every
$`v \in H^1_0(\Omega)`, where $`a` is the cylindrical Meyers coefficient. -/
theorem energyFormH1_smul_cylindricalMeyersCoefficient_eq_zero (hμ0 : 0 < μ) (c : ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (u : W1p volume Ω 2)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ)
    (v : W1p0 volume Ω 2) :
    energyFormH1 (c • cylindricalMeyersCoefficient μ) 0 0 u (v : W1p volume Ω 2) = 0 := by
  have := energyFormH1_smul_coefficients (cylindricalMeyersCoefficient μ) 0 0 c u
    (v : W1p volume Ω 2)
  rw [smul_zero, smul_zero] at this
  rw [this, energyFormH1_cylindricalMeyersCoefficient_eq_zero hμ0 u hu v, mul_zero]

/-! ### Integrability of the gradient -/

private theorem measurable_cylGrad : Measurable (cylGrad (n := n) μ) := by
  unfold cylGrad
  fun_prop

/-- *Sobolev integrability of the cylindrical Meyers solution.* Let $`0 < \mu`, $`1 \le p < \infty`,
and let $`\Omega \subseteq \mathbb{R}^{n+2}` be a bounded open set. If $`p (1 - \mu) < 2`, in
particular for every {lean}`p` if $`\mu \ge 1`, then $`\|(x_0, x_1)\|^{\mu - 1} x_0` lies in
$`W^{1,p}(\Omega)`: its gradient is bounded by a multiple of $`\|(x_0, x_1)\|^{\mu - 1}`, which is
{lean}`p`-integrable near the subspace $`x_0 = x_1 = 0` in this range. -/
theorem exists_w1p_value_ae_eq_cylindricalMeyersSolution (hμ0 : 0 < μ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    (h : p.toReal * (1 - μ) < 2) :
    ∃ u : W1p volume Ω p,
      W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
        cylindricalMeyersSolution μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 2)))
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- The solution is bounded by `R ^ μ` on `Ω`.
  have hsol := cylindricalMeyersSolution_eq_comp (n := n) (μ := μ)
  have hu : MemLp (cylindricalMeyersSolution μ) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) := by
    refine MemLp.of_bound (continuous_cylindricalMeyersSolution hμ0).aestronglyMeasurable
      (R ^ μ) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, hsol, Function.comp_apply]
    refine (abs_meyersSolution_le _).trans (Real.rpow_le_rpow (norm_nonneg _) ?_ hμ0.le)
    exact (norm_proj_le x).trans (mem_closedBall_zero_iff.1 (hR hx))
  -- `‖(x₀, x₁)‖ ^ (p (μ - 1))` is locally integrable, as the pullback of a planar function.
  have hloc : LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ (p.toReal * (μ - 1)))
      volume :=
    locallyIntegrable_of_norm_le_rpow (by simp) (C := 1) (α := -(p.toReal * (μ - 1)))
      (by rw [finrank_euclideanSpace_fin]; push_cast; nlinarith)
      (ae_of_all _ fun y => by
        rw [neg_neg, one_mul, Real.norm_of_nonneg (by positivity)])
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 2) =>
        ‖y‖ ^ (p.toReal * (μ - 1))).aestronglyMeasurable
  have hlocP := (hloc.locallyIntegrableOn univ).comp_surjective isOpen_univ
    (proj_surjective (n := n)) (μ := volume)
  rw [preimage_univ, locallyIntegrableOn_univ] at hlocP
  have hker : IntegrableOn (fun x => ‖proj n x‖ ^ (p.toReal * (μ - 1)))
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) :=
    (hlocP.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set hR
  have hg : MemLp (cylGrad μ) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) := by
    refine (integrable_norm_rpow_iff measurable_cylGrad.aestronglyMeasurable hp0 hp).1 ?_
    refine (hker.const_mul ((1 + |μ - 1|) ^ p.toReal)).mono'
      (measurable_cylGrad.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ae_proj_ne_zero] with x hx
    rw [Real.norm_of_nonneg (by positivity), mul_comm p.toReal, Real.rpow_mul (norm_nonneg _),
      ← Real.mul_rpow (by positivity) (by positivity), norm_cylGrad hx]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_gradient_meyersSolution_le hx) hpr.le
  refine ⟨W1p.mk hu.toLp hg.toLp
    (((hasWeakFDerivOn_cylindricalMeyersSolution hμ0 Ω).congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun x hx => by simp only [hx])), ?_⟩
  rw [W1p.value_mk]
  exact hu.coeFn_toLp

/-- *The gradient of the cylindrical Meyers solution is not {lean}`p`-integrable near the origin for
large {lean}`p`.* Let $`\mu > 0` and let $`u \in W^{1,q}(\Omega)` be equal to
$`\|(x_0, x_1)\|^{\mu - 1} x_0` almost everywhere on an open set {lean}`Ω` containing the origin. If
its weak gradient is {lean}`p`-integrable on a neighbourhood of the origin, then $`p (1 - \mu) < 2`.
For finite {lean}`p` and $`\mu < 1` this says $`p < 2 / (1 - \mu)`: near the subspace
$`x_0 = x_1 = 0` the gradient is bounded below by $`\mu \|(x_0, x_1)\|^{\mu - 1}`, which is
{lean}`p`-integrable in the transverse plane only in this range. For $`p = \infty` the conclusion is
trivial, since {lean}`p.toReal = 0`. -/
theorem toReal_mul_one_sub_lt_two_of_memLp_gradient_cylindricalMeyersSolution (hμ0 : 0 < μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))} (u : W1p volume Ω q)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))]
      cylindricalMeyersSolution μ)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ Ω) {s : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (hs : s ∈ 𝓝 0) {p : ℝ≥0∞} (hmem : MemLp (W1p.gradient u) p (volume.restrict s)) :
    p.toReal * (1 - μ) < 2 := by
  rcases le_or_gt 1 μ with hμ1 | hμ1
  · nlinarith [ENNReal.toReal_nonneg (a := p)]
  rcases (ENNReal.toReal_nonneg (a := p)).eq_or_lt with hpr | hpr
  · rw [← hpr, zero_mul]
    positivity
  obtain ⟨hp0, hp⟩ := ENNReal.toReal_pos_iff.1 hpr
  have hs' : s ∩ Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (n + 2))) := inter_mem hs (Ω.isOpen.mem_nhds h0)
  -- On `s ∩ Ω` the weak gradient is the candidate gradient.
  have hG : MemLp (cylGrad μ) p (volume.restrict (s ∩ Ω)) :=
    (hmem.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).ae_eq
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right (gradient_ae_eq_cylGrad hμ0 u hu))
  have hint : IntegrableOn (fun x => ‖cylGrad μ x‖ ^ p.toReal) (s ∩ Ω) :=
    hG.integrable_norm_rpow hp0.ne' hp.ne
  -- `‖(x₀, x₁)‖ ^ (p (μ - 1)) ≤ μ ^ (-p) ‖∇u‖ ^ p` off the subspace `x₀ = x₁ = 0`.
  have hpow : IntegrableOn ((fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ (p.toReal * (μ - 1))) ∘
      proj n) (s ∩ Ω) := by
    refine (hint.const_mul (μ ^ (-p.toReal))).mono'
      (by fun_prop : Measurable ((fun y : EuclideanSpace ℝ (Fin 2) =>
        ‖y‖ ^ (p.toReal * (μ - 1))) ∘ proj n)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ae_proj_ne_zero] with x hx
    rw [Function.comp_apply, Real.norm_of_nonneg (by positivity), mul_comm p.toReal,
      Real.rpow_mul (norm_nonneg _), Real.rpow_neg hμ0.le, le_inv_mul_iff₀ (by positivity),
      ← Real.mul_rpow hμ0.le (by positivity)]
    rw [norm_cylGrad hx]
    exact Real.rpow_le_rpow (by positivity) (mul_rpow_le_norm_gradient_meyersSolution hμ0 hμ1.le hx)
      hpr.le
  obtain ⟨t, ht, hgt⟩ := hpow.exists_mem_nhds_integrableOn_of_comp_surjective (ν := volume) hs'
    proj_surjective
  rw [map_zero] at ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
  have := (integrableOn_norm_rpow_ball_iff hr).1 (hgt.mono_set hball)
  rw [finrank_euclideanSpace_fin] at this
  push_cast at this
  nlinarith

end PDE

end TauCeti
