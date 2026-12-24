/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Analysis.Calculus.FDeriv.ExpSmul
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.ODE.BoundaryValue
import TauCeti.Analysis.ODE.Periodic
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.MeasureTheory.Integral.Rectangle
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^2` estimates of the stationary cylinder and strip operators

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`J_t` a continuous family of
$`\omega`-compatible complex structures with associated inner products
$`g_t = \omega(\cdot, J_t \cdot)`, and $`S_t` a continuous family of infinitesimally symplectic
maps, the linearized Hamiltonian vector field along an orbit or a chord. The linearized Floer
operator at the stationary cylinder over an orbit, or at the stationary strip over a chord, is

$`D \xi = \partial_s \xi + J_t (\partial_t \xi - S_t \xi) = \partial_s \xi + A \xi`

({name}`TauCeti.Floer.stationaryCylinderOperator`), with the asymptotic operator
$`A \zeta = J_t (\zeta' - S_t \zeta)` ({name}`TauCeti.Floer.asymptoticOperator`). This file proves
that $`D` is bounded below in $`L^2` when the orbit is nondegenerate, that is, when the return map
$`\Psi(1)` of $`\zeta' = S_t \zeta` does not have $`1` as an eigenvalue, and on the strip with
boundary values in isotropic subspaces $`F_0` and $`F_1` when the chord is nondegenerate, that is,
when $`\Psi(1) F_0 \cap F_1 = 0`. These are the basic estimates behind the Fredholm property of the
linearized operator on the cylindrical ends of Floer's moduli spaces of cylinders and on the
strip-like ends of the moduli spaces of Floer strips between two Lagrangians.

* *The loop estimate.* If $`\det (1 - \Psi(1)) \ne 0`, there is a constant $`C` such that every loop
  $`\zeta` with $`\zeta 1 = \zeta 0` satisfies
  $`\int_0^1 g(\zeta, \zeta) \le C \int_0^1 g(\zeta' - S \zeta, \zeta' - S \zeta)`
  ({forward (full := TauCeti.Floer.exists_forall_integral_associatedBilinForm_le_mul_integral)}`Floer.exists_forall_integral_associatedBilinForm_le_mul_integral`),
  that is, $`\int_0^1 g(\zeta, \zeta) \le C \int_0^1 g(A \zeta, A \zeta)`
  ({forward (full := TauCeti.Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator)}`Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator`).
  It is the $`L^2` estimate {name}`TauCeti.exists_forall_integral_norm_sq_le_mul_integral_norm_sq`
  for the linear equation $`\zeta' = S_t \zeta + f`, transported to the forms $`g_t`, which are
  uniformly equivalent to the norm because $`t` ranges over the compact interval $`[0, 1]`.
* *The cylinder estimate.* The energy identity
  {name (full := TauCeti.Floer.setIntegral_associatedBilinForm_stationaryCylinderOperator)}`Floer.setIntegral_associatedBilinForm_stationaryCylinderOperator`
  writes $`\int g(D \xi, D \xi)` over $`[a, b] \times [0, 1]` as
  $`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S \xi, \partial_t \xi - S \xi))`
  plus slice pairings at $`s = a` and $`s = b`, which vanish when $`\xi` vanishes on those two
  slices. Applying the loop estimate on every slice and integrating over $`s` bounds
  $`\int g(\xi, \xi)` by the same quantity, so

  $`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S \xi, \partial_t \xi - S \xi) + g(\xi, \xi)) \le C \int g(D \xi, D \xi)`

  with $`C` independent of $`a`, $`b` and $`\xi`
  ({forward (full := TauCeti.Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator)}`Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`).
  For an actual nondegenerate one-periodic orbit of a Hamiltonian, the hypothesis on the return map
  holds
  ({forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator)}`SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`).
* *The strip estimate.* For a path with $`\zeta 0 \in F_0` and $`\zeta 1 \in F_1`, the $`L^2`
  estimate {name}`TauCeti.exists_forall_integral_norm_sq_le_mul_integral_norm_sq_of_disjoint` for
  boundary values in two subspaces gives
  $`\int_0^1 g(\zeta, \zeta) \le C \int_0^1 g(\zeta' - S \zeta, \zeta' - S \zeta)` when
  $`\Psi(1) F_0 \cap F_1 = 0`
  ({forward (full := TauCeti.Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_of_disjoint)}`Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_of_disjoint`,
  and
  {forward (full := TauCeti.Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator_of_disjoint)}`Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator_of_disjoint`
  for the asymptotic operator). When $`F_0` and $`F_1` are isotropic, for instance the tangent
  spaces of two Lagrangians at the ends of a chord, the energy identity holds on the strip
  ({name (full := TauCeti.Floer.setIntegral_associatedBilinForm_stationaryCylinderOperator_of_isIsotropic)}`Floer.setIntegral_associatedBilinForm_stationaryCylinderOperator_of_isIsotropic`),
  and the same slice argument as on the cylinder gives the strip estimate for maps with
  $`\xi (s, 0) \in F_0` and $`\xi (s, 1) \in F_1`
  ({forward (full := TauCeti.Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_of_disjoint)}`Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_of_disjoint`).
* *The weighted estimate.* The weighted operator $`D - \delta` is the stationary cylinder operator
  of $`S_t - \delta J_t`, whose return map stays nondegenerate for small $`\delta`, so the cylinder
  estimate holds for $`D - \delta` for every weight $`\delta` close to $`0`
  ({forward (full := TauCeti.Floer.eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul)}`eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul`,
  in Floer and, at a Hamiltonian orbit, in {forward_lean (ns := TauCeti.Floer)}`SymplecticForm`).
  Moreover, the $`e^{2 \delta s}`-weighted energy of $`\eta` is controlled by the energy of
  $`e^{\delta s} \eta` for the field $`S_t - \delta J_t`
  ({forward (full := TauCeti.Floer.setIntegral_exp_mul_associatedBilinForm_le)}`Floer.setIntegral_exp_mul_associatedBilinForm_le`),
  which turns estimates of $`D - \delta` into estimates in $`L^2` norms with weight $`e^{\delta s}`.
* *Stability under perturbation.* The cylinder estimate survives replacing $`D \xi` by any $`\eta`
  with $`\|\eta - D \xi\| \le \varepsilon (\|\partial t \xi\| + \|\xi\|)` for a small $`\varepsilon`
  depending only on the constant, $`J` and $`S`
  ({forward (full := TauCeti.Floer.exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le)}`Floer.exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le`).
  The perturbation is bounded by $`\varepsilon` times the quantity being estimated and is absorbed.
  This is the form in which the estimate passes to the linearized operator of a Floer solution on a
  far part of a cylindrical end, which is such a perturbation of $`D`
  ({module -checked}`TauCeti.Geometry.Symplectic.Floer.EndLinearization`).
* *The norm of $`V`.* Since the $`g_t` are uniformly equivalent to the norm of $`V` for
  $`t \in [0, 1]` and
  $`\|\partial_t \xi\|^2 \le 2 \|\partial_t \xi - S \xi\|^2 + 2 \|S\|^2 \|\xi\|^2`, an estimate of
  the energy of $`\xi` in the $`g_t` by $`\int g(\eta, \eta)` gives one of
  $`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2)` by $`\int \|\eta\|^2`
  ({forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_mul_setIntegral_norm_sq_of_le)}`SymplecticForm.exists_forall_setIntegral_le_mul_mul_setIntegral_norm_sq_of_le`).

In contrast,
{name (full := TauCeti.Floer.eq_zero_of_stationaryCylinderOperator_eq_zero)}`Floer.eq_zero_of_stationaryCylinderOperator_eq_zero`
shows that $`D` is injective on decaying maps with no nondegeneracy assumption, but without an
estimate; at a degenerate orbit the loops $`t \mapsto \Psi(t) v` with $`\Psi(1) v = v`, cut off in
$`s`, show that no estimate of this form can hold. The estimate is stated for maps vanishing on two
slices, the form in which it is applied to compactly supported maps on a cylindrical end; the
Sobolev completion and the Fredholm property themselves are not treated here.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc. 27
  (1995), 1–33.
* A. Floer, _Morse theory for Lagrangian intersections_, J. Differential Geom. 28 (1988),
  513–547 (the linearized operator on strips with Lagrangian boundary conditions).
-/

public section

open Function Filter Set MeasureTheory Topology
open scoped Manifold NNReal

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}

/-- Passage from the norm to the forms $`g_t = \omega(\cdot, J_t \cdot)` for uniformly tame $`J_t`:
an estimate $`\int_0^1 \|\zeta\|^2 \le C_0 \int_0^1 \|f\|^2` gives
$`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(f, f)` with $`C` depending only on {lean}`C₀`,
{lean}`ω` and {lean}`J`, because the forms are uniformly equivalent to the norm on $`[0, 1]`. -/
private theorem exists_forall_integral_associatedBilinForm_le_of_integral_norm_sq_le
    (hJ : ∀ t, ω.Tames (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ζ f : ℝ → V⦄, Continuous ζ → Continuous f →
      ∫ t in 0..1, ‖ζ t‖ ^ 2 ≤ C₀ * ∫ t in 0..1, ‖f t‖ ^ 2 →
      ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t) := by
  have he : Continuous fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap :=
    continuous_clm_apply.2 fun v ↦ by
      simpa [Function.comp_def] using hJc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, ha, b, hb, hab⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    isCompact_Icc he.continuousOn fun t _ ↦ hJ t
  refine ⟨b * C₀ / a, by positivity, fun ζ f hζc hf h₃ ↦ ?_⟩
  have h₁ : ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤ ∫ t in 0..1, b * ‖ζ t‖ ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one
      ((ω.continuous_apply_comp hζc (hJc.comp (continuous_id.prodMk hζc))).intervalIntegrable _ _)
      ((continuous_const.mul (hζc.norm.pow 2)).intervalIntegrable _ _)
      fun t ht ↦ (hab t ht _).2
  have h₂ : ∫ t in 0..1, a * ‖f t‖ ^ 2 ≤ ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul (hf.norm.pow 2)).intervalIntegrable _ _)
      ((ω.continuous_apply_comp hf (hJc.comp (continuous_id.prodMk hf))).intervalIntegrable _ _)
      fun t ht ↦ (hab t ht _).1
  rw [intervalIntegral.integral_const_mul] at h₁ h₂
  calc _ ≤ b * ∫ t in 0..1, ‖ζ t‖ ^ 2 := h₁
    _ ≤ b * (C₀ * ∫ t in 0..1, ‖f t‖ ^ 2) := by gcongr
    _ = b * C₀ / a * (a * ∫ t in 0..1, ‖f t‖ ^ 2) := by field_simp
    _ ≤ b * C₀ / a * ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t) := by gcongr

/-- *The $`L^2` loop estimate at a nondegenerate orbit.* Let each $`J_t` be {lean}`ω`-tame and
depend continuously on $`t`, let {lean}`S` be continuous, and suppose that
$`\det (1 - \Psi(1)) \ne 0` for the return map $`\Psi(1) = \operatorname{dysonSeriesLeft}(S, 1)` of
$`\zeta' = S_t \zeta`. Then there is a constant $`C \ge 0` such that every solution of
$`\zeta' = S_t \zeta + f` with $`f` continuous and $`\zeta 1 = \zeta 0` satisfies
$`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(f, f)` for $`g_t = \omega(\cdot, J_t \cdot)`. -/
theorem exists_forall_integral_associatedBilinForm_le_mul_integral (hJ : ∀ t, ω.Tames (J t))
    (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ζ f : ℝ → V⦄, Continuous f → (∀ t, HasDerivAt ζ (S t (ζ t) + f t) t) →
      ζ 1 = ζ 0 → ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t) := by
  have hP : IsUnit ((1 : ℝ) • 1 - dysonSeriesLeft S 1) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det]
    simpa using hdet
  obtain ⟨C₀, hC₀, hle⟩ := exists_forall_integral_norm_sq_le_mul_integral_norm_sq hSc zero_le_one hP
  obtain ⟨C, hC, hg⟩ :=
    exists_forall_integral_associatedBilinForm_le_of_integral_norm_sq_le hJ hJc hC₀
  exact ⟨C, hC, fun ζ f hf hζ hζ1 ↦ hg (continuous_iff_continuousAt.2 fun t ↦ (hζ t).continuousAt)
    hf (hle hf hζ (by rw [hζ1, one_smul]))⟩

omit [FiniteDimensional ℝ V] in
/-- The asymptotic-operator form of a path estimate. Let {lean}`P` be a boundary condition on paths
$`[0, 1] \to V` for which every solution of $`\zeta' = S_t \zeta + f` satisfying {lean}`P` has
$`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(f, f)`. Then every $`C^1` path {lean}`ζ` satisfying
{lean}`P` has $`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(A \zeta, A \zeta)` for the asymptotic
operator $`A \zeta = J_t (\zeta' - S_t \zeta)`, taking $`f = \zeta' - S_t \zeta`. -/
private theorem integral_associatedBilinForm_le_mul_integral_asymptoticOperator_of_path
    (hSc : Continuous S) {P : (ℝ → V) → Prop} {C : ℝ}
    (hpath : ∀ ⦃ζ f : ℝ → V⦄, Continuous f → (∀ t, HasDerivAt ζ (S t (ζ t) + f t) t) → P ζ →
      ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t))
    {ζ : ℝ → V} (hζ : ContDiff ℝ 1 ζ) (hP : P ζ) :
    ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
      C * ∫ t in 0..1, ω.associatedBilinForm (J t) (asymptoticOperator J S ζ t)
        (asymptoticOperator J S ζ t) := by
  have hd (t : ℝ) : HasDerivAt ζ (S t (ζ t) + (deriv ζ t - S t (ζ t))) t := by
    rw [add_sub_cancel]
    exact (hζ.differentiable one_ne_zero t).hasDerivAt
  simpa only [asymptoticOperator_def, SymplecticForm.associatedBilinForm_apply_apply_self_eq]
    using hpath (f := fun t ↦ deriv ζ t - S t (ζ t))
      ((hζ.continuous_deriv le_rfl).sub (hSc.clm_apply hζ.continuous)) hd hP

/-- *The $`L^2` lower bound of the asymptotic operator at a nondegenerate orbit.* Under the
hypotheses of {name}`exists_forall_integral_associatedBilinForm_le_mul_integral`, there is a
constant $`C \ge 0` such that every $`C^1` loop $`\zeta` with $`\zeta 1 = \zeta 0` satisfies
$`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(A \zeta, A \zeta)` for the asymptotic operator
$`A \zeta = J_t (\zeta' - S_t \zeta)`. -/
theorem exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator
    (hJ : ∀ t, ω.Tames (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ζ : ℝ → V⦄, ContDiff ℝ 1 ζ → ζ 1 = ζ 0 →
      ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (asymptoticOperator J S ζ t)
          (asymptoticOperator J S ζ t) := by
  obtain ⟨C, hC, h⟩ := exists_forall_integral_associatedBilinForm_le_mul_integral hJ hJc hSc hdet
  exact ⟨C, hC, fun ζ hζ hζ1 ↦
    integral_associatedBilinForm_le_mul_integral_asymptoticOperator_of_path hSc
      (P := fun ζ ↦ ζ 1 = ζ 0) h hζ hζ1⟩

/-- The cylinder and strip estimates from a slice estimate. Let {lean}`P` be a boundary condition on
paths $`[0, 1] \to V` for which every solution of $`\zeta' = S_t \zeta + f` satisfying {lean}`P` has
$`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(f, f)`. If {lean}`ξ` satisfies {lean}`P` on every
slice {forward_lean}`s = const`, vanishes on the slices $`s = a` and $`s = b`, and satisfies the
energy identity over $`[a, b] \times [0, 1]`, then the $`W^{1,2}` energy of {lean}`ξ` there is at
most $`1 + C` times $`\int g(D \xi, D \xi)`. -/
private theorem setIntegral_le_mul_setIntegral_stationaryCylinderOperator_of_slice
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2)
    (hSc : Continuous S) {P : (ℝ → V) → Prop} {C : ℝ} (hC : 0 ≤ C)
    (hpath : ∀ ⦃ζ f : ℝ → V⦄, Continuous f → (∀ t, HasDerivAt ζ (S t (ζ t) + f t) t) → P ζ →
      ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t))
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ) (hP : ∀ s, P fun t ↦ ξ (s, t)) {a b : ℝ}
    (ha : ∀ t, ξ (a, t) = 0) (hb : ∀ t, ξ (b, t) = 0)
    (hid : ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
        (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) =
      (∫ z in Icc a b ×ˢ Icc 0 1,
        (ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
            (fderiv ℝ ξ z stdComplexLineReal) +
          ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
            (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)))) +
        ((∫ t in (0 : ℝ)..1,
            ω (fderiv ℝ ξ (b, t) stdComplexLineImag - S t (ξ (b, t))) (ξ (b, t))) -
          ∫ t in (0 : ℝ)..1,
            ω (fderiv ℝ ξ (a, t) stdComplexLineImag - S t (ξ (a, t))) (ξ (a, t)))) :
    ∫ z in Icc a b ×ˢ Icc 0 1,
        ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
            (fderiv ℝ ξ z stdComplexLineReal) +
          ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
            (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
          ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
      (1 + C) * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
        (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) := by
  set w : ℝ × ℝ → V := fun z ↦ fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)
  have hw : Continuous w := ((hξ.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
    ((hSc.comp continuous_snd).clm_apply hξ.continuous)
  -- The boundary slices of the energy identity vanish.
  simp only [ha, hb, map_zero, intervalIntegral.integral_zero, sub_zero, add_zero] at hid
  -- On each slice, the path estimate bounds `∫ g(ξ, ξ)` by `C ∫ g(w, w)`.
  have hslice (s : ℝ) : ∫ t in Icc (0 : ℝ) 1, ω.associatedBilinForm (J t) (ξ (s, t)) (ξ (s, t)) ≤
      C * ∫ t in Icc (0 : ℝ) 1, ω.associatedBilinForm (J t) (w (s, t)) (w (s, t)) := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ ξ (s, t)) (S t (ξ (s, t)) + w (s, t)) t := by
      have h := (hξ.differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prodMk_right s t)
      simpa only [w, stdComplexLineImag_eq, add_sub_cancel, Function.comp_def] using h
    have h := hpath (hw.comp (Continuous.prodMk_right s)) hd (hP s)
    simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      Function.comp_def] using h
  have hrect := isCompact_Icc (a := a) (b := b) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hQ := (continuous_associatedBilinForm_apply_self (ω := ω) hJc hξ.continuous).continuousOn
    |>.integrableOn_compact (μ := volume) hrect
  have hW := (continuous_associatedBilinForm_apply_self (ω := ω) hJc hw).continuousOn
    |>.integrableOn_compact (μ := volume) hrect
  have hE := (continuous_associatedBilinForm_add_apply_self (ω := ω) hJc hSc
    (hξ.of_le one_le_two)).continuousOn |>.integrableOn_compact (μ := volume) hrect
  have hfub : ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (ξ z) (ξ z) ≤
      C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (w z) (w z) :=
    setIntegral_rect_le_mul_of_forall_setIntegral_le hQ hW fun s _ ↦ hslice s
  -- Hence `∫ (g(∂s ξ) + g(w)) + ∫ g(ξ) ≤ (1 + C) ∫ (g(∂s ξ) + g(w)) = (1 + C) ∫ g(D ξ)`.
  have hW' : ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (w z) (w z) ≤
      ∫ z in Icc a b ×ˢ Icc 0 1, (ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
        (fderiv ℝ ξ z stdComplexLineReal) + ω.associatedBilinForm (J z.2) (w z) (w z)) :=
    setIntegral_mono hW hE fun z ↦ le_add_of_nonneg_left ((hJ _).associatedBilinForm_self_nonneg _)
  have hsplit := integral_add hE hQ
  simp only [w] at hsplit hfub hW'
  rw [hsplit, hid]
  linarith [mul_le_mul_of_nonneg_left hW' hC]

/-- *The cylinder estimate at a nondegenerate orbit.* Let each $`J_t` be {lean}`ω`-compatible and
depend continuously on $`t`, let each $`S_t` be infinitesimally symplectic and {lean}`S` continuous,
and suppose that $`\det (1 - \Psi(1)) \ne 0` for the return map
$`\Psi(1) = \operatorname{dysonSeriesLeft}(S, 1)`. Then there is a constant $`C \ge 0` such that for
every $`C^2` map $`\xi` of period one in $`t` and every $`a \le b` with $`\xi` vanishing on the
slices $`s = a` and $`s = b`,

$`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S \xi, \partial_t \xi - S \xi) + g(\xi, \xi)) \le C \int g(D \xi, D \xi)`

over $`[a, b] \times [0, 1]`, for $`g_t = \omega(\cdot, J_t \cdot)` and the stationary cylinder
operator $`D \xi = \partial_s \xi + J_t (\partial_t \xi - S_t \xi)`. The constant does not depend on
$`a`, $`b` or $`\xi`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
              ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) := by
  obtain ⟨C, hC, hloop⟩ :=
    exists_forall_integral_associatedBilinForm_le_mul_integral (fun t ↦ (hJ t).tames) hJc hSc hdet
  refine ⟨1 + C, by positivity, fun ξ hξ hper a b hab ha hb ↦ ?_⟩
  exact setIntegral_le_mul_setIntegral_stationaryCylinderOperator_of_slice hJ hJc hSc hC hloop hξ
    (fun s ↦ by simpa using hper s 0) ha hb
    (setIntegral_associatedBilinForm_stationaryCylinderOperator (fun t ↦ (hJ t).invariant) hJc hS
      hSc hξ hper hab)

section Strip

variable {F₀ F₁ : Submodule ℝ V}

/-- *The $`L^2` path estimate at a nondegenerate chord.* Let each $`J_t` be {lean}`ω`-tame and
depend continuously on $`t`, let {lean}`S` be continuous, and suppose that
$`\Psi(1) F_0 \cap F_1 = 0` for the propagator $`\Psi = \operatorname{dysonSeriesLeft}(S)` of
$`\zeta' = S_t \zeta`. Then there is a constant $`C \ge 0` such that every solution of
$`\zeta' = S_t \zeta + f` with $`f` continuous, $`\zeta 0 \in F_0` and $`\zeta 1 \in F_1` satisfies
$`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(f, f)` for $`g_t = \omega(\cdot, J_t \cdot)`. -/
theorem exists_forall_integral_associatedBilinForm_le_mul_integral_of_disjoint
    (hJ : ∀ t, ω.Tames (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hSc : Continuous S)
    (hP : Disjoint (F₀.map (↑(dysonSeriesLeft S 1) : V →ₗ[ℝ] V)) F₁) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ζ f : ℝ → V⦄, Continuous f → (∀ t, HasDerivAt ζ (S t (ζ t) + f t) t) →
      ζ 0 ∈ F₀ → ζ 1 ∈ F₁ → ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (f t) (f t) := by
  obtain ⟨C₀, hC₀, hle⟩ :=
    exists_forall_integral_norm_sq_le_mul_integral_norm_sq_of_disjoint hSc zero_le_one hP
  obtain ⟨C, hC, hg⟩ :=
    exists_forall_integral_associatedBilinForm_le_of_integral_norm_sq_le hJ hJc hC₀
  exact ⟨C, hC, fun ζ f hf hζ h₀ h₁ ↦ hg (continuous_iff_continuousAt.2 fun t ↦ (hζ t).continuousAt)
    hf (hle hf hζ h₀ h₁)⟩

/-- *The $`L^2` lower bound of the asymptotic operator at a nondegenerate chord.* Under the
hypotheses of {name}`exists_forall_integral_associatedBilinForm_le_mul_integral_of_disjoint`, there
is a constant $`C \ge 0` such that every $`C^1` path $`\zeta` with $`\zeta 0 \in F_0` and
$`\zeta 1 \in F_1` satisfies $`\int_0^1 g_t(\zeta, \zeta) \le C \int_0^1 g_t(A \zeta, A \zeta)` for
the asymptotic operator $`A \zeta = J_t (\zeta' - S_t \zeta)`. -/
theorem exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator_of_disjoint
    (hJ : ∀ t, ω.Tames (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hSc : Continuous S)
    (hP : Disjoint (F₀.map (↑(dysonSeriesLeft S 1) : V →ₗ[ℝ] V)) F₁) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ζ : ℝ → V⦄, ContDiff ℝ 1 ζ → ζ 0 ∈ F₀ → ζ 1 ∈ F₁ →
      ∫ t in 0..1, ω.associatedBilinForm (J t) (ζ t) (ζ t) ≤
        C * ∫ t in 0..1, ω.associatedBilinForm (J t) (asymptoticOperator J S ζ t)
          (asymptoticOperator J S ζ t) := by
  obtain ⟨C, hC, h⟩ :=
    exists_forall_integral_associatedBilinForm_le_mul_integral_of_disjoint hJ hJc hSc hP
  exact ⟨C, hC, fun ζ hζ h₀ h₁ ↦
    integral_associatedBilinForm_le_mul_integral_asymptoticOperator_of_path hSc
      (P := fun ζ ↦ ζ 0 ∈ F₀ ∧ ζ 1 ∈ F₁) (fun ζ f hf hζ h' ↦ h hf hζ h'.1 h'.2) hζ ⟨h₀, h₁⟩⟩

/-- *The strip estimate at a nondegenerate chord.* Let each $`J_t` be {lean}`ω`-compatible and
depend continuously on $`t`, let each $`S_t` be infinitesimally symplectic and {lean}`S` continuous,
let {lean}`F₀` and {lean}`F₁` be isotropic, for instance Lagrangian, and suppose that
$`\Psi(1) F_0 \cap F_1 = 0` for the propagator $`\Psi = \operatorname{dysonSeriesLeft}(S)`. Then
there is a constant $`C \ge 0` such that for every $`C^2` map $`\xi` with boundary values
$`\xi (s, 0) \in F_0` and $`\xi (s, 1) \in F_1` and every $`a \le b` with $`\xi` vanishing on the
slices $`s = a` and $`s = b`,

$`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S \xi, \partial_t \xi - S \xi) + g(\xi, \xi)) \le C \int g(D \xi, D \xi)`

over $`[a, b] \times [0, 1]`, for $`g_t = \omega(\cdot, J_t \cdot)` and the stationary strip
operator $`D \xi = \partial_s \xi + J_t (\partial_t \xi - S_t \xi)`. The constant does not depend on
$`a`, $`b` or $`\xi`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_of_disjoint
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hF₀ : ω.IsIsotropic F₀) (hF₁ : ω.IsIsotropic F₁)
    (hP : Disjoint (F₀.map (↑(dysonSeriesLeft S 1) : V →ₗ[ℝ] V)) F₁) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s, ξ (s, 0) ∈ F₀) →
      (∀ s, ξ (s, 1) ∈ F₁) → ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
              ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) := by
  obtain ⟨C, hC, hpath⟩ := exists_forall_integral_associatedBilinForm_le_mul_integral_of_disjoint
    (fun t ↦ (hJ t).tames) hJc hSc hP
  refine ⟨1 + C, by positivity, fun ξ hξ h₀ h₁ a b hab ha hb ↦ ?_⟩
  exact setIntegral_le_mul_setIntegral_stationaryCylinderOperator_of_slice hJ hJc hSc hC
    (P := fun ζ ↦ ζ 0 ∈ F₀ ∧ ζ 1 ∈ F₁) (fun ζ f hf hζ h ↦ hpath hf hζ h.1 h.2) hξ
    (fun s ↦ ⟨h₀ s, h₁ s⟩) ha hb
    (setIntegral_associatedBilinForm_stationaryCylinderOperator_of_isIsotropic
      (fun t ↦ (hJ t).invariant) hJc hS hSc hξ hF₀ hF₁ h₀ h₁ hab)

end Strip

/-- The pointwise comparison behind
{forward}`exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le`, for numbers: if
$`g_D \le M \|D\|^2`, the forms $`g_{\eta}, g_s, g_w, g_{\xi}` dominate {lean}`m` times the squared
norms, and $`\|D\| \le \|\eta\| + \varepsilon N (\|w\| + \|\xi\|)`, then
$`m g_D \le 2 M g_{\eta} + 4 M \varepsilon^2 N^2 (g_s + g_w + g_{\xi})`. -/
private theorem mul_le_of_norm_le_add {m M ε N gD gη gs gw gξ nD nη ns nw nξ : ℝ}
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hnD : 0 ≤ nD)
    (hgD : gD ≤ M * nD ^ 2) (hgη : m * nη ^ 2 ≤ gη) (hgs : m * ns ^ 2 ≤ gs)
    (hgw : m * nw ^ 2 ≤ gw) (hgξ : m * nξ ^ 2 ≤ gξ) (hD : nD ≤ nη + ε * N * (nw + nξ)) :
    m * gD ≤ 2 * M * gη + 4 * M * ε ^ 2 * N ^ 2 * (gs + gw + gξ) := by
  have hsq : nD ^ 2 ≤ 2 * nη ^ 2 + 4 * ε ^ 2 * N ^ 2 * (nw ^ 2 + nξ ^ 2) := by
    have h₁ := pow_le_pow_left₀ hnD hD 2
    have h₂ : (nw + nξ) ^ 2 ≤ 2 * (nw ^ 2 + nξ ^ 2) := by nlinarith [sq_nonneg (nw - nξ)]
    calc nD ^ 2 ≤ (nη + ε * N * (nw + nξ)) ^ 2 := h₁
      _ ≤ 2 * nη ^ 2 + 2 * (ε * N) ^ 2 * (nw + nξ) ^ 2 := by
        nlinarith [sq_nonneg (nη - ε * N * (nw + nξ))]
      _ ≤ 2 * nη ^ 2 + 2 * (ε * N) ^ 2 * (2 * (nw ^ 2 + nξ ^ 2)) := by gcongr
      _ = _ := by ring
  have hgs₀ : 0 ≤ gs := (mul_nonneg hm (sq_nonneg ns)).trans hgs
  calc m * gD ≤ m * (M * nD ^ 2) := by gcongr
    _ ≤ m * (M * (2 * nη ^ 2 + 4 * ε ^ 2 * N ^ 2 * (nw ^ 2 + nξ ^ 2))) := by gcongr
    _ = 2 * M * (m * nη ^ 2) + 4 * M * ε ^ 2 * N ^ 2 * (m * nw ^ 2 + m * nξ ^ 2) := by ring
    _ ≤ 2 * M * gη + 4 * M * ε ^ 2 * N ^ 2 * (gw + gξ) := by gcongr
    _ ≤ _ := by gcongr; linarith

/-- The absorption step behind
{forward}`exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le`, for
numbers: if $`q \le C_0 d`, $`m d \le 2 M e + k q` and $`C_0 k \le m / 2` with $`q \ge 0`, then
$`q \le (4 C_0 M / m) e`. -/
private theorem le_div_mul_of_le_mul_of_mul_le {m M C₀ k q d e : ℝ} (hm : 0 < m)
    (hC₀ : 0 ≤ C₀) (hq : 0 ≤ q) (hqd : q ≤ C₀ * d) (hd : m * d ≤ 2 * M * e + k * q)
    (hk : C₀ * k ≤ m / 2) : q ≤ 4 * C₀ * M / m * e := by
  have h₁ : m * q ≤ C₀ * (m * d) := by nlinarith
  have h₂ : C₀ * (m * d) ≤ C₀ * (2 * M * e) + C₀ * k * q := by nlinarith
  have h₃ : C₀ * k * q ≤ m / 2 * q := mul_le_mul_of_nonneg_right hk hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith

/-- *The cylinder estimate persists under small perturbations of the operator.* Let each $`J_t` be
{lean}`ω`-tame and depend continuously on $`t`, and let {lean}`S` be continuous. For every
$`C_0 \ge 0` there are $`\varepsilon > 0` and $`C \ge 0` with the following property. Let $`\xi` be
a $`C^1` map satisfying the cylinder estimate with constant {lean}`C₀` over $`[a, b] \times [0, 1]`,
as {name}`exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator` provides at a
nondegenerate orbit, and let $`\eta` be continuous on that rectangle and differ there from the
stationary cylinder operator $`D \xi = \partial_s \xi + J_t (\partial_t \xi - S_t \xi)` by at most
$`\varepsilon (\|\partial t \xi\| + \|\xi\|)`. Then $`\eta` controls the same quantity:

$`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S \xi, \partial_t \xi - S \xi) + g(\xi, \xi)) \le C \int g(\eta, \eta)`

over $`[a, b] \times [0, 1]`, for $`g_t = \omega(\cdot, J_t \cdot)`. The constants depend only on
{lean}`C₀`, {lean}`J` and {lean}`S`, not on $`a`, $`b`, $`\xi` or $`\eta`. -/
theorem exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le
    (hJ : ∀ t, ω.Tames (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hSc : Continuous S)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε > 0, ∃ C, 0 ≤ C ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 1 ξ → ∀ ⦃a b : ℝ⦄,
      ∫ z in Icc a b ×ˢ Icc 0 1,
          ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
              (fderiv ℝ ξ z stdComplexLineReal) +
            ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
              (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
            ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
        C₀ * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
          (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) →
      ∀ ⦃η : ℝ × ℝ → V⦄, ContinuousOn η (Icc a b ×ˢ Icc 0 1) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖η z - stationaryCylinderOperator J S ξ z‖ ≤
        ε * (‖fderiv ℝ ξ z stdComplexLineImag‖ + ‖ξ z‖)) →
      ∫ z in Icc a b ×ˢ Icc 0 1,
          ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
              (fderiv ℝ ξ z stdComplexLineReal) +
            ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
              (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
            ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
        C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (η z) (η z) := by
  have he : Continuous fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap :=
    continuous_clm_apply.2 fun v ↦ by
      simpa [Function.comp_def] using hJc.comp (continuous_id.prodMk continuous_const)
  -- Over `t ∈ [0, 1]`, `m ‖v‖² ≤ g_t(v, v) ≤ M ‖v‖²` and `‖S_t‖ ≤ N - 1`.
  obtain ⟨m, hm, M, hM, hmM⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) he.continuousOn fun t _ ↦ hJ t
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hSc.continuousOn
  set N := |B| + 1 with hN
  -- The choice of `ε` makes `4 C₀ M ε² N² ≤ m / 2`, so the perturbation is absorbed.
  set κ := 8 * C₀ * M * N ^ 2 / m with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set ε := 1 / (κ + 1) with hε
  have habs : C₀ * (4 * M * ε ^ 2 * N ^ 2) ≤ m / 2 := by
    have h : ε ^ 2 * κ ≤ 1 := by
      rw [hε, div_pow, one_pow, ← mul_div_right_comm, one_mul, div_le_one (by positivity)]
      nlinarith
    rw [hκ, mul_div_assoc', div_le_one hm] at h
    nlinarith
  refine ⟨ε, by positivity, 4 * C₀ * M / m, by positivity,
    fun ξ hξ a b hest η hη hclose ↦ ?_⟩
  have hR : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hQi : IntegrableOn (fun z : ℝ × ℝ ↦
      (ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
          (fderiv ℝ ξ z stdComplexLineReal) +
        ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
          (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
        ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) (Icc a b ×ˢ Icc 0 1) :=
    ((continuous_associatedBilinForm_add_apply_self (ω := ω) hJc hSc hξ).add
    (continuous_associatedBilinForm_apply_self (ω := ω) hJc hξ.continuous)).continuousOn
    |>.integrableOn_compact (μ := volume) hR
  have hDc := continuous_stationaryCylinderOperator he hSc hξ
  have hdi := (continuous_associatedBilinForm_apply_self (ω := ω) hJc hDc).continuousOn
    |>.integrableOn_compact (μ := volume) hR
  have hηi : IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2) (η z) (η z))
      (Icc a b ×ˢ Icc 0 1) :=
    (ω.continuousOn_apply_comp hη (hJc.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hη))).integrableOn_compact hR
  -- Integrate the pointwise comparison `m g(D ξ) ≤ 2 M g(η) + 4 M ε² N² Q` over the rectangle.
  refine le_div_mul_of_le_mul_of_mul_le hm hC₀ (setIntegral_nonneg hR.measurableSet
    fun z ⟨_, ht⟩ ↦ ?_) hest ?_ habs
  · have h := fun v ↦ (hmM z.2 ht v).1
    nlinarith [h (fderiv ℝ ξ z stdComplexLineReal),
      h (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)), h (ξ z)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hηi.const_mul _) (hQi.const_mul _)]
  refine setIntegral_mono_on (hdi.const_mul _) ((hηi.const_mul _).add (hQi.const_mul _))
    hR.measurableSet fun z ⟨hs, ht⟩ ↦ ?_
  -- `‖∂t ξ‖ + ‖ξ‖ ≤ N (‖∂t ξ - S ξ‖ + ‖ξ‖)`, since `‖S_t‖ ≤ |B|`.
  have hdt : ‖fderiv ℝ ξ z stdComplexLineImag‖ + ‖ξ z‖ ≤
      N * (‖fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)‖ + ‖ξ z‖) := by
    have h₁ : ‖S z.2 (ξ z)‖ ≤ |B| * ‖ξ z‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by gcongr; exact (hB z.2 ht).trans (le_abs_self B))
    have h₂ := norm_le_norm_add_norm_sub' (fderiv ℝ ξ z stdComplexLineImag) (S z.2 (ξ z))
    rw [hN]
    nlinarith [mul_nonneg (abs_nonneg B) (norm_nonneg
      (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)))]
  have hD : ‖stationaryCylinderOperator J S ξ z‖ ≤ ‖η z‖ +
      ε * N * (‖fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)‖ + ‖ξ z‖) := by
    have h := norm_le_norm_add_norm_sub' (stationaryCylinderOperator J S ξ z) (η z)
    rw [norm_sub_rev] at h
    nlinarith [hclose z ⟨hs, ht⟩, mul_le_mul_of_nonneg_left hdt (le_of_lt (by positivity : 0 < ε))]
  have := mul_le_of_norm_le_add hM hm.le (norm_nonneg _)
    (hmM z.2 ht _).2 (hmM z.2 ht (η z)).1 (hmM z.2 ht (fderiv ℝ ξ z stdComplexLineReal)).1
    (hmM z.2 ht _).1 (hmM z.2 ht (ξ z)).1 hD
  simpa only [mul_add, add_assoc] using this

/-- *The weighted cylinder estimate.* Under the hypotheses of
{name}`exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`, for every weight
$`\delta` close enough to $`0` there is a constant $`C \ge 0` such that for every $`C^2` map $`\xi`
of period one in $`t` and every $`a \le b` with $`\xi` vanishing on the slices $`s = a` and
$`s = b`,

$`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S_\delta \xi, \partial_t \xi - S_\delta \xi) + g(\xi, \xi)) \le C \int g((D - \delta) \xi, (D - \delta) \xi)`

over $`[a, b] \times [0, 1]`, where $`S_{\delta} = S_t - \delta J_t` is the linearized field of the
weighted operator $`D - \delta` ({name}`stationaryCylinderOperator_sub_smul`), whose return map
stays nondegenerate for small $`\delta`
({name}`eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero`). The constant does not depend on
$`a`, $`b` or $`\xi`. -/
theorem eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ t, ξ (a, t) = 0) →
      (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag -
                  (S z.2 - δ • LinearMap.toContinuousLinearMap (J z.2).toLinearMap) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  (S z.2 - δ • LinearMap.toContinuousLinearMap (J z.2).toLinearMap) (ξ z))) +
              ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (stationaryCylinderOperator J S ξ z - δ • ξ z)
            (stationaryCylinderOperator J S ξ z - δ • ξ z) := by
  have hJo : Continuous fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap :=
    continuous_clm_apply.2 fun v ↦ by
      simpa [Function.comp_def] using hJc.comp (continuous_id.prodMk continuous_const)
  filter_upwards [eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero hSc
    (AlmostComplexStructure.continuous_iff.2 hJo) hdet] with δ hdetδ
  obtain ⟨C, hC, hest⟩ := exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator
    hJ hJc (fun t ↦ sub_smul_apply_add_apply_eq_zero (hJ t).invariant (hS t) δ)
    (hSc.sub (hJo.const_smul δ)) hdetδ
  refine ⟨C, hC, fun ξ hξ hper a b hab ha hb ↦ ?_⟩
  simp only [← stationaryCylinderOperator_sub_smul]
  exact hest hξ hper hab ha hb

/-- *The energy density under the exponential weight.* For a compatible {lean}`J₀` with metric
$`g = \omega(\cdot, J_0 \cdot)` and any {lean}`T`, the $`e^{2 \delta s}`-weighted energy density of
{lean}`η` at {lean}`z` is at most $`2 + 4 \delta^2` times the energy density of
$`\xi = e^{\delta s} \eta` for the shifted field $`T - \delta J_0`: one has
$`e^{\delta s} \partial s \eta = \partial s \xi - \delta \xi` and
$`e^{\delta s} (\partial t \eta - T \eta) = (\partial t \xi - (T - \delta J_0) \xi) - \delta J_0 \xi`.
-/
theorem exp_mul_associatedBilinForm_le {J₀ : AlmostComplexStructure V} (hJ₀ : ω.Compatible J₀)
    (T : V →L[ℝ] V) (δ : ℝ) {η : ℝ × ℝ → V} {z : ℝ × ℝ} (hη : DifferentiableAt ℝ η z) :
    Real.exp (2 * δ * z.1) * ((ω.associatedBilinForm J₀ (fderiv ℝ η z stdComplexLineReal)
          (fderiv ℝ η z stdComplexLineReal) +
        ω.associatedBilinForm J₀ (fderiv ℝ η z stdComplexLineImag - T (η z))
          (fderiv ℝ η z stdComplexLineImag - T (η z))) +
        ω.associatedBilinForm J₀ (η z) (η z)) ≤
      (2 + 4 * δ ^ 2) *
        ((ω.associatedBilinForm J₀
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineReal)
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineReal) +
          ω.associatedBilinForm J₀
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineImag -
              (T - δ • J₀.toLinearMap.toContinuousLinearMap) (Real.exp (δ * z.1) • η z))
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineImag -
              (T - δ • J₀.toLinearMap.toContinuousLinearMap) (Real.exp (δ * z.1) • η z))) +
          ω.associatedBilinForm J₀ (Real.exp (δ * z.1) • η z) (Real.exp (δ * z.1) • η z)) := by
  set e := Real.exp (δ * z.1)
  have hd := fderiv_exp_smul_apply (φ := fun w : ℝ × ℝ ↦ δ * w.1)
    ((hasFDerivAt_fst (p := z)).const_smul δ) hη
  -- The derivatives of `ξ = e^{δ s} η` in terms of those of `η`.
  have hs : fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineReal =
      e • fderiv ℝ η z stdComplexLineReal + δ • (e • η z) := by
    simp only [hd, smul_apply, ContinuousLinearMap.coe_fst', stdComplexLineReal_fst, smul_eq_mul,
      mul_one]
    module
  have ht : fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineImag -
      (T - δ • J₀.toLinearMap.toContinuousLinearMap) (e • η z) =
      e • (fderiv ℝ η z stdComplexLineImag - T (η z)) + δ • J₀ (e • η z) := by
    simp only [hd, smul_apply, ContinuousLinearMap.coe_fst', stdComplexLineImag_fst, smul_eq_mul,
      mul_zero, zero_smul, add_zero, sub_apply, LinearMap.coe_toContinuousLinearMap', map_smul]
    module
  have hexp : Real.exp (2 * δ * z.1) = e * e := by
    rw [← Real.exp_add]
    ring_nf
  rw [hs, ht, hexp]
  have h := hJ₀.associatedBilinForm_add_add_le δ (e • fderiv ℝ η z stdComplexLineReal) (e • η z)
    (e • (fderiv ℝ η z stdComplexLineImag - T (η z)))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h ⊢
  linarith

/-- *The weighted energy under the exponential weight.* The integrated form of
{name}`exp_mul_associatedBilinForm_le` over a compact set {lean}`R` of the cylinder: for compatible
$`J_t` depending continuously on $`t` and continuous {lean}`S`, the $`e^{2 \delta s}`-weighted
energy of a $`C^1` map {lean}`η` is at most $`2 + 4 \delta^2` times the energy of
$`e^{\delta s} \eta` for the shifted field $`S_t - \delta J_t`. -/
theorem setIntegral_exp_mul_associatedBilinForm_le (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) (hSc : Continuous S) (δ : ℝ)
    {η : ℝ × ℝ → V} (hη : ContDiff ℝ 1 η) {R : Set (ℝ × ℝ)} (hR : IsCompact R) :
    ∫ z in R, Real.exp (2 * δ * z.1) *
        ((ω.associatedBilinForm (J z.2) (fderiv ℝ η z stdComplexLineReal)
            (fderiv ℝ η z stdComplexLineReal) +
          ω.associatedBilinForm (J z.2) (fderiv ℝ η z stdComplexLineImag - S z.2 (η z))
            (fderiv ℝ η z stdComplexLineImag - S z.2 (η z))) +
          ω.associatedBilinForm (J z.2) (η z) (η z)) ≤
      (2 + 4 * δ ^ 2) * ∫ z in R,
        ((ω.associatedBilinForm (J z.2)
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineReal)
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineReal) +
          ω.associatedBilinForm (J z.2)
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineImag -
              (S z.2 - δ • (J z.2).toLinearMap.toContinuousLinearMap) (Real.exp (δ * z.1) • η z))
            (fderiv ℝ (fun w ↦ Real.exp (δ * w.1) • η w) z stdComplexLineImag -
              (S z.2 - δ • (J z.2).toLinearMap.toContinuousLinearMap) (Real.exp (δ * z.1) • η z))) +
          ω.associatedBilinForm (J z.2) (Real.exp (δ * z.1) • η z) (Real.exp (δ * z.1) • η z)) := by
  have hJo : Continuous fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap :=
    continuous_clm_apply.2 fun v ↦ by
      simpa [Function.comp_def] using hJc.comp (continuous_id.prodMk continuous_const)
  have hξ : ContDiff ℝ 1 fun w : ℝ × ℝ ↦ Real.exp (δ * w.1) • η w :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul hη
  have hL := ((Real.continuous_exp.comp ((continuous_const (y := 2 * δ)).mul continuous_fst)).mul
    ((continuous_associatedBilinForm_add_apply_self (ω := ω) hJc hSc hη).add
      (continuous_associatedBilinForm_apply_self (ω := ω) hJc hη.continuous))).continuousOn
    |>.integrableOn_compact (μ := volume) hR
  have hQ := ((continuous_associatedBilinForm_add_apply_self (ω := ω) hJc
    (hSc.sub (hJo.const_smul δ)) hξ).add
      (continuous_associatedBilinForm_apply_self (ω := ω) hJc hξ.continuous)).continuousOn
    |>.integrableOn_compact (μ := volume) hR
  rw [← integral_const_mul]
  exact setIntegral_mono_on hL (hQ.const_mul (2 + 4 * δ ^ 2)) hR.measurableSet
    fun z _ ↦ exp_mul_associatedBilinForm_le (hJ z.2) _ δ (hη.differentiable one_ne_zero z)

end Floer

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The cylinder estimate at a nondegenerate Hamiltonian orbit.* Let {lean}`x` be an orbit of a
jointly $`C^2` time-dependent Hamiltonian {lean}`H` whose suspended vector field is globally
Lipschitz, with $`x(0)` a nondegenerate fixed point of the time-one map, as for a nondegenerate
one-periodic orbit of a one-periodic Hamiltonian, and let $`J_t` be {lean}`ω`-compatible complex
structures depending continuously on $`t`. Then the stationary cylinder operator
$`D \xi = \partial_s \xi + J_t (\partial_t \xi - S_t \xi)` along {lean}`x`, with
$`S_t = dX_{H_t}(x(t))`, satisfies the estimate of
{name}`Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`; the
hypothesis on the return map is
{name}`det_one_sub_dysonSeriesLeft_ne_zero_of_isNondegenerateFixedPt`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → AlmostComplexStructure V} (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (ξ z))) +
              ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (Floer.stationaryCylinderOperator J
              (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z)
            (Floer.stationaryCylinderOperator J
              (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z) := by
  have hSc : Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) :=
    ω.continuous_fderiv_hamiltonianVectorField_comp hH
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
  exact Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator
    (S := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) hJ hJc
    (fun t ↦ ω.apply_fderiv_hamiltonianVectorField_add
      (hH.comp (contDiff_prodMk_right t)).contDiffAt) hSc
    (ω.det_one_sub_dysonSeriesLeft_ne_zero_of_isNondegenerateFixedPt hX hH hx hnd)

/-- *The weighted cylinder estimate at a nondegenerate Hamiltonian orbit.* Under the hypotheses of
{name}`exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`, for every weight
$`\delta` close enough to $`0` the weighted operator $`D - \delta` along {lean}`x` satisfies the
estimate of
{name}`Floer.eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul`
for $`S_t = dX_{H_t}(x(t))`: there is a constant $`C \ge 0` such that every $`C^2` map $`\xi` of
period one in $`t`, vanishing on two slices $`s = a` and $`s = b`, satisfies

$`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S_\delta \xi, \partial_t \xi - S_\delta \xi) + g(\xi, \xi)) \le C \int g((D - \delta) \xi, (D - \delta) \xi)`

over $`[a, b] \times [0, 1]`, with $`S_{\delta} = S_t - \delta J_t` and
$`g_t = \omega(\cdot, J_t \cdot)`. -/
theorem eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → AlmostComplexStructure V} (hJ : ∀ t, ω.Compatible (J t))
    (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ t, ξ (a, t) = 0) →
      (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • LinearMap.toContinuousLinearMap (J z.2).toLinearMap) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • LinearMap.toContinuousLinearMap (J z.2).toLinearMap) (ξ z))) +
              ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (Floer.stationaryCylinderOperator J
              (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z - δ • ξ z)
            (Floer.stationaryCylinderOperator J
              (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z - δ • ξ z) :=
  Floer.eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul
    (S := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) hJ hJc
    (fun t ↦ ω.apply_fderiv_hamiltonianVectorField_add
      (hH.comp (contDiff_prodMk_right t)).contDiffAt)
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt))
    (ω.det_one_sub_dysonSeriesLeft_ne_zero_of_isNondegenerateFixedPt hX hH hx hnd)

/-- *From the norms $`\omega(\cdot, J_0(t) \cdot)` to the norm of {lean}`V`.* Let $`J_0(t)` be
{lean}`ω`-tame complex structures and $`S(t)` linear maps, both continuous in $`t`. Then there is a
constant $`k \ge 0` with the following property. If a $`C^1` map $`\xi` and a map $`\eta` continuous
on $`[a, b] \times [0, 1]` satisfy

$`\int (g(\partial_s \xi, \partial_s \xi) + g(\partial_t \xi - S \xi, \partial_t \xi - S \xi) + g(\xi, \xi)) \le C \int g(\eta, \eta)`

over $`[a, b] \times [0, 1]`, for $`g_t = \omega(\cdot, J_0(t) \cdot)` and a constant $`C \ge 0`,
then $`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le k C \int \|\eta\|^2` over
the same rectangle. This turns the estimates of stationary cylinder operators and their
perturbations, stated in the norms $`g_t`, into estimates in the norm of {lean}`V`. -/
theorem exists_forall_setIntegral_le_mul_mul_setIntegral_norm_sq_of_le (ω : SymplecticForm V)
    {J₀ : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V} (hJ₀ : ∀ t, ω.Tames (J₀ t))
    (hJ₀c : Continuous fun t ↦ (J₀ t).toLinearMap.toContinuousLinearMap) (hSc : Continuous S) :
    ∃ k, 0 ≤ k ∧ ∀ ⦃ξ η : ℝ × ℝ → V⦄ ⦃a b C : ℝ⦄, ContDiff ℝ 1 ξ →
      ContinuousOn η (Icc a b ×ˢ Icc 0 1) → 0 ≤ C →
      ∫ z in Icc a b ×ˢ Icc 0 1,
          ((ω.associatedBilinForm (J₀ z.2) (fderiv ℝ ξ z stdComplexLineReal)
              (fderiv ℝ ξ z stdComplexLineReal) +
            ω.associatedBilinForm (J₀ z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
              (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
            ω.associatedBilinForm (J₀ z.2) (ξ z) (ξ z)) ≤
        C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J₀ z.2) (η z) (η z) →
      ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
        k * C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖η z‖ ^ 2 := by
  -- The inner products `g_t` are uniformly equivalent to the norm, and `‖S_t‖ ≤ m`, for
  -- `t ∈ [0, 1]`.
  obtain ⟨a₀, ha₀, b₀, hb₀, hg⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hJ₀c.continuousOn fun t _ ↦ hJ₀ t
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hSc.continuousOn
  set k₁ := (2 + 2 * m ^ 2) / a₀
  refine ⟨k₁ * b₀, by positivity, fun ξ η a b C hξ hη hC hest ↦ ?_⟩
  have hrect := isCompact_Icc (a := a) (b := b) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hmeas : MeasurableSet (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hJzc : ContinuousOn (fun z : ℝ × ℝ ↦ (J₀ z.2).toLinearMap.toContinuousLinearMap)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) := (hJ₀c.comp continuous_snd).continuousOn
  have hdξ := hξ.continuous_fderiv one_ne_zero
  have hξc := hξ.continuous
  -- The energy density of `ξ` in the inner products `g_t`.
  set G : ℝ × ℝ → ℝ := fun z ↦
    (ω.associatedBilinForm (J₀ z.2) (fderiv ℝ ξ z stdComplexLineReal)
        (fderiv ℝ ξ z stdComplexLineReal) +
      ω.associatedBilinForm (J₀ z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
        (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) +
      ω.associatedBilinForm (J₀ z.2) (ξ z) (ξ z)
  have hG : ContinuousOn G (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
    have hSz : Continuous fun z : ℝ × ℝ ↦ fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z) := by
      have : Continuous fun z : ℝ × ℝ ↦ S z.2 := hSc.comp continuous_snd
      fun_prop
    exact ((ω.continuousOn_associatedBilinForm_apply_self hJzc
      (hdξ.clm_apply continuous_const).continuousOn).add
      (ω.continuousOn_associatedBilinForm_apply_self hJzc hSz.continuousOn)).add
      (ω.continuousOn_associatedBilinForm_apply_self hJzc hξc.continuousOn)
  calc _ ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, k₁ * G z :=
        setIntegral_mono_on (ContinuousOn.integrableOn_compact hrect (by fun_prop))
          ((hG.integrableOn_compact hrect).const_mul k₁) hmeas fun z hz ↦
            norm_sq_add_norm_sq_add_norm_sq_le ha₀ (fun w ↦ (hg z.2 hz.2 w).1) (hm z.2 hz.2) _ _ _
    _ = k₁ * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, G z := integral_const_mul _ _
    _ ≤ k₁ * (C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, b₀ * ‖η z‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hest.trans (mul_le_mul_of_nonneg_left ?_ hC))
          (by positivity)
        exact setIntegral_mono_on
          ((ω.continuousOn_associatedBilinForm_apply_self hJzc hη).integrableOn_compact
            (μ := volume) hrect)
          ((hη.norm.pow 2).integrableOn_compact (μ := volume) hrect |>.const_mul b₀) hmeas
          fun z hz ↦ (hg z.2 hz.2 _).2
    _ = _ := by
        rw [integral_const_mul]
        ring

end SymplecticForm

end TauCeti
