/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import scripts.DocRoles

set_option doc.verso true

/-!
# Decay of the mean oscillation of the Hessian for constant coefficients

Let $`A` be a constant coefficient matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi`, $`0 < \lambda`,
and let $`u \in W^{2,p}(\Omega)`, $`1 \le p \le \infty`, be a strong solution of the homogeneous
equation

$`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` almost everywhere on an open set
$`\Omega \subseteq \mathbb{R}^n`.

This file shows that $`u` agrees almost everywhere with a smooth function $`g` solving the equation
classically on $`\Omega`
({forward}`TauCeti.PDE.exists_contDiffOn_ae_eq_and_sum_smul_fderiv_fderiv_eq_zero`), and that the
$`L^1` mean oscillation of its weak Hessian $`D^2u` decays on concentric balls
$`B_{\rho} \subseteq B_R \subseteq \Omega` one order faster than the volume:

$`\int_{B_\rho} \|D^2u - (D^2u)_\rho\| \le C (\Lambda / \lambda)^{(n + 1) / 2} (\rho / R)^{n + 1} \int_{B_R} \|D^2u - c\|`

for every constant $`c`, with $`C = 2^{3n + 4} (n + 1)` and $`\xi^T A \xi \le \Lambda \|\xi\|^2`
({forward}`TauCeti.PDE.setIntegral_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero`).
In averaged form,
$`\unicode{x2A0D}_{B_\rho} \|D^2u - (D^2u)_\rho\| \le C (\Lambda / \lambda)^{(n + 1) / 2} (\rho / R) \unicode{x2A0D}_{B_R} \|D^2u - c\|`
({forward}`TauCeti.PDE.setAverage_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero`).

No integrability of $`D^2u` beyond $`L^p` with $`p \ge 1` is assumed, and the right-hand side
involves only the $`L^1` norm. Both are the case $`\gamma = 1` of the $`L^{\gamma}` decay below.

The $`L^{\gamma}` mean oscillation decays in the same way for every $`\gamma \ge 1`, in averaged
form:

$`\unicode{x2A0D}_{B_\rho} \|D^2u - (D^2u)_\rho\|^\gamma \le (C (\Lambda / \lambda)^{(n + 1) / 2} \rho / R)^\gamma \unicode{x2A0D}_{B_R} \|D^2u - c\|^\gamma`

with $`C = 2^{3n + 4} (n + 1)`, whenever $`\|D^2u - c\|^{\gamma}` is integrable on $`B_R` (in the
TauCeti.PDE namespace,
{forward (full := TauCeti.PDE.setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero)}`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).
This is the decay of the frozen problem in Krylov's mean oscillation estimates in $`L^{\gamma}`,
which give the $`W^{2,q}` theory with coefficients of vanishing mean oscillation for every
$`q > \gamma`; with $`1 < \gamma < q \le 2` it reaches the range where the solutions need not have
square integrable second derivatives and the $`L^2` decay
({name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.MeanOscillation")}`TauCeti.PDE.setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq`)
does not apply.

## The argument

Only the symmetric part of $`A` enters, and a linear change of variables $`e` with
$`\Delta(\varphi \circ e) = (\sum_{ij} A_{ij} \partial_i\partial_j\varphi) \circ e` for smooth
$`\varphi` ({name}`TauCeti.PDE.exists_continuousLinearEquiv_laplacian_comp_eq`) turns the operator
into the Laplacian.

* *Weyl's lemma.* For a test function $`\varphi` on $`e^{-1}(\Omega)`, the test function
  $`\psi = \varphi \circ e^{-1}` on $`\Omega` has
  $`\Delta\varphi \circ e^{-1} = \sum_{ij} A_{ij} \partial_i\partial_j\psi`, and integrating by
  parts twice
  ({name}`TauCeti.Wkp.integral_sum_smul_fderiv_fderiv_smul_value_eq_sum_mul_inner_iteratedGradient`)
  gives
  $`\int \Delta\varphi \, (u \circ e) \, d(\operatorname{map}_{e^{-1}} \mu) = \int \psi \sum_{ij} A_{ij} \partial_i\partial_j u \, d\mu = 0`;
  the Haar measure the pushforward {name}`MeasureTheory.Measure.map` of $`\mu` under $`e^{-1}`,
  which $`e` carries to $`\mu`, avoids the Jacobian of $`e`. So $`u \circ e` is weakly harmonic,
  hence harmonic up to a null set ({name}`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`).
* *Decay.* The weak Hessian of $`u` is then the classical Hessian $`D^2g` almost everywhere
  ({name}`TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn`). Its composite with $`e` is the
  derivative of the harmonic field $`\nabla g \circ e` followed by $`e^{-1}`, so it is harmonic
  ({name}`InnerProductSpace.HarmonicOnNhd.fderiv`), and the $`L^{\gamma}` decay of harmonic
  functions after a linear change of variables
  ({name}`TauCeti.setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp`) applies, with
  $`\|e^{-1}\| \le \lambda^{-1/2}` and $`\|e\| \le \Lambda^{1/2}`.

## References

* H. Dong, D. Kim, *On the $`L_p`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. 199 (2011), 889–941 (mean oscillation estimates of
  the frozen problem in $`L^q`, $`q > 1`).
* N. V. Krylov, _Lectures on Elliptic and Parabolic Equations in Sobolev Spaces_, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008, Chapter 6.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.1 (reduction of a constant-coefficient operator to the Laplacian).
-/

public section

open InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped ContDiff Distributions Gradient Laplacian Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p : ENNReal} [Fact (1 ≤ p)] {lam Lam : ℝ}

/-- The weak half of Weyl's lemma for $`\sum_{ij} A_{ij} \partial_i\partial_j`: if the linear
automorphism {lean}`e` turns the operator into the Laplacian, then for a strong solution
$`u \in W^{2,p}(\Omega)` of $`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` the composite
$`u \circ e` is weakly harmonic on $`e^{-1}(\Omega)` for the Haar measure the pushforward
{name}`MeasureTheory.Measure.map` of $`\mu` under $`e^{-1}`, which {lean}`e` carries to $`\mu`. -/
private theorem weaklyHarmonicOn_value_comp {e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι}
    (he : ∀ (v : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι), ContDiffAt ℝ 2 v (e y) →
      Δ (v ∘ e) y = ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ v) (e y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (u : Wkp mu Omega p 2)
    (heq : ∀ᵐ x ∂mu.restrict Omega, ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) :
    WeaklyHarmonicOn (mu.map e.symm) ⟨e ⁻¹' Omega, Omega.isOpen.preimage e.continuous⟩
      ((Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) ∘ e) := by
  set f : EuclideanSpace ℝ ι → ℝ := (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ)
  set Omega' : Opens (EuclideanSpace ℝ ι) := ⟨e ⁻¹' Omega, Omega.isOpen.preimage e.continuous⟩
  have hmaps : Set.MapsTo e Omega' Omega := fun _ hy => hy
  have hmp : MeasurePreserving e (mu.map e.symm) mu := e.measurePreserving_map_symm mu
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hf : LocallyIntegrableOn f Omega mu := Wkp.locallyIntegrableOn_value 2 u
  refine weaklyHarmonicOn_iff.2 ⟨?_, fun φ => ?_⟩
  · refine (locallyIntegrableOn_iff Omega'.isOpen.isLocallyClosed).2 fun K hKΩ hK => ?_
    have hK' : IntegrableOn f (e '' K) mu :=
      hf.integrableOn_compact_subset (Set.image_subset_iff.2 hKΩ) (hK.image e.continuous)
    simpa [Set.preimage_image_eq K e.injective] using
      (hmp.integrableOn_comp_preimage hemb (f := f) (s := e '' K)).2 hK'
  set ψ : 𝓓(Omega, ℝ) := ContinuousLinearEquiv.transportTestFunction ℝ e hmaps φ
  have hψe : (ψ : EuclideanSpace ℝ ι → ℝ) ∘ e = φ := funext fun y => by simp [ψ]
  -- `Δφ ∘ e⁻¹` is the operator applied to the test function `ψ = φ ∘ e⁻¹` on `Ω`.
  have hΔ : ∀ x, Δ (φ : EuclideanSpace ℝ ι → ℝ) (e.symm x) =
      ∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ ι → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun x => by
    have h := he ψ (e.symm x) (ψ.contDiff.contDiffAt.of_le (by simp))
    rwa [hψe, ContinuousLinearEquiv.apply_symm_apply] at h
  calc ∫ y, Δ (φ : EuclideanSpace ℝ ι → ℝ) y • (f ∘ e) y ∂(mu.map e.symm)
      = ∫ x, Δ (φ : EuclideanSpace ℝ ι → ℝ) (e.symm x) • f x ∂mu := by
        simpa using
          hmp.integral_comp hemb fun x => Δ (φ : EuclideanSpace ℝ ι → ℝ) (e.symm x) • f x
    _ = ∫ x, (ψ : EuclideanSpace ℝ ι → ℝ) x • ∑ i, ∑ j, A i j *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ∂mu := by
        simp_rw [hΔ]
        exact Wkp.integral_sum_smul_fderiv_fderiv_smul_value_eq_sum_mul_inner_iteratedGradient A
          (fun i => EuclideanSpace.single i 1) u ψ
    _ = 0 := by
        rw [← setIntegral_smul_eq_integral_smul]
        exact (integral_congr_ae (g := fun _ => (0 : ℝ))
          (heq.mono fun x hx => by simp [hx])).trans (by simp)

/-- *Strong solutions of constant-coefficient equations are smooth.* Let {lean}`A` be a square
matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi`, $`0 < \lambda`, and let $`u \in W^{2,p}(\Omega)`
solve $`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` almost everywhere on the open set $`\Omega`,
with $`\partial_i\partial_j u = \langle D^2u \, e_i, e_j \rangle` the entries of the weak Hessian.
Then {lean}`u` agrees almost everywhere on $`\Omega` with a function $`g` that is smooth on
$`\Omega` and solves $`\sum_{ij} A_{ij} \partial_i\partial_j g = 0` classically there. This is
Weyl's lemma for the operator $`\sum_{ij} A_{ij} \partial_i\partial_j`, for strong solutions in
$`W^{2,p}` with any $`p \ge 1`. -/
theorem exists_contDiffOn_ae_eq_and_sum_smul_fderiv_fderiv_eq_zero (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (u : Wkp mu Omega p 2)
    (heq : ∀ᵐ x ∂mu.restrict Omega, ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] g ∧
      ∀ x ∈ Omega, ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
  -- The operator is the Laplacian in the coordinates given by a linear automorphism `e`; an upper
  -- bound on the quadratic form, which `e` requires, is the norm of the attached bilinear form.
  have hA' := toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A
  obtain ⟨e, -, -, -, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA hA'
  have hmp : MeasurePreserving e (mu.map e.symm) mu := e.measurePreserving_map_symm mu
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  -- Weyl's lemma gives a harmonic `h` with `u ∘ e = h` almost everywhere; then `g = h ∘ e⁻¹`.
  obtain ⟨h, hh, hfh⟩ := (weaklyHarmonicOn_value_comp he u heq).exists_harmonicOnNhd_ae_eq
  -- Name the representative of `u`, so that the measure in its type can be rewritten.
  set f : EuclideanSpace ℝ ι → ℝ := (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ)
  have hmem : ∀ x ∈ Omega, e.symm x ∈ e ⁻¹' (Omega : Set (EuclideanSpace ℝ ι)) := fun x hx => by
    simpa using hx
  have han : ∀ x ∈ Omega, AnalyticAt ℝ (h ∘ e.symm) x := fun x hx =>
    (hh _ (hmem x hx)).analyticAt.comp
      ((e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).analyticAt x)
  refine ⟨h ∘ e.symm, fun x hx => (han x hx).contDiffAt.contDiffWithinAt, ?_, fun x hx => ?_⟩
  · rw [Filter.EventuallyEq, ← (hmp.restrict_preimage_emb hemb Omega).map_eq, hemb.ae_map_iff]
    filter_upwards [hfh] with y hy
    simpa using hy
  · have hcd : ContDiffAt ℝ 2 (h ∘ e.symm) (e (e.symm x)) := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (han x hx).contDiffAt
    have hΔ := he (h ∘ e.symm) (e.symm x) hcd
    have hcomp : (h ∘ e.symm) ∘ e = h := funext fun y => by simp
    rw [hcomp, ContinuousLinearEquiv.apply_symm_apply, (hh _ (hmem x hx)).2.eq_of_nhds] at hΔ
    exact hΔ.symm

/-- *The Hessian of a constant-coefficient solution is harmonic after a change of variables.* If
$`u \in W^{2,p}(\Omega)` solves $`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` almost everywhere on
$`B_R = \operatorname{ball}(x_0, R) \subseteq \Omega`, then its weak Hessian agrees almost
everywhere on $`B_R` with a field $`H` such that $`H \circ e` is harmonic on $`e^{-1}(B_R)`, for a
linear automorphism $`e` with $`\|e^{-1} x\| \le \lambda^{-1/2} \|x\|` and
$`\|e y\| \le \Lambda^{1/2} \|y\|`: $`H` is the Hessian of the smooth representative of {lean}`u`.
-/
private theorem exists_harmonicOnNhd_comp_and_iteratedGradient_ae_eq (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {R : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) :
    ∃ (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
      (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι),
      (∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖) ∧ (∀ y, ‖e y‖ ≤ √Lam * ‖y‖) ∧
        HarmonicOnNhd (H ∘ e) (e ⁻¹' ball x₀ R) ∧
          Wkp.iteratedGradient 1 u =ᵐ[mu.restrict (ball x₀ R)] H := by
  -- Restrict `u` to `B_R`, where the equation holds, and take its smooth representative `g`.
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hHB : Wkp.iteratedGradient 1 (Wkp.restrictL hB 2 u)
      =ᵐ[mu.restrict (ball x₀ R)] Wkp.iteratedGradient 1 u :=
    Wkp.iteratedGradient_restrictL_ae hB 1 u
  have heqB : ∀ᵐ x ∂mu.restrict (B : Set (EuclideanSpace ℝ ι)), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 (Wkp.restrictL hB 2 u) x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = 0 := by
    filter_upwards [heq, hHB] with x hx h
    rw [h]
    exact hx
  obtain ⟨g, hg, hval, hLg⟩ :=
    exists_contDiffOn_ae_eq_and_sum_smul_fderiv_fderiv_eq_zero hlam hA _ heqB
  have hg2 : ContDiffOn ℝ 2 g (ball x₀ R) := hg.of_le (by simp)
  -- The weak Hessian is the classical Hessian `D²g = D(∇g)` almost everywhere on `B_R`.
  have hU : Wkp.iteratedGradient 1 u =ᵐ[mu.restrict (ball x₀ R)] fderiv ℝ (∇ g) := by
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 _ (hg.of_le (by simp)) hval, hHB]
      with x hx hx'
    rw [← hx', hx, iteratedGradientChain_succ, iteratedGradientChain_zero]
  -- After the change of variables `e`, the Hessian of `g` becomes harmonic: it is the derivative of
  -- the harmonic field `∇g ∘ e`, followed by `e⁻¹`.
  obtain ⟨e, -, hae, hbe, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA hA'
  have hW := harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero he isOpen_ball hg2 hLg
  set M : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip
      (e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  have hUe : HarmonicOnNhd (fderiv ℝ (∇ g) ∘ e) (e ⁻¹' ball x₀ R) := by
    convert hW.fderiv.comp_CLM M using 1
    funext y
    ext v
    simp [M, e.comp_right_fderiv]
  exact ⟨_, e, hae, hbe, hUe, hU⟩

/-- *Decay of the $`L^{\gamma}` mean oscillation of the Hessian for constant coefficients.* Let
{lean}`A` be a square matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and
$`0 < \lambda`, and let $`u \in W^{2,p}(\Omega)`, $`p \ge 1`, solve
$`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` almost everywhere on a ball
$`B_R = \operatorname{ball}(x_0, R) \subseteq \Omega \subseteq \mathbb{R}^n`. Let $`1 \le \gamma`
and let {lean}`c` be a constant with $`\|D^2u - c\|^{\gamma}` integrable on $`B_R`. Then for every
$`0 \le \rho \le R`,

$`\unicode{x2A0D}_{B_\rho} \|D^2u - (D^2u)_\rho\|^\gamma \le (C (\Lambda / \lambda)^{(n + 1) / 2} \rho / R)^\gamma \unicode{x2A0D}_{B_R} \|D^2u - c\|^\gamma`
with $`C = 2^{3n + 4} (n + 1)`,

where $`(D^2u)_{\rho}` is the average of $`D^2u` over $`B_{\rho}`. The constant depends only on $`n`
and the ellipticity ratio $`\Lambda / \lambda`. For $`1 < \gamma < 2` this is the decay of the
frozen problem in the mean oscillation estimates in $`L^{\gamma}` behind the $`W^{2,q}` theory for
coefficients of small mean oscillation in the range $`1 < q \le 2`. -/
theorem setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {ρ R γ : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (hγ : 1 ≤ γ) {c : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hint : IntegrableOn (fun x ↦ ‖Wkp.iteratedGradient 1 u x - c‖ ^ γ) (ball x₀ R) mu)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y ∂mu‖ ^ γ ∂mu ≤
      (2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) *
          √(Lam / lam) ^ (Fintype.card ι + 1) * (ρ / R)) ^ γ *
        ⨍ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ^ γ ∂mu := by
  obtain ⟨H, e, hae, hbe, hUe, hU⟩ :=
    exists_harmonicOnNhd_comp_and_iteratedGradient_ae_eq hlam hA hA' u hball heq
  have hint' : IntegrableOn (fun x ↦ ‖H x - c‖ ^ γ) (ball x₀ R) mu :=
    hint.congr (hU.mono fun x hx ↦ by simp only [hx])
  have hdec := setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp e hae hbe
    (by positivity) hUe hγ hint' hρ hρR
  rw [finrank_euclideanSpace, inv_mul_eq_div, ← Real.sqrt_div' _ hlam.le] at hdec
  have hUρ := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) hU
  have hL : ⨍ x in ball x₀ ρ, ‖Wkp.iteratedGradient 1 u x -
        ⨍ y in ball x₀ ρ, H y ∂mu‖ ^ γ ∂mu =
      ⨍ x in ball x₀ ρ, ‖H x - ⨍ y in ball x₀ ρ, H y ∂mu‖ ^ γ ∂mu :=
    average_congr (hUρ.mono fun x hx ↦ by simp only [hx])
  have hR : ⨍ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ^ γ ∂mu =
      ⨍ x in ball x₀ R, ‖H x - c‖ ^ γ ∂mu :=
    average_congr (hU.mono fun x hx ↦ by simp only [hx])
  rwa [average_congr hUρ, hL, hR]

/-- *Decay of the mean oscillation of the Hessian for constant coefficients, averaged form.* Let
{lean}`A` be a square matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and
$`0 < \lambda`, and let $`u \in W^{2,p}(\Omega)`, $`p \ge 1`, solve
$`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` almost everywhere on a ball
$`B_R = \operatorname{ball}(x_0, R) \subseteq \Omega \subseteq \mathbb{R}^n`. Then for every
constant {lean}`c` and every $`0 \le \rho \le R`,

$`\unicode{x2A0D}_{B_\rho} \|D^2u - (D^2u)_\rho\| \le C (\Lambda / \lambda)^{(n + 1) / 2} (\rho / R) \unicode{x2A0D}_{B_R} \|D^2u - c\|`
with $`C = 2^{3n + 4} (n + 1)`.

This is the case $`\gamma = 1` of
{name}`TauCeti.PDE.setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`,
where the integrability of $`\|D^2u - c\|` on $`B_R` follows from $`u \in W^{2,p}`. It is the
scale-invariant form in which the mean oscillation of the frozen problem enters the sharp function
method. -/
theorem setAverage_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {ρ R : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (c : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y ∂mu‖ ∂mu ≤
      2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) * √(Lam / lam) ^ (Fintype.card ι + 1) *
        (ρ / R) * ⨍ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ∂mu := by
  have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (fun x ↦ ‖Wkp.iteratedGradient 1 u x - c‖ ^ (1 : ℝ)) (ball x₀ R) mu := by
    simp_rw [Real.rpow_one]
    exact ((((Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure
      (Measure.restrict_mono hball le_rfl)).integrable Fact.out).sub
        (integrableOn_const measure_ball_lt_top.ne)).norm
  simpa only [Real.rpow_one] using
    setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
      hlam hA hA' u hball heq le_rfl hint hρ hρR

/-- *Decay of the $`L^1` mean oscillation of the Hessian for constant coefficients.* Let {lean}`A`
be a square matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` and
$`0 < \lambda`, and let $`u \in W^{2,p}(\Omega)`, $`p \ge 1`, solve
$`\sum_{ij} A_{ij} \partial_i\partial_j u = 0` almost everywhere on a ball
$`B_R = \operatorname{ball}(x_0, R) \subseteq \Omega \subseteq \mathbb{R}^n`. Then for every
constant {lean}`c` and every $`0 \le \rho \le R`, the weak Hessian $`D^2u` satisfies

$`\int_{B_\rho} \|D^2u - (D^2u)_\rho\| \le C (\Lambda / \lambda)^{(n + 1) / 2} (\rho / R)^{n + 1} \int_{B_R} \|D^2u - c\|`
with $`C = 2^{3n + 4} (n + 1)`,

where $`(D^2u)_{\rho}` is the average of $`D^2u` over $`B_{\rho}`. The constant depends only on $`n`
and the ellipticity ratio $`\Lambda / \lambda`. -/
theorem setIntegral_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {ρ R : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (c : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y ∂mu‖ ∂mu ≤
      2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) * √(Lam / lam) ^ (Fintype.card ι + 1) *
        (ρ / R) ^ (Fintype.card ι + 1) *
          ∫ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ∂mu := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  have hR : 0 < R := hρ.trans_le hρR
  have hω : 0 < mu.real (ball (0 : EuclideanSpace ℝ ι) 1) := measureReal_ball_pos mu 0 one_pos
  -- Multiply the averaged form by the volumes of the balls.
  have h := setAverage_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero
    hlam hA hA' u hball heq c hρ.le hρR
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne,
    ← measure_smul_setAverage _ measure_ball_lt_top.ne, smul_eq_mul, smul_eq_mul,
    mu.addHaar_real_ball_of_pos x₀ hρ, mu.addHaar_real_ball_of_pos x₀ hR, finrank_euclideanSpace]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp
  ring

end PDE

end TauCeti
