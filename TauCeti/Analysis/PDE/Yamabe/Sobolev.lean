/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.ConformalInvariance
public import TauCeti.Analysis.PDE.Yamabe.PositiveApproximation
public import TauCeti.Analysis.PDE.Yamabe.UpperBound
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Abs
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Embedding
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Multiplication
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.MeasureTheory.Integral.AbsRpow
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Yamabe quotient on the Sobolev space $`H^1`

On a closed smooth Riemannian manifold $`(M, g)` of dimension $`n`, the weak form of the conformal
Laplacian $`L_g = a_n \Delta^+_g + \operatorname{Scal}_g` on $`H^1(M)`
({name}`TauCeti.Manifold.SobolevH1`) is the continuous symmetric bilinear form
$`E_g(w, v) = a_n D_g(w, v) + \int \operatorname{Scal}_g w v \, dV_g`
({forward}`TauCeti.Yamabe.energyForm`). Dividing $`E_g(w, w)` by
$`\left(\int |w|^{p_n} \, dV_g\right)^{2 / p_n}` ($`p_n = 2 n / (n - 2)`) defines the *weak Yamabe
quotient* {forward}`TauCeti.Yamabe.weakYamabeQuotient` on $`H^1(M)`. Dividing instead by
$`\left(\int |w|^{q} \, dV_g\right)^{2 / q}` for an exponent $`q` defines the *subcritical Yamabe
quotient* {forward}`TauCeti.Yamabe.subcriticalYamabeQuotient`, which is the weak Yamabe quotient at
$`q = p_n` and is scale invariant for every $`q \ne 0`.

In dimension $`n > 2`, the critical Sobolev embedding
{name (full := TauCeti.Manifold.SobolevH1.toLpOfLE)}`SobolevH1.toLpOfLE` makes the denominator
finite, norm-continuous, and positive away from $`0`. We establish:
* *Isometry and conformal invariance*
  ({forward (full := TauCeti.Yamabe.energyForm_compRiemannianIsometry)}`energyForm_compRiemannianIsometry`,
  {forward (full := TauCeti.Yamabe.weakYamabeQuotient_compRiemannianIsometry)}`weakYamabeQuotient_compRiemannianIsometry`,
  {forward (full := TauCeti.Yamabe.conformalMulEquiv)}`conformalMulEquiv`,
  {forward (full := TauCeti.Yamabe.energyForm_conformalMulEquiv)}`energyForm_conformalMulEquiv`,
  {forward (full := TauCeti.Yamabe.weakYamabeQuotient_conformalMulEquiv)}`weakYamabeQuotient_conformalMulEquiv`,
  {forward (full := TauCeti.Yamabe.sInf_weakYamabeQuotient_eq_of_mem_conformalClass)}`sInf_weakYamabeQuotient_eq_of_mem_conformalClass`);
* *First variation and weak Euler–Lagrange equation*
  ({forward (full := TauCeti.Yamabe.hasDerivAt_subcriticalYamabeQuotient_add_smul)}`hasDerivAt_subcriticalYamabeQuotient_add_smul`,
  {forward (full := TauCeti.Yamabe.hasDerivAt_weakYamabeQuotient_add_smul)}`hasDerivAt_weakYamabeQuotient_add_smul`,
  {forward (full := TauCeti.Yamabe.forall_hasDerivAt_weakYamabeQuotient_add_smul_iff_exists_energyForm_eq)}`forall_hasDerivAt_weakYamabeQuotient_add_smul_iff_exists_energyForm_eq`,
  {forward (full := TauCeti.Yamabe.forall_ofSmooth_hasDerivAt_weakYamabeQuotient_iff_exists_energyForm_eq)}`forall_ofSmooth_hasDerivAt_weakYamabeQuotient_iff_exists_energyForm_eq`,
  {forward (full := TauCeti.Yamabe.weakYamabeQuotient_eq_of_energyForm_eq)}`weakYamabeQuotient_eq_of_energyForm_eq`);
* *Coercivity*
  ({forward (full := TauCeti.Yamabe.isCoercive_energyForm_of_forall_mul_norm_toLp_sq_le)}`isCoercive_energyForm_of_forall_mul_norm_toLp_sq_le`):
  a lower bound $`E_g(w, w) \ge \mu \|w\|^2_{L^2}` with $`\mu > 0` makes $`E_g` coercive on
  $`H^1(M)`, since $`\operatorname{Scal}_g` is bounded below
  ({name}`CovariantDerivative.exists_nonneg_forall_neg_le_scalarCurvature`,
  {forward (full := TauCeti.Yamabe.neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul)}`neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul`,
  {forward (full := TauCeti.Yamabe.neg_mul_norm_toLp_sq_le_energyForm)}`neg_mul_norm_toLp_sq_le_energyForm`,
  {forward (full := TauCeti.Yamabe.conformalCoefficient_mul_dirichletForm_le)}`conformalCoefficient_mul_dirichletForm_le`);
* *Weak lower semicontinuity*
  ({forward (full := TauCeti.Yamabe.tendsto_energyForm_sub_self)}`tendsto_energyForm_sub_self`,
  {forward (full := TauCeti.Yamabe.energyForm_self_le_of_tendsto)}`energyForm_self_le_of_tendsto`):
  if $`w_k \to w` weakly in $`H^1(M)` and $`E_g(w_k, w_k) \to c`, then
  $`E_g(w_k - w, w_k - w) \to c - E_g(w, w)` and $`E_g(w, w) \le c`; if moreover $`w_k \to w` in
  $`L^2(M)` and $`c = E_g(w, w)`, then $`w_k \to w` in $`H^1(M)`
  ({forward (full := TauCeti.Yamabe.tendsto_of_tendsto_energyForm)}`tendsto_of_tendsto_energyForm`);
* *Absolute values*
  ({forward (full := TauCeti.Yamabe.energyForm_self_le_of_toLp_eq_abs)}`energyForm_self_le_of_toLp_eq_abs`,
  {forward (full := TauCeti.Yamabe.weakYamabeQuotient_le_of_toLp_eq_abs)}`weakYamabeQuotient_le_of_toLp_eq_abs`,
  {forward (full := TauCeti.Yamabe.exists_toLp_eq_abs_and_weakYamabeQuotient_le)}`exists_toLp_eq_abs_and_weakYamabeQuotient_le`,
  {forward (full := TauCeti.Yamabe.sInf_weakYamabeQuotient_nonneg_eq)}`sInf_weakYamabeQuotient_nonneg_eq`):
  replacing $`w` by its absolute value in $`H^1(M)`
  ({name}`TauCeti.Manifold.SobolevH1.exists_toLp_eq_abs_and_dirichletForm_le`) does not increase the
  quotient, so the infimum over nonzero $`H^1` elements is an infimum over nonnegative ones;
* *Lower bounds, equality of weak and smooth infima, and Aubin's bound*
  ({forward (full := TauCeti.Yamabe.neg_integral_scalarCurvature_negPart_rpow_le_weakYamabeQuotient)}`neg_integral_scalarCurvature_negPart_rpow_le_weakYamabeQuotient`,
  {forward (full := TauCeti.Yamabe.sInf_weakYamabeQuotient_mul_le_energyForm)}`sInf_weakYamabeQuotient_mul_le_energyForm`,
  {forward (full := TauCeti.Yamabe.isLeast_image_weakYamabeQuotient_of_scalarCurvature_eq)}`isLeast_image_weakYamabeQuotient_of_scalarCurvature_eq`,
  {forward (full := TauCeti.Yamabe.sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient)}`sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient`,
  {forward (full := TauCeti.Yamabe.sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient_pos)}`sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient_pos`,
  {forward (full := TauCeti.Yamabe.exists_yamabeQuotient_lt)}`exists_yamabeQuotient_lt`,
  {forward (full := TauCeti.Yamabe.sInf_weakYamabeQuotient_le_sphereYamabeConstant)}`sInf_weakYamabeQuotient_le_sphereYamabeConstant`).

## References

* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), §2–§3.
* T. Aubin, *Équations différentielles non linéaires et problème de Yamabe concernant la courbure
  scalaire*, J. Math. Pures Appl. 55 (1976), 269–296.
-/

public section

open Bundle Filter MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Yamabe

section EnergyAndQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The scalar curvature of {lean}`M` packaged as an element of $`L^{\infty}(M)`. -/
private def scalarCurvatureLp : Lp ℝ ⊤ (riemannianVolume I M) :=
  ContinuousMap.toLp ⊤ (riemannianVolume I M) ℝ
    ⟨(CovariantDerivative.leviCivitaConnection I M).scalarCurvature,
      (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature⟩

/-- The *weak Yamabe energy form*
$`E_g(w, v) = a_n D_g(w, v) + \int \operatorname{Scal}_g w v \, dV_g` on $`H^1(M)`, the continuous
symmetric bilinear form associated with the conformal Laplacian
$`a_n \Delta^+_g + \operatorname{Scal}_g`. -/
def energyForm : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  conformalCoefficient (finrank ℝ E) • SobolevH1.dirichletForm +
    SobolevH1.potentialForm (scalarCurvatureLp I)

variable {I}

/-- Formula for {name}`TauCeti.Yamabe.energyForm` in terms of {name}`SobolevH1.dirichletForm` and
the $`L^2` scalar-curvature integral. -/
theorem energyForm_apply (w v : SobolevH1 I M) :
    energyForm I w v =
      conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm w v +
        ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
          SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M := by
  rw [energyForm, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
    SobolevH1.potentialForm_apply]
  congr 1
  exact integral_congr_ae <| (ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℝ) (riemannianVolume I M)
    ⟨(CovariantDerivative.leviCivitaConnection I M).scalarCurvature,
      (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature⟩).mono
    fun x hx ↦ by dsimp only; rw [scalarCurvatureLp, hx, ContinuousMap.coe_mk]

/-- The weak Yamabe energy form is symmetric. -/
theorem energyForm_comm (w v : SobolevH1 I M) : energyForm I w v = energyForm I v w := by
  rw [energyForm, add_apply, add_apply, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, SobolevH1.dirichletForm_comm, SobolevH1.potentialForm_comm]

/-- Quadratic expansion of {name}`energyForm` on a sum. -/
theorem energyForm_add_self (w v : SobolevH1 I M) :
    energyForm I (w + v) (w + v) =
      energyForm I w w + 2 * energyForm I w v + energyForm I v v := by
  simp only [map_add, add_apply, energyForm_comm v w]; ring

/-- On smooth functions {lean}`u` and {lean}`v`, {name}`energyForm` is the classical Yamabe bilinear
energy
$`\int (a_n \langle \operatorname{grad} u, \operatorname{grad} v \rangle + \operatorname{Scal}_g u v) \, dV_g`.
-/
@[simp]
theorem energyForm_ofSmooth (u v : C^∞⟮I, M; ℝ⟯) :
    energyForm I (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth v) =
      ∫ x, (conformalCoefficient (finrank ℝ E) * inner ℝ (mgradient I u x) (mgradient I v x) +
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * (u x * v x))
        ∂riemannianVolume I M := by
  have h1 : Continuous fun x ↦
      conformalCoefficient (finrank ℝ E) * inner ℝ (mgradient I u x) (mgradient I v x) :=
    continuous_const.mul (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
      (v.contMDiff.of_le (by simp)))
  have h2 : Continuous fun x ↦
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * (u x * v x) :=
    (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.mul
      ((map_continuous u).mul (map_continuous v))
  have hpot : ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      SobolevH1.toLp (SobolevH1.ofSmooth u) x *
      SobolevH1.toLp (SobolevH1.ofSmooth v) x ∂riemannianVolume I M =
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * (u x * v x)
        ∂riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u, SobolevH1.toLp_ofSmooth_ae_eq v] with x hu hv
    rw [hu, hv, mul_assoc]
  rw [energyForm_apply, SobolevH1.dirichletForm_ofSmooth, hpot, ← integral_const_mul,
    ← integral_add h1.integrable_of_compactSpace h2.integrable_of_compactSpace]

/-- On the diagonal of a smooth function {lean}`u`, {name}`energyForm` is the classical Yamabe
energy $`\int (a_n |\operatorname{grad} u|^2 + \operatorname{Scal}_g u^2) \, dV_g`. -/
theorem energyForm_ofSmooth_self (u : C^∞⟮I, M; ℝ⟯) :
    energyForm I (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth u) =
      ∫ x, (conformalCoefficient (finrank ℝ E) * ‖mgradient I u x‖ ^ 2 +
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x ^ 2)
        ∂riemannianVolume I M := by
  simp only [energyForm_ofSmooth, real_inner_self_eq_norm_sq, sq]

/-- *Green's identity for the weak Yamabe energy form.* On a closed manifold, pairing
$`w \in H^1(M)` with a smooth test function {lean}`φ` in {name}`energyForm` integrates
$`\operatorname{toLp}(w)` against {lean}`conformalLaplacian I φ`. -/
theorem energyForm_ofSmooth_right [I.Boundaryless] (w : SobolevH1 I M) (φ : C^∞⟮I, M; ℝ⟯) :
    energyForm I w (SobolevH1.ofSmooth φ) =
      ∫ x, SobolevH1.toLp w x * conformalLaplacian I φ x ∂riemannianVolume I M := by
  have hint {f : M → ℝ} (hf : Continuous f) :
      Integrable (fun x ↦ SobolevH1.toLp w x * f x) (riemannianVolume I M) :=
    (Lp.memLp (SobolevH1.toLp w)).integrable_mul
      (hf.memLp_of_hasCompactSupport (p := 2) (.of_compactSpace _))
  have h1 : Integrable (fun x ↦ conformalCoefficient (finrank ℝ E) *
      (SobolevH1.toLp w x * -laplaceBeltrami I φ x)) (riemannianVolume I M) :=
    (hint (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).neg).const_mul _
  have h2 : Integrable (fun x ↦ SobolevH1.toLp w x *
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * φ x))
      (riemannianVolume I M) :=
    hint ((CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.mul
      (map_continuous φ))
  have hpot : ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      SobolevH1.toLp w x * SobolevH1.toLp (SobolevH1.ofSmooth φ) x ∂riemannianVolume I M =
      ∫ x, SobolevH1.toLp w x *
        ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * φ x)
        ∂riemannianVolume I M :=
    integral_congr_ae <| (SobolevH1.toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ by
      dsimp only; rw [hx]; ring
  rw [energyForm_apply, SobolevH1.dirichletForm_ofSmooth_right, hpot, ← integral_const_mul,
    ← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only [Pi.add_apply]; rw [conformalLaplacian_def]; ring)

/-- Nonnegative scalar curvature makes {name}`energyForm` nonnegative on the diagonal. -/
theorem energyForm_self_nonneg_of_scalarCurvature_nonneg (w : SobolevH1 I M)
    (hS : ∀ x, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    0 ≤ energyForm I w w := by
  rw [energyForm_apply]
  refine add_nonneg (mul_nonneg (conformalCoefficient_nonneg _)
    (SobolevH1.dirichletForm_self_nonneg w)) (integral_nonneg fun x ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [mul_assoc]
  exact mul_nonneg (hS x) (mul_self_nonneg (SobolevH1.toLp w x))

/-- If $`\operatorname{Scal}_g \ge -K`, then the scalar-curvature term of $`E_g(w, w)` is at least
$`-K \|w\|^2_{L^2}`. -/
theorem neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul {K : ℝ}
    (hS : ∀ x, -K ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    (w : SobolevH1 I M) :
    -K * ‖SobolevH1.toLp w‖ ^ 2 ≤
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
        SobolevH1.toLp w x * SobolevH1.toLp w x ∂riemannianVolume I M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.continuousOn
  have hsq : Integrable (fun x ↦ SobolevH1.toLp w x ^ 2) (riemannianVolume I M) :=
    (Lp.memLp (SobolevH1.toLp w)).integrable_sq
  have hSff : Integrable (fun x ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      SobolevH1.toLp w x * SobolevH1.toLp w x) (riemannianVolume I M) := by
    simpa only [mul_assoc, ← sq] using hsq.bdd_mul
      (Continuous.aestronglyMeasurable
        (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature)
      (.of_forall fun x ↦ hC x (mem_univ x))
  rw [← SobolevH1.integral_toLp_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_mono (hsq.const_mul _) hSff fun x ↦ ?_
  dsimp only
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (hS x) (sq_nonneg _)

/-- If $`\operatorname{Scal}_g \ge -K`, then $`E_g(w, w) \ge -K \|w\|^2_{L^2}`, since the Dirichlet
term is nonnegative. -/
theorem neg_mul_norm_toLp_sq_le_energyForm {K : ℝ}
    (hS : ∀ x, -K ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    (w : SobolevH1 I M) :
    -K * ‖SobolevH1.toLp w‖ ^ 2 ≤ energyForm I w w := by
  rw [energyForm_apply]
  exact le_add_of_nonneg_of_le (mul_nonneg (conformalCoefficient_nonneg _)
    (SobolevH1.dirichletForm_self_nonneg w))
    (neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul hS w)

/-- If $`\operatorname{Scal}_g \ge -K`, then $`a_n D(v, v) \le E_g(v, v) + K \|v\|^2_{L^2}`. -/
theorem conformalCoefficient_mul_dirichletForm_le {K : ℝ}
    (hS : ∀ x, -K ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)
    (v : SobolevH1 I M) :
    conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm v v ≤
      energyForm I v v + K * ‖SobolevH1.toLp v‖ ^ 2 := by
  have h := neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul hS v
  rw [energyForm_apply]
  linarith

/-- If $`w_k \to x` weakly in $`H^1(M)` and $`E_g(w_k, w_k) \to c`, then
$`E_g(w_k - x, w_k - x) \to c - E_g(x, x)`. -/
theorem tendsto_energyForm_sub_self {w : ℕ → SobolevH1 I M} {x : SobolevH1 I M} {c : ℝ}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) x)))
    (hc : Tendsto (fun k ↦ energyForm I (w k) (w k)) atTop (𝓝 c)) :
    Tendsto (fun k ↦ energyForm I (w k - x) (w k - x)) atTop (𝓝 (c - energyForm I x x)) := by
  have hlin : Tendsto (fun k ↦ energyForm I x (w k)) atTop (𝓝 (energyForm I x x)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw (energyForm I x)
  convert (hc.sub (hlin.const_mul 2)).add_const (energyForm I x x) using 1
  · funext k
    simp only [map_sub, sub_apply]
    rw [energyForm_comm (w k) x]
    ring
  · congr 1
    ring

/-- *Weak lower semicontinuity of the energy.* On a closed manifold, if $`w_k \to x` weakly in
$`H^1(M)` and $`E_g(w_k, w_k) \to c`, then $`E_g(x, x) \le c`. -/
theorem energyForm_self_le_of_tendsto [I.Boundaryless] {w : ℕ → SobolevH1 I M}
    {x : SobolevH1 I M} {c : ℝ}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) x)))
    (hc : Tendsto (fun k ↦ energyForm I (w k) (w k)) atTop (𝓝 c)) :
    energyForm I x x ≤ c := by
  obtain ⟨K, -, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  -- By Rellich–Kondrachov the values converge in `L²`, so `-K ‖wₖ - x‖²_{L²} → 0`, and it bounds
  -- `E_g(wₖ - x, wₖ - x) → c - E_g(x, x)` from below.
  have hL2 : Tendsto (fun k ↦ SobolevH1.toLp (w k)) atTop (𝓝 (SobolevH1.toLp x)) :=
    ContinuousLinearMap.isDunfordPettis_def.1 SobolevH1.isCompactOperator_toLp.isDunfordPettis hw
  have h0 : Tendsto (fun k ↦ -K * ‖SobolevH1.toLp (w k - x)‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hL2).pow 2).const_mul (-K)
  have h := le_of_tendsto_of_tendsto' h0 (tendsto_energyForm_sub_self hw hc)
    fun k ↦ neg_mul_norm_toLp_sq_le_energyForm hS (w k - x)
  linarith

/-- If $`w_k \to z` weakly in $`H^1(M)` and in $`L^2(M)`, and $`E_g(w_k, w_k) \to E_g(z, z)`, then
$`w_k \to z` in $`H^1(M)`. -/
theorem tendsto_of_tendsto_energyForm (hn : 2 < finrank ℝ E) {w : ℕ → SobolevH1 I M}
    {z : SobolevH1 I M}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (SobolevH1 I M) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) z)))
    (hL2 : Tendsto (fun k ↦ SobolevH1.toLp (w k)) atTop (𝓝 (SobolevH1.toLp z)))
    (hE : Tendsto (fun k ↦ energyForm I (w k) (w k)) atTop (𝓝 (energyForm I z z))) :
    Tendsto w atTop (𝓝 z) := by
  obtain ⟨K, -, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  have ha := conformalCoefficient_pos hn
  have hr : Tendsto (fun k ↦ ‖SobolevH1.toLp (w k - z)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [map_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_iff_norm_sub_tendsto_zero.1 hL2).pow 2
  -- `‖wₖ - z‖² = D(wₖ - z, wₖ - z) + ‖wₖ - z‖²_{L²}`, and both terms tend to `0`.
  have hbound : Tendsto (fun k ↦ (energyForm I (w k - z) (w k - z) +
      K * ‖SobolevH1.toLp (w k - z)‖ ^ 2) / conformalCoefficient (finrank ℝ E) +
        ‖SobolevH1.toLp (w k - z)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero, zero_div] using
      (((tendsto_energyForm_sub_self hw hE).add (hr.const_mul K)).div_const _).add hr
  have hsq : Tendsto (fun k ↦ ‖w k - z‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hbound
    rw [SobolevH1.norm_sq_eq_dirichletForm_add]
    exact add_le_add_left ((le_div_iff₀' ha).2
      (conformalCoefficient_mul_dirichletForm_le hS (w k - z))) _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt

/-- *An $`L^2` lower bound makes the energy form coercive.* In dimension $`n > 2`, if
$`\mu \|w\|^2_{L^2} \le E_g(w, w)` for some $`\mu > 0` and every $`w \in H^1(M)`, then $`E_g` is
coercive on $`H^1(M)`. -/
theorem isCoercive_energyForm_of_forall_mul_norm_toLp_sq_le (hn : 2 < finrank ℝ E) {μ : ℝ}
    (hμ : 0 < μ) (h : ∀ w : SobolevH1 I M, μ * ‖SobolevH1.toLp w‖ ^ 2 ≤ energyForm I w w) :
    IsCoercive (energyForm I (M := M)) := by
  -- The scalar curvature is bounded below, so `E_g` controls the Dirichlet energy.
  obtain ⟨K, hK0, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  have ha := conformalCoefficient_pos hn
  set B := (1 + K / μ) / conformalCoefficient (finrank ℝ E) + 1 / μ
  refine ⟨B⁻¹, inv_pos.2 (by positivity), fun w ↦ ?_⟩
  have hf : ‖SobolevH1.toLp w‖ ^ 2 ≤ energyForm I w w / μ := (le_div_iff₀' hμ).2 (h w)
  have hD : SobolevH1.dirichletForm w w ≤
      (energyForm I w w + K * (energyForm I w w / μ)) / conformalCoefficient (finrank ℝ E) := by
    have hpot := neg_mul_norm_toLp_sq_le_integral_scalarCurvature_mul hS w
    rw [le_div_iff₀' ha]
    rw [energyForm_apply] at hf ⊢
    nlinarith [mul_le_mul_of_nonneg_left hf hK0]
  rw [mul_assoc, ← sq, SobolevH1.norm_sq_eq_dirichletForm_add, inv_mul_le_iff₀ (by positivity)]
  calc SobolevH1.dirichletForm w w + ‖SobolevH1.toLp w‖ ^ 2 ≤
      (energyForm I w w + K * (energyForm I w w / μ)) / conformalCoefficient (finrank ℝ E) +
        energyForm I w w / μ := add_le_add hD hf
    _ = B * energyForm I w w := by ring

variable (I) in
/-- The *weak Yamabe quotient* $`Q_g(w) = E_g(w, w) / \left(\int |w|^{p_n} \, dV_g\right)^{2 / p_n}`
of an element $`w \in H^1(M)` on a closed Riemannian manifold of dimension $`n`, where
$`p_n = 2 n / (n - 2)`. -/
def weakYamabeQuotient (w : SobolevH1 I M) : ℝ :=
  energyForm I w w /
    (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
      (2 / criticalExponent (finrank ℝ E))

variable (I) in
/-- Unfolding lemma for {name}`TauCeti.Yamabe.weakYamabeQuotient`. -/
theorem weakYamabeQuotient_def (w : SobolevH1 I M) :
    weakYamabeQuotient I w =
      energyForm I w w /
        (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
          (2 / criticalExponent (finrank ℝ E)) := (rfl)

variable (I) in
/-- The *subcritical Yamabe quotient*
$`Q^q_g(w) = E_g(w, w) / \left(\int |w|^{q} \, dV_g\right)^{2 / q}` of an element $`w \in H^1(M)` at
an exponent {lean}`q`. At the critical exponent $`q = p_n` it is the weak Yamabe quotient
({forward}`TauCeti.Yamabe.subcriticalYamabeQuotient_criticalExponent`); the exponents
$`2 \le q < p_n` approximate the Yamabe problem from below. -/
def subcriticalYamabeQuotient (q : ℝ) (w : SobolevH1 I M) : ℝ :=
  energyForm I w w / (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q)

variable (I) in
/-- Unfolding lemma for {name}`TauCeti.Yamabe.subcriticalYamabeQuotient`. -/
theorem subcriticalYamabeQuotient_def (q : ℝ) (w : SobolevH1 I M) :
    subcriticalYamabeQuotient I q w =
      energyForm I w w / (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) :=
  (rfl)

/-- At the critical exponent $`p_n`, the subcritical Yamabe quotient is the weak Yamabe quotient. -/
@[simp]
theorem subcriticalYamabeQuotient_criticalExponent (w : SobolevH1 I M) :
    subcriticalYamabeQuotient I (criticalExponent (finrank ℝ E)) w = weakYamabeQuotient I w := by
  rw [subcriticalYamabeQuotient_def, weakYamabeQuotient_def]

/-- The subcritical Yamabe quotient of $`0` is $`0`. -/
@[simp]
theorem subcriticalYamabeQuotient_zero (q : ℝ) :
    subcriticalYamabeQuotient I q (0 : SobolevH1 I M) = 0 := by
  simp [subcriticalYamabeQuotient_def]

/-- *Scale invariance of the subcritical Yamabe quotient.* For an exponent $`q \ne 0`, multiplying
$`w \in H^1(M)` by a nonzero constant {lean}`c` preserves {name}`subcriticalYamabeQuotient`. -/
theorem subcriticalYamabeQuotient_smul {q : ℝ} (hq : q ≠ 0) {w : SobolevH1 I M} {c : ℝ}
    (hc : c ≠ 0) : subcriticalYamabeQuotient I q (c • w) = subcriticalYamabeQuotient I q w := by
  have hnum : energyForm I (c • w) (c • w) = c ^ 2 * energyForm I w w := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have hc2 : (|c| ^ q) ^ (2 / q) = c ^ 2 := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq, Real.rpow_two, sq_abs]
  have hmoment : ∫ x, |(c • SobolevH1.toLp w) x| ^ q ∂riemannianVolume I M =
      |c| ^ q * ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M := by
    exact (integral_congr_ae ((Lp.coeFn_smul c (SobolevH1.toLp w)).fun_comp
      (fun y : ℝ ↦ |y| ^ q))).trans (integral_abs_smul_rpow q c (SobolevH1.toLp w))
  rw [subcriticalYamabeQuotient_def, subcriticalYamabeQuotient_def, hnum,
    map_smul SobolevH1.toLp c w, hmoment,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    hc2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- On smooth functions, {name}`weakYamabeQuotient` agrees with {name}`yamabeQuotient`. -/
@[simp]
theorem weakYamabeQuotient_ofSmooth (u : C^∞⟮I, M; ℝ⟯) :
    weakYamabeQuotient I (SobolevH1.ofSmooth u) = yamabeQuotient I u := by
  rw [weakYamabeQuotient_def, yamabeQuotient_def, energyForm_ofSmooth_self]
  congr 2
  exact integral_congr_ae <| (SobolevH1.toLp_ofSmooth_ae_eq u).mono fun x hx ↦ by
    dsimp only; rw [hx]

@[simp]
theorem weakYamabeQuotient_zero : weakYamabeQuotient I (0 : SobolevH1 I M) = 0 := by
  simp [weakYamabeQuotient_def]

/-- Nonnegative scalar curvature makes {name}`weakYamabeQuotient` nonnegative on all of $`H^1(M)`.
-/
theorem weakYamabeQuotient_nonneg_of_scalarCurvature_nonneg (w : SobolevH1 I M)
    (hS : ∀ x, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    0 ≤ weakYamabeQuotient I w :=
  div_nonneg (energyForm_self_nonneg_of_scalarCurvature_nonneg w hS)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- If the value of {lean}`w'` in $`L^2` is $`|w|` and its Dirichlet energy is at most that of
{lean}`w`, then its weak Yamabe energy is at most that of {lean}`w`: the scalar-curvature term only
depends on $`|w|`. -/
theorem energyForm_self_le_of_toLp_eq_abs {w w' : SobolevH1 I M}
    (h : SobolevH1.toLp w' = |SobolevH1.toLp w|)
    (hD : SobolevH1.dirichletForm w' w' ≤ SobolevH1.dirichletForm w w) :
    energyForm I w' w' ≤ energyForm I w w := by
  have hae : ⇑(SobolevH1.toLp w') =ᵐ[riemannianVolume I M] fun x ↦ |SobolevH1.toLp w x| :=
    h ▸ Lp.coeFn_abs _
  have hS : ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      SobolevH1.toLp w' x * SobolevH1.toLp w' x ∂riemannianVolume I M =
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
        SobolevH1.toLp w x * SobolevH1.toLp w x ∂riemannianVolume I M :=
    integral_congr_ae <| hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, mul_assoc, mul_assoc, abs_mul_abs_self]
  rw [energyForm_apply, energyForm_apply, hS]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hD (conformalCoefficient_nonneg _)) _

/-- If the value of {lean}`w'` in $`L^2` is $`|w|` and its Dirichlet energy is at most that of
{lean}`w`, then its weak Yamabe quotient is at most that of {lean}`w`. -/
theorem weakYamabeQuotient_le_of_toLp_eq_abs {w w' : SobolevH1 I M}
    (h : SobolevH1.toLp w' = |SobolevH1.toLp w|)
    (hD : SobolevH1.dirichletForm w' w' ≤ SobolevH1.dirichletForm w w) :
    weakYamabeQuotient I w' ≤ weakYamabeQuotient I w := by
  have hae : ⇑(SobolevH1.toLp w') =ᵐ[riemannianVolume I M] fun x ↦ |SobolevH1.toLp w x| :=
    h ▸ Lp.coeFn_abs _
  have hN : ∫ x, |SobolevH1.toLp w' x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M =
      ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M :=
    integral_congr_ae <| hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_abs]
  rw [weakYamabeQuotient_def, weakYamabeQuotient_def, hN]
  exact div_le_div_of_nonneg_right (energyForm_self_le_of_toLp_eq_abs h hD)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- *Absolute values do not increase the weak Yamabe quotient.* Every $`w \in H^1(M)` has an
absolute value $`w' \in H^1(M)`, with value $`|w|` in $`L^2`, whose weak Yamabe quotient is at most
that of {lean}`w`. -/
theorem exists_toLp_eq_abs_and_weakYamabeQuotient_le (w : SobolevH1 I M) :
    ∃ w' : SobolevH1 I M, SobolevH1.toLp w' = |SobolevH1.toLp w| ∧
      weakYamabeQuotient I w' ≤ weakYamabeQuotient I w :=
  (SobolevH1.exists_toLp_eq_abs_and_dirichletForm_le w).imp fun _ h ↦
    ⟨h.1, weakYamabeQuotient_le_of_toLp_eq_abs h.1 h.2⟩

/-- *Scale invariance of the weak Yamabe quotient.* In dimension $`n > 2`, multiplying
$`w \in H^1(M)` by a nonzero constant {lean}`c` preserves {name}`weakYamabeQuotient`. -/
theorem weakYamabeQuotient_smul (hn : 2 < finrank ℝ E) {w : SobolevH1 I M} {c : ℝ} (hc : c ≠ 0) :
    weakYamabeQuotient I (c • w) = weakYamabeQuotient I w := by
  simpa only [subcriticalYamabeQuotient_criticalExponent] using
    subcriticalYamabeQuotient_smul (criticalExponent_pos hn).ne' (w := w) hc

/-- *Norm continuity of the weak Yamabe quotient away from zero.* On a closed manifold of dimension
$`n > 2`, {name}`weakYamabeQuotient` (for the model $`I`) is continuous at every nonzero
$`w \in H^1(M)`. -/
theorem continuousAt_weakYamabeQuotient [I.Boundaryless] (hn : 2 < finrank ℝ E)
    {w : SobolevH1 I M} (hw : w ≠ 0) :
    ContinuousAt (weakYamabeQuotient I) w := by
  have hp2 := two_lt_criticalExponent hn
  have hN_cont : Continuous fun v : SobolevH1 I M ↦
      ∫ x, |SobolevH1.toLp v x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M :=
    SobolevH1.continuous_integral_abs_toLp_rpow hn (by linarith) (criticalExponent_def _).le
  have hN_pos := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn (criticalExponent_pos hn)
    (criticalExponent_def _).le).2 hw
  exact ((energyForm I).continuous.clm_apply continuous_id).continuousAt.div
    (hN_cont.continuousAt.rpow_const (Or.inl hN_pos.ne')) (Real.rpow_pos_of_pos hN_pos _).ne'

end EnergyAndQuotient

/-! ### Isometry and conformal invariance on $`H^1` -/

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

section Isometry

variable [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [CompactSpace N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E (fun y : N ↦ TangentSpace I' y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace I' y)]

/-- *Isometry invariance of the weak Yamabe energy form.* Pullback along a Riemannian isometry
$`\Phi : M \to N` preserves {name}`energyForm`. -/
@[simp]
theorem energyForm_compRiemannianIsometry (Φ : RiemannianIsometry I I' M N)
    (w v : SobolevH1 I' N) :
    energyForm I (SobolevH1.compRiemannianIsometry Φ w) (SobolevH1.compRiemannianIsometry Φ v) =
      energyForm I' w v := by
  have hmp := Φ.measurePreserving_riemannianVolume
  rw [energyForm_apply, energyForm_apply, SobolevH1.dirichletForm_compRiemannianIsometry]; congr 1
  rw [← hmp.integral_comp Φ.toDiffeomorph.toHomeomorph.measurableEmbedding (fun y ↦
    (CovariantDerivative.leviCivitaConnection I' N).scalarCurvature y *
      SobolevH1.toLp w y * SobolevH1.toLp v y)]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH1.toLp_compRiemannianIsometry Φ w ▸
      Lp.coeFn_compMeasurePreserving (SobolevH1.toLp w) hmp,
    SobolevH1.toLp_compRiemannianIsometry Φ v ▸
      Lp.coeFn_compMeasurePreserving (SobolevH1.toLp v) hmp] with x hxw hxv
  rw [hxw, hxv, Function.comp_apply, Function.comp_apply,
    Φ.isLocalRiemannianIsometry.scalarCurvature_map x]

/-- *Isometry invariance of the weak Yamabe quotient.* Pullback along a Riemannian isometry
$`\Phi : M \to N` preserves {name}`weakYamabeQuotient`. -/
@[simp]
theorem weakYamabeQuotient_compRiemannianIsometry (Φ : RiemannianIsometry I I' M N)
    (w : SobolevH1 I' N) :
    weakYamabeQuotient I (SobolevH1.compRiemannianIsometry Φ w) = weakYamabeQuotient I' w := by
  have hmp := Φ.measurePreserving_riemannianVolume
  rw [weakYamabeQuotient_def, weakYamabeQuotient_def, energyForm_compRiemannianIsometry]; congr 2
  rw [← hmp.integral_comp Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    (fun y ↦ |SobolevH1.toLp w y| ^ criticalExponent (finrank ℝ E))]
  exact integral_congr_ae <| (SobolevH1.toLp_compRiemannianIsometry Φ w ▸
    Lp.coeFn_compMeasurePreserving (SobolevH1.toLp w) hmp).mono fun x hx ↦ by
      dsimp only; rw [hx, Function.comp_apply]

end Isometry

section ConformalCarrier

variable [IsManifold I 1 M]

/-- *Conformal transport on $`H^1`.* Given a positive smooth function {lean}`u` on {lean}`M` with
conformal metric $`\hat{g} = u^{4 / (n - 2)} g`, transporting along {name}`SobolevH1.congrRescale`
and multiplying by {lean}`u` defines a continuous linear equivalence from
$`H^1(\operatorname{WithMetric}(\hat{g}))` to $`H^1(\operatorname{WithMetric}(g))`. -/
def conformalMulEquiv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))} :
    SobolevH1 I
        (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos)) ≃L[ℝ]
      SobolevH1 I (WithMetric g) :=
  let uM : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
  (SobolevH1.congrRescale g hf hf_pos).trans
    (SobolevH1.mulLeftEquiv
      (uM.comp (WithMetric.diffeomorph g ∞).toContMDiffMap)
      fun x ↦ by
        rw [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, WithMetric.coe_diffeomorph]
        exact (hu_pos x.ofWithMetric).ne')

@[simp]
theorem conformalMulEquiv_ofSmooth
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    (v : C^∞⟮I, WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos);
      ℝ⟯) :
    conformalMulEquiv g hu hu_pos (SobolevH1.ofSmooth v) =
      SobolevH1.ofSmooth
        (ContMDiffMap.comp ⟨u, hu⟩ (WithMetric.diffeomorph g ∞).toContMDiffMap *
          v.comp (WithMetric.diffeomorphWithMetric g
            (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos)
            ∞).toContMDiffMap) := by
  simp [conformalMulEquiv]

/-- Under {name}`conformalMulEquiv`, the $`L^2` value on {lean}`WithMetric g` is almost everywhere
{lean}`u` times the $`L^2` value on $`\operatorname{WithMetric}(\hat{g})`. -/
theorem toLp_conformalMulEquiv_ae_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    (w : SobolevH1 I
      (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos))) :
    SobolevH1.toLp (conformalMulEquiv g hu hu_pos w) =ᵐ[riemannianVolume I (WithMetric g)]
      fun x ↦ u x.ofWithMetric *
        SobolevH1.toLp w
          (WithMetric.toWithMetric
            (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos)
            x.ofWithMetric) := by
  let uM : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
  have hmul : conformalMulEquiv g hu hu_pos w =
      SobolevH1.mulLeft (uM.comp (WithMetric.diffeomorph g ∞).toContMDiffMap)
        (SobolevH1.congrRescale g hf hf_pos w) :=
    DFunLike.congr_fun (SobolevH1.coe_mulLeftEquiv _ _) _
  filter_upwards [hmul ▸ SobolevH1.toLp_mulLeft_ae_eq
      (uM.comp (WithMetric.diffeomorph g ∞).toContMDiffMap)
      (SobolevH1.congrRescale g hf hf_pos w),
    SobolevH1.toLp_congrRescale_ae_eq g hf hf_pos w] with x hx1 hx2
  refine hx1.trans ?_
  rw [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, WithMetric.coe_diffeomorph, hx2]
  rfl

end ConformalCarrier

variable [IsManifold I ∞ M]

/-- *Conformal invariance of the critical $`L^p` integral on $`H^1`.* Under
{name}`conformalMulEquiv`, the integral of $`|\operatorname{toLp}(\cdot)|^{p_n}` is preserved. -/
theorem integral_abs_toLp_conformalMulEquiv_rpow
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    (w : SobolevH1 I
      (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos))) :
    ∫ x, |SobolevH1.toLp (conformalMulEquiv g hu hu_pos w) x| ^
        criticalExponent (finrank ℝ E) ∂riemannianVolume I (WithMetric g) =
      ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I
          (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos)) := by
  let ĝ := g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos
  have hvol := WithMetric.integral_abs_rpow_rescale_rpow (g := g) (fun x ↦ (hu_pos x).le)
    (hf := hf) (hf_pos := hf_pos) (fun y ↦ SobolevH1.toLp w (WithMetric.toWithMetric ĝ y))
  simp only [WithMetric.toWithMetric_ofWithMetric, ← criticalExponent_def] at hvol
  rw [hvol]
  exact integral_congr_ae <| (toLp_conformalMulEquiv_ae_eq g hu hu_pos w).mono fun x hx ↦ by
    dsimp only; rw [hx]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Smooth energy on {lean}`WithMetric g` written as an integral over {lean}`WithMetric g` using
{lean}`g` on {lean}`M`. -/
private theorem energyForm_ofSmooth_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (φ : C^∞⟮I, M; ℝ⟯) :
    energyForm I (SobolevH1.ofSmooth (φ.comp (WithMetric.diffeomorph g ∞).toContMDiffMap))
        (SobolevH1.ofSmooth (φ.comp (WithMetric.diffeomorph g ∞).toContMDiffMap)) =
      ∫ x, ((letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          conformalCoefficient (finrank ℝ E) * ‖mgradient I φ x.ofWithMetric‖ ^ 2) +
          g.scalarCurvature x.ofWithMetric * φ x.ofWithMetric ^ 2)
        ∂riemannianVolume I (WithMetric g) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hcomp : φ.comp (WithMetric.diffeomorph g ∞).toContMDiffMap =
      φ.comp (WithMetric.riemannianIsometry g).toDiffeomorph.toContMDiffMap := by ext x; simp
  rw [hcomp, ← SobolevH1.compRiemannianIsometry_ofSmooth, energyForm_compRiemannianIsometry,
    energyForm_ofSmooth_self, WithMetric.integral_comp_ofWithMetric g fun y ↦
      conformalCoefficient (finrank ℝ E) * ‖mgradient I φ y‖ ^ 2 + g.scalarCurvature y * φ y ^ 2]
  simp only [g.scalarCurvature_def]

/-- *Conformal invariance of the diagonal weak Yamabe energy.* On a closed manifold of dimension
$`n \ne 2`, {name}`conformalMulEquiv` preserves $`w \mapsto \operatorname{energyForm}(I, w, w)`. -/
theorem energyForm_conformalMulEquiv_self [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    (w : SobolevH1 I
      (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos))) :
    energyForm I (conformalMulEquiv g hu hu_pos w) (conformalMulEquiv g hu hu_pos w) =
      energyForm I w w := by
  let ĝ := g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos
  refine SobolevH1.induction_on w
    (isClosed_eq (((energyForm I).continuous.comp
      (conformalMulEquiv g hu hu_pos).continuous).clm_apply
      (conformalMulEquiv g hu hu_pos).continuous)
      ((energyForm I).continuous.clm_apply continuous_id)) fun v ↦ ?_
  let vM : C^∞⟮I, M; ℝ⟯ := v.comp (WithMetric.diffeomorph ĝ ∞).symm.toContMDiffMap
  let uM : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
  let uvM : C^∞⟮I, M; ℝ⟯ := uM * vM
  have hv : v = vM.comp (WithMetric.diffeomorph ĝ ∞).toContMDiffMap := by ext x; simp [vM]
  have huv : ContMDiffMap.comp ⟨u, hu⟩ (WithMetric.diffeomorph g ∞).toContMDiffMap *
      v.comp (WithMetric.diffeomorphWithMetric g ĝ ∞).toContMDiffMap =
      uvM.comp (WithMetric.diffeomorph g ∞).toContMDiffMap := by
    have hv' : v.comp (WithMetric.diffeomorphWithMetric g ĝ ∞).toContMDiffMap =
        vM.comp (WithMetric.diffeomorph g ∞).toContMDiffMap := by ext x; simp [vM]
    rw [hv']
    exact (ContMDiffMap.mul_comp uM vM (WithMetric.diffeomorph g ∞).toContMDiffMap).symm
  have huv_coe : (uvM : M → ℝ) = u * vM := ContMDiffMap.coe_mul uM vM
  rw [conformalMulEquiv_ofSmooth, huv, energyForm_ofSmooth_withMetric g uvM, hv,
    energyForm_ofSmooth_withMetric ĝ vM, huv_coe]
  exact (integral_energy_rescale g hn hu_pos (hf := hf) (hf_pos := hf_pos)
    (vM.contMDiff.of_le (by simp)) (HasCompactSupport.of_compactSpace _)).symm

/-- *Conformal invariance of the weak Yamabe energy form.* On a closed manifold of dimension
$`n \ne 2`, {name}`conformalMulEquiv` preserves the bilinear form {name}`energyForm`. -/
theorem energyForm_conformalMulEquiv [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    (w v : SobolevH1 I
      (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos))) :
    energyForm I (conformalMulEquiv g hu hu_pos w) (conformalMulEquiv g hu hu_pos v) =
      energyForm I w v := by
  have hsum := energyForm_conformalMulEquiv_self g hn hu hu_pos (hf := hf) (hf_pos := hf_pos)
    (w + v)
  rw [map_add (conformalMulEquiv g hu hu_pos), energyForm_add_self, energyForm_add_self,
    energyForm_conformalMulEquiv_self g hn hu hu_pos (hf := hf) (hf_pos := hf_pos) w,
    energyForm_conformalMulEquiv_self g hn hu hu_pos (hf := hf) (hf_pos := hf_pos) v] at hsum
  linarith

/-- *Conformal invariance of the weak Yamabe quotient on $`H^1`.* On a closed manifold of dimension
$`n \ne 2`, let $`\hat{g} = u^{4 / (n - 2)} g` for a positive smooth function {lean}`u`. Then
$`Q_g(\operatorname{conformalMulEquiv}(w)) = Q_{\hat{g}}(w)` for every
$`w \in H^1(\operatorname{WithMetric}(\hat{g}))`. -/
theorem weakYamabeQuotient_conformalMulEquiv [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {hf : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    {hf_pos : ∀ x, 0 < u x ^ (4 / ((finrank ℝ E : ℝ) - 2))}
    (w : SobolevH1 I
      (WithMetric (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2))) hf hf_pos))) :
    weakYamabeQuotient I (conformalMulEquiv g hu hu_pos w) = weakYamabeQuotient I w := by
  rw [weakYamabeQuotient_def, weakYamabeQuotient_def,
    energyForm_conformalMulEquiv_self g hn hu hu_pos w,
    integral_abs_toLp_conformalMulEquiv_rpow g hu hu_pos w]

/-- *Conformal metrics have the same nonzero weak Yamabe quotients.* On a closed manifold of
dimension $`n \ne 2`, if {lean}`g' ∈ g.conformalClass`, the set of values of
{name}`weakYamabeQuotient` on nonzero elements of $`H^1(\operatorname{WithMetric}(g'))` equals that
on $`H^1(\operatorname{WithMetric}(g))`. -/
theorem image_weakYamabeQuotient_eq_of_mem_conformalClass [I.Boundaryless]
    (hn : finrank ℝ E ≠ 2)
    {g g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg' : g' ∈ g.conformalClass) :
    weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g') | w ≠ 0} =
      weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0} := by
  let p := 4 / ((finrank ℝ E : ℝ) - 2)
  have hp : p ≠ 0 := div_ne_zero four_ne_zero (sub_ne_zero.2 (by exact_mod_cast hn))
  obtain ⟨u, hu, hu_pos, rfl⟩ :=
    (ContMDiffRiemannianMetric.mem_conformalClass_iff_exists_rpow hp).mp hg'
  let Φ := conformalMulEquiv g hu hu_pos
    (hf := hu.rpow_const_of_ne (fun x ↦ (hu_pos x).ne') p)
    (hf_pos := fun x ↦ Real.rpow_pos_of_pos (hu_pos x) p)
  ext q; constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Φ w, (map_ne_zero_iff Φ Φ.injective).2 hw,
      weakYamabeQuotient_conformalMulEquiv g hn hu hu_pos w⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Φ.symm w, (map_ne_zero_iff Φ.symm Φ.symm.injective).2 hw, ?_⟩
    simpa only [Φ, ContinuousLinearEquiv.apply_symm_apply] using
      (weakYamabeQuotient_conformalMulEquiv g hn hu hu_pos (Φ.symm w)).symm

/-- *Conformal invariance of the weak Yamabe infimum.* On a closed manifold of dimension $`n \ne 2`,
the infimum of {name}`weakYamabeQuotient` over nonzero $`H^1` elements depends only on the conformal
class of the metric. -/
theorem sInf_weakYamabeQuotient_eq_of_mem_conformalClass [I.Boundaryless]
    (hn : finrank ℝ E ≠ 2)
    {g g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg' : g' ∈ g.conformalClass) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g') | w ≠ 0}) =
      sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) :=
  congrArg sInf (image_weakYamabeQuotient_eq_of_mem_conformalClass hn hg')

end Invariance

/-! ### First variation and weak Euler–Lagrange equation on $`H^1` -/

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Quadratic derivative of {lean}`fun t : ℝ ↦ energyForm I (w + t • v) (w + t • v)` at $`t = 0`. -/
private theorem hasDerivAt_energyForm_add_smul (w v : SobolevH1 I M) :
    HasDerivAt (fun t : ℝ ↦ energyForm I (w + t • v) (w + t • v))
      (2 * energyForm I v w) 0 := by
  have hquad (t : ℝ) : energyForm I (w + t • v) (w + t • v) =
      energyForm I w w + t * (2 * energyForm I v w) + t ^ 2 * energyForm I v v := by
    simp only [energyForm_add_self, map_smul, smul_apply, smul_eq_mul, energyForm_comm w v]; ring
  simp_rw [hquad]
  convert (((hasDerivAt_id (0 : ℝ)).mul_const (2 * energyForm I v w)).const_add
    (energyForm I w w)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (energyForm I v v)) using 1
  · funext t; simp only [Pi.add_apply, id]
  · simp

/-- *First variation of the subcritical Yamabe quotient on $`H^1`.* On a closed manifold, for
$`1 < q \le p_n`, $`w \ne 0` and {lean}`v` in $`H^1(M)` with
$`N_q(w) = \int |\operatorname{toLp}(w)|^q \, dV`, the derivative of
{lean}`fun t : ℝ ↦ subcriticalYamabeQuotient I q (w + t • v)` at $`t = 0` is
$`2 \left(E_g(v, w) / N_q(w)^{2 / q} - Q^q_g(w) \left(\int |w|^{q - 2} w v \, dV\right) / N_q(w)\right)`,
where $`|w|^{q - 2} w` is read as $`0` where $`w = 0`. -/
theorem hasDerivAt_subcriticalYamabeQuotient_add_smul [I.Boundaryless] {q : ℝ} (hq : 1 < q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) {w : SobolevH1 I M} (hw : w ≠ 0)
    (v : SobolevH1 I M) :
    HasDerivAt (fun t : ℝ ↦ subcriticalYamabeQuotient I q (w + t • v))
      (2 * (energyForm I v w / (∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M) ^ (2 / q) -
        subcriticalYamabeQuotient I q w *
          (∫ x, |SobolevH1.toLp w x| ^ (q - 2) * SobolevH1.toLp w x * SobolevH1.toLp v x
            ∂riemannianVolume I M) /
          ∫ x, |SobolevH1.toLp w x| ^ q ∂riemannianVolume I M)) 0 := by
  set μ := riemannianVolume I M
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn : 2 < finrank ℝ E := criticalExponent_pos_iff.1 (hq0.trans_le hqp)
  have hqp' := ENNReal.ofReal_le_ofReal (hqp.trans (criticalExponent_def (finrank ℝ E)).le)
  have hmw := SobolevH1.memLp_toLp hn hqp' w
  have hmv := SobolevH1.memLp_toLp hn hqp' v
  have hN_eq (t : ℝ) : ∫ x, |SobolevH1.toLp (w + t • v) x| ^ q ∂μ =
      ∫ x, |SobolevH1.toLp w x + t * SobolevH1.toLp v x| ^ q ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [map_add SobolevH1.toLp w (t • v) ▸
        Lp.coeFn_add (SobolevH1.toLp w) (SobolevH1.toLp (t • v)),
      map_smul SobolevH1.toLp t v ▸ Lp.coeFn_smul t (SobolevH1.toLp v)] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  set N := ∫ x, |SobolevH1.toLp w x| ^ q ∂μ
  have hN0 : 0 < N := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn hq0
    (hqp.trans (criticalExponent_def _).le)).2 hw
  have hN_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x, |SobolevH1.toLp (w + t • v) x| ^ q ∂μ)
      (q * ∫ x, |SobolevH1.toLp w x| ^ (q - 2) * SobolevH1.toLp w x *
        SobolevH1.toLp v x ∂μ) 0 := by
    simp_rw [hN_eq]; exact hmw.hasDerivAt_integral_abs_add_mul_rpow hmv hq
  have h0 : ∫ x, |SobolevH1.toLp (w + (0 : ℝ) • v) x| ^ q ∂μ = N := by simp [N]
  have hQ := (hasDerivAt_energyForm_add_smul w v).div
    (hN_deriv.rpow_const (p := 2 / q) (Or.inl (h0 ▸ hN0.ne')))
    (h0 ▸ (Real.rpow_pos_of_pos hN0 _).ne')
  have hE0 : energyForm I (w + (0 : ℝ) • v) (w + (0 : ℝ) • v) = energyForm I w w := by simp
  rw [h0, hE0] at hQ
  convert hQ using 1
  · exact funext fun t ↦ subcriticalYamabeQuotient_def I q (w + t • v)
  · have hQw : subcriticalYamabeQuotient I q w = energyForm I w w / N ^ (2 / q) :=
      subcriticalYamabeQuotient_def I q w
    rw [hQw, Real.rpow_sub_one hN0.ne']
    dsimp only [μ]; field_simp

/-- *First variation of the weak Yamabe quotient on $`H^1`.* On a closed manifold of dimension
$`n > 2`, for $`w \ne 0` and {lean}`v` in $`H^1(M)` with
$`N(w) = \int |\operatorname{toLp}(w)|^{p_n} \, dV`, the derivative of
{lean}`fun t : ℝ ↦ weakYamabeQuotient I (w + t • v)` at $`t = 0` is
$`2 \left(E_g(v, w) / N(w)^{2 / p_n} - Q_g(w) \left(\int |w|^{p_n - 2} w v \, dV\right) / N(w)\right)`.
-/
theorem hasDerivAt_weakYamabeQuotient_add_smul [I.Boundaryless] (hn : 2 < finrank ℝ E)
    {w : SobolevH1 I M} (hw : w ≠ 0) (v : SobolevH1 I M) :
    HasDerivAt (fun t : ℝ ↦ weakYamabeQuotient I (w + t • v))
      (2 * (energyForm I v w /
          (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
            ∂riemannianVolume I M) ^ (2 / criticalExponent (finrank ℝ E)) -
        weakYamabeQuotient I w *
          (∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
            SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M) /
          ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
            ∂riemannianVolume I M)) 0 := by
  simpa only [subcriticalYamabeQuotient_criticalExponent] using
    hasDerivAt_subcriticalYamabeQuotient_add_smul (one_lt_two.trans (two_lt_criticalExponent hn))
      le_rfl hw v

/-- *Multiplier of the weak Euler–Lagrange equation.* In dimension $`n > 2`, if $`w \in H^1(M)`
satisfies $`E_g(w, v) = c \int |w|^{p_n - 2} w v \, dV` for all $`v \in H^1(M)`, then
$`Q_g(w) = c \left(\int |w|^{p_n} \, dV\right)^{1 - 2 / p_n}`. -/
theorem weakYamabeQuotient_eq_of_energyForm_eq (hn : 2 < finrank ℝ E) {w : SobolevH1 I M} {c : ℝ}
    (h : ∀ v : SobolevH1 I M, energyForm I w v =
      c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M) :
    weakYamabeQuotient I w =
      c * (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I M) ^ (1 - 2 / criticalExponent (finrank ℝ E)) := by
  have hp := two_lt_criticalExponent hn
  have hww : ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
      SobolevH1.toLp w x * SobolevH1.toLp w x ∂riemannianVolume I M =
      ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_add' (abs_nonneg _) (by linarith), sub_add_cancel])
  rw [weakYamabeQuotient_def, h w, hww]
  rcases (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (SobolevH1.toLp w x))
    (criticalExponent (finrank ℝ E)) :
      0 ≤ ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I M).eq_or_lt with hN | hN
  · have : 2 / criticalExponent (finrank ℝ E) < 1 := (div_lt_one (by linarith)).2 hp
    rw [← hN, Real.zero_rpow (by positivity), Real.zero_rpow (by linarith)]; simp
  · rw [Real.rpow_sub hN, Real.rpow_one, mul_div_assoc]

/-- *Multiplier of the weak Euler–Lagrange equation at unit critical norm.* If $`w \in H^1(M)`
solves $`E_g(w, v) = c \int |w|^{p_n - 2} w v \, dV` with $`\int |w|^{p_n} \, dV = 1`, then
{lean}`weakYamabeQuotient I w = c`. -/
theorem weakYamabeQuotient_eq_of_energyForm_eq_of_integral_eq_one (hn : 2 < finrank ℝ E)
    {w : SobolevH1 I M} {c : ℝ}
    (h : ∀ v : SobolevH1 I M, energyForm I w v =
      c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M)
    (h1 : ∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M = 1) :
    weakYamabeQuotient I w = c := by
  rw [weakYamabeQuotient_eq_of_energyForm_eq hn h, h1, Real.one_rpow, mul_one]

/-- *Equivalence of variational and distributional weak solutions.* On a closed manifold of
dimension $`n > 2`, an element $`w \in H^1(M)` satisfies
$`E_g(w, v) = c \int |w|^{p_n - 2} w v \, dV` for every $`v \in H^1(M)` if and only if it satisfies
the integrated-by-parts identity
$`\int w (L_g \varphi) \, dV = c \int |w|^{p_n - 2} w \varphi \, dV` against every smooth function
$`\varphi`. -/
theorem forall_energyForm_eq_iff_forall_contMDiff_integral_conformalLaplacian_eq
    [I.Boundaryless] (hn : 2 < finrank ℝ E) (w : SobolevH1 I M) (c : ℝ) :
    (∀ v : SobolevH1 I M, energyForm I w v =
        c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
          SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M) ↔
      ∀ φ : C^∞⟮I, M; ℝ⟯,
        ∫ x, SobolevH1.toLp w x * conformalLaplacian I φ x ∂riemannianVolume I M =
          c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
            SobolevH1.toLp w x * φ x ∂riemannianVolume I M := by
  have hp2 := two_lt_criticalExponent hn
  have hφ_rhs (φ : C^∞⟮I, M; ℝ⟯) :
      ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
          SobolevH1.toLp w x * SobolevH1.toLp (SobolevH1.ofSmooth φ) x ∂riemannianVolume I M =
        ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
          SobolevH1.toLp w x * φ x ∂riemannianVolume I M :=
    integral_congr_ae <| (SobolevH1.toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ by
      dsimp only; rw [hx]
  refine ⟨fun h φ ↦ by rw [← energyForm_ofSmooth_right w φ, h (SobolevH1.ofSmooth φ), hφ_rhs],
    fun h v ↦ SobolevH1.induction_on v
      (isClosed_eq (energyForm I w).continuous
        (continuous_const.mul (SobolevH1.continuous_integral_abs_toLp_rpow_sub_two_mul hn
          (by linarith) (criticalExponent_def _).le w)))
      fun φ ↦ by rw [energyForm_ofSmooth_right w φ, h φ, hφ_rhs]⟩

/-- Smooth-direction stationarity implies the weak Euler–Lagrange equation on all of $`H^1`. -/
private theorem exists_energyForm_eq_of_forall_ofSmooth_hasDerivAt [I.Boundaryless]
    (hn : 2 < finrank ℝ E) {w : SobolevH1 I M} (hw : w ≠ 0)
    (hcrit : ∀ φ : C^∞⟮I, M; ℝ⟯,
      HasDerivAt (fun t : ℝ ↦ weakYamabeQuotient I (w + t • SobolevH1.ofSmooth φ)) 0 0) :
    ∃ c : ℝ, ∀ v : SobolevH1 I M, energyForm I w v =
      c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M := by
  let p := criticalExponent (finrank ℝ E)
  let N := ∫ x, |SobolevH1.toLp w x| ^ p ∂riemannianVolume I M
  have hp := two_lt_criticalExponent hn
  have hN0 : 0 < N := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn (by linarith)
    (criticalExponent_def _).le).2 hw
  have hNp : 0 < N ^ (2 / p) := Real.rpow_pos_of_pos hN0 _
  let c₀ := weakYamabeQuotient I w * N ^ (2 / p) / N
  refine ⟨c₀, fun v ↦ SobolevH1.induction_on v
    (isClosed_eq (energyForm I w).continuous
      (continuous_const.mul (SobolevH1.continuous_integral_abs_toLp_rpow_sub_two_mul hn
        (by linarith) (criticalExponent_def _).le w))) fun φ ↦ ?_⟩
  have h0 := (hasDerivAt_weakYamabeQuotient_add_smul hn hw (SobolevH1.ofSmooth φ)).unique (hcrit φ)
  have hsub := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left two_ne_zero)
  rw [energyForm_comm (SobolevH1.ofSmooth φ) w, div_eq_iff hNp.ne'] at hsub
  rw [hsub]; dsimp only [c₀]; ring

/-- *The weak Euler–Lagrange equation of the Yamabe quotient on $`H^1`.* On a closed manifold of
dimension $`n > 2`, a nonzero $`w \in H^1(M)` has vanishing directional derivative of
{name}`weakYamabeQuotient` in every $`H^1` direction $`v` if and only if it satisfies
$`E_g(w, v) = c \int |w|^{p_n - 2} w v \, dV` for some constant $`c` and all $`v \in H^1(M)`. -/
theorem forall_hasDerivAt_weakYamabeQuotient_add_smul_iff_exists_energyForm_eq
    [I.Boundaryless] (hn : 2 < finrank ℝ E) {w : SobolevH1 I M} (hw : w ≠ 0) :
    (∀ v : SobolevH1 I M,
        HasDerivAt (fun t : ℝ ↦ weakYamabeQuotient I (w + t • v)) 0 0) ↔
      ∃ c : ℝ, ∀ v : SobolevH1 I M, energyForm I w v =
        c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
          SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M := by
  refine ⟨fun h ↦ exists_energyForm_eq_of_forall_ofSmooth_hasDerivAt hn hw
    fun φ ↦ h (SobolevH1.ofSmooth φ), ?_⟩
  rintro ⟨c, hc⟩ v
  let p := criticalExponent (finrank ℝ E)
  let N := ∫ x, |SobolevH1.toLp w x| ^ p ∂riemannianVolume I M
  have hp := two_lt_criticalExponent hn
  have hN0 : 0 < N := (SobolevH1.integral_abs_toLp_rpow_pos_iff hn (by linarith)
    (criticalExponent_def _).le).2 hw
  have hNp : 0 < N ^ (2 / p) := Real.rpow_pos_of_pos hN0 _
  have hc₀ : weakYamabeQuotient I w * N ^ (2 / p) / N = c := by
    rw [weakYamabeQuotient_eq_of_energyForm_eq hn hc, mul_assoc,
      ← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one, mul_div_cancel_right₀ c hN0.ne']
  convert hasDerivAt_weakYamabeQuotient_add_smul hn hw v using 1
  rw [energyForm_comm v w, hc v, ← hc₀]
  have hNne : (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M) ≠ 0 := hN0.ne'
  have hNpne : (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E)
      ∂riemannianVolume I M) ^ (2 / criticalExponent (finrank ℝ E)) ≠ 0 := hNp.ne'
  dsimp only [N, p]; field_simp; ring

/-- *Smooth-direction stationarity suffices on $`H^1`.* On a closed manifold of dimension $`n > 2`,
a nonzero $`w \in H^1(M)` is stationary for {name}`weakYamabeQuotient` along all smooth
perturbations $`\operatorname{ofSmooth}(\varphi)` if and only if it satisfies the weak
Euler–Lagrange equation against all $`v \in H^1(M)`. -/
theorem forall_ofSmooth_hasDerivAt_weakYamabeQuotient_iff_exists_energyForm_eq
    [I.Boundaryless] (hn : 2 < finrank ℝ E) {w : SobolevH1 I M} (hw : w ≠ 0) :
    (∀ φ : C^∞⟮I, M; ℝ⟯,
        HasDerivAt (fun t : ℝ ↦ weakYamabeQuotient I (w + t • SobolevH1.ofSmooth φ)) 0 0) ↔
      ∃ c : ℝ, ∀ v : SobolevH1 I M, energyForm I w v =
        c * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
          SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M :=
  ⟨exists_energyForm_eq_of_forall_ofSmooth_hasDerivAt hn hw, fun h φ ↦
    (forall_hasDerivAt_weakYamabeQuotient_add_smul_iff_exists_energyForm_eq hn hw).2 h
      (SobolevH1.ofSmooth φ)⟩

/-- *Weak Euler–Lagrange equation for almost everywhere nonnegative $`H^1` functions.* When
{lean}`0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp w`, criticality of $`w \ne 0` is equivalent to the
weak Yamabe equation $`E_g(w, v) = c \int w^{p_n - 1} v \, dV`. -/
theorem forall_hasDerivAt_weakYamabeQuotient_add_smul_iff_exists_energyForm_eq_of_ae_nonneg
    [I.Boundaryless] (hn : 2 < finrank ℝ E) {w : SobolevH1 I M} (hw : w ≠ 0)
    (hnn : 0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp w) :
    (∀ v : SobolevH1 I M,
        HasDerivAt (fun t : ℝ ↦ weakYamabeQuotient I (w + t • v)) 0 0) ↔
      ∃ c : ℝ, ∀ v : SobolevH1 I M, energyForm I w v =
        c * ∫ x, SobolevH1.toLp w x ^ (criticalExponent (finrank ℝ E) - 1) *
          SobolevH1.toLp v x ∂riemannianVolume I M := by
  have hp := two_lt_criticalExponent hn
  have hae (v : SobolevH1 I M) :
      ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
          SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M =
        ∫ x, SobolevH1.toLp w x ^ (criticalExponent (finrank ℝ E) - 1) *
          SobolevH1.toLp v x ∂riemannianVolume I M :=
    integral_congr_ae <| hnn.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [abs_of_nonneg hx, ← Real.rpow_add_one' hx (by linarith)]; ring_nf
  simpa only [hae] using
    forall_hasDerivAt_weakYamabeQuotient_add_smul_iff_exists_energyForm_eq hn hw

end FirstVariation

/-! ### Lower bounds, equality of weak and smooth infima, and Aubin's bound -/

section InvariantAndBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Smooth density and norm continuity propagate any lower bound from nonzero smooth functions to
nonzero $`H^1` elements. -/
private theorem le_weakYamabeQuotient_of_forall_ofSmooth (hn : 2 < finrank ℝ E) {c : ℝ}
    (hc : ∀ u : C^∞⟮I, M; ℝ⟯, (u : M → ℝ) ≠ 0 → c ≤ yamabeQuotient I u)
    {w : SobolevH1 I M} (hw : w ≠ 0) :
    c ≤ weakYamabeQuotient I w := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hnhds : {v : SobolevH1 I M | v ≠ 0 ∧
      weakYamabeQuotient I v < weakYamabeQuotient I w + ε} ∈ 𝓝 w :=
    Filter.inter_mem (isOpen_ne.mem_nhds hw)
      ((continuousAt_weakYamabeQuotient hn hw).eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε)))
  obtain ⟨_, ⟨hne, hlt⟩, u, rfl⟩ :=
    mem_closure_iff_nhds.1 (SobolevH1.denseRange_ofSmooth w) _ hnhds
  rw [weakYamabeQuotient_ofSmooth] at hlt
  refine (hc u fun h ↦ hne ?_).trans_lt hlt
  have hu0 : u = 0 := ContMDiffMap.ext (congrFun h)
  simp [hu0]

/-- *Scalar-curvature lower bound on $`H^1`.* On a closed manifold of dimension $`n > 2`, every
$`w \in H^1(M)` satisfies $`Q_g(w) \ge -\|\operatorname{Scal}_g^-\|_{L^{n/2}}`. -/
theorem neg_integral_scalarCurvature_negPart_rpow_le_weakYamabeQuotient
    (hn : 2 < finrank ℝ E) (w : SobolevH1 I M) :
    -(∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x)⁻ ^
        ((finrank ℝ E : ℝ) / 2) ∂riemannianVolume I M) ^ (2 / (finrank ℝ E : ℝ)) ≤
      weakYamabeQuotient I w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [weakYamabeQuotient_zero]
    exact neg_nonpos.2 (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (negPart_nonneg _) _) _)
  · exact le_weakYamabeQuotient_of_forall_ofSmooth hn
      (fun u _ ↦ neg_integral_scalarCurvature_negPart_rpow_le_yamabeQuotient hn
        (u.contMDiff.of_le (by simp))) hw

/-- On a closed manifold of dimension $`n > 2`, the weak Yamabe quotients of nonzero $`H^1` elements
are bounded below. -/
theorem bddBelow_image_weakYamabeQuotient (hn : 2 < finrank ℝ E) :
    BddBelow (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) :=
  ⟨_, fun _ ⟨w, _, h⟩ ↦ h ▸ neg_integral_scalarCurvature_negPart_rpow_le_weakYamabeQuotient hn w⟩

/-- *The Yamabe invariant bounds the energy.* In dimension $`n > 2`, every $`w \in H^1(M)` satisfies
$`Y \left(\int |w|^{p_n} \, dV\right)^{2 / p_n} \le E_g(w, w)`, where $`Y` is the infimum of the
weak Yamabe quotient over the nonzero elements of $`H^1(M)`. -/
theorem sInf_weakYamabeQuotient_mul_le_energyForm (hn : 2 < finrank ℝ E) (w : SobolevH1 I M) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) *
        (∫ x, |SobolevH1.toLp w x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
          (2 / criticalExponent (finrank ℝ E)) ≤ energyForm I w w := by
  have hpos := SobolevH1.integral_abs_toLp_rpow_pos_iff (I := I) (M := M) hn
    (criticalExponent_pos hn) (criticalExponent_def _).le (w := w)
  rcases eq_or_ne w 0 with rfl | hw
  · have hN : ∫ x, |SobolevH1.toLp (0 : SobolevH1 I M) x| ^ criticalExponent (finrank ℝ E)
        ∂riemannianVolume I M = 0 :=
      le_antisymm (not_lt.1 fun h ↦ hpos.1 h rfl)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [hN, Real.zero_rpow (div_pos two_pos (criticalExponent_pos hn)).ne', mul_zero]
    simp
  have hQ := csInf_le (bddBelow_image_weakYamabeQuotient hn) (mem_image_of_mem _ hw)
  rwa [weakYamabeQuotient_def, le_div_iff₀ (Real.rpow_pos_of_pos (hpos.2 hw) _)] at hQ

/-- *Positive scalar curvature bounds the weak Yamabe quotient away from zero.* On a closed manifold
of dimension $`n > 2` with $`\operatorname{Scal}_g > 0`, there is a constant $`C > 0` such that
$`C \le \operatorname{weakYamabeQuotient}(I, w)` for every nonzero $`w \in H^1(M)`. -/
theorem exists_pos_le_weakYamabeQuotient_of_scalarCurvature_pos (hn : 2 < finrank ℝ E)
    (hS : ∀ x, 0 < (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    ∃ C, 0 < C ∧ ∀ w : SobolevH1 I M, w ≠ 0 → C ≤ weakYamabeQuotient I w := by
  obtain ⟨C, hC0, hCu⟩ := exists_pos_le_yamabeQuotient_of_scalarCurvature_pos (I := I) hn hS
  exact ⟨C, hC0, fun w hw ↦ le_weakYamabeQuotient_of_forall_ofSmooth hn
    (fun u hu0 ↦ hCu u (u.contMDiff.of_le (by simp)) hu0) hw⟩

/-- *The Yamabe invariant for constant nonpositive scalar curvature.* If the scalar curvature of a
nonempty closed manifold of dimension $`n > 2` is a constant $`c \le 0`, then the least weak Yamabe
quotient of a nonzero $`H^1` element is $`c \operatorname{Vol}(g)^{2 / n}`, attained by the
constants. So a flat metric has Yamabe invariant $`0`, and a hyperbolic metric, of scalar curvature
$`-n(n - 1)`, has Yamabe invariant $`-n (n - 1) \operatorname{Vol}(g)^{2 / n}`. -/
theorem isLeast_image_weakYamabeQuotient_of_scalarCurvature_eq [Nonempty M]
    (hn : 2 < finrank ℝ E) {c : ℝ} (hc : c ≤ 0)
    (hS : ∀ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = c) :
    IsLeast (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})
      (c * riemannianTotalVolume I M ^ (2 / (finrank ℝ E : ℝ))) := by
  refine ⟨⟨SobolevH1.ofSmooth 1, SobolevH1.ofSmooth_one_ne_zero, ?_⟩, ?_⟩
  · rw [weakYamabeQuotient_ofSmooth]
    exact yamabeQuotient_one_of_scalarCurvature_eq (by omega) hS
  · have hle := (isLeast_image_yamabeQuotient_of_scalarCurvature_eq (I := I) hn hc hS).2
    rintro _ ⟨w, hw, rfl⟩
    exact le_weakYamabeQuotient_of_forall_ofSmooth hn
      (fun u hu0 ↦ hle ⟨u, ⟨u.contMDiff.of_le (by simp), hu0⟩, rfl⟩) hw

/-- *Equality of weak and smooth Yamabe infima.* On a closed manifold of dimension $`n > 2`, the
infimum of {name}`weakYamabeQuotient` over nonzero $`H^1` elements equals the infimum of
{name}`yamabeQuotient` over nonzero smooth functions. -/
theorem sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient (hn : 2 < finrank ℝ E) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) =
      sInf (yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ u ≠ 0}) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [eq_empty_of_forall_notMem (s := {w : SobolevH1 I M | w ≠ 0})
        fun w hw ↦ hw (Subsingleton.elim w 0),
      eq_empty_of_forall_notMem (s := {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ u ≠ 0})
        fun u hu ↦ hu.2 (Subsingleton.elim u 0), image_empty, image_empty]
  let W := weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}
  let S := yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ u ≠ 0}
  have hSW : S ⊆ W := by
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    let u' : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
    have heq : ∫ x, |SobolevH1.toLp (SobolevH1.ofSmooth u') x| ^
        criticalExponent (finrank ℝ E) ∂riemannianVolume I M =
        ∫ x, |u x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M :=
      integral_congr_ae <| (SobolevH1.toLp_ofSmooth_ae_eq u').mono fun x hx ↦ by
        dsimp only; rw [hx]; rfl
    exact ⟨SobolevH1.ofSmooth u',
      (SobolevH1.integral_abs_toLp_rpow_pos_iff hn (criticalExponent_pos hn)
        (criticalExponent_def _).le).1
        (heq ▸ integral_abs_rpow_pos hu.continuous hu0 (criticalExponent_pos hn)),
      weakYamabeQuotient_ofSmooth u'⟩
  have hS_ne : S.Nonempty := ⟨_, ⟨fun _ ↦ 1, ⟨contMDiff_const,
    fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary M))⟩, rfl⟩⟩
  have hbW : BddBelow W := bddBelow_image_weakYamabeQuotient hn
  refine le_antisymm (csInf_le_csInf hbW hS_ne hSW) (le_csInf (hS_ne.mono hSW) ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact le_weakYamabeQuotient_of_forall_ofSmooth hn
    (fun u hu0 ↦ csInf_le (hbW.mono hSW) ⟨u, ⟨u.contMDiff, hu0⟩, rfl⟩) hw

/-- *Equality of the weak Yamabe infimum and the positive smooth Yamabe infimum.* On a closed
manifold of dimension $`n > 2`, the infimum of {name}`weakYamabeQuotient` over
$`\{w \in H^1(M) \mid w \ne 0\}` equals the infimum of {name}`yamabeQuotient` over strictly positive
smooth functions. -/
theorem sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient_pos (hn : 2 < finrank ℝ E) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) =
      sInf (yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, 0 < u x}) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hR : {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, 0 < u x} = {0} :=
      Set.ext fun u ↦ ⟨fun _ ↦ Subsingleton.elim u 0,
        fun hu ↦ hu ▸ ⟨contMDiff_const, fun x ↦ hM.elim x⟩⟩
    rw [eq_empty_of_forall_notMem (s := {w : SobolevH1 I M | w ≠ 0})
        fun w hw ↦ hw (Subsingleton.elim w 0),
      image_empty, Real.sInf_empty, hR, image_singleton, csInf_singleton]
    simpa using (weakYamabeQuotient_ofSmooth (I := I) (0 : C^∞⟮I, M; ℝ⟯))
  · rw [sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient hn,
      ← sInf_yamabeQuotient_pos_eq hn (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))]

/-- *The weak Yamabe invariant is an infimum over nonnegative elements.* On a closed manifold
of dimension $`n > 2`, the infimum of {name}`weakYamabeQuotient` over nonzero $`H^1` elements with
nonnegative value in $`L^2` equals its infimum over all nonzero $`H^1` elements. -/
theorem sInf_weakYamabeQuotient_nonneg_eq (hn : 2 < finrank ℝ E) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0 ∧ 0 ≤ SobolevH1.toLp w}) =
      sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) := by
  have hST : {w : SobolevH1 I M | w ≠ 0 ∧ 0 ≤ SobolevH1.toLp w} ⊆ {w | w ≠ 0} :=
    fun _ hw ↦ hw.1
  have hbT := bddBelow_image_weakYamabeQuotient (I := I) (M := M) hn
  have key (w : SobolevH1 I M) (hw : w ≠ 0) : ∃ w' ∈ {w : SobolevH1 I M | w ≠ 0 ∧
      0 ≤ SobolevH1.toLp w}, weakYamabeQuotient I w' ≤ weakYamabeQuotient I w := by
    obtain ⟨w', hw', hQ⟩ := exists_toLp_eq_abs_and_weakYamabeQuotient_le w
    refine ⟨w', ⟨fun h0 ↦ hw (SobolevH1.toLp_injective ?_), hw' ▸ abs_nonneg _⟩, hQ⟩
    rw [map_zero, ← norm_eq_zero, ← norm_abs_eq_norm, ← hw', h0, map_zero, norm_zero]
  rcases eq_empty_or_nonempty {w : SobolevH1 I M | w ≠ 0} with hT | ⟨w₀, hw₀⟩
  · rw [hT, subset_empty_iff.1 (hST.trans hT.subset)]
  obtain ⟨w₁, hw₁, -⟩ := key w₀ hw₀
  refine le_antisymm (le_csInf ⟨_, mem_image_of_mem _ hw₀⟩ ?_)
    (csInf_le_csInf hbT ⟨_, mem_image_of_mem _ hw₁⟩ (image_mono hST))
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨w', hw'S, hQ⟩ := key w hw
  exact (csInf_le (hbT.mono (image_mono hST)) (mem_image_of_mem _ hw'S)).trans hQ

/-- *Aubin's universal upper bound for positive smooth functions.* On a closed manifold of dimension
$`n > 2`, for every $`\varepsilon > 0` there is a strictly positive smooth function $`u` with
$`\operatorname{yamabeQuotient}(I, u) < \operatorname{sphereYamabeConstant}(n) + \varepsilon`. -/
theorem exists_yamabeQuotient_lt (hn : 2 < finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
      yamabeQuotient I u < sphereYamabeConstant (finrank ℝ E) + ε := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, contMDiff_const, fun x ↦ hM.elim x, ?_⟩
    have h0 : yamabeQuotient I (0 : M → ℝ) = 0 := by
      simpa using (weakYamabeQuotient_ofSmooth (I := I) (0 : C^∞⟮I, M; ℝ⟯)).symm
    rw [h0]
    exact add_pos (sphereYamabeConstant_pos (by omega)) hε
  obtain ⟨v, hv, -, -, -, hv_pos, hvQ⟩ :=
    exists_contMDiff_hasCompactSupport_yamabeQuotient_lt (I := I) (M := M) hn isOpen_univ
      (univ_nonempty (α := M)) hε
  exact exists_contMDiff_pos_yamabeQuotient_lt hn (by simp) hv
    (fun h ↦ by subst h; simp [Real.zero_rpow (criticalExponent_pos hn).ne'] at hv_pos) hvQ

/-- *Aubin's bound for the smooth Yamabe invariant.* On a closed manifold of dimension $`n > 2`,
the infimum of {name}`yamabeQuotient` over strictly positive smooth functions is at most
{forward_lean}`sphereYamabeConstant n`. -/
theorem sInf_yamabeQuotient_pos_le_sphereYamabeConstant (hn : 2 < finrank ℝ E) :
    sInf (yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, 0 < u x}) ≤
      sphereYamabeConstant (finrank ℝ E) := by
  have hb : BddBelow (yamabeQuotient I '' {u : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, 0 < u x}) :=
    ⟨_, fun _ ⟨u, hu, h⟩ ↦
      h ▸ neg_integral_scalarCurvature_negPart_rpow_le_yamabeQuotient hn (hu.1.of_le (by simp))⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hu_pos, huQ⟩ := exists_yamabeQuotient_lt (I := I) (M := M) hn hε
  exact (csInf_le hb ⟨u, ⟨hu, hu_pos⟩, rfl⟩).trans_lt huQ

/-- *Aubin's bound for the weak Yamabe invariant.* On a closed manifold of dimension $`n > 2`, the
infimum of {name}`weakYamabeQuotient` over nonzero $`H^1` elements is at most
{forward_lean}`sphereYamabeConstant n`. -/
theorem sInf_weakYamabeQuotient_le_sphereYamabeConstant (hn : 2 < finrank ℝ E) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ≤
      sphereYamabeConstant (finrank ℝ E) := by
  rw [sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient_pos hn]
  exact sInf_yamabeQuotient_pos_le_sphereYamabeConstant hn

end InvariantAndBounds

end TauCeti.Yamabe
