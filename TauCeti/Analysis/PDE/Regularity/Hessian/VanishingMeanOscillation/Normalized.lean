/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Restrict

set_option doc.verso true

/-!
# Normalized $`W^{2,p}` estimates for coefficients of vanishing mean oscillation

The interior, whole-space and shifted $`W^{2,p}` estimates for the non-divergence equation

$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` on
$`\mathbb{R}^{n+1}`, $`1 < p < \infty`,

with coefficients $`a` of vanishing mean oscillation, and their counterparts near a flat boundary
portion and on a half-space for $`u` vanishing on the boundary hyperplane, are proved in
{module}`TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic`,
{module}`TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation` and
{module}`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift` with constants chosen after the
ellipticity constants $`\lambda` and $`\Lambda` are fixed. This file states them with constants
that depend on $`\lambda` and $`\Lambda` only through a bound $`\mathrm{ratio}` for
$`\Lambda / \lambda`, uniformly over all $`\lambda > 0`.

Dividing $`a`, $`b`, $`c`, the shift $`\mu` and the datum $`f` by $`\lambda` does not change the
solutions. It turns the ellipticity constants
$`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda` into
$`1 \le \Lambda / \lambda \le \mathrm{ratio}`
({name}`TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`) and the VMO modulus $`\eta_a` into
$`\eta_a / \lambda` ({name}`Matrix.vmoModulus_toEuclideanCLM_inv_smul_le`). So each estimate
below is its counterpart at the constants $`(1, \mathrm{ratio})` applied to the rescaled
equation. In the normalized statements the VMO threshold reads
$`\eta_a(16 r_0) \le \lambda \delta`, the lower-order bounds read $`r_0 \|b\| \le B \lambda` and
$`r_0^2 |c| \le G \lambda` on the whole space and $`\|b\| \le \beta \lambda` and
$`|c| \le \gamma \lambda` on a ball, and the datum enters as $`\|f\| / \lambda`. For the shifted
equation the threshold reads $`\mu \ge K \lambda r_0^{-2}` and the estimate is
$`\mu \|u\| + \sqrt{\lambda \mu} \|\nabla u\| + \lambda \|D^2 u\| \le C \|f\|`.

## Main declarations

In the TauCeti.PDE namespace:

* {forward}`exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le_of_le_mul`: the interior
  estimate
  $`(R - r)^2 \|D^2 u\|_{L^p(B_r)} \le C (R^2 \|f\|_{L^p(B_R)} / \lambda + \|u\|_{L^p(B_R)})`;
* The interior estimate with lower-order terms,
  {forward}`exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul`,
  states
  $`(R - r)^2 \|D^2 u\|_{L^p(B_r)} \le C (R^2 \|f\|_{L^p(B_R)} / \lambda + (1 + \beta R + \gamma R^2)^2 \|u\|_{L^p(B_R)})`;
* {forward}`exists_lpNorm_iteratedGradient_ball_le_of_memVMO_of_le_mul`: its form below a radius
  $`r_0` attached to a field of vanishing mean oscillation;
* {forward}`exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul` and
  {forward}`exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO_of_le_mul`: the
  whole-space estimate
  $`\|D^2 u\|_{L^p} \le C (\|f\|_{L^p} / \lambda + r_0^{-2} \|u\|_{L^p})`;
* the whole-space estimate with lower-order terms and its form for a field of vanishing mean
  oscillation:
  {forward}`exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul`
  {forward}`exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_memVMO_of_le_mul`
* Krylov's estimate with a zero-order shift, without and with lower-order terms, and its form for a
  field of vanishing mean oscillation:
  {forward}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`
  {forward}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_add_inner_add_mul_sub_mul_eq`
  {forward}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
* {forward}`exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le_of_le_mul` and
  {forward}`exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO_of_le_mul`: the estimate near
  a flat boundary portion,
  $`\|D^2 u\|_{L^p(\Omega \cap B_{R/2})} \le C (\|f\| / \lambda + R^{-1} \|\nabla u\| + R^{-2} \|u\|)`
  with the norms on the right over $`\Omega \cap B_R`;
* {forward}`exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul` and
  {forward}`exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt_of_le_mul`: the half-space
  estimate
  $`\|D^2 u\|_{L^p(H)} \le C (\|f\|_{L^p(H)} / \lambda + r_0^{-2} \|u\|_{L^p(H)})`;
* Krylov's estimate with a zero-order shift on a half-space, and its form for a field of
  vanishing mean oscillation:
  {forward}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt`
  {forward}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_memVMO_of_inner_lt`

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475, Theorem 2.6.
* F. Chiarenza, M. Frasca, P. Longo, _Interior $`W^{2,p}` estimates for non divergence elliptic
  equations with discontinuous coefficients_, Ricerche Mat. *40* (1991), 149–168.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace Metric Set
open Matrix (toEuclideanCLM_smul_apply locallyIntegrable_toEuclideanCLM_smul
  vmoModulus_toEuclideanCLM_inv_smul_le)
open scoped ENNReal NNReal InnerProductSpace ContDiff

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Rescaling

variable {X ι : Type*} [Fintype ι]

/-- Dividing the principal part of the non-divergence operator by $`\lambda`. -/
private theorem sum_inv_smul_mul_eq (lam : ℝ) (a : X → Matrix ι ι ℝ) (x : X)
    (g : ι → ι → ℝ) :
    ∑ i, ∑ j, (lam⁻¹ • a) x i j * g i j = lam⁻¹ * ∑ i, ∑ j, a x i j * g i j := by
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end Rescaling

/-- From the normalized shifted estimate for $`\lambda^{-1} \mu`, $`\lambda^{-1} \cdot f` and
$`\lambda > 0`, the estimate
$`\mu \|u\| + \sqrt{\lambda \mu} \|\nabla u\| + \lambda \|D^2 u\| \le C \|f\|`. -/
private theorem mul_add_sqrt_mul_add_mul_le_of_le {lam μ U V D C F : ℝ} (hlam : 0 < lam)
    (h : lam⁻¹ * μ * U + √(lam⁻¹ * μ) * V + D ≤ C * (lam⁻¹ * F)) :
    μ * U + √(lam * μ) * V + lam * D ≤ C * F := by
  have hsq : √(lam * μ) = lam * √(lam⁻¹ * μ) := by
    rw [show lam * μ = lam ^ 2 * (lam⁻¹ * μ) by field_simp, Real.sqrt_mul (sq_nonneg lam),
      Real.sqrt_sq hlam.le]
  have h' := mul_le_mul_of_nonneg_left h hlam.le
  calc μ * U + √(lam * μ) * V + lam * D
      = lam * (lam⁻¹ * μ * U + √(lam⁻¹ * μ) * V + D) := by
        rw [hsq]
        field_simp
    _ ≤ lam * (C * (lam⁻¹ * F)) := h'
    _ = C * F := by field_simp

/-- On the whole space, the representative of $`\lambda^{-1} \cdot f` for an $`L^p` class {lean}`f`
is almost everywhere $`\lambda^{-1}` times that of {lean}`f`. -/
private theorem ae_coeFn_inv_smul {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {q : ℝ≥0∞} (lam : ℝ) (f : Lp ℝ q (μ.restrict (⊤ : Opens X))) :
    ∀ᵐ x ∂μ, (lam⁻¹ • f) x = lam⁻¹ * f x :=
  ((Lp.coeFn_smul lam⁻¹ f).filter_mono Measure.ae_le_ae_restrict_coe_opens_top).mono
    fun x hx => by rw [hx, Pi.smul_apply, smul_eq_mul]

section LowerOrder

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A drift bound $`r \|b\| \le B \lambda` becomes $`r \|\lambda^{-1} \cdot b\| \le B` once
{lean}`b` is divided by $`\lambda > 0`. -/
private theorem ae_mul_norm_inv_smul_le {b : X → E} {lam r B : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, r * ‖b x‖ ≤ B * lam) : ∀ᵐ x ∂μ, r * ‖(lam⁻¹ • b) x‖ ≤ B :=
  h.mono fun _ hx => (mul_norm_inv_smul_le_iff hlam).2 hx

/-- A potential bound $`r |c| \le G \lambda` becomes $`r |\lambda^{-1} c| \le G` once {lean}`c` is
divided by $`\lambda > 0`. -/
private theorem ae_mul_abs_inv_mul_le {c : X → ℝ} {lam r G : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, r * |c x| ≤ G * lam) : ∀ᵐ x ∂μ, r * |lam⁻¹ * c x| ≤ G :=
  ae_mul_norm_inv_smul_le (b := c) hlam h

/-- A drift bound $`\|b\| \le B \lambda` on {lean}`s` becomes $`\|\lambda^{-1} \cdot b\| \le B` on
{lean}`s` once {lean}`b` is divided by $`\lambda > 0`. -/
private theorem ae_norm_inv_smul_le_of_mem {b : X → E} {s : Set X} {lam B : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, x ∈ s → ‖b x‖ ≤ B * lam) : ∀ᵐ x ∂μ, x ∈ s → ‖(lam⁻¹ • b) x‖ ≤ B :=
  h.mono fun _ hx hxs => (norm_inv_smul_le_iff hlam).2 ((hx hxs).trans_eq (mul_comm _ _))

/-- A potential bound $`|c| \le G \lambda` on {lean}`s` becomes $`|\lambda^{-1} c| \le G` on
{lean}`s` once {lean}`c` is divided by $`\lambda > 0`. -/
private theorem ae_abs_inv_mul_le_of_mem {c : X → ℝ} {s : Set X} {lam G : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ x ∂μ, x ∈ s → |c x| ≤ G * lam) : ∀ᵐ x ∂μ, x ∈ s → |lam⁻¹ * c x| ≤ G :=
  ae_norm_inv_smul_le_of_mem (b := c) hlam h

end LowerOrder

section Interior

/-- *The interior Calderón–Zygmund estimate with lower-order terms for coefficients of vanishing
mean oscillation, normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`,
{lean}`p` and {lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable, uniformly elliptic with the constants $`\lambda, \Lambda` on $`B(x_0, 2 R)`, and
of VMO modulus $`\eta_a(16 R) \le \lambda \delta`, and let $`b` and $`c` be measurable lower-order
coefficients with $`\|b(x)\| \le \beta \lambda` and $`|c(x)| \le \gamma \lambda` for almost every
$`x \in B_R = B(x_0, R)`. Let $`r < R` with $`B_R \subseteq \Omega`. Then every
$`u \in W^{2,p}(\Omega)` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` almost
everywhere on $`B_R` satisfies

$`(R - r)^2 \|D^2 u\|_{L^p(B_r)} \le C \left(R^2 \|f\|_{L^p(B_R)} / \lambda + (1 + \beta R + \gamma R^2)^2 \|u\|_{L^p(B_R)}\right)`.

In the TauCeti.PDE namespace this is
{name}`exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le`
with constants uniform in $`\lambda`: the coefficients enter only through $`\Lambda / \lambda`, the
normalized VMO modulus $`\eta_a / \lambda` and the dimensionless bounds $`\beta R` for
$`R \|b\|_\infty / \lambda` and $`\gamma R^2` for $`R^2 \|c\|_\infty / \lambda`. -/
theorem
  exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {R β γ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ * lam) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * (lpNorm f p (volume.restrict (ball x₀ R)) / lam) +
            (1 + β * R + γ * R ^ 2) ^ 2 *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) :=
  exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio |>.elim fun C ⟨δ, hδ, H⟩ =>
    ⟨C, δ, hδ, fun {lam Lam a b c x₀ R β γ} hloc hell hratio hη hb hbβ hc hcγ {Omega} hR u f heq
        {r} hrR => by
      have hlam : 0 < lam := hell.pos
      -- Divide `a`, `b`, `c` and `f` by `λ` and apply the estimate at the constants `(1, ratio)`.
      have h := H (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x)
        (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹) (hell.inv_smul_of_le_mul hratio)
        (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (hb.const_smul _)
        (ae_norm_inv_smul_le_of_mem hlam hbβ) (hc.const_mul _) (ae_abs_inv_mul_le_of_mem hlam hcγ)
        hR u (lam⁻¹ • f) (heq.mono fun x hx => by
          rw [sum_inv_smul_mul_eq, Pi.smul_apply, Pi.smul_apply, real_inner_smul_left, ← hx,
            smul_eq_mul]
          ring) hrR
      rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h⟩

/-- *The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation,
normalized by the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`. There are
constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the
following property. Let $`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be
a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose
operators $`a(x)` are locally integrable, uniformly elliptic with the constants $`\lambda, \Lambda`
on $`B(x_0, 2 R)`, and of VMO modulus $`\eta_a(16 R) \le \lambda \delta`. Let $`r < R` with
$`B(x_0, R) \subseteq \Omega`. Then every $`u \in W^{2,p}(\Omega)` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f` almost everywhere on $`B_R = B(x_0, R)` satisfies

$`(R - r)^2 \|D^2 u\|_{L^p(B_r)} \le C \left(R^2 \|f\|_{L^p(B_R)} / \lambda + \|u\|_{L^p(B_R)}\right)`.

This is {name}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le` with
constants uniform in $`\lambda`. -/
theorem exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      ∀ {r : ℝ}, r < R →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 * (lpNorm f p (volume.restrict (ball x₀ R)) / lam) +
            lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) :=
  exists_mul_lpNorm_iteratedGradient_ball_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
      (n := n) hp hp_top ratio |>.elim fun C ⟨δ, hδ, hmain⟩ =>
    ⟨C, δ, hδ, fun {lam Lam a x₀ R} hloc hell hratio hη {Omega} hR u f heq {r} hrR => by
      simpa using hmain (b := 0) (c := 0) (β := 0) (γ := 0) hloc hell hratio hη
        aestronglyMeasurable_const (ae_of_all _ fun _ _ => by simp) aestronglyMeasurable_const
        (ae_of_all _ fun _ _ => by simp) hR u f (heq.mono fun x hx => by simpa using hx) hrR⟩

/-- *The interior Calderón–Zygmund estimate for coefficients of vanishing mean oscillation, below a
radius $`r_0`, normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There is a constant $`C`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with the constants $`\lambda, \Lambda`, whose operators
$`a(x)` have vanishing mean oscillation. Then there is a radius $`r_0 > 0` such that for every ball
$`B_R = B(x_0, R) \subseteq \Omega` with $`R \le r_0`, every $`u \in W^{2,p}(\Omega)` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f` almost everywhere on $`B_R` satisfies

$`\|D^2 u\|_{L^p(B_{R/2})} \le C \left(\|f\|_{L^p(B_R)} / \lambda + R^{-2} \|u\|_{L^p(B_R)}\right)`.

This is {name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_ball_le_of_memVMO` with a constant uniform
in $`\lambda`; the radius $`r_0` depends on $`a`. -/
theorem exists_lpNorm_iteratedGradient_ball_le_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, R ≤ r₀ →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, ball x₀ R ⊆ Omega →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict (ball x₀ R)) / lam +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, H⟩ := exists_lpNorm_iteratedGradient_ball_le_of_memVMO (n := n) hp hp_top 1 ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  have hlam : 0 < lam := hell.pos
  obtain ⟨r₀, hr₀, hr⟩ := H (a := lam⁻¹ • a)
    (by rw [toEuclideanCLM_smul_apply]; exact hvmo.const_smul _) (hell.inv_smul_of_le_mul hratio)
  refine ⟨r₀, hr₀, fun {x₀ R} hRr {Omega} hR u f heq => ?_⟩
  have h := hr hRr hR u (lam⁻¹ • f) (heq.mono fun x hx => by
    rw [sum_inv_smul_mul_eq, hx, Pi.smul_apply, smul_eq_mul])
  rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

end Interior

section WholeSpace

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})`, explicit in the VMO modulus and
normalized by the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`. There are
constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the
following property. Let $`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a
coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose
operators $`a(x)` are locally integrable and uniformly elliptic with the constants
$`\lambda, \Lambda`, and let $`r_0 > 0` be a radius with $`\eta_a(16 r_0) \le \lambda \delta`. Then
every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f \in L^p(\mathbb{R}^{n+1})` almost everywhere
satisfies

$`\|D^2 u\|_{L^p} \le C \left(\|f\|_{L^p} / \lambda + r_0^{-2} \|u\|_{L^p}\right)`.

This is {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`
with constants uniform in $`\lambda`. -/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη u f heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have h := H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.inv_smul_of_le_mul hratio) hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq])
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})` for coefficients of vanishing
mean oscillation, normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There is a constant $`C`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with the constants $`\lambda, \Lambda`, whose operators
$`a(x)` have vanishing mean oscillation. Then there is a radius $`r_0 > 0` such that every
$`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f \in L^p(\mathbb{R}^{n+1})` almost everywhere
satisfies

$`\|D^2 u\|_{L^p} \le C \left(\|f\|_{L^p} / \lambda + r_0^{-2} \|u\|_{L^p}\right)`.

The radius $`r_0` depends on $`a`; any radius with $`\eta_a(16 r_0) \le \lambda \delta` works in
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`.
-/
theorem exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul (n := n) hp
      hp_top ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hell.pos hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, H hvmo.memBMO.locallyIntegrable hell hratio hr₀ hη⟩

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})` with lower-order terms, explicit
in the VMO modulus and normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There is $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, and for all bounds $`B, G \ge 0` a constant $`C`, depending only on {lean}`n`,
{lean}`p`, {lean}`ratio`, $`B` and $`G`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable and uniformly elliptic with the constants $`\lambda, \Lambda`, let $`r_0 > 0` be
a radius with $`\eta_a(16 r_0) \le \lambda \delta`, and let $`b`, $`c` be measurable with
$`r_0 \|b\| \le B \lambda` and $`r_0^2 |c| \le G \lambda` almost everywhere. Then every
$`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f \in L^p(\mathbb{R}^{n+1})`
almost everywhere satisfies

$`\|D^2 u\|_{L^p} \le C \left(\|f\|_{L^p} / \lambda + r_0^{-2} \|u\|_{L^p}\right)`.

In the TauCeti.PDE namespace this is
{name}`exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le` with
constants uniform in $`\lambda`: the coefficients enter only through $`\Lambda / \lambda`, the
normalized VMO modulus $`\eta_a / \lambda` and the dimensionless bounds
$`r_0 \|b\|_\infty / \lambda` and $`r_0^2 \|c\|_\infty / \lambda`. -/
theorem exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ C : ℝ≥0,
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G * lam) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio
  refine ⟨δ, hδ, fun B G => ?_⟩
  obtain ⟨C, hC⟩ := H B G
  refine ⟨C, fun {lam Lam a b c r₀} hloc hell hratio hr₀ hη hb hbB hc hcG u f heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x)
    (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹) (hell.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (hb.const_smul _)
    (ae_mul_norm_inv_smul_le hlam hbB) (hc.const_mul _) (ae_mul_abs_inv_mul_le hlam hcG)
    u (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq, Pi.smul_apply, real_inner_smul_left]
      ring)
  rwa [norm_smul, Real.norm_of_nonneg hlam', inv_mul_eq_div] at h

/-- *The Calderón–Zygmund estimate in $`W^{2,p}(\mathbb{R}^{n+1})` with lower-order terms, for
coefficients of vanishing mean oscillation, normalized by the ellipticity constant.* Let
$`1 < p < \infty`, {lean}`(ratio : ℝ)` and $`B, G \ge 0`. There is a constant $`C`, depending only
on {lean}`n`, {lean}`p`, {lean}`ratio`, {lean}`B` and {lean}`G`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with the constants $`\lambda, \Lambda`, whose operators
$`a(x)` have vanishing mean oscillation. Then there is a radius $`r_0 > 0` such that for every
$`0 < r \le r_0` and all measurable $`b`, $`c` with $`r \|b\| \le B \lambda` and
$`r^2 |c| \le G \lambda` almost everywhere, every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f \in L^p(\mathbb{R}^{n+1})`
almost everywhere satisfies

$`\|D^2 u\|_{L^p} \le C \left(\|f\|_{L^p} / \lambda + r^{-2} \|u\|_{L^p}\right)`.

The radius $`r_0` depends on $`a`. Allowing every $`r \le r_0` lets bounded $`b` and $`c` meet the
bounds $`r \|b\| \le B \lambda` and $`r^2 |c| \le G \lambda` by shrinking $`r`, as in
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_memVMO`.
Any radius with $`\eta_a(16 r) \le \lambda \delta` works in
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul`.
-/
theorem exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) (B G : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {r : ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, 0 < r → r ≤ r₀ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r ^ 2 * |c x| ≤ G * lam) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_norm_iteratedGradient_le_of_add_inner_add_mul_eq_of_vmoModulus_le_of_le_mul (n := n) hp
      hp_top ratio
  obtain ⟨C, hC⟩ := H B G
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hell.pos hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, fun {r b c} hr hrr₀ => hC hvmo.memBMO.locallyIntegrable hell hratio hr
    ((monotone_vmoModulus _ _ (by linarith)).trans hη)⟩

/-- *Krylov's whole-space $`W^{2,p}` estimate with a zero-order shift, explicit in the VMO modulus
and normalized by the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`. There
are constants $`C`, $`K > 0` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and let $`r_0 > 0` be
a radius with $`\eta_a(16 r_0) \le \lambda \delta`. Then for every $`\mu \ge K \lambda r_0^{-2}`,
every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u - \mu u = f \in L^p` almost everywhere satisfies

$`\mu \|u\|_{L^p} + \sqrt{\lambda \mu} \|\nabla u\|_{L^p} + \lambda \|D^2 u\|_{L^p} \le C \|f\|_{L^p}`.

In the TauCeti.PDE namespace this is
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`
with constants uniform in $`\lambda`. The factors $`\lambda` cannot be dropped: for $`a = \lambda I`
the solution of $`\lambda \Delta u - \mu u = f` is $`\lambda^{-1}` times that of
$`\Delta u - (\mu / \lambda) u = f`. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, H⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio
  refine ⟨C, K, δ, hK, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη μ hμ u f heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h := H (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.inv_smul_of_le_mul hratio) hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith))
    u (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq]
      ring)
  rw [norm_smul, Real.norm_of_nonneg hlam'] at h
  exact mul_add_sqrt_mul_add_mul_le_of_le hlam h

/-- *Krylov's whole-space $`W^{2,p}` estimate with a zero-order shift and lower-order terms,
explicit in the VMO modulus and normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`,
{lean}`p` and {lean}`ratio`, and for all bounds $`B, G \ge 0` a constant $`K > 0`, depending
moreover on $`B` and $`G`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, let $`r_0 > 0` be a
radius with $`\eta_a(16 r_0) \le \lambda \delta`, and let $`b`, $`c` be measurable with
$`r_0 \|b\| \le B \lambda` and $`r_0^2 |c| \le G \lambda` almost everywhere. Then for every
$`\mu \ge K \lambda r_0^{-2}`, every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u - \mu u = f \in L^p`
almost everywhere satisfies

$`\mu \|u\|_{L^p} + \sqrt{\lambda \mu} \|\nabla u\|_{L^p} + \lambda \|D^2 u\|_{L^p} \le C \|f\|_{L^p}`.

In the TauCeti.PDE namespace this is
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le`
with constants uniform in $`\lambda`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_add_inner_add_mul_sub_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ K : ℝ, 0 < K ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B * lam) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G * lam) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun B G => ?_⟩
  obtain ⟨K, hK, hKC⟩ := H B G
  refine ⟨K, hK, fun {lam Lam a b c r₀} hloc hell hratio hr₀ hη hb hbB hc hcG μ hμ u f heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have h := hKC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x)
    (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹) (hell.inv_smul_of_le_mul hratio) hr₀
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (hb.const_smul _)
    (ae_mul_norm_inv_smul_le hlam hbB) (hc.const_mul _) (ae_mul_abs_inv_mul_le hlam hcG)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith))
    u (lam⁻¹ • f) (by
      filter_upwards [heq, ae_coeFn_inv_smul lam f] with x hx h
      rw [h, ← hx, sum_inv_smul_mul_eq, Pi.smul_apply, real_inner_smul_left]
      ring)
  rw [norm_smul, Real.norm_of_nonneg hlam'] at h
  exact mul_add_sqrt_mul_add_mul_le_of_le hlam h

/-- *Krylov's whole-space $`W^{2,p}` estimate with a zero-order shift, for coefficients of vanishing
mean oscillation, normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There is a constant $`C`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, whose operators $`a(x)`
have vanishing mean oscillation. Then there is $`\lambda_0 > 0` such that for every
$`\mu \ge \lambda_0`, every $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{i j} a_{i j} \partial_i \partial_j u - \mu u = f \in L^p` almost everywhere satisfies

$`\mu \|u\|_{L^p} + \sqrt{\lambda \mu} \|\nabla u\|_{L^p} + \lambda \|D^2 u\|_{L^p} \le C \|f\|_{L^p}`.

The threshold $`\lambda_0` depends on $`a`. The estimate in terms of the VMO modulus is, in the
TauCeti.PDE namespace,
{name}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`.
-/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, H⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  have hlam : 0 < lam := hell.pos
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * lam * (r₀ ^ 2)⁻¹, by positivity,
    H hvmo.memBMO.locallyIntegrable hell hratio hr₀ hη⟩

end WholeSpace

section HalfSpace

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The $`W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation, normalized by the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`.
There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable, uniformly elliptic with the constants $`\lambda, \Lambda` on $`B(x_0, 2 R)`, and
of VMO modulus $`\eta_a(16 R) \le \lambda \delta`. Let
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, and let $`\Omega` be open with
$`\Omega \cap B_R = H \cap B_R`, where $`B_R = B(x_0, R)`. Then every $`u \in W^{2,p}(\Omega)`
vanishing on this flat boundary portion, in the sense that $`\psi u \in W^{1,p}_0(\Omega)` for every
smooth $`\psi` with compact support in $`B_R`, with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f` almost everywhere on $`\Omega \cap B_R` satisfies

$`\|D^2 u\|_{L^p(\Omega \cap B_{R/2})} \le C \left(\|f\|_{L^p(\Omega \cap B_R)} / \lambda + R^{-1} \|\nabla u\|_{L^p(\Omega \cap B_R)} + R^{-2} \|u\|_{L^p(\Omega \cap B_R)}\right)`.

This is {name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le` with
constants uniform in $`\lambda`. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : E} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ (u : Wkp volume Omega p 2),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      ∀ (f : E → ℝ),
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) / lam +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {lam Lam a x₀ R} hloc hell hratio hη {H ν c₀} hν hH {Omega} hΩH u hu0 f
    heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have h := hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.inv_smul_of_le_mul hratio) (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) hν hH hΩH u
    hu0 (lam⁻¹ • f) (heq.mono fun x hx => by
      rw [sum_inv_smul_mul_eq, hx, Pi.smul_apply, smul_eq_mul])
  rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- *The $`W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation, below a radius $`r_0`, normalized by the ellipticity constant.* Let $`1 < p < \infty`
and {lean}`(ratio : ℝ)`. There is a constant $`C`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with the constants $`\lambda, \Lambda`, whose operators
$`a(x)` have vanishing mean oscillation. Then there is a radius $`r_0 > 0` such that for every ball
$`B_R = B(x_0, R)` with $`R \le r_0` and every open $`\Omega` with $`\Omega \cap B_R = H \cap B_R`
for a half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, every $`u \in W^{2,p}(\Omega)`
vanishing on the flat boundary portion, in the sense that $`\psi u \in W^{1,p}_0(\Omega)` for every
smooth $`\psi` with compact support in $`B_R`, with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f` almost everywhere on $`\Omega \cap B_R` satisfies

$`\|D^2 u\|_{L^p(\Omega \cap B_{R/2})} \le C \left(\|f\|_{L^p(\Omega \cap B_R)} / \lambda + R^{-1} \|\nabla u\|_{L^p(\Omega \cap B_R)} + R^{-2} \|u\|_{L^p(\Omega \cap B_R)}\right)`.

This is {name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO` with a constant
uniform in $`\lambda`; the radius $`r_0` depends on $`a`. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : E} {R : ℝ}, R ≤ r₀ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ (u : Wkp volume Omega p 2),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      ∀ (f : E → ℝ),
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) / lam +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, hC⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO (n := n) hp hp_top 1 ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  have hlam : 0 < lam := hell.pos
  obtain ⟨r₀, hr₀, hr⟩ := hC (a := lam⁻¹ • a)
    (by rw [toEuclideanCLM_smul_apply]; exact hvmo.const_smul _) (hell.inv_smul_of_le_mul hratio)
  refine ⟨r₀, hr₀, fun {x₀ R} hRr {H ν c₀} hν hH {Omega} hΩH u hu0 f heq => ?_⟩
  have h := hr hRr hν hH hΩH u hu0 (lam⁻¹ • f) (heq.mono fun x hx => by
    rw [sum_inv_smul_mul_eq, hx, Pi.smul_apply, smul_eq_mul])
  rwa [lpNorm_const_smul_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- *The Calderón–Zygmund estimate on a half-space, explicit in the VMO modulus and normalized by
the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`. There are constants $`C`
and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following
property. Let $`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a coefficient
matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)`
are locally integrable and uniformly elliptic with the constants $`\lambda, \Lambda`, and let
$`r_0 > 0` be a radius with $`\eta_a(16 r_0) \le \lambda \delta`. Then for every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, every $`u \in W^{2,p}(H)`
vanishing on the boundary hyperplane, in the sense that its first-order part lies in
$`W^{1,p}_0(H)`, with $`\sum_{i j} a_{i j} \partial_i \partial_j u = f \in L^p(H)` almost everywhere
on $`H` satisfies

$`\|D^2 u\|_{L^p(H)} \le C \left(\|f\|_{L^p(H)} / \lambda + r_0^{-2} \|u\|_{L^p(H)}\right)`.

This is {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt` with
constants uniform in $`\lambda`, and the half-space counterpart of
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`.
-/
theorem exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {lam Lam a r₀} hloc hell hratio hr₀ hη {H ν c₀} hν hH u hu f heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have h := hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.inv_smul_of_le_mul hratio) hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) hν hH u
    hu (lam⁻¹ • f) (by
      filter_upwards [heq, Lp.coeFn_smul lam⁻¹ f] with x hx h
      rw [h, sum_inv_smul_mul_eq, Pi.smul_apply, smul_eq_mul, ← hx])
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div] at h

/-- *The Calderón–Zygmund estimate on a half-space for coefficients of vanishing mean oscillation,
normalized by the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`. There is a
constant $`C`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following
property. Let $`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a
coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with the constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is a radius
$`r_0 > 0` such that for every half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with
$`\nu \ne 0`, every $`u \in W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that its
first-order part lies in $`W^{1,p}_0(H)`, with
$`\sum_{i j} a_{i j} \partial_i \partial_j u = f \in L^p(H)` almost everywhere on $`H` satisfies

$`\|D^2 u\|_{L^p(H)} \le C \left(\|f\|_{L^p(H)} / \lambda + r_0^{-2} \|u\|_{L^p(H)}\right)`.

The radius $`r_0` depends on $`a` and not on $`H`; any radius with
$`\eta_a(16 r_0) \le \lambda \delta` works in
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul`. -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ / lam + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt_of_le_mul (n := n) hp hp_top
      ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hell.pos hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, hC hvmo.memBMO.locallyIntegrable hell hratio hr₀ hη⟩

/-- *Krylov's $`W^{2,p}` estimate on a half-space with a zero-order shift, explicit in the VMO
modulus and normalized by the ellipticity constant.* Let $`1 < p < \infty` and {lean}`(ratio : ℝ)`.
There are constants $`C`, $`K > 0` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general, whose operators $`a(x)` are
locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and let $`r_0 > 0` be
a radius with $`\eta_a(16 r_0) \le \lambda \delta`. Then for every $`\mu \ge K \lambda r_0^{-2}`,
every half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, and every
$`u \in W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that its first-order part
lies in $`W^{1,p}_0(H)`, with $`\sum_{i j} a_{i j} \partial_i \partial_j u - \mu u = f \in L^p(H)`
almost everywhere on $`H`,

$`\mu \|u\|_{L^p(H)} + \sqrt{\lambda \mu} \|\nabla u\|_{L^p(H)} + \lambda \|D^2 u\|_{L^p(H)} \le C \|f\|_{L^p(H)}`.

In the TauCeti.PDE namespace this is
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt` with constants
uniform in $`\lambda`, and the half-space counterpart of
{name}`exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`.
-/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ μ : ℝ, K * lam * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top
      1 ratio
  refine ⟨C, K, δ, hK, hδ,
    fun {lam Lam a r₀} hloc hell hratio hr₀ hη μ hμ {H ν c₀} hν hH u hu f heq => ?_⟩
  have hlam : 0 < lam := hell.pos
  have h := hC (a := lam⁻¹ • a) (locallyIntegrable_toEuclideanCLM_smul hloc lam⁻¹)
    (hell.inv_smul_of_le_mul hratio) hr₀ (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ * μ) ((le_inv_mul_iff₀ hlam).2 (by linarith)) hν hH u hu (lam⁻¹ • f) (by
      filter_upwards [heq, Lp.coeFn_smul lam⁻¹ f] with x hx h
      rw [h, sum_inv_smul_mul_eq, Pi.smul_apply, smul_eq_mul, ← hx]
      ring)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)] at h
  exact mul_add_sqrt_mul_add_mul_le_of_le hlam h

/-- *Krylov's $`W^{2,p}` estimate on a half-space with a zero-order shift, for coefficients of
vanishing mean oscillation, normalized by the ellipticity constant.* Let $`1 < p < \infty` and
{lean}`(ratio : ℝ)`. There is a constant $`C`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let
$`0 < \lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, and let $`a` be a coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, whose operators $`a(x)`
have vanishing mean oscillation. Then there is $`\lambda_0 > 0` such that for every
$`\mu \ge \lambda_0`, every half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with
$`\nu \ne 0`, and every $`u \in W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that
its first-order part lies in $`W^{1,p}_0(H)`, with
$`\sum_{i j} a_{i j} \partial_i \partial_j u - \mu u = f \in L^p(H)` almost everywhere on $`H`,

$`\mu \|u\|_{L^p(H)} + \sqrt{\lambda \mu} \|\nabla u\|_{L^p(H)} + \lambda \|D^2 u\|_{L^p(H)} \le C \|f\|_{L^p(H)}`.

The threshold $`\lambda_0` depends on $`a` and not on $`H`. The estimate in terms of the VMO modulus
is
{name}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt`.
-/
theorem exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √(lam * μ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          lam * ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_mul_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp
      hp_top ratio
  refine ⟨C, fun {lam Lam a} hvmo hell hratio => ?_⟩
  have hlam : 0 < lam := hell.pos
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)) (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * lam * (r₀ ^ 2)⁻¹, by positivity,
    hC hvmo.memBMO.locallyIntegrable hell hratio hr₀ hη⟩

end HalfSpace

end PDE

end TauCeti
