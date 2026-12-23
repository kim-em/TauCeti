/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Young
public import TauCeti.Analysis.PDE.Caccioppoli.Truncation
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Caccioppoli inequality with lower-order terms

Let $`u \in H^1(\Omega)` be a weak subsolution of the full divergence-form equation

$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le f` in $`\Omega`,

that is, $`a(u, v) \le \int_{\Omega} f v` for every nonnegative $`v \in H^1_0(\Omega)`, where
$`a(\cdot, \cdot)` is the energy form with drift $`b` and mass coefficient $`c`. Let $`a` be
measurable and uniformly elliptic with constants $`0 < \lambda \le \Lambda`, and let $`b` and $`c`
be measurable and bounded, with $`\|b\| \le \beta`. For a level $`k` with
$`w = (u - k)^+ \in L^2(\Omega)`, every smooth $`\psi` compactly supported in $`\Omega` satisfies

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le 2 (2\Lambda/\lambda)^2 \int_\Omega \|\nabla \psi\|^2 w^2 + (2\beta/\lambda)^2 \int_\Omega \psi^2 w^2 + (4/\lambda) \int_\Omega \psi^2 (f - c u) w`.

Moving the drift and mass terms to the right-hand side makes $`u` a subsolution of the principal
part with the effective forcing $`f - \langle b, \nabla u \rangle - c u`, so the principal-part
inequality applies. The drift is then absorbed into the left-hand side by Young's inequality, at the
cost of the zeroth-order term $`(2\beta/\lambda)^2 \int \psi^2 w^2`. The mass term is kept on the
right-hand side next to the forcing, where its sign is visible: under the sign condition $`c \ge 0`
and at a level $`k \ge 0`, the product $`c u w` is nonnegative, because $`w > 0` forces
$`u > k \ge 0`, so the term can be dropped. That is the form on concentric balls
$`B(x_0, r) \subseteq B(x_0, R) \subseteq \Omega` for subsolutions of $`L u \le 0`:

$`\int_{B(x_0, r)} \|\nabla w\|^2 \le \left(2 (2\Lambda/\lambda)^2 (C/(R - r))^2 + (2\beta/\lambda)^2\right) \int_{B(x_0, R)} w^2`,

with $`C` depending only on the dimension. Unlike the principal-part inequality
{name}`TauCeti.PDE.exists_setIntegral_ball_norm_gradient_posPartAbove_sq_le`, this is not invariant
under dilations: the drift term is comparable to the cutoff term only on balls with
$`\beta R/\lambda` bounded. This is the energy estimate that De Giorgi's iteration needs for
equations with lower-order terms. The boundedness hypothesis on $`c` serves only to make the energy
form integrable.

For a weak solution $`u` of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f` itself,
testing against $`\psi^2 u` and absorbing the drift in the same way bounds the mass term by
$`\gamma \int \psi^2 u^2` whatever the sign of $`c`:

$`\int_\Omega \psi^2 \|\nabla u\|^2 \le 2 (2\Lambda/\lambda)^2 \int_\Omega \|\nabla \psi\|^2 u^2 + \left((2\beta/\lambda)^2 + 4\gamma/\lambda\right) \int_\Omega \psi^2 u^2 + (4/\lambda) \int_\Omega \psi^2 f u`,

and on concentric balls Young's inequality splits the forcing term into $`u^2` and $`f^2`. This is
the gradient bound that turns interior regularity estimates in terms of $`f`, $`\nabla u` and $`u`
into estimates in terms of $`f` and $`u` alone.

## Main declarations

All eight are in the namespace TauCeti.PDE.

* {forward (full := TauCeti.PDE.UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_memLp)}`UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_memLp`:
  Caccioppoli's inequality for $`(u - k)^+` at an arbitrary level with an $`L^2` hypothesis.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder)}`UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder`:
  the nonnegative-level specialization, whose $`L^2` hypothesis is automatic.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_nonpos)}`UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_nonpos`:
  the cutoff form for subsolutions of $`L u \le 0` with $`c \ge 0`, at a level $`k \ge 0`, where the
  forcing and mass term drop out.
* {forward (full := TauCeti.PDE.exists_setIntegral_ball_norm_gradient_posPartAbove_sq_le_lowerOrder)}`exists_setIntegral_ball_norm_gradient_posPartAbove_sq_le_lowerOrder`:
  the form on concentric balls for subsolutions of $`L u \le 0` with $`c \ge 0`.
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_sq_le_lowerOrder)}`UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_sq_le_lowerOrder`:
  Caccioppoli's inequality for weak solutions with lower-order terms and no sign condition on $`c`.
* {forward (full := TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_lowerOrder)}`exists_setIntegral_ball_norm_gradient_sq_le_lowerOrder`:
  its form on concentric balls.
* {forward (full := TauCeti.PDE.exists_sq_toReal_eLpNorm_gradient_ball_le_lowerOrder)}`exists_sq_toReal_eLpNorm_gradient_ball_le_lowerOrder`:
  the same in terms of $`L^2` norms on the balls, for coefficients controlled on the outer ball
  only.
* {forward (full := TauCeti.PDE.exists_toReal_eLpNorm_gradient_ball_le_eLpNorm_value)}`exists_toReal_eLpNorm_gradient_ball_le_eLpNorm_value`:
  its dimensionless form on $`B(x_0, r) \subseteq B(x_0, 2 r)`,
  $`\|\nabla u\|_{L^2(B(x_0, r))} \le C (\|u\| / r + r \|f\| / \lambda)`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  §8.5 and §8.6.
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Chapter 4.
* L. C. Evans, _Partial Differential Equations_, §6.3.1, proof of Theorem 1 (Step 1), for the
  inequality for weak solutions.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ}

/-- Moving the drift and mass terms to the right-hand side: a weak subsolution of the full equation
with forcing {lean}`f` is a weak subsolution of the principal part with the effective forcing
$`f - c u - \langle b, \nabla u \rangle`. -/
private theorem UniformlyEllipticOn.energyFormH1_zero_zero_le_of_lowerOrder
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hg : MemLp (fun x => f x - c x * W1p.value u x - ⟪b x, W1p.gradient u x⟫_ℝ) 2
      (mu.restrict Omega))
    (v : W1p0 mu Omega 2) (hv : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) :
    energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤
      ∫ x in Omega, hg.toLp _ x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hvLp := Lp.memLp (W1p.value (v : W1p mu Omega 2))
  have hE := h.integrable_energyIntegrand_jetField (b := 0) (c := 0) (beta := 0)
    (gamma := 0) ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) (fun _ _ => by simp) u v
  have hfv : Integrable (fun x => f x * W1p.value (v : W1p mu Omega 2) x)
      (mu.restrict Omega) := (Lp.memLp f).integrable_mul hvLp
  have hBC : Integrable (fun x => ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x
      + c x * W1p.value u x * W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
    (hfv.sub (hg.integrable_mul hvLp)).congr (.of_forall fun x => by
      simp only [Pi.sub_apply, Pi.mul_apply]; ring)
  have hsplit : energyFormH1 a b c u (v : W1p mu Omega 2) =
      energyFormH1 a 0 0 u (v : W1p mu Omega 2) + ∫ x in Omega,
        (⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x
          + c x * W1p.value u x * W1p.value (v : W1p mu Omega 2) x) ∂mu := by
    have hlower : Integrable (fun x => energyIntegrand 0 (b x) (c x) (jetField u x)
        (jetField (v : W1p mu Omega 2) x)) (mu.restrict Omega) := by
      simpa [energyIntegrand_apply, jetField_apply] using hBC
    -- Split off the lower-order part with `energyFormIntegral_principal_add_lowerOrder`, after
    -- writing the `H¹` form as `energyFormIntegral` and its vanishing coefficients as
    -- `fun _ => 0`, the form the split lemma uses.
    have hH1 : ∀ b' c', energyFormH1 a b' c' u (v : W1p mu Omega 2) =
        energyFormIntegral (mu.restrict Omega) a b' c' (jetField u)
          (jetField (v : W1p mu Omega 2)) := fun b' c' => by
      rw [energyFormH1_def, energyFormIntegral_def]
    rw [hH1, hH1, Pi.zero_def, Pi.zero_def, energyFormIntegral_principal_add_lowerOrder _ a b c
      _ _ (by simpa using hE) hlower, add_right_inj, energyFormIntegral_def]
    simp [energyIntegrand_apply, jetField_apply]
  have hforce : ∫ x in Omega, hg.toLp _ x * W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu - ∫ x in Omega,
        (⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x
          + c x * W1p.value u x * W1p.value (v : W1p mu Omega 2) x) ∂mu := by
    rw [← integral_sub hfv hBC]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    ring
  linarith [hu v hv]

omit [DecidableEq ι] in
/-- Young's inequality for the drift: for $`w = (u - k)^+` and $`\|b\| \le \beta` on $`\Omega`, the
drift part of the forcing $`F - \langle b, \nabla u \rangle`, tested against $`\psi^2 w`, is at most
$`\lambda/4 \cdot \int \psi^2 \|\nabla w\|^2 + \beta^2/\lambda \cdot \int \psi^2 w^2` above the
{lean}`F` part. -/
private theorem setIntegral_sq_mul_sub_inner_mul_posPartAbove_le (hlam : 0 < lam)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    {F : EuclideanSpace ℝ ι → ℝ} (hF : MemLp F 2 (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hg : MemLp (fun x => F x - ⟪b x, W1p.gradient u x⟫_ℝ) 2 (mu.restrict Omega)) {k : ℝ}
    (hwLp : MemLp (fun x => max (W1p.value u x - k) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) :
    let w := W1p.posPartAboveOfMemLp (by norm_num) k u hwLp
    ∫ x in Omega, ψ x ^ 2 * hg.toLp _ x * W1p.value w x ∂mu ≤
      ∫ x in Omega, ψ x ^ 2 * F x * W1p.value w x ∂mu
        + (lam / 4 * ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu
          + beta ^ 2 / lam * ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu) := by
  intro w
  have hψ2 : MemLp (fun x => ψ x ^ 2) ⊤ (mu.restrict Omega) :=
    (hψ.continuous.pow 2).memLp_top_of_hasCompactSupport (hcpt.comp_left (zero_pow two_ne_zero)) _
  have hX : Integrable (fun x => ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient w)).norm.integrable_sq.mul_of_top_right hψ2
  have hZ : Integrable (fun x => ψ x ^ 2 * W1p.value w x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value w)).integrable_sq.mul_of_top_right hψ2
  have hFw : Integrable (fun x => ψ x ^ 2 * F x * W1p.value w x) (mu.restrict Omega) :=
    ((hF.integrable_mul (Lp.memLp (W1p.value w))).mul_of_top_right hψ2).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hG : Integrable (fun x => ψ x ^ 2 * hg.toLp _ x * W1p.value w x) (mu.restrict Omega) :=
    (((Lp.memLp (hg.toLp _)).integrable_mul (Lp.memLp (W1p.value w))).mul_of_top_right hψ2).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hR : Integrable (fun x => lam / 4 * (ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2)
      + beta ^ 2 / lam * (ψ x ^ 2 * W1p.value w x ^ 2)) (mu.restrict Omega) :=
    (hX.const_mul _).add (hZ.const_mul _)
  refine (integral_mono_ae hG (hFw.add hR) ?_).trans_eq (by
    simp only [Pi.add_apply]
    rw [integral_add hFw hR, integral_add (hX.const_mul _) (hZ.const_mul _), integral_const_mul,
      integral_const_mul])
  -- On the active set `∇w = ∇u`; off it, `w` vanishes.
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hg.coeFn_toLp,
    W1p.gradient_posPartAboveOfMemLp_ae (by norm_num) k u hwLp,
    W1p.value_posPartAboveOfMemLp_ae (by norm_num) k u hwLp] with x hx hgx hwg hwv
  have hactive : ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value w x =
      ⟪b x, W1p.gradient w x⟫_ℝ * W1p.value w x := by
    by_cases hxu : k < W1p.value u x
    · have hxmem : x ∈ {y : EuclideanSpace ℝ ι | k < W1p.value u y} := hxu
      rw [hwg, Set.indicator_of_mem hxmem]
    · rw [hwv, max_eq_right (sub_nonpos.mpr (le_of_not_gt hxu)), mul_zero, mul_zero]
  have hyoung := two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ) (-(ψ x * W1p.value w x) • b x)
    (ψ x • W1p.gradient w x) (by positivity : (0 : ℝ) < 2 / lam)
  simp only [RCLike.re_to_real, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, inv_div] at hyoung
  have hb2 : (ψ x * W1p.value w x) ^ 2 * ‖b x‖ ^ 2 ≤ (ψ x * W1p.value w x) ^ 2 * beta ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb_bound x hx) 2)
      (sq_nonneg _)
  rw [hgx, Pi.add_apply]
  linear_combination (hyoung + 2 / lam * hb2) / 2 - ψ x ^ 2 * hactive

/-- *The Caccioppoli inequality for a positive truncation of a weak subsolution with lower-order
terms.* Let {lean}`a` be measurable and uniformly elliptic on $`\Omega` with constants
$`0 < \lambda \le \Lambda`, and let {lean}`b` and {lean}`c` be measurable with $`\|b\| \le \beta`
and $`\|c\| \le \gamma` on $`\Omega`. Let $`u \in H^1(\Omega)` satisfy

$`a(u, v) \le \int_{\Omega} f v`

for every nonnegative $`v \in H^1_0(\Omega)`, where {lean}`a` is the energy form of
$`-\partial_i(a^{ij} \partial_j \cdot) + b^i \partial_i + c`. At any level {lean}`k` for which
$`w = (u - k)^+` belongs to $`L^2(\Omega)`, every smooth {lean}`ψ` compactly supported in $`\Omega`
satisfies

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le 2 (2\Lambda/\lambda)^2 \int_\Omega \|\nabla \psi\|^2 w^2 + (2\beta/\lambda)^2 \int_\Omega \psi^2 w^2 + (4/\lambda) \int_\Omega \psi^2 (f - c u) w`.

The bound $`\gamma` on the mass coefficient does not enter the estimate. -/
theorem
    UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_memLp
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {k : ℝ}
    (hwLp : MemLp (fun x => max (W1p.value u x - k) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    let w := W1p.posPartAboveOfMemLp (by norm_num) k u hwLp
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
      2 * (2 * Lam / lam) ^ 2 * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
        + (2 * beta / lam) ^ 2 * ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu
        + 4 / lam * ∫ x in Omega, ψ x ^ 2 * (f x - c x * W1p.value u x) * W1p.value w x ∂mu := by
  -- With the drift and mass terms moved to the right-hand side, `u` is a weak subsolution of
  -- the principal part with the effective forcing `g = f - c u - ⟪b, ∇u⟫`, so the
  -- principal-part inequality applies. The drift part of `∫ ψ² g w` is then bounded by Young's
  -- inequality and its gradient share absorbed into the left-hand side.
  dsimp only
  have hlam := h.pos
  have hB : MemLp (fun x => ⟪b x, W1p.gradient u x⟫_ℝ) 2 (mu.restrict Omega) :=
    MemLp.of_bilin (inner ℝ) 1 (memLp_top_of_bound hb beta
      (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hb_bound)) (Lp.memLp _)
      continuous_inner
      (.of_forall fun x => by simpa using nnNorm_inner_le_nnNorm (b x) (W1p.gradient u x))
  have hC : MemLp (fun x => c x * W1p.value u x) 2 (mu.restrict Omega) :=
    (memLp_top_of_bound hc gamma (ae_restrict_of_forall_mem Omega.isOpen.measurableSet
      hc_bound)).fun_mul (Lp.memLp _)
  have hF : MemLp (fun x => f x - c x * W1p.value u x) 2 (mu.restrict Omega) :=
    (Lp.memLp f).sub hC
  have hg : MemLp (fun x => f x - c x * W1p.value u x - ⟪b x, W1p.gradient u x⟫_ℝ) 2
      (mu.restrict Omega) := hF.sub hB
  have hcacc := h.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_of_memLp ha
    (h.energyFormH1_zero_zero_le_of_lowerOrder ha hu hg) hwLp hψ hcpt hts
  have hdrift := setIntegral_sq_mul_sub_inner_mul_posPartAbove_le hlam hb_bound hF hg hwLp hψ hcpt
  dsimp only at hcacc hdrift
  -- Absorb the drift's quarter of the gradient term into the left-hand side.
  set w := W1p.posPartAboveOfMemLp (by norm_num) k u hwLp
  set X := ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu
  set Z := ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu
  set F := ∫ x in Omega, ψ x ^ 2 * (f x - c x * W1p.value u x) * W1p.value w x ∂mu
  have hsplit : 2 / lam * (F + (lam / 4 * X + beta ^ 2 / lam * Z)) =
      2 / lam * F + X / 2 + (2 * beta / lam) ^ 2 / 2 * Z := by
    field_simp
    ring
  have h4 : 4 / lam * F = 2 * (2 / lam * F) := by ring
  have hmono := mul_le_mul_of_nonneg_left hdrift (by positivity : (0 : ℝ) ≤ 2 / lam)
  rw [hsplit] at hmono
  linarith

/-- *The Caccioppoli inequality for a nonnegative-level truncation of a weak subsolution with
lower-order terms.* This specializes
{name}`UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_memLp`;
the condition $`k \ge 0` makes $`(u - k)^+ \in L^2(\Omega)` automatic even when $`\Omega` has
infinite measure. -/
theorem UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {k : ℝ} (hk : 0 ≤ k) {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    let w := W1p.posPartAbove (by norm_num) hk u
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
      2 * (2 * Lam / lam) ^ 2 * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
        + (2 * beta / lam) ^ 2 * ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu
        + 4 / lam * ∫ x in Omega, ψ x ^ 2 * (f x - c x * W1p.value u x) * W1p.value w x ∂mu := by
  have hgeneral := h.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_memLp
    ha hb hc hb_bound hc_bound hu (W1p.memLp_posPartAbove hk u) hψ hcpt hts
  rw [W1p.posPartAboveOfMemLp_eq_posPartAbove (by norm_num) hk u
    (W1p.memLp_posPartAbove hk u)] at hgeneral
  exact hgeneral

/-- *The zero-forcing Caccioppoli inequality for a nonnegative-level truncation with lower-order
terms.* Let {lean}`a` be measurable and uniformly elliptic on $`\Omega` with constants
$`0 < \lambda \le \Lambda`, let {lean}`b` and {lean}`c` be measurable with $`\|b\| \le \beta`,
$`\|c\| \le \gamma` and $`c \ge 0` on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak subsolution
of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`. At any level $`k \ge 0`, with
$`w = (u - k)^+`, every smooth {lean}`ψ` compactly supported in $`\Omega` satisfies

$`\int_\Omega \psi^2 \|\nabla w\|^2 \le 2 (2\Lambda/\lambda)^2 \int_\Omega \|\nabla \psi\|^2 w^2 + (2\beta/\lambda)^2 \int_\Omega \psi^2 w^2`.

This specializes
{name}`UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder`: the
mass term $`c u w` is nonnegative because $`w > 0` forces $`u > k \ge 0`. -/
theorem
    UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_nonpos
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    {k : ℝ} (hk : 0 ≤ k) {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    let w := W1p.posPartAbove (by norm_num) hk u
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ∂mu ≤
      2 * (2 * Lam / lam) ^ 2 * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2 ∂mu
        + (2 * beta / lam) ^ 2 * ∫ x in Omega, ψ x ^ 2 * W1p.value w x ^ 2 ∂mu := by
  have hcacc := h.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder ha hb hc
    hb_bound hc_bound (f := 0) (fun v hv => (hu v hv).trans_eq (integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hx
      rw [hx, Pi.zero_apply, zero_mul])).symm) hk hψ hcpt hts
  dsimp only at hcacc ⊢
  set w := W1p.posPartAbove (by norm_num) hk u
  have hmem : ∀ᵐ x ∂mu.restrict Omega, x ∈ (Omega : Set (EuclideanSpace ℝ ι)) :=
    ae_restrict_mem Omega.isOpen.measurableSet
  -- Under `c ≥ 0` and `k ≥ 0`, the mass term `c u w` is nonnegative, so the forcing term is not.
  have hforce : ∫ x in Omega, ψ x ^ 2 * ((0 : Lp ℝ 2 (mu.restrict Omega)) x -
      c x * W1p.value u x) * W1p.value w x ∂mu ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hmem, W1p.value_posPartAbove_ae (by norm_num) hk u,
      Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hx hwx hzero
    rw [hwx, hzero, Pi.zero_apply, zero_sub]
    by_cases hxu : k < W1p.value u x
    · have hcu : 0 ≤ c x * W1p.value u x := mul_nonneg (hc_nonneg x hx) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.2 hcu)) (le_max_right _ _)
    · rw [max_eq_right (sub_nonpos.2 (le_of_not_gt hxu)), mul_zero]
  have hlam := h.pos
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 4 / lam) hforce]

/-- *The Caccioppoli inequality on concentric balls, with lower-order terms.* There is a constant
$`C > 0`, depending only on the dimension, such that the following holds for every additive Haar
measure $`\mu`. Let $`a` be measurable and uniformly elliptic on $`\Omega` with constants
$`0 < \lambda \le \Lambda`, let $`b` and $`c` be measurable with $`\|b\| \le \beta`,
$`\|c\| \le \gamma` and $`c \ge 0` on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak subsolution
of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`. At any level $`k \ge 0`, with
$`w = (u - k)^+`, and for every pair of balls $`B(x_0, r) \subseteq B(x_0, R) \subseteq \Omega` with
$`r < R`,

$`\int_{B(x_0, r)} \|\nabla w\|^2 \le \left(2 (2\Lambda/\lambda)^2 (C / (R - r))^2 + (2\beta/\lambda)^2\right) \int_{B(x_0, R)} w^2`.
-/
theorem exists_setIntegral_ball_norm_gradient_posPartAbove_sq_le_lowerOrder :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam beta gamma : ℝ} {u : W1p mu Omega 2} {k : ℝ} (hk : 0 ≤ k)
      {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      r < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∫ x in ball x₀ r, ‖W1p.gradient (W1p.posPartAbove (by norm_num) hk u) x‖ ^ 2 ∂mu ≤
        (2 * (2 * Lam / lam) ^ 2 * (C / (R - r)) ^ 2 + (2 * beta / lam) ^ 2) *
          ∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_ball_norm_gradient_sq_le_of_cutoff (ι := ι)
  refine ⟨C, hC0, ?_⟩
  intro mu _ Omega a b c lam Lam beta gamma u k hk x₀ r R h ha hb hc hb_bound hc_bound hc_nonneg
    hu hrR hball
  -- Caccioppoli's inequality for `w`, with the forcing and mass term dropped, localized to the
  -- balls.
  have hloc := hC (W1p.posPartAbove (by norm_num) hk u) (A := 2 * (2 * Lam / lam) ^ 2)
    (B := (2 * beta / lam) ^ 2) (by positivity) (sq_nonneg _) hrR hball
    fun ψ hψ hcpt hts =>
      h.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_lowerOrder_of_nonpos ha hb hc
        hb_bound hc_bound hc_nonneg hu hk hψ hcpt hts
  refine hloc.trans_eq ?_
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hball (by
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hk u] with x hx
    rw [hx]))]

/-! ### Weak solutions with lower-order terms -/

omit [DecidableEq ι] in
/-- The pointwise bound behind the Caccioppoli inequality with lower-order terms: with
$`\|b\| \le \beta` and $`\|c\| \le \gamma`, the forcing $`f - \langle b, \nabla u \rangle - c u` of
the principal equation, tested against $`\psi^2 u`, is at most
$`\psi^2 f u + \lambda/4 \cdot \psi^2 \|\nabla u\|^2 + (\beta^2/\lambda + \gamma) \psi^2 u^2`. -/
private theorem sub_inner_sub_mul_mul_le (hlam : 0 < lam) {s fx ux cx : ℝ}
    {bx gx : EuclideanSpace ℝ ι} (hs : 0 ≤ s) (hb : ‖bx‖ ≤ beta) (hc : ‖cx‖ ≤ gamma) :
    (fx - ⟪bx, gx⟫_ℝ - cx * ux) * (s * ux) ≤
      s * fx * ux + (lam / 4 * (s * ‖gx‖ ^ 2) + (beta ^ 2 / lam + gamma) * (s * ux ^ 2)) := by
  have hc' : |cx| ≤ gamma := by rwa [← Real.norm_eq_abs]
  -- Young's inequality `-u ⟪b, ∇u⟫ ≤ λ/4 ‖∇u‖² + β²/λ u²`.
  have hyoung : -(⟪bx, gx⟫_ℝ * ux) ≤ lam / 4 * ‖gx‖ ^ 2 + beta ^ 2 / lam * ux ^ 2 := by
    have h := two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ) (-ux • bx) gx
      (by positivity : (0 : ℝ) < 2 / lam)
    simp only [RCLike.re_to_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, inv_div] at h
    have hb2 : ux ^ 2 * ‖bx‖ ^ 2 ≤ ux ^ 2 * beta ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)
    linear_combination (h + 2 / lam * hb2) / 2
  have hmass : -(cx * ux * ux) ≤ gamma * ux ^ 2 := by
    have : -(cx * ux * ux) ≤ |cx| * ux ^ 2 := by
      rw [mul_assoc, ← sq, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs cx) (sq_nonneg _)
    exact this.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hyoung hs, mul_le_mul_of_nonneg_left hmass hs]

omit [DecidableEq ι] in
/-- The lower-order part of the forcing of the principal equation, tested against $`v = \psi^2 u`,
is bounded by Young's inequality: $`\int_\Omega (f - \langle b, \nabla u \rangle - c u) v` is at
most
$`\int_\Omega \psi^2 f u + \lambda/4 \int_\Omega \psi^2 \|\nabla u\|^2 + (\beta^2/\lambda + \gamma) \int_\Omega \psi^2 u^2`.
-/
private theorem setIntegral_sub_inner_sub_mul_mul_le (hlam : 0 < lam)
    (hbM : MemLp b ⊤ (mu.restrict Omega)) (hcM : MemLp c ⊤ (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) (f : Lp ℝ 2 (mu.restrict Omega))
    {u v : W1p mu Omega 2} {ψ : EuclideanSpace ℝ ι → ℝ}
    (hvalue : ∀ᵐ x ∂mu.restrict Omega, W1p.value v x = ψ x ^ 2 * W1p.value u x)
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) :
    ∫ x in Omega, (f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) *
      W1p.value v x ∂mu ≤
      ∫ x in Omega, ψ x ^ 2 * f x * W1p.value u x ∂mu
        + (lam / 4 * ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu
          + (beta ^ 2 / lam + gamma) * ∫ x in Omega, ψ x ^ 2 * W1p.value u x ^ 2 ∂mu) := by
  have hψ2 : MemLp (fun x => ψ x ^ 2) ⊤ (mu.restrict Omega) :=
    (hψ.continuous.pow 2).memLp_top_of_hasCompactSupport (hcpt.comp_left (zero_pow two_ne_zero)) _
  have hX : Integrable (fun x => ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq.mul_of_top_right hψ2
  have hZ : Integrable (fun x => ψ x ^ 2 * W1p.value u x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_sq.mul_of_top_right hψ2
  have hFu : Integrable (fun x => ψ x ^ 2 * f x * W1p.value u x) (mu.restrict Omega) :=
    (((Lp.memLp f).integrable_mul (Lp.memLp (W1p.value u))).mul_of_top_right hψ2).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hG : Integrable (fun x => (f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) *
      W1p.value v x) (mu.restrict Omega) :=
    (((Lp.memLp f).sub (memLp_lowerOrder hbM hcM u)).integrable_mul
      (Lp.memLp (W1p.value v))).congr
      (Eventually.of_forall fun x => by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
  have hR : Integrable (fun x => lam / 4 * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2)
      + (beta ^ 2 / lam + gamma) * (ψ x ^ 2 * W1p.value u x ^ 2)) (mu.restrict Omega) :=
    (hX.const_mul _).add (hZ.const_mul _)
  refine (integral_mono_ae hG (hFu.add hR) ?_).trans_eq (by
    simp only [Pi.add_apply]
    rw [integral_add hFu hR, integral_add (hX.const_mul _) (hZ.const_mul _),
      integral_const_mul, integral_const_mul])
  filter_upwards [hvalue, hb_bound, hc_bound] with x hvx hbx hcx
  rw [hvx]
  exact sub_inner_sub_mul_mul_le hlam (sq_nonneg _) hbx hcx

/-- *The Caccioppoli inequality for weak solutions with lower-order terms.* Let {lean}`a` be
measurable and uniformly elliptic on $`\Omega` with constants $`0 < \lambda \le \Lambda`, let
{lean}`b` and {lean}`c` be measurable with $`\|b\| \le \beta` and $`\|c\| \le \gamma` almost
everywhere on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`,

with no boundary condition. Then every smooth {lean}`ψ` with compact support, either contained in
$`\Omega` or arbitrary when $`u \in H^1_0(\Omega)`, satisfies

$`\int_\Omega \psi^2 \|\nabla u\|^2 \le 2 (2\Lambda/\lambda)^2 \int_\Omega \|\nabla \psi\|^2 u^2 + \left((2\beta/\lambda)^2 + 4\gamma/\lambda\right) \int_\Omega \psi^2 u^2 + (4/\lambda) \int_\Omega \psi^2 f u`.

No sign condition on {lean}`c` and no smallness of {lean}`b` is needed: both enter through the
zeroth-order term in {lean}`ψ`. This is the energy bound of Evans, §6.3.1, proof of Theorem 1 (Step
1). -/
theorem UniformlyEllipticOn.setIntegral_sq_mul_norm_gradient_sq_le_lowerOrder
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) ∨ u ∈ w1p0Submodule mu Omega 2) :
    ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu ≤
      2 * (2 * Lam / lam) ^ 2 * ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 ∂mu
        + ((2 * beta / lam) ^ 2 + 4 * gamma / lam) *
          ∫ x in Omega, ψ x ^ 2 * W1p.value u x ^ 2 ∂mu
        + 4 / lam * ∫ x in Omega, ψ x ^ 2 * f x * W1p.value u x ∂mu := by
  -- Test the principal equation, with forcing `f - ⟪b, ∇u⟫ - c u`, against `ψ² u`, bound the
  -- lower-order part of the forcing by Young's inequality, and absorb its gradient share.
  have hlam := h.pos
  have hbM : MemLp b ⊤ (mu.restrict Omega) := memLp_top_of_bound hb beta hb_bound
  have hcM : MemLp c ⊤ (mu.restrict Omega) := memLp_top_of_bound hc gamma hc_bound
  have ha' : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) := by
    simpa using memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  obtain ⟨v, hvalue, -, hstep⟩ :=
    h.exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1 ha u hψ hcpt hts
  rw [energyFormH1_principal_eq_setIntegral_sub ha' hbM hcM hu v] at hstep
  have hforce := setIntegral_sub_inner_sub_mul_mul_le hlam hbM hcM hb_bound hc_bound f hvalue hψ
    hcpt
  set X := ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu
  set Z := ∫ x in Omega, ψ x ^ 2 * W1p.value u x ^ 2 ∂mu
  set F := ∫ x in Omega, ψ x ^ 2 * f x * W1p.value u x ∂mu
  have hsplit : 2 / lam * (F + (lam / 4 * X + (beta ^ 2 / lam + gamma) * Z)) =
      2 / lam * F + X / 2 + ((2 * beta / lam) ^ 2 + 4 * gamma / lam) / 2 * Z := by
    field_simp
    ring
  have hmono := mul_le_mul_of_nonneg_left hforce (by positivity : (0 : ℝ) ≤ 2 / lam)
  rw [hsplit] at hmono
  have h4 : 4 / lam * F = 2 * (2 / lam * F) := by ring
  linarith

omit [DecidableEq ι] in
/-- Young's inequality for the forcing term of Caccioppoli's inequality at the scale {lean}`R`:
$`B \int_\Omega \psi^2 u^2 + (4/\lambda) \int_\Omega \psi^2 f u \le \int_\Omega \psi^2 \left((B + 2/R^2) u^2 + 2 (R/\lambda)^2 f^2\right)`.
-/
private theorem mul_setIntegral_add_div_mul_setIntegral_le (hlam : 0 < lam) {R : ℝ} (hR : 0 < R)
    (B : ℝ) (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) {ψ : EuclideanSpace ℝ ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) :
    B * ∫ x in Omega, ψ x ^ 2 * W1p.value u x ^ 2 ∂mu
        + 4 / lam * ∫ x in Omega, ψ x ^ 2 * f x * W1p.value u x ∂mu ≤
      ∫ x in Omega, ψ x ^ 2 * ((B + 2 / R ^ 2) * W1p.value u x ^ 2 +
        2 * (R / lam) ^ 2 * f x ^ 2) ∂mu := by
  have hψ2 : MemLp (fun x => ψ x ^ 2) ⊤ (mu.restrict Omega) :=
    (hψ.continuous.pow 2).memLp_top_of_hasCompactSupport (hcpt.comp_left (zero_pow two_ne_zero)) _
  have hZ : Integrable (fun x => ψ x ^ 2 * W1p.value u x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_sq.mul_of_top_right hψ2
  have hFu : Integrable (fun x => ψ x ^ 2 * f x * W1p.value u x) (mu.restrict Omega) :=
    (((Lp.memLp f).integrable_mul (Lp.memLp (W1p.value u))).mul_of_top_right hψ2).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hg : Integrable (fun x => ψ x ^ 2 * ((B + 2 / R ^ 2) * W1p.value u x ^ 2 +
      2 * (R / lam) ^ 2 * f x ^ 2)) (mu.restrict Omega) :=
    (((Lp.memLp (W1p.value u)).integrable_sq.const_mul _).add
      ((Lp.memLp f).integrable_sq.const_mul _)).mul_of_top_right hψ2
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hZ.const_mul _) (hFu.const_mul _)]
  refine integral_mono ((hZ.const_mul _).add (hFu.const_mul _)) hg fun x => ?_
  -- Young's inequality `2 u f ≤ (λ / R²) u² + (R² / λ) f²`, multiplied by `2 ψ² / λ`.
  have hyoung := two_mul_le_add_mul_sq (a := W1p.value u x) (b := f x)
    (by positivity : 0 < lam / R ^ 2)
  rw [inv_div] at hyoung
  have he : ψ x ^ 2 * ((B + 2 / R ^ 2) * W1p.value u x ^ 2 + 2 * (R / lam) ^ 2 * f x ^ 2) -
      (B * (ψ x ^ 2 * W1p.value u x ^ 2) + 4 / lam * (ψ x ^ 2 * f x * W1p.value u x)) =
      2 / lam * ψ x ^ 2 * (lam / R ^ 2 * W1p.value u x ^ 2 + R ^ 2 / lam * f x ^ 2 -
        2 * W1p.value u x * f x) := by
    field_simp
    ring
  have : 0 ≤ 2 / lam * ψ x ^ 2 * (lam / R ^ 2 * W1p.value u x ^ 2 + R ^ 2 / lam * f x ^ 2 -
      2 * W1p.value u x * f x) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hyoung)
  linarith

/-- *The Caccioppoli inequality on concentric balls for weak solutions with lower-order terms.*
There is a constant $`C > 0`, depending only on the dimension, such that the following holds for
every additive Haar measure $`\mu`. Let $`a` be measurable and uniformly elliptic on $`\Omega` with
constants $`0 < \lambda \le \Lambda`, let $`b` and $`c` be measurable with $`\|b\| \le \beta` and
$`\|c\| \le \gamma` almost everywhere on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak solution
of $`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`. Then for every pair of balls $`B(x_0, r) \subseteq B(x_0, R) \subseteq \Omega`
with $`r < R`,

$`\int_{B(x_0, r)} \|\nabla u\|^2 \le \left(2 (2\Lambda/\lambda)^2 (C/(R - r))^2 + (2\beta/\lambda)^2 + 4\gamma/\lambda + 2/R^2\right) \int_{B(x_0, R)} u^2`
$`\quad + 2 (R/\lambda)^2 \int_{B(x_0, R)} f^2`.

Multiplied by $`R^2`, the coefficients are the dimensionless $`\Lambda/\lambda`, $`R\beta/\lambda`
and $`R^2\gamma/\lambda` and the ratio $`R/(R - r)`, so the estimate is invariant under dilations.
-/
theorem exists_setIntegral_ball_norm_gradient_sq_le_lowerOrder :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam beta gamma : ℝ} {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta) →
      (∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < R → r < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2 ∂mu ≤
        (2 * (2 * Lam / lam) ^ 2 * (C / (R - r)) ^ 2 + (2 * beta / lam) ^ 2 + 4 * gamma / lam
            + 2 / R ^ 2) * ∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu
          + 2 * (R / lam) ^ 2 * ∫ x in ball x₀ R, f x ^ 2 ∂mu := by
  obtain ⟨C, hC0, hC⟩ := exists_setIntegral_ball_norm_gradient_sq_le_add_setIntegral_of_cutoff
    (ι := ι)
  refine ⟨C, hC0, ?_⟩
  intro mu _ Omega a b c lam Lam beta gamma f u x₀ r R h ha hb hc hb_bound hc_bound hu hR hrR
    hball
  have hlam := h.pos
  -- The ball has positive measure, so the almost everywhere bound forces `0 ≤ γ`.
  have : (ae (mu.restrict Omega)).NeBot := ae_restrict_neBot.2
    ((measure_ball_pos mu x₀ hR).trans_le (measure_mono hball)).ne'
  have hγ0 : 0 ≤ gamma := let ⟨_, hx⟩ := hc_bound.exists; (norm_nonneg _).trans hx
  set g := fun x => ((2 * beta / lam) ^ 2 + 4 * gamma / lam + 2 / R ^ 2) * W1p.value u x ^ 2 +
    2 * (R / lam) ^ 2 * f x ^ 2
  have hg : Integrable g (mu.restrict Omega) :=
    ((Lp.memLp (W1p.value u)).integrable_sq.const_mul _).add
      ((Lp.memLp f).integrable_sq.const_mul _)
  -- Caccioppoli's inequality, with the forcing term split by Young's inequality, localized to
  -- the balls.
  have hloc := hC u (A := 2 * (2 * Lam / lam) ^ 2) (g := g) (by positivity) hg
    (Eventually.of_forall fun x => by positivity) hrR hball fun ψ hψ hcpt hts => by
      linarith [h.setIntegral_sq_mul_norm_gradient_sq_le_lowerOrder ha hb hc hb_bound hc_bound hu
        hψ hcpt (.inl hts), mul_setIntegral_add_div_mul_setIntegral_le hlam hR
          ((2 * beta / lam) ^ 2 + 4 * gamma / lam) f u hψ hcpt]
  refine hloc.trans_eq ?_
  simp only [g]
  rw [integral_add
    (IntegrableOn.mono_set ((Lp.memLp (W1p.value u)).integrable_sq.const_mul _) hball)
    (IntegrableOn.mono_set ((Lp.memLp f).integrable_sq.const_mul _) hball), integral_const_mul,
    integral_const_mul]
  ring

/-- *Caccioppoli's inequality on balls, for coefficients controlled on the outer ball only.* There
is a constant $`C`, depending only on the dimension, such that the following holds. Let
$`B(x_0, r) \subseteq B(x_0, R) \subseteq \Omega` with $`r < R`, let $`a` be measurable and
uniformly elliptic on $`B(x_0, R)` with constants $`0 < \lambda \le \Lambda`, let $`b` and $`c` be
measurable on $`B(x_0, R)` with $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere there,
and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`. Then, with $`L^2` norms on the indicated balls,

$`\|\nabla u\|^2_{B(x_0, r)} \le \left(2 (2\Lambda/\lambda)^2 (C/(R - r))^2 + (2\beta/\lambda)^2 + 4\gamma/\lambda + 2/R^2\right) \|u\|^2_{B(x_0, R)}`
$`\quad + 2 (R/\lambda)^2 \|f\|^2_{B(x_0, R)}`.

Nothing is assumed about the coefficients outside $`B(x_0, R)`: this is
{name}`TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_lowerOrder` for the restriction of
$`u` to $`B(x_0, R)`. -/
theorem exists_sq_toReal_eLpNorm_gradient_ball_le_lowerOrder :
    ∃ C : ℝ, ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃r R lam Lam β γ : ℝ⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < R → r < R → Metric.ball x₀ R ⊆ Omega →
      UniformlyEllipticOn (Metric.ball x₀ R) a lam Lam →
      AEStronglyMeasurable a (mu.restrict (Metric.ball x₀ R)) →
      AEStronglyMeasurable b (mu.restrict (Metric.ball x₀ R)) →
      AEStronglyMeasurable c (mu.restrict (Metric.ball x₀ R)) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ R), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ R), |c x| ≤ γ) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ r))).toReal ^ 2 ≤
        (2 * (2 * Lam / lam) ^ 2 * (C / (R - r)) ^ 2 + (2 * β / lam) ^ 2 + 4 * γ / lam
            + 2 / R ^ 2) * (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ R))).toReal ^ 2
          + 2 * (R / lam) ^ 2 * (eLpNorm f 2 (mu.restrict (Metric.ball x₀ R))).toReal ^ 2 := by
  obtain ⟨C, -, hcacc⟩ := exists_setIntegral_ball_norm_gradient_sq_le_lowerOrder (ι := ι)
  refine ⟨C, ?_⟩
  intro mu _ Omega a b c x₀ r R lam Lam β γ f u hR hrR hΩ ha ham hb hc hβ hγ hu
  have hrRs : Metric.ball x₀ r ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hUΩ : U ≤ Omega := SetLike.coe_subset_coe.mp hΩ
  have hle : mu.restrict U ≤ mu.restrict Omega := Measure.restrict_mono hΩ le_rfl
  have hfU : MemLp f 2 (mu.restrict U) := (Lp.memLp f).mono_measure hle
  have hcU := hcacc (mu := mu) (Omega := U) (f := hfU.toLp f) (u := W1p.restrictL hUΩ u)
    (x₀ := x₀) (r := r) (R := R) ha ham
    hb hc hβ
    (hγ.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
    (fun v => by
      rw [energyFormH1_restrictL_eq_setIntegral hUΩ hu v]
      refine integral_congr_ae ?_
      filter_upwards [hfU.coeFn_toLp] with x hx
      rw [hx])
    hR hrR subset_rfl
  -- Return from the restriction to `u` and `f`, and from integrals to `L²` norms.
  have hgrad : ∫ x in Metric.ball x₀ r, ‖W1p.gradient (W1p.restrictL hUΩ u) x‖ ^ 2 ∂mu =
      ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ 2 ∂mu :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hrRs
      ((W1p.gradient_restrictL_ae hUΩ u).mono fun x hx => by simp only [hx]))
  have hval : ∫ x in Metric.ball x₀ R, W1p.value (W1p.restrictL hUΩ u) x ^ 2 ∂mu =
      ∫ x in Metric.ball x₀ R, ‖W1p.value u x‖ ^ 2 ∂mu :=
    integral_congr_ae ((W1p.value_restrictL_ae hUΩ u).mono fun x hx => by
      simp only [hx, Real.norm_eq_abs, sq_abs])
  have hfor : ∫ x in Metric.ball x₀ R, hfU.toLp f x ^ 2 ∂mu =
      ∫ x in Metric.ball x₀ R, ‖f x‖ ^ 2 ∂mu :=
    integral_congr_ae (hfU.coeFn_toLp.mono fun x hx => by
      simp only [hx, Real.norm_eq_abs, sq_abs])
  have hmG : MemLp (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ r)) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono (hrRs.trans hΩ) le_rfl)
  have hmV : MemLp (W1p.value u) 2 (mu.restrict (Metric.ball x₀ R)) :=
    (Lp.memLp _).mono_measure hle
  have hmF : MemLp f 2 (mu.restrict (Metric.ball x₀ R)) := hfU
  rw [hgrad, hval, hfor, ← hmG.norm_toLp_sq, ← hmV.norm_toLp_sq, ← hmF.norm_toLp_sq,
    Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at hcU
  exact hcU

/-- The arithmetic of Caccioppoli's inequality in dimensionless form. Under the bounds
$`\Lambda, r \beta, r^2 \gamma \le M \lambda`, the inequality from $`B(x_0, r)` to $`B(x_0, 2 r)`,
with the norms $`G` of $`\nabla u`, and $`U`, $`F` of $`u` and $`f`, gives
$`G \le Q (U / r + r F / \lambda)` for a constant $`Q` depending only on {lean}`M` and on the
constant {lean}`C` of that inequality. -/
private theorem exists_le_mul_div_add_mul_div_of_sq_le (M C : ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ ⦃Lam lam β γ r G U F : ℝ⦄, 0 < lam → 0 < r → 0 ≤ Lam → 0 ≤ β →
      0 ≤ G → 0 ≤ U → 0 ≤ F → Lam ≤ M * lam → r * β ≤ M * lam → r ^ 2 * γ ≤ M * lam →
      G ^ 2 ≤ (2 * (2 * Lam / lam) ^ 2 * (C / (2 * r - r)) ^ 2 + (2 * β / lam) ^ 2 +
        4 * γ / lam + 2 / (2 * r) ^ 2) * U ^ 2 + 2 * (2 * r / lam) ^ 2 * F ^ 2 →
      G ≤ Q * (U / r + r * F / lam) := by
  set Q := 8 * M ^ 2 * C ^ 2 + 4 * M ^ 2 + 4 * M + 4
  have hQ : 3 ≤ Q := by simp only [Q]; nlinarith [sq_nonneg (M * C), sq_nonneg (2 * M + 1)]
  refine ⟨Q, by linarith, ?_⟩
  intro Lam lam β γ r G U F hlam hr hΛ0 hβ0 hG hU hF hΛ hβ hγ hcacc
  have h1 : Lam / lam ≤ M := by rw [div_le_iff₀ hlam]; linarith
  have h2 : r * β / lam ≤ M := by rw [div_le_iff₀ hlam]; linarith
  have h3 : r ^ 2 * γ / lam ≤ M := by rw [div_le_iff₀ hlam]; linarith
  have he : (2 * (2 * Lam / lam) ^ 2 * (C / (2 * r - r)) ^ 2 + (2 * β / lam) ^ 2 +
      4 * γ / lam + 2 / (2 * r) ^ 2) * U ^ 2 + 2 * (2 * r / lam) ^ 2 * F ^ 2 =
      (8 * (Lam / lam) ^ 2 * C ^ 2 + 4 * (r * β / lam) ^ 2 + 4 * (r ^ 2 * γ / lam) + 1 / 2) *
        (U / r) ^ 2 + 8 * (r * F / lam) ^ 2 := by
    field_simp
    ring
  have hP : 8 * (Lam / lam) ^ 2 * C ^ 2 + 4 * (r * β / lam) ^ 2 + 4 * (r ^ 2 * γ / lam) + 1 / 2 ≤
      Q := by
    have : 0 ≤ Lam / lam := by positivity
    have : 0 ≤ r * β / lam := by positivity
    have : (Lam / lam) ^ 2 * C ^ 2 ≤ M ^ 2 * C ^ 2 := by gcongr
    have : (r * β / lam) ^ 2 ≤ M ^ 2 := by gcongr
    simp only [Q]
    linarith
  rw [he] at hcacc
  have hx : 0 ≤ U / r := by positivity
  have hy : 0 ≤ r * F / lam := by positivity
  refine (pow_le_pow_iff_left₀ hG (by positivity) two_ne_zero).1 (hcacc.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hP (sq_nonneg (U / r)), mul_nonneg hx hy,
    mul_le_mul_of_nonneg_right (by nlinarith : Q ≤ Q ^ 2) (sq_nonneg (U / r)),
    mul_le_mul_of_nonneg_right (by nlinarith : (8 : ℝ) ≤ Q ^ 2) (sq_nonneg (r * F / lam)),
    mul_nonneg (mul_nonneg hx hy) (sq_nonneg Q)]

/-- *Caccioppoli's inequality on balls, in dimensionless form.* Fix {lean}`M`. There is a constant
$`C`, depending only on the dimension $`n` and on {lean}`M`, with the following property. Let $`a`
be measurable and uniformly elliptic on $`B(x_0, 2 r) \subseteq \Omega` with constants
$`\lambda \le \Lambda`, let $`b`, $`c` be measurable on $`B(x_0, 2 r)` with $`\|b\| \le \beta` and
$`|c| \le \gamma` almost everywhere there, and suppose that $`\Lambda \le M \lambda`,
$`r \beta \le M \lambda` and $`r^2 \gamma \le M \lambda`. Let $`u \in H^1(\Omega)` be a weak
solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`

and no boundary condition. Then

$`\|\nabla u\|_{L^2(B(x_0, r))} \le C (\|u\| / r + r \|f\| / \lambda)`,

the norms on the right being those of $`L^2(B(x_0, 2 r))`. Both sides scale in the same way under
the dilations $`x \mapsto x_0 + r x`. This is
{name}`TauCeti.PDE.exists_sq_toReal_eLpNorm_gradient_ball_le_lowerOrder` with $`R = 2 r`. -/
theorem exists_toReal_eLpNorm_gradient_ball_le_eLpNorm_value (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃r lam Lam β γ : ℝ⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < r → Metric.ball x₀ (2 * r) ⊆ Omega →
      UniformlyEllipticOn (Metric.ball x₀ (2 * r)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict (Metric.ball x₀ (2 * r))) →
      AEStronglyMeasurable b (mu.restrict (Metric.ball x₀ (2 * r))) →
      AEStronglyMeasurable c (mu.restrict (Metric.ball x₀ (2 * r))) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (2 * r)), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (2 * r)), |c x| ≤ γ) →
      Lam ≤ M * lam → r * β ≤ M * lam → r ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ r))).toReal ≤
        C * ((eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal / r +
          r * (eLpNorm f 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal / lam) := by
  obtain ⟨C₂, hcacc⟩ := exists_sq_toReal_eLpNorm_gradient_ball_le_lowerOrder (ι := ι)
  obtain ⟨Q, hQ, harith⟩ := exists_le_mul_div_add_mul_div_of_sq_le M C₂
  refine ⟨Q, hQ, ?_⟩
  intro mu _ Omega a b c x₀ r lam Lam β γ f u hr hΩ ha ham hbm hcm hβ hγ hMΛ hMβ hMγ hu
  -- The ball has positive measure, so the almost everywhere bound forces `0 ≤ β`.
  have : (ae (mu.restrict (Metric.ball x₀ (2 * r)))).NeBot :=
    ae_restrict_neBot.2 (Metric.measure_ball_pos mu x₀ (by positivity)).ne'
  have hβ0 : 0 ≤ β := let ⟨_, hx⟩ := hβ.exists; (norm_nonneg _).trans hx
  exact harith ha.pos hr ha.upper_nonneg hβ0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hMΛ hMβ hMγ
    (hcacc mu (by positivity) (by linarith) hΩ ha ham hbm hcm hβ hγ hu)

end PDE

end TauCeti
