/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Meyers.Example
public import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponent in De Giorgi's theorem degenerates with the ellipticity ratio

De Giorgi's theorem
({name (scope := "TauCeti.Analysis.PDE.Regularity.HolderContinuity")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative`)
gives an exponent $`\alpha \in (0, 1]`, depending only on the dimension and the ellipticity
constants $`\lambda \le \Lambda`, such that every weak solution of
$`-\partial_i(a^{ij} \partial_j u) = 0` with measurable coefficients, uniformly elliptic with
constants $`\lambda, \Lambda`, is locally $`\alpha`-Hölder. This file shows that in dimension
$`n + 2 \ge 2` every such exponent satisfies

$`\alpha (\alpha + n) \le (n + 1) \lambda / \Lambda`.

In particular $`\alpha \le \sqrt{(n + 1) \lambda / \Lambda}`, and for $`n \ge 1` also
$`\alpha \le (n + 1) \lambda / (n \Lambda)`, so in every dimension $`n + 2 \ge 2` the exponent
$`\alpha` tends to $`0` as the ellipticity ratio $`\Lambda / \lambda` tends to infinity. In the
plane, $`n = 0`, the bound reads $`\alpha \le \sqrt{\lambda / \Lambda}`. On the line no such bound
holds: there every weak solution is Lipschitz.

The witness field is symmetric, so for it the operator-bound and the inverse-coercive constants
agree ({name}`TauCeti.PDE.UniformlyEllipticOn.isUniformlyEllipticAE_of_ae_isSymm`). The bound
therefore also applies to the normalized form of De Giorgi's theorem under inverse-coercive
ellipticity
({name (scope := "TauCeti.Analysis.PDE.Regularity.InverseCoercive")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`),
whose exponent depends only on a bound $`\mathrm{ratio}` for $`\Lambda / \lambda`: every such
exponent satisfies $`\alpha (\alpha + n) \le (n + 1) / \mathrm{ratio}`, and any choice of exponents
$`\alpha(\mathrm{ratio})` tends to $`0` as $`\mathrm{ratio} \to \infty`.

The witness is Meyers' example ({module}`TauCeti.Analysis.PDE.Regularity.Meyers.Example`). For
$`0 < \mu \le 1` the coefficient field {forward_lean}`a = TauCeti.PDE.meyersCoefficient μ` on
$`\mathbb{R}^{n+2}`, with eigenvalue $`1` in the radial direction and
$`\kappa = \mu (\mu + n) / (n + 1)` in the tangential directions, is uniformly elliptic with
constants $`\kappa` and $`1`, and $`u(x) = \|x\|^{\mu - 1} x_0` is a weak solution of
$`\operatorname{div}(a \nabla u) = 0` lying in $`H^1` of every bounded open set. It is $`\mu`-Hölder
({name}`TauCeti.PDE.holderWith_meyersSolution`) and no better at the origin
({name}`TauCeti.PDE.not_holderOnWith_meyersSolution`). Taking for $`\mu` the positive root of
$`\mu (\mu + n) = (n + 1) \lambda / \Lambda` and the field $`\Lambda a`, whose constants are
$`\Lambda \kappa = \lambda` and $`\Lambda`, gives a solution whose precise representative is not
$`\alpha`-Hölder near the origin for any $`\alpha > \mu`.

## Main declarations

* {forward}`TauCeti.PDE.mul_add_le_mul_div_of_forall_exists_holderOnWith`: if, on a bounded open set
  $`\Omega \subseteq \mathbb{R}^{n+2}` containing the origin, every weak solution with measurable
  symmetric coefficients, uniformly elliptic with constants $`\lambda, \Lambda`, has a precise
  representative that is $`\alpha`-Hölder on a fixed neighbourhood of the origin, then
  $`\alpha (\alpha + n) \le (n + 1) \lambda / \Lambda`.
* {forward}`TauCeti.PDE.mul_add_le_mul_div_of_forall_holderOnWith_preciseRepresentative`: the same
  bound for every exponent with the property stated by De Giorgi's theorem in $`\mathbb{R}^{n+2}`.
* {forward}`TauCeti.PDE.mul_add_le_div_of_forall_holderOnWith_of_isUniformlyEllipticAE`:
  every exponent with the property stated by the normalized De Giorgi theorem for the ratio bound
  $`\mathrm{ratio} \ge 1` satisfies $`\alpha (\alpha + n) \le (n + 1) / \mathrm{ratio}`.
* {forward}`TauCeti.PDE.tendsto_atTop_nhds_zero_of_forall_holderOnWith_of_isUniformlyEllipticAE`:
  any choice of such exponents $`\alpha(\mathrm{ratio})` tends to $`0` as $`\mathrm{ratio}` tends to
  infinity.

## References

* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 189–206, §5 (the coefficient
  field and the solution in the plane).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.22 (De Giorgi's theorem).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped NNReal ENNReal Topology

namespace TauCeti

namespace PDE

/-- *The exponent in De Giorgi's theorem degenerates with the ellipticity ratio.* Let
$`0 < \lambda \le \Lambda`, let $`\Omega \subseteq \mathbb{R}^{n+2}` be a bounded open set
containing the origin and let {lean}`s` be a neighbourhood of the origin. Suppose that for every
measurable coefficient field $`a`, symmetric and uniformly elliptic on {lean}`Ω` with constants
$`\lambda, \Lambda`, every weak solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) = 0` on {lean}`Ω` has a precise representative that is
{lean}`α`-Hölder on {lean}`s`, with some constant. Then
$`\alpha (\alpha + n) \le (n + 1) \lambda / \Lambda`; in the plane this is
$`\alpha \le \sqrt{\lambda / \Lambda}`.

The witness is Meyers' solution for the field $`\Lambda a` with
{forward_lean}`a = TauCeti.PDE.meyersCoefficient μ` and
$`\mu (\mu + n) = (n + 1) \lambda / \Lambda`. It is itself $`\mu`-Hölder
({name}`TauCeti.PDE.holderWith_meyersSolution`), so this example yields no smaller bound. -/
theorem mul_add_le_mul_div_of_forall_exists_holderOnWith {n : ℕ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ Ω) {s : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (hs : s ∈ 𝓝 0) {α : ℝ≥0}
    (h : ∀ (a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
      (u : W1p volume Ω 2),
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 2)))) a lam Lam →
      (∀ x, (a x).IsSymm) →
      AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) = 0) →
      ∃ C, HolderOnWith C α (preciseRepresentative volume (W1p.value u)) s) :
    (α : ℝ) * (α + n) ≤ (n + 1) * (lam / Lam) := by
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  obtain ⟨μ, hμ0, -, hμ⟩ := exists_meyersEigenvalue_eq (n := n) (div_pos hlam hLam0)
    ((div_le_one hLam0).2 hLam)
  -- Meyers' solution for the field `Λ a`, uniformly elliptic with constants `Λ κ = λ` and `Λ`.
  obtain ⟨u, hu⟩ := exists_w1p_value_ae_eq_meyersSolution hμ0 (p := 2) (by norm_num) hb
    (by simp only [ENNReal.toReal_ofNat]; nlinarith)
  obtain ⟨C, hC⟩ := h _ u (uniformlyEllipticOn_smul_meyersCoefficient hμ0 hlam hLam hμ _)
    (fun x => (isSymm_meyersCoefficient x).smul Lam)
    (stronglyMeasurable_meyersCoefficient.const_smul Lam).aestronglyMeasurable
    (energyFormH1_smul_meyersCoefficient_eq_zero hμ0 Lam u hu)
  -- On `Ω` the precise representative is Meyers' solution itself, which is continuous.
  have heq : EqOn (preciseRepresentative volume (W1p.value u)) (meyersSolution μ) Ω :=
    eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn hu (continuous_meyersSolution hμ0).continuousOn
  have hC' : HolderOnWith C α (meyersSolution μ) (s ∩ Ω) := fun x hx y hy => by
    rw [← heq hx.2, ← heq hy.2]
    exact hC x hx.1 y hy.1
  -- So `α ≤ μ`, and `t ↦ t (t + n)` is monotone on `t ≥ 0`.
  have hαμ : (α : ℝ) ≤ μ := by
    by_contra hα
    exact not_holderOnWith_meyersSolution (not_le.1 hα) C
      (Filter.inter_mem hs (Ω.isOpen.mem_nhds h0)) hC'
  rw [← meyersEigenvalue_eq_iff.1 hμ]
  exact mul_le_mul hαμ (by linarith) (by positivity) hμ0.le

/-- *The exponent of De Giorgi's theorem in $`\mathbb{R}^{n+2}` satisfies
$`\alpha (\alpha + n) \le (n + 1) \lambda / \Lambda`.* Let $`0 < \lambda \le \Lambda`. If {lean}`α`
and {lean}`C` have the property stated by De Giorgi's theorem
({name (scope := "TauCeti.Analysis.PDE.Regularity.HolderContinuity")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative`)
for Lebesgue measure on $`\mathbb{R}^{n+2}`, namely that for every open $`\Omega`, every measurable
$`a` uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda` and every weak solution
$`u \in H^1(\Omega)` of $`-\partial_i(a^{ij} \partial_j u) = 0`, the precise representative of $`u`
is {lean}`α`-Hölder with constant $`C R^{-\alpha - (n + 2) / 2} \|u\|_{L^2(\Omega)}` on every $`K`
whose closed $`R`-thickening lies in $`\Omega`, then
$`\alpha (\alpha + n) \le (n + 1) \lambda / \Lambda`. So {lean}`α` tends to $`0` as
$`\Lambda / \lambda` tends to infinity; in the plane the bound is
$`\alpha \le \sqrt{\lambda / \Lambda}`. -/
theorem mul_add_le_mul_div_of_forall_holderOnWith_preciseRepresentative {n : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) {α : ℝ≥0} {C : ℝ}
    (h : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 2)))}
      {a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
      {u : W1p volume Omega 2} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 2)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 2))))) →
      (∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 u (v : W1p volume Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 2)))) →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card (Fin (n + 2)) : ℝ) / 2) *
          √(∫ y in Omega, W1p.value u y ^ 2))).toNNReal α
          (preciseRepresentative volume (W1p.value u)) K) :
    (α : ℝ) * (α + n) ≤ (n + 1) * (lam / Lam) := by
  -- Apply the local form on `Ω = B(0, 2)` with `K` the closed ball of radius `1 / 2` and `R = 1`.
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 2))) := ⟨ball 0 2, isOpen_ball⟩
  refine mul_add_le_mul_div_of_forall_exists_holderOnWith hlam hLam (Ω := Ω) isBounded_ball
    (mem_ball_self two_pos) (closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    fun a u ha _ ham hu => ⟨_, h ha ham hu one_pos ?_⟩
  rw [cthickening_closedBall zero_le_one (by norm_num)]
  exact closedBall_subset_ball (by norm_num)

/-- *The exponent of the normalized De Giorgi theorem in $`\mathbb{R}^{n+2}` satisfies
$`\alpha (\alpha + n) \le (n + 1) / \mathrm{ratio}`.* Let {lean}`ratio ≥ 1` bound the ellipticity
ratio. If {lean}`α` and {lean}`C` have the property stated by De Giorgi's theorem under
inverse-coercive ellipticity
({name (scope := "TauCeti.Analysis.PDE.Regularity.InverseCoercive")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`)
for Lebesgue measure on $`\mathbb{R}^{n+2}` and the bound {lean}`ratio`, namely that for every ball
$`B(x_0, 2r)`, every measurable $`a` uniformly elliptic on it in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, and every weak solution
$`u \in H^1(B(x_0, 2r))` of $`-\partial_i(a^{ij} \partial_j u) = 0`, the precise representative of
$`u` is {lean}`α`-Hölder on $`B(x_0, r)` with constant
$`C r^{-\alpha} r^{-(n + 2)/2} \|u\|_{L^2(B(x_0, 2r))}`, then
$`\alpha (\alpha + n) \le (n + 1) / \mathrm{ratio}`. In the plane the bound is
{lean}`α ≤ 1 / √ratio`. -/
theorem mul_add_le_div_of_forall_holderOnWith_of_isUniformlyEllipticAE {n : ℕ} {ratio : ℝ}
    (hratio : 1 ≤ ratio) {α : ℝ≥0} {C : ℝ}
    (h : ∀ {lam Lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 2))} {r : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
      {u : W1p volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2},
      IsUniformlyEllipticAE volume (ball x₀ (2 * r)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ (2 * r))) →
      (∀ v : W1p0 volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2,
        energyFormH1 a 0 0 u (v : W1p volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2) = 0) →
      HolderOnWith (C * r ^ (-(α : ℝ)) * (r ^ (-(Fintype.card (Fin (n + 2)) : ℝ) / 2) *
          √(∫ y in ball x₀ (2 * r), W1p.value u y ^ 2))).toNNReal α
        (preciseRepresentative volume (W1p.value u)) (ball x₀ r)) :
    (α : ℝ) * (α + n) ≤ (n + 1) / ratio := by
  -- Apply the local form with `λ = 1`, `Λ = ratio` on `B(0, 2)`, with `s = B(0, 1)`. The fields
  -- it quantifies over are symmetric, so their inverse-coercive constants are `(1, ratio)`.
  have := mul_add_le_mul_div_of_forall_exists_holderOnWith one_pos hratio
    (Ω := ⟨ball 0 (2 * 1), isOpen_ball⟩) isBounded_ball (mem_ball_self (by norm_num))
    (ball_mem_nhds 0 one_pos) (α := α) fun a u ha hsymm ham hu =>
      ⟨_, h (ha.isUniformlyEllipticAE_of_ae_isSymm (ae_of_all _ hsymm)
        measurableSet_ball.nullMeasurableSet) (mul_one ratio).ge ham hu⟩
  rwa [one_div, ← div_eq_mul_inv] at this

/-- *The exponent of the normalized De Giorgi theorem tends to zero as the ellipticity ratio tends
to infinity.* In $`\mathbb{R}^{n+2}`, let $`\alpha(\mathrm{ratio})` and $`C(\mathrm{ratio})` have,
for every $`\mathrm{ratio}`, the property stated by De Giorgi's theorem under inverse-coercive
ellipticity
({name (scope := "TauCeti.Analysis.PDE.Regularity.InverseCoercive")}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`)
for the bound $`\mathrm{ratio}` on the ellipticity ratio, as in
{name}`TauCeti.PDE.mul_add_le_div_of_forall_holderOnWith_of_isUniformlyEllipticAE`. Then
$`\alpha(\mathrm{ratio}) \to 0` as $`\mathrm{ratio} \to \infty`. -/
theorem tendsto_atTop_nhds_zero_of_forall_holderOnWith_of_isUniformlyEllipticAE {n : ℕ}
    {α : ℝ → ℝ≥0} {C : ℝ → ℝ}
    (h : ∀ ratio, ∀ {lam Lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 2))} {r : ℝ}
      {a : EuclideanSpace ℝ (Fin (n + 2)) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
      {u : W1p volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2},
      IsUniformlyEllipticAE volume (ball x₀ (2 * r)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (volume.restrict (ball x₀ (2 * r))) →
      (∀ v : W1p0 volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2,
        energyFormH1 a 0 0 u (v : W1p volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2) = 0) →
      HolderOnWith (C ratio * r ^ (-(α ratio : ℝ)) *
          (r ^ (-(Fintype.card (Fin (n + 2)) : ℝ) / 2) *
            √(∫ y in ball x₀ (2 * r), W1p.value u y ^ 2))).toNNReal (α ratio)
        (preciseRepresentative volume (W1p.value u)) (ball x₀ r)) :
    Tendsto α atTop (𝓝 0) := by
  -- `0 ≤ α(ratio) ≤ √((n + 1) / ratio)` for `ratio ≥ 1`, and the bound tends to `0`.
  rw [← NNReal.tendsto_coe, NNReal.coe_zero]
  have hbound : Tendsto (fun ratio : ℝ => √((n + 1) / ratio)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, id] using (tendsto_const_nhds.div_atTop tendsto_id).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun ratio => (α ratio).coe_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with ratio hratio
  have hle := mul_add_le_div_of_forall_holderOnWith_of_isUniformlyEllipticAE hratio (h ratio)
  have hsq : (α ratio : ℝ) ^ 2 ≤ (n + 1) / ratio := by
    nlinarith [mul_nonneg (α ratio).coe_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

end PDE

end TauCeti
