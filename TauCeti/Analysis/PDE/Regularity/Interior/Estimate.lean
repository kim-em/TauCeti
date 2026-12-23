/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.PDE.Caccioppoli.LowerOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Thickening
import scripts.DocRoles

set_option doc.verso true

/-!
# The interior $`H^2` estimate in terms of the forcing and the solution

Let $`a` be uniformly elliptic and Lipschitz on $`B(x_0, 4 r)`, let $`b, c \in L^\infty(\Omega)`
with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`B(x_0, 4 r)`, and let $`u \in H^1(\Omega)` be a
weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in
$`\Omega \supseteq B(x_0, 4 r)`, with $`f \in L^2(\Omega)`.

The interior estimate on balls
({name}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball`) bounds the
second weak derivatives of $`u` on $`B(x_0, r)` by the $`L^2` norms of $`f`, $`\nabla u` and $`u` on
$`B(x_0, 2 r)`. This file removes $`\nabla u` from the right-hand side: by Caccioppoli's inequality
with lower-order terms ({name}`TauCeti.PDE.exists_toReal_eLpNorm_gradient_ball_le_eLpNorm_value`),
the gradient on $`B(x_0, 2 r)` is bounded by $`f` and $`u` on $`B(x_0, 4 r)`. The result is the
classical form of the interior estimate,

$`\|D^2 u\|_{L^2(B(x_0, r))} \le C (\|f\|_{L^2(B(x_0, 4 r))} / \lambda + \|u\|_{L^2(B(x_0, 4 r))} / r^2)`,

with $`C` depending only on the dimension and on a bound $`M` for the dimensionless coefficient
parameters $`\Lambda / \lambda`, $`r \beta / \lambda`, $`r K / \lambda` and $`r^2 \gamma / \lambda`,
where $`K` is the Lipschitz constant of $`a` and $`\beta`, $`\gamma` bound $`b`, $`c`. It is
quantitative in the solution as well as in the data, as it must be: the equation with $`f = 0` is
invariant under $`u \mapsto t u`. Together with that Caccioppoli inequality, which bounds
$`\|\nabla u\|_{L^2(B(x_0, r))}` in the same terms, it bounds the full $`H^2(B(x_0, r))` norm of
$`u` by $`f` and $`u` alone.

The same bounds hold on every open set $`V` at distance at least $`\delta` from the boundary, in the
sense that its $`\delta`-thickening $`V_{\delta}`, the points at distance less than $`\delta` from
$`V`, lies in $`\Omega`:

$`\|D^2 u\|_{L^2(V)} \le C (\|f\| / \lambda + \|u\| / \delta^2)` and
$`\|\nabla u\|_{L^2(V)} \le C (\delta \|f\| / \lambda + \|u\| / \delta)`,

with norms on $`V_{\delta}` on the right and $`C` depending only on the dimension and on a bound for
the dimensionless parameters $`\Lambda / \lambda`, $`\delta \beta / \lambda`, $`\delta K / \lambda`
and $`\delta^2 \gamma / \lambda`. Together they bound the $`W^{2,2}(V)` norm of $`u`: this is the
classical estimate $`\|u\|_{H^2(V)} \le C (\|f\|_{L^2(\Omega)} + \|u\|_{L^2(\Omega)})`, with the
dependence on $`\operatorname{dist}(V, \partial\Omega)` explicit. $`V` need not be bounded. The
estimates on the balls $`B(z, r)` of a fixed radius $`r \sim \delta` that meet $`V` are averaged
over their centres ({name}`TauCeti.eLpNorm_restrict_le_of_forall_ball_inter_nonempty`), which
replaces a covering of $`V` by balls with bounded overlap, and the local second derivatives on these
balls glue to weak derivatives on $`V`
({name}`TauCeti.exists_hasWeakLineDerivOn_eLpNorm_le_of_forall_ball_inter_nonempty`).

## Main declarations

* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_ball`:
  *the interior $`H^2` estimate on balls* in terms of the forcing and the solution.
* {forward}`TauCeti.PDE.exists_toReal_eLpNorm_gradient_le_of_thickening`: the interior gradient
  estimate on a set at distance $`\delta` from the boundary.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_restrictL_le_of_memLpLoc`: for locally
  essentially bounded lower-order coefficients, the $`H^1` norm of $`u` on a compactly contained
  open set in terms of the $`L^2` norms of $`f` and $`u` on $`\Omega`.
* *The interior $`H^2` estimate on a set at distance $`\delta` from the boundary*, in the
  TauCeti.PDE namespace:
  {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening)}`UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_seminorm_le_of_thickening`:
  the same estimate in scaled form, seminorm by seminorm:
  $`\delta^l |u|_{l,2; V} \le C (\delta^2 \|f\| / \lambda + \|u\|)` for $`l \le 2`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_norm_le_of_thickening`:
  the same estimate in the norm of $`W^{2,2}(V)`.

## References

* L. C. Evans, _Partial Differential Equations_, §6.3.1, Theorem 1.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.8.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

/-- The arithmetic of the interior $`H^2` estimate in terms of the forcing and the solution: the
interior estimate on balls with norms {lean}`F₂`, {lean}`G₂`, {lean}`U₂` of $`f`, $`\nabla u`, $`u`
on $`B(x_0, 2 r)`, and Caccioppoli's inequality bounding {lean}`G₂` by the norms {lean}`F₄`,
{lean}`U₄` on $`B(x_0, 4 r)`, give a bound by $`F_4 / \lambda + U_4 / r^2` alone. -/
private theorem le_mul_div_add_div_of_le {X Y F₂ F₄ G₂ U₂ U₄ Lam lam β γ r K C₁ C₂ M : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hΛ0 : 0 ≤ Lam) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hY : 0 ≤ Y)
    (hG₂ : 0 ≤ G₂) (hU₂ : 0 ≤ U₂) (hF₄ : 0 ≤ F₄)
    (hΛ : Lam ≤ M * lam) (hβ : r * β ≤ M * lam) (hK : r * K ≤ M * lam) (hγ : r ^ 2 * γ ≤ M * lam)
    (hF : F₂ ≤ F₄) (hU : U₂ ≤ U₄)
    (hX : X ≤ Y * (F₂ + (β + 2 * K + C₁ * Lam / r) * G₂ +
      (γ + C₁ * K / r + C₁ * Lam / r ^ 2) * U₂) / lam)
    (hG : G₂ ≤ C₂ * (U₄ / (2 * r) + 2 * r * F₄ / lam)) :
    X ≤ (1 + 2 * ((3 + C₁) * M * C₂) + ((3 + C₁) * M * C₂ + (1 + 2 * C₁) * M)) * Y *
      (F₄ / lam + U₄ / r ^ 2) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (hΛ0.trans hΛ) hlam
  have hU₄ : 0 ≤ U₄ := hU₂.trans hU
  -- The coefficients of the gradient and value terms are at most `m₁ λ / r` and `m₂ λ / r²`.
  set m₁ := (3 + C₁) * M
  set m₂ := (1 + 2 * C₁) * M
  have hA₁ : (β + 2 * K + C₁ * Lam / r) * G₂ ≤ m₁ * C₂ * lam * (U₄ / r ^ 2) + 2 * m₁ * C₂ * F₄ := by
    have : β + 2 * K + C₁ * Lam / r ≤ m₁ * lam / r := by
      rw [le_div_iff₀ hr, add_mul, add_mul, div_mul_cancel₀ _ hr.ne']
      nlinarith [mul_le_mul_of_nonneg_left hΛ hC₁]
    have h₀ : 0 ≤ m₁ * C₂ * lam * (U₄ / r ^ 2) := by positivity
    calc (β + 2 * K + C₁ * Lam / r) * G₂ ≤ m₁ * lam / r * G₂ :=
          mul_le_mul_of_nonneg_right this hG₂
      _ ≤ m₁ * lam / r * (C₂ * (U₄ / (2 * r) + 2 * r * F₄ / lam)) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = m₁ * C₂ * lam * (U₄ / r ^ 2) / 2 + 2 * m₁ * C₂ * F₄ := by field_simp
      _ ≤ _ := by linarith
  have hA₂ : (γ + C₁ * K / r + C₁ * Lam / r ^ 2) * U₂ ≤ m₂ * lam * (U₄ / r ^ 2) := by
    have : γ + C₁ * K / r + C₁ * Lam / r ^ 2 ≤ m₂ * lam / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have e : (γ + C₁ * K / r + C₁ * Lam / r ^ 2) * r ^ 2 =
          r ^ 2 * γ + C₁ * (r * K) + C₁ * Lam := by
        field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hΛ hC₁, mul_le_mul_of_nonneg_left hK hC₁]
    calc (γ + C₁ * K / r + C₁ * Lam / r ^ 2) * U₂ ≤ m₂ * lam / r ^ 2 * U₂ :=
          mul_le_mul_of_nonneg_right this hU₂
      _ ≤ m₂ * lam / r ^ 2 * U₄ := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  have hsum : (F₂ + (β + 2 * K + C₁ * Lam / r) * G₂ + (γ + C₁ * K / r + C₁ * Lam / r ^ 2) * U₂)
      / lam ≤ (1 + 2 * (m₁ * C₂) + (m₁ * C₂ + m₂)) * (F₄ / lam + U₄ / r ^ 2) := by
    rw [div_le_iff₀ hlam]
    have e : (1 + 2 * (m₁ * C₂) + (m₁ * C₂ + m₂)) * (F₄ / lam + U₄ / r ^ 2) * lam =
        F₄ + 2 * m₁ * C₂ * F₄ + m₁ * C₂ * lam * (U₄ / r ^ 2) + m₂ * lam * (U₄ / r ^ 2) +
          (m₁ * C₂ + m₂) * F₄ + (1 + 2 * (m₁ * C₂)) * lam * (U₄ / r ^ 2) := by
      field_simp
      ring
    rw [e]
    have h₁ : 0 ≤ (m₁ * C₂ + m₂) * F₄ := by positivity
    have h₂ : 0 ≤ (1 + 2 * (m₁ * C₂)) * lam * (U₄ / r ^ 2) := by positivity
    linarith
  calc X ≤ Y * ((F₂ + (β + 2 * K + C₁ * Lam / r) * G₂ +
        (γ + C₁ * K / r + C₁ * Lam / r ^ 2) * U₂) / lam) := by rwa [mul_div_assoc] at hX
    _ ≤ Y * ((1 + 2 * (m₁ * C₂) + (m₁ * C₂ + m₂)) * (F₄ / lam + U₄ / r ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hY
    _ = _ := by ring

/-- *The interior $`H^2` estimate on balls, in terms of the forcing and the solution* (Evans,
§6.3.1, Theorem 1; Gilbarg–Trudinger, Theorem 8.8). Fix {lean}`M`. There is a constant $`C`,
depending only on the dimension $`n` and on {lean}`M`, with the following property. Let $`a` be
uniformly elliptic on $`B(x_0, 4 r) \subseteq \Omega` with constants $`\lambda \le \Lambda`, with
$`x \mapsto a(x)` $`K`-Lipschitz there in the operator norm of its bilinear forms, let
$`b, c \in L^\infty(\Omega)` with $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on
$`B(x_0, 4 r)`, and suppose that the dimensionless coefficient parameters are bounded:

$`\Lambda \le M \lambda`, $`r \beta \le M \lambda`, $`r K \le M \lambda`,
$`r^2 \gamma \le M \lambda`.

Let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`

and no boundary condition. Then on $`B(x_0, r)` every derivative $`\partial_y u` has a weak
derivative in every direction $`w`, with

$`\|\partial_w \partial_y u\|_{L^2(B(x_0, r))} \le C \|y\| \|w\| (\|f\| / \lambda + \|u\| / r^2)`,

the norms on the right being those of $`L^2(B(x_0, 4 r))`. Unlike
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball`, the
right-hand side does not involve $`\nabla u`. The estimate is invariant under the dilations
$`x \mapsto x_0 + r x` and under $`(a, b, c, f) \mapsto (a, b, c, f) / \lambda`. No sign of $`c`,
smallness of $`b` or regularity of $`\partial\Omega` is assumed. -/
theorem UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_ball
    [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃r lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < r → Metric.ball x₀ (4 * r) ⊆ Omega →
      UniformlyEllipticOn (Metric.ball x₀ (4 * r)) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (4 * r)) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (4 * r)), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (4 * r)), |c x| ≤ γ) →
      Lam ≤ M * lam → r * β ≤ M * lam → r * K ≤ M * lam → r ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ y w : EuclideanSpace ℝ ι, ∃ G : Lp ℝ 2 (mu.restrict (Metric.ball x₀ r)),
        ‖G‖ ≤ C * ‖y‖ * ‖w‖ *
          ((eLpNorm f 2 (mu.restrict (Metric.ball x₀ (4 * r)))).toReal / lam +
            (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (4 * r)))).toReal / r ^ 2) ∧
        HasWeakLineDerivOn mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (fun x => ⟪W1p.gradient u x, y⟫_ℝ) G w := by
  obtain ⟨C₁, hC₁, hball⟩ :=
    UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball (ι := ι)
  set M' := max M 0
  -- Caccioppoli's inequality on `B(x₀, 2 r) ⊆ B(x₀, 4 r)`, whose dimensionless parameters are at
  -- most `4 M'`.
  obtain ⟨C₂, hC₂, hcacc⟩ := exists_toReal_eLpNorm_gradient_ball_le_eLpNorm_value (ι := ι) (4 * M')
  refine ⟨1 + 2 * ((3 + C₁) * M' * C₂) + ((3 + C₁) * M' * C₂ + (1 + 2 * C₁) * M'), by positivity,
    ?_⟩
  intro mu _ Omega a b c x₀ r lam Lam β γ K f u hr hΩ ha hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu y w
  have hlam := ha.pos
  have hMlam : M * lam ≤ M' * lam := mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le
  have hM'lam : 0 ≤ M' * lam := mul_nonneg (le_max_right _ _) hlam.le
  have h24 : Metric.ball x₀ (2 * r) ⊆ Metric.ball x₀ (4 * r) :=
    Metric.ball_subset_ball (by linarith)
  -- The interior estimate on `B(x₀, r)`, with the norms of `f`, `∇u` and `u` on `B(x₀, 2 r)`.
  obtain ⟨G, hG, hGd⟩ := hball mu hr (h24.trans hΩ) (ha.mono_set h24) (hK.mono h24) hb hc
    (ae_restrict_of_ae_restrict_of_subset h24 hβ) (ae_restrict_of_ae_restrict_of_subset h24 hγ)
    hu y w
  refine ⟨G, ?_, hGd⟩
  -- Caccioppoli's inequality bounds `∇u` on `B(x₀, 2 r)` by `u` and `f` on `B(x₀, 4 r)`.
  have hcU : (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal ≤
      C₂ * ((eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (4 * r)))).toReal / (2 * r) +
        2 * r * (eLpNorm f 2 (mu.restrict (Metric.ball x₀ (4 * r)))).toReal / lam) := by
    have h4 : 4 * r = 2 * (2 * r) := by ring
    have ham : AEStronglyMeasurable a (mu.restrict (Metric.ball x₀ (4 * r))) :=
      (continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet
    rw [h4] at hΩ ha ham hβ hγ ⊢
    exact hcacc mu (by positivity) hΩ ha ham
      (hb.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩ le_rfl))
      (hc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩ le_rfl)) hβ hγ
      (by nlinarith) (by nlinarith) (by nlinarith) hu
  rw [mul_assoc _ ‖y‖]
  exact le_mul_div_add_div_of_le hlam hr ha.upper_nonneg hC₁ hC₂ (by positivity)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hMΛ.trans hMlam)
    (hMβ.trans hMlam) (hMK.trans hMlam) (hMγ.trans hMlam) (Lp.toReal_eLpNorm_restrict_mono f h24 hΩ)
    (Lp.toReal_eLpNorm_restrict_mono _ h24 hΩ) hG hcU

/-! ### The interior estimates on a set at positive distance from the boundary -/

/-- If $`\delta t \le m` and $`0 \le m`, then $`r t \le m` for $`0 \le r \le \delta`, whatever the
sign of {lean}`t`. -/
private theorem mul_le_of_mul_le_of_le {r δ t m : ℝ} (hr : 0 ≤ r) (hrδ : r ≤ δ)
    (h : δ * t ≤ m) (hm : 0 ≤ m) : r * t ≤ m := by
  rcases le_total 0 t with ht | ht <;> nlinarith

/-- The arithmetic of the averaged gradient estimate on a set, with balls of radius $`\delta / 3`.
-/
private theorem two_mul_two_pow_mul_add_le {C₀ U F lam δ : ℝ} (n : ℕ) (hC₀ : 0 ≤ C₀)
    (hF : 0 ≤ F) (hlam : 0 < lam) (hδ : 0 < δ) :
    2 * 2 ^ n * (C₀ / (δ / 3) * U + C₀ * (δ / 3) / lam * F) ≤
      6 * 2 ^ n * C₀ * (δ * F / lam + U / δ) := by
  have e : C₀ / (δ / 3) * U + C₀ * (δ / 3) / lam * F =
      3 * C₀ * (U / δ) + 1 / 3 * (C₀ * (δ * F / lam)) := by
    field_simp
  rw [e]
  have : 0 ≤ (2 : ℝ) ^ n * (C₀ * (δ * F / lam)) := by positivity
  nlinarith

/-- The arithmetic of the averaged second-derivative estimate on a set, with balls of radius
$`\delta / 5`. -/
private theorem two_mul_four_pow_mul_add_le {c₀ F W lam δ : ℝ} (n : ℕ) (hc₀ : 0 ≤ c₀)
    (hF : 0 ≤ F) (hlam : 0 < lam) (hδ : 0 < δ) :
    2 * 4 ^ n * (c₀ / lam * F + c₀ / (δ / 5) ^ 2 * W) ≤
      50 * 4 ^ n * c₀ * (F / lam + W / δ ^ 2) := by
  have e : c₀ / lam * F + c₀ / (δ / 5) ^ 2 * W = c₀ * (F / lam) + 25 * (c₀ * (W / δ ^ 2)) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ (4 : ℝ) ^ n * (c₀ * (F / lam)) := by positivity
  nlinarith

/-- *The interior gradient estimate on a set at positive distance from the boundary.* Fix {lean}`M`.
There is a constant $`C`, depending only on the dimension $`n` and on {lean}`M`, with the following
property. Let $`V` be open, let $`\delta > 0`, and let the $`\delta`-thickening $`V_{\delta}` of
$`V`, the points at distance less than $`\delta` from $`V`, lie in $`\Omega`. Let $`a` be measurable
and uniformly elliptic on $`V_{\delta}` with constants $`\lambda \le \Lambda`, let $`b`, $`c` be
measurable on $`V_{\delta}` with $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere there,
and suppose that $`\Lambda \le M \lambda`, $`\delta \beta \le M \lambda` and
$`\delta^2 \gamma \le M \lambda`. Let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`

and no boundary condition. Then

$`\|\nabla u\|_{L^2(V)} \le C (\delta \|f\| / \lambda + \|u\| / \delta)`,

the norms on the right being those of $`L^2(V_{\delta})`. $`V` need not be bounded, and the
coefficients need not be continuous. -/
theorem exists_toReal_eLpNorm_gradient_le_of_thickening [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃δ lam Lam β γ : ℝ⦄ ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < δ → Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega →
      UniformlyEllipticOn (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) a lam Lam →
      AEStronglyMeasurable a (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)))) →
      AEStronglyMeasurable b (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)))) →
      AEStronglyMeasurable c (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)))) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), |c x| ≤ γ) →
      Lam ≤ M * lam → δ * β ≤ M * lam → δ ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      (eLpNorm (W1p.gradient u) 2 (mu.restrict V)).toReal ≤
        C * (δ * (eLpNorm f 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / lam +
          (eLpNorm (W1p.value u) 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / δ) := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_toReal_eLpNorm_gradient_ball_le_eLpNorm_value (ι := ι) M
  refine ⟨6 * 2 ^ Fintype.card ι * C₀, by positivity, ?_⟩
  intro mu _ Omega V a b c δ lam Lam β γ f u hδ hΩ ha ham hbm hcm hβ hγ hMΛ hMβ hMγ hu
  set T := Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))
  have hr : 0 < δ / 3 := by positivity
  have hM0 : 0 ≤ M * lam := ha.upper_nonneg.trans hMΛ
  -- Every ball `B(z, δ / 3)` meeting `V` has `B(z, 2 δ / 3) ⊆ V_δ`.
  have hsub : ∀ z, (Metric.ball z (δ / 3) ∩ V).Nonempty → Metric.ball z (2 * (δ / 3)) ⊆ T :=
    fun z hz => ball_subset_thickening_of_inter_nonempty hz (by linarith)
  -- Average Caccioppoli's inequality on these balls over their centres.
  have hest := eLpNorm_restrict_le_of_forall_ball_inter_nonempty (μ := mu) (p := 2) one_le_two
    ENNReal.ofNat_ne_top V.isOpen.measurableSet Metric.isOpen_thickening.measurableSet
    ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
      (Measure.restrict_mono ((Metric.self_subset_thickening hδ _).trans hΩ) le_rfl))
    ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure (Measure.restrict_mono hΩ le_rfl))
    ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono hΩ le_rfl))
    (c₁ := C₀ / (δ / 3)) (c₂ := C₀ * (δ / 3) / lam) one_le_two hr fun z hz => ⟨hsub z hz, ?_⟩
  · have hlam := ha.pos
    rw [finrank_euclideanSpace] at hest
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hest.trans
      (ENNReal.mul_ofReal_mul_add_ofReal_mul_le_ofReal (by finiteness)
        (Lp.eLpNorm_restrict_ne_top _ hΩ) (Lp.eLpNorm_restrict_ne_top f hΩ) (by positivity)
        (by positivity) (by
          rw [show (2 * ENNReal.ofReal 2 ^ Fintype.card ι).toReal = 2 * 2 ^ Fintype.card ι by simp]
          exact two_mul_two_pow_mul_add_le _ hC₀ ENNReal.toReal_nonneg hlam hδ)))
  -- The local estimate on a ball meeting `V`.
  have hzT := hsub z hz
  exact ENNReal.le_ofReal_mul_add_ofReal_mul_of_toReal_le
    (Lp.eLpNorm_restrict_ne_top _ ((Metric.ball_subset_ball (by linarith)).trans (hzT.trans hΩ)))
    (Lp.eLpNorm_restrict_ne_top _ (hzT.trans hΩ)) (Lp.eLpNorm_restrict_ne_top _ (hzT.trans hΩ))
    (by positivity) (by have := ha.pos; positivity) ((hball mu hr (hzT.trans hΩ) (ha.mono_set hzT)
      (ham.mono_measure (Measure.restrict_mono hzT le_rfl))
      (hbm.mono_measure (Measure.restrict_mono hzT le_rfl))
      (hcm.mono_measure (Measure.restrict_mono hzT le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hzT hβ) (ae_restrict_of_ae_restrict_of_subset hzT hγ)
      hMΛ (mul_le_of_mul_le_of_le hr.le (by linarith) hMβ hM0)
      (mul_le_of_mul_le_of_le (by positivity) (pow_le_pow_left₀ hr.le (by linarith) 2) hMγ hM0)
      hu).trans_eq (by ring))

/-- *Caccioppoli's inequality on a compactly contained set.* Let {lean}`a` be uniformly elliptic and
measurable on $`\Omega`, let the drift {lean}`b` and the mass {lean}`c` be locally essentially
bounded on $`\Omega`, that is, essentially bounded on every compact subset of $`\Omega` (for
instance continuous on $`\Omega`, by {name}`ContinuousOn.memLpLoc`), and let {lean}`W` be an open
set whose closure is compact and contained in $`\Omega`. Then there is a constant $`C`, depending on
{lean}`W`, $`\Omega` and the coefficients, such that every weak solution $`u \in H^1(\Omega)` of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`,

and no boundary condition satisfies
$`\|u\|_{H^1(W)} \le C (\|f\|_{L^2(\Omega)} + \|u\|_{L^2(\Omega)})`. This is
{name}`TauCeti.PDE.exists_toReal_eLpNorm_gradient_le_of_thickening` on a thickening of {lean}`W`
inside a compact subset of $`\Omega`, where {lean}`b` and {lean}`c` are essentially bounded. -/
theorem UniformlyEllipticOn.exists_norm_restrictL_le_of_memLpLoc [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ham : AEStronglyMeasurable a (mu.restrict Omega))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLpLoc ∞ (Omega : Set (EuclideanSpace ℝ ι)) b mu)
    (hc : MemLpLoc ∞ (Omega : Set (EuclideanSpace ℝ ι)) c mu)
    {W : Opens (EuclideanSpace ℝ ι)} (hW : IsCompact (closure (W : Set (EuclideanSpace ℝ ι))))
    (hWΩ : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2),
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ‖W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)) u‖ ≤
        C * (‖f‖ + ‖W1p.value u‖) := by
  -- A thickening `T` of `W` inside a compact subset `closure W₂` of `Ω`.
  obtain ⟨W₂, hW₂, hWW₂, hW₂Ω, hW₂c⟩ :=
    exists_open_between_and_isCompact_closure hW Omega.isOpen hWΩ
  obtain ⟨δ, hδ, hδW⟩ := hW.exists_thickening_subset_open hW₂ hWW₂
  set T := Metric.thickening δ (W : Set (EuclideanSpace ℝ ι))
  have hTW₂ : T ⊆ W₂ := (Metric.thickening_subset_of_subset δ subset_closure).trans hδW
  have hTΩ : T ⊆ Omega := hTW₂.trans (subset_closure.trans hW₂Ω)
  have hTm : mu.restrict T ≤ mu.restrict Omega := Measure.restrict_mono hTΩ le_rfl
  -- The lower-order coefficients are essentially bounded on `W₂ ⊇ T`.
  have hbT := (hb.memLp_restrict_of_isCompact_closure hW₂c hW₂Ω).mono_measure
    (Measure.restrict_mono hTW₂ le_rfl)
  have hcT := (hc.memLp_restrict_of_isCompact_closure hW₂c hW₂Ω).mono_measure
    (Measure.restrict_mono hTW₂ le_rfl)
  set β := lpNorm b ∞ (mu.restrict T)
  set γ := lpNorm c ∞ (mu.restrict T)
  have hlam := ha.pos
  obtain ⟨C₂, hC₂, hgrad⟩ := exists_toReal_eLpNorm_gradient_le_of_thickening (ι := ι)
    (max (Lam / lam) (max (δ * β / lam) (δ ^ 2 * γ / lam)))
  refine ⟨1 + C₂ * δ / lam + C₂ / δ, by positivity, fun f u hu => ?_⟩
  have hWΩ' : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := subset_closure.trans hWΩ
  -- Caccioppoli's inequality at distance `δ` from `∂Ω` bounds the gradient on `W`.
  have hgradW := hgrad mu hδ hTΩ (ha.mono_set hTΩ) (ham.mono_measure hTm)
    hbT.aestronglyMeasurable hcT.aestronglyMeasurable (ae_le_lpNorm_exponent_top hbT)
    ((ae_le_lpNorm_exponent_top hcT).mono fun x hx => (Real.norm_eq_abs _).symm.trans_le hx)
    (by rw [← div_le_iff₀ hlam]; exact le_max_left _ _)
    (by rw [← div_le_iff₀ hlam]; exact (le_max_left _ _).trans (le_max_right _ _))
    (by rw [← div_le_iff₀ hlam]; exact (le_max_right _ _).trans (le_max_right _ _)) hu
  set A := ‖f‖
  set B := ‖W1p.value u‖
  have hval : ‖W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp hWΩ') u)‖ ≤ B :=
    W1p.norm_value_restrictL_le _ u
  have hgrad' : ‖W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp hWΩ') u)‖ ≤
      C₂ * (δ * A / lam + B / δ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (W1p.gradient_restrictL_ae _ u)]
    refine hgradW.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₂)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Lp.toReal_eLpNorm_restrict_le_norm _ hTΩ) hδ.le) hlam.le
    · exact div_le_div_of_nonneg_right (Lp.toReal_eLpNorm_restrict_le_norm _ hTΩ) hδ.le
  have e : (1 + C₂ * δ / lam + C₂ / δ) * (A + B) =
      B + C₂ * (δ * A / lam + B / δ) + A + C₂ * δ / lam * B + C₂ / δ * A := by ring
  have h₁ : 0 ≤ C₂ * δ / lam * B := by positivity
  have h₂ : 0 ≤ C₂ / δ * A := by positivity
  have h₃ : 0 ≤ A := norm_nonneg _
  have := (W1p.norm_le_norm_value_add_norm_gradient _).trans (add_le_add hval hgrad')
  linarith


namespace UniformlyEllipticOn

/-- *The interior $`H^2` estimate on a set at positive distance from the boundary* (Evans, §6.3.1,
Theorem 1; Gilbarg–Trudinger, Theorem 8.8). Fix {lean}`M`. There is a constant $`C`, depending only
on the dimension $`n` and on {lean}`M`, with the following property. Let $`V` be open, let
$`\delta > 0`, and let the $`\delta`-thickening $`V_{\delta}` of $`V`, the points at distance less
than $`\delta` from $`V`, lie in $`\Omega`. Let $`a` be uniformly elliptic on $`V_{\delta}` with
constants $`\lambda \le \Lambda`, with $`x \mapsto a(x)` $`K`-Lipschitz there in the operator norm
of its bilinear forms, let $`b, c \in L^\infty(\Omega)` with $`\|b\| \le \beta` and
$`|c| \le \gamma` almost everywhere on $`V_{\delta}`, and suppose that the dimensionless coefficient
parameters are bounded:

$`\Lambda \le M \lambda`, $`\delta \beta \le M \lambda`, $`\delta K \le M \lambda`,
$`\delta^2 \gamma \le M \lambda`.

Let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`

and no boundary condition. Then on $`V` every derivative $`\partial_y u` has a weak derivative in
every direction $`w`, with

$`\|\partial_w \partial_y u\|_{L^2(V)} \le C \|y\| \|w\| (\|f\| / \lambda + \|u\| / \delta^2)`,

the norms on the right being those of $`L^2(V_{\delta})`. Every point of $`V` is at distance at
least $`\delta` from the complement of $`\Omega`, and the constant depends on $`\delta` only through
the dimensionless parameters. $`V` need not be bounded. -/
theorem exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening
    [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃δ lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < δ → Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega →
      UniformlyEllipticOn (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), |c x| ≤ γ) →
      Lam ≤ M * lam → δ * β ≤ M * lam → δ * K ≤ M * lam → δ ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ y w : EuclideanSpace ℝ ι, ∃ G : Lp ℝ 2 (mu.restrict V),
        ‖G‖ ≤ C * ‖y‖ * ‖w‖ * ((eLpNorm f 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / lam +
          (eLpNorm (W1p.value u) 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / δ ^ 2) ∧
        HasWeakLineDerivOn mu V (fun x => ⟪W1p.gradient u x, y⟫_ℝ) G w := by
  obtain ⟨C₀, hC₀, hball⟩ :=
    UniformlyEllipticOn.exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_ball (ι := ι) M
  refine ⟨50 * 4 ^ Fintype.card ι * C₀, by positivity, ?_⟩
  intro mu _ Omega V a b c δ lam Lam β γ K f u hδ hΩ ha hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu y w
  set T := Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))
  have hr : 0 < δ / 5 := by positivity
  have hrδ : δ / 5 ≤ δ := by linarith
  have hlam := ha.pos
  have hM0 : 0 ≤ M * lam := ha.upper_nonneg.trans hMΛ
  set c₀ := C₀ * ‖y‖ * ‖w‖
  -- The estimate on balls applies on every ball `B(z, δ / 5)` meeting `V`: `B(z, 4 δ / 5) ⊆ V_δ`.
  have hsub : ∀ z, (Metric.ball z (δ / 5) ∩ V).Nonempty → Metric.ball z (4 * (δ / 5)) ⊆ T :=
    fun z hz => ball_subset_thickening_of_inter_nonempty hz (by linarith)
  -- Glue the local second derivatives and average their bounds.
  obtain ⟨G₀, hGV, hglob⟩ := exists_hasWeakLineDerivOn_eLpNorm_le_of_forall_ball_inter_nonempty
    one_le_two ENNReal.ofNat_ne_top Metric.isOpen_thickening.measurableSet
    ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono hΩ le_rfl))
    ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure (Measure.restrict_mono hΩ le_rfl))
    (c₁ := c₀ / lam) (c₂ := c₀ / (δ / 5) ^ 2) (κ := 4) hr (by norm_num) fun z hz => by
      have hzΩ := (hsub z hz).trans hΩ
      obtain ⟨G, hG, hGd⟩ := hball mu hr hzΩ (ha.mono_set (hsub z hz)) (hK.mono (hsub z hz)) hb hc
        (ae_restrict_of_ae_restrict_of_subset (hsub z hz) hβ)
        (ae_restrict_of_ae_restrict_of_subset (hsub z hz) hγ) hMΛ
        (mul_le_of_mul_le_of_le hr.le hrδ hMβ hM0) (mul_le_of_mul_le_of_le hr.le hrδ hMK hM0)
        (mul_le_of_mul_le_of_le (by positivity) (pow_le_pow_left₀ hr.le hrδ 2) hMγ hM0) hu y w
      exact ⟨hsub z hz, G, hGd, ENNReal.le_ofReal_mul_add_ofReal_mul_of_toReal_le
        (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_restrict_ne_top f hzΩ) (Lp.eLpNorm_restrict_ne_top _ hzΩ)
        (by positivity) (by positivity) (hG.trans_eq (by ring))⟩
  -- The glued derivative lies in `L²(V)`, with the stated norm.
  rw [finrank_euclideanSpace] at hglob
  replace hglob := hglob.trans (ENNReal.mul_ofReal_mul_add_ofReal_mul_le_ofReal (by finiteness)
    (Lp.eLpNorm_restrict_ne_top f hΩ) (Lp.eLpNorm_restrict_ne_top _ hΩ) (by positivity)
    (by positivity) (by
      rewrite [show (2 * ENNReal.ofReal 4 ^ Fintype.card ι).toReal = 2 * 4 ^ Fintype.card ι by simp]
      exact two_mul_four_pow_mul_add_le _ (by positivity) ENNReal.toReal_nonneg hlam hδ))
  have hmem : MemLp G₀ 2 (mu.restrict V) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hglob.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem.toLp G₀, ?_, hGV.congr_ae_deriv hmem.coeFn_toLp.symm⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hglob).trans_eq (by ring)

end UniformlyEllipticOn

/-- *The scaled interior $`H^2` estimate on a set at positive distance from the boundary.* Fix
{lean}`M`. There is a constant $`C`, depending only on the dimension $`n` and on {lean}`M`, with the
following property. Let $`V` be open, let $`\delta > 0`, and let the $`\delta`-thickening
$`V_{\delta}` of $`V` lie in $`\Omega`. Let $`a` be uniformly elliptic on $`V_{\delta}` with
constants $`\lambda \le \Lambda`, with $`x \mapsto a(x)` $`K`-Lipschitz there in the operator norm
of its bilinear forms, let $`b, c \in L^\infty(\Omega)` with $`\|b\| \le \beta` and
$`|c| \le \gamma` almost everywhere on $`V_{\delta}`, and suppose that $`\Lambda \le M \lambda`,
$`\delta \beta \le M \lambda`, $`\delta K \le M \lambda` and $`\delta^2 \gamma \le M \lambda`. Let
$`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`

and no boundary condition. Then the restriction of $`u` to $`V` is the first-order part of some
$`U \in W^{2,2}(V)` with

$`\delta^l |U|_{l,2} \le C (\delta^2 \|f\| / \lambda + \|u\|)` for $`l \le 2`,

the norms on the right being those of $`L^2(V_{\delta})`. Every term has the scaling of the dilation
$`x \mapsto \delta x`, which is why $`C` does not depend on $`\delta`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_seminorm_le_of_thickening
    [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃δ lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄ (hδ : 0 < δ)
      (hΩ : Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
      UniformlyEllipticOn (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), |c x| ≤ γ) →
      Lam ≤ M * lam → δ * β ≤ M * lam → δ * K ≤ M * lam → δ ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U = W1p.restrictL (SetLike.coe_subset_coe.mp
          ((Metric.self_subset_thickening hδ _).trans hΩ)) u ∧
        ∀ l (hl : l ≤ 2), δ ^ l * Wkp.seminorm 2 l hl U ≤ C * (δ ^ 2 * (eLpNorm f 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / lam +
          (eLpNorm (W1p.value u) 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal) := by
  obtain ⟨C₁, hC₁, hsecond⟩ :=
    exists_norm_le_eLpNorm_value_hasWeakLineDerivOn_gradient_of_thickening (ι := ι) M
  obtain ⟨C₂, hC₂, hgrad⟩ := exists_toReal_eLpNorm_gradient_le_of_thickening (ι := ι) M
  refine ⟨1 + C₂ + Fintype.card ι ^ 2 * C₁, by positivity, ?_⟩
  intro mu _ Omega V a b c δ lam Lam β γ K f u hδ hΩ ha hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu
  have hgradV := hgrad mu hδ hΩ ha
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Metric.isOpen_thickening.measurableSet)
    (hb.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩ le_rfl))
    (hc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩ le_rfl)) hβ hγ hMΛ hMβ hMγ hu
  set T := Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))
  have hVT : (V : Set (EuclideanSpace ℝ ι)) ⊆ T := Metric.self_subset_thickening hδ _
  set hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (hVT.trans hΩ)
  -- The second derivatives `∂ᵢ ⟪∇u, eⱼ⟫` on `V` give `U ∈ W^{2,2}(V)`.
  set F := (eLpNorm f 2 (mu.restrict T)).toReal
  set W := (eLpNorm (W1p.value u) 2 (mu.restrict T)).toReal
  obtain ⟨U, hU, hHess⟩ := W1p.exists_lowerOrder_eq_restrictL_and_norm_iteratedGradient_one_le hVΩ u
    (X := C₁ * (F / lam + W / δ ^ 2)) fun y w =>
      let ⟨G, hG, hGd⟩ := hsecond mu hδ hΩ ha hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu y w
      ⟨G, hG.trans_eq (by ring), hGd⟩
  rw [finrank_euclideanSpace] at hHess
  have hlam := ha.pos
  refine ⟨U, hU, fun l hl => ?_⟩
  -- The bounds on `V` in terms of `P = δ² ‖f‖ / λ + ‖u‖`.
  set P := δ ^ 2 * F / lam + W with hPdef
  have hP : 0 ≤ P := by positivity
  have hN : (0 : ℝ) ≤ Fintype.card ι ^ 2 * C₁ := by positivity
  have hC : 1 ≤ 1 + C₂ + Fintype.card ι ^ 2 * C₁ := by linarith
  interval_cases l
  · -- The value: `|U|_{0,2} = ‖u‖_{L²(V)}`.
    rw [pow_zero, one_mul, Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder, Wkp.firstOrder_one,
      hU, Lp.norm_def, eLpNorm_congr_ae (W1p.value_restrictL_ae hVΩ u)]
    exact (Lp.toReal_eLpNorm_restrict_mono _ hVT hΩ).trans ((le_add_of_nonneg_left
      (by positivity)).trans (le_mul_of_one_le_left hP hC))
  · -- The gradient, by Caccioppoli's inequality on `V_δ`.
    have h1 : Wkp.seminorm 2 1 hl U = (eLpNorm (W1p.gradient u) 2 (mu.restrict V)).toReal := by
      rw [Wkp.seminorm_one_apply, Wkp.firstOrder_one, hU, Lp.norm_def,
        eLpNorm_congr_ae (W1p.gradient_restrictL_ae hVΩ u)]
    rw [h1, pow_one]
    calc δ * (eLpNorm (W1p.gradient u) 2 (mu.restrict V)).toReal
        ≤ δ * (C₂ * (δ * F / lam + W / δ)) := by gcongr
      _ = C₂ * P := by rw [hPdef]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP
  · -- The Hessian.
    rw [Wkp.seminorm_succ_self_apply]
    calc δ ^ 2 * ‖Wkp.iteratedGradient 1 U‖
        ≤ δ ^ 2 * (Fintype.card ι ^ 2 * (C₁ * (F / lam + W / δ ^ 2))) := by gcongr
      _ = Fintype.card ι ^ 2 * C₁ * P := by rw [hPdef]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP

/-- *The interior $`H^2` estimate on a set at positive distance from the boundary, in the norm of
$`W^{2,2}`.* Fix {lean}`M`. There is a constant $`C`, depending only on the dimension $`n` and on
{lean}`M`, with the following property. Let $`V` be open, let $`\delta > 0`, and let the
$`\delta`-thickening $`V_{\delta}` of $`V` lie in $`\Omega`. Let $`a` be uniformly elliptic on
$`V_{\delta}` with constants $`\lambda \le \Lambda`, with $`x \mapsto a(x)` $`K`-Lipschitz there in
the operator norm of its bilinear forms, let $`b, c \in L^\infty(\Omega)` with $`\|b\| \le \beta`
and $`|c| \le \gamma` almost everywhere on $`V_{\delta}`, and suppose that $`\Lambda \le M \lambda`,
$`\delta \beta \le M \lambda`, $`\delta K \le M \lambda` and $`\delta^2 \gamma \le M \lambda`. Let
$`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, with
$`f \in L^2(\Omega)`

and no boundary condition. Then the restriction of $`u` to $`V` is the first-order part of some
$`U \in W^{2,2}(V)` with

$`\|U\| \le C (1 + \delta^{-2}) (\delta^2 \|f\| / \lambda + \|u\|)`,

the norms on the right being those of $`L^2(V_{\delta})`. This is the estimate
$`\|u\|_{H^2(V)} \le C (\|f\|_{L^2(\Omega)} + \|u\|_{L^2(\Omega)})` of Evans, §6.3.1, Theorem 1,
with the dependence of $`C` on $`\operatorname{dist}(V, \partial\Omega) \ge \delta` explicit. It
follows from the scaled bounds on the seminorms,
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_seminorm_le_of_thickening`.
-/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_and_norm_le_of_thickening
    [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega V : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃δ lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄ (hδ : 0 < δ)
      (hΩ : Metric.thickening δ (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega),
      UniformlyEllipticOn (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))), |c x| ≤ γ) →
      Lam ≤ M * lam → δ * β ≤ M * lam → δ * K ≤ M * lam → δ ^ 2 * γ ≤ M * lam →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U = W1p.restrictL (SetLike.coe_subset_coe.mp
          ((Metric.self_subset_thickening hδ _).trans hΩ)) u ∧
        ‖U‖ ≤ C * (1 + δ⁻¹ ^ 2) * (δ ^ 2 * (eLpNorm f 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / lam +
          (eLpNorm (W1p.value u) 2
            (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal) := by
  obtain ⟨C, hC, hsem⟩ := exists_lowerOrder_eq_restrictL_and_seminorm_le_of_thickening (ι := ι) M
  refine ⟨3 * C, by positivity, ?_⟩
  intro mu _ Omega V a b c δ lam Lam β γ K f u hδ hΩ ha hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu
  obtain ⟨U, hU, hUb⟩ := hsem mu hδ hΩ ha hK hb hc hβ hγ hMΛ hMβ hMK hMγ hu
  refine ⟨U, hU, ?_⟩
  have hlam := ha.pos
  set Q := δ ^ 2 * (eLpNorm f 2
      (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal / lam +
    (eLpNorm (W1p.value u) 2
      (mu.restrict (Metric.thickening δ (V : Set (EuclideanSpace ℝ ι))))).toReal
  -- The seminorm of order `l` is at most `δ⁻ˡ C Q`, and `max(1, δ⁻¹)² ≤ 1 + δ⁻²`.
  have hmax : max 1 δ⁻¹ ^ 2 ≤ 1 + δ⁻¹ ^ 2 := by
    rcases le_total 1 δ⁻¹ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; nlinarith [sq_nonneg δ⁻¹]
  calc ‖U‖ ≤ ((2 : ℕ) + 1) * max 1 δ⁻¹ ^ 2 * (C * Q) :=
        Wkp.norm_le_of_forall_pow_mul_seminorm_le U hδ hUb
    _ ≤ ((2 : ℕ) + 1) * (1 + δ⁻¹ ^ 2) * (C * Q) := by gcongr
    _ = _ := by push_cast; ring

end PDE

end TauCeti
