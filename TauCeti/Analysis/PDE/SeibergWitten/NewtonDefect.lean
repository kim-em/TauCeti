/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Newton.Remainder
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The anti-invariant part of the cutoff current and the Newton defects of its slices

Let $`(a, \alpha)` be an abelian Higgs pair with $`a = i b` on a real normed space $`E`, with
covariant derivative $`\nabla_a \alpha` and cutoff current
$`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)` ({name}`TauCeti.SeibergWitten.cutoffCurrent`), where
$`i F_a = -db`. In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the
rescaled $`\Theta` is a closed two-form on a tube $`V \times \mathbb{C}` about the limiting curve,
and the coefficients of the monic polynomial whose roots are the zeros of $`\alpha` in a normal disc
are the Newton coefficients $`b_j` of the moments of its normal slices. Their equation
$`\partial\operatorname{bar}(b_j) + j(\nu, b_j) + \ldots = A_j` is driven by the Newton combination
$`A_j` of the moment defects, and $`A_j` is bounded by the fibre integral of
$`\|\Theta - L^* \Theta\|`, twice the part of $`\Theta` anti-invariant under the complex structure
$`L` of the normal model ({name}`TauCeti.norm_sum_newtonCoeff_sliceMoment_smul_le`). This file
bounds that anti-invariant part by the two quantities that the large-parameter equations control.

*The pointwise bound.* For any real-linear map $`L : E \to E`, write
$`G = \nabla_a \alpha \circ L - i \nabla_a \alpha` for the failure of $`\nabla_a \alpha` to
intertwine $`L` with $`i`. Since
$`\Theta(v, w) = (1 - \chi(s))\, i F_a(v, w) + 2 \chi'(s) \operatorname{Im}(\operatorname{conj}(\nabla_v \alpha)\, \nabla_w \alpha)`
with $`s = |\alpha|^2` ({name}`TauCeti.SeibergWitten.cutoffCurrent_apply_pair`) and
$`\nabla_{L v} \alpha = i \nabla_v \alpha + G v`,

$`\|\Theta - L^* \Theta\| \le |1 - \chi(s)| \|F_a - L^* F_a\| + 2 |\chi'(s)| \|G\| (2 \|\nabla_a \alpha\| + \|G\|)`

({forward}`TauCeti.SeibergWitten.norm_cutoffCurrent_sub_compContinuousLinearMap_le`). No property of
$`L` is used. When $`L` is an almost complex structure $`J`, $`G = -2 i \bar\partial_a \alpha`
({name}`TauCeti.SeibergWitten.covariantDeriv_comp_sub_I_smul_eq`); for a nearby $`L`,
$`\|G\| \le 2 \|\bar\partial_a \alpha\| + \|\nabla_a \alpha\| \|L - J\|`
({name}`TauCeti.SeibergWitten.norm_covariantDeriv_comp_sub_I_smul_le`), and the pullbacks of a form
along $`L` and $`J` differ by at most $`2 \|F_a\| \max (\|L\|, \|J\|) \|L - J\|`
({name}`ContinuousAlternatingMap.norm_compContinuousLinearMap_sub_compContinuousLinearMap_le`). So
the anti-$`L`-invariant part of $`\Theta` is controlled by the anti-$`J`-invariant part of the
curvature, by $`\bar\partial_a \alpha`, and by the distance from $`L` to $`J`
({forward}`TauCeti.SeibergWitten.norm_cutoffCurrent_sub_compContinuousLinearMap_le_of_norm_sub_le`).

*The Newton defects.* On $`V \times \mathbb{C}`, with $`L(z, w)` the complex structure of a normal
Cauchy–Riemann operator $`D = \bar\partial + \nu W + \mu \bar W` and $`\Theta` vanishing outside
$`V \times K` for a compact $`K` in the closed disc of radius $`R`, the Newton combination of the
moment defects of the slices of $`\Theta` satisfies, over a set $`S` of the base on which the slices
have total variation at most $`B`,

$`\|A_j(z)\| \le j ((B + 1) R)^{j-1} \int_K (|1 - \chi(s)| \|F_a - L^* F_a\| + 2 |\chi'(s)| \|G\| (2 \|\nabla_a \alpha\| + \|G\|))`

({forward}`TauCeti.SeibergWitten.norm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le`), and the
same bound holds between $`L^p(S)` norms
({forward}`TauCeti.SeibergWitten.eLpNorm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le`). The
$`L^{p_m}` estimate of the Newton combination in Taubes's analysis is thereby reduced to $`L^{p_m}`
estimates of the fibre integrals of the anti-invariant curvature and of
$`\|G\| \|\nabla_a \alpha\|`.

## Main results

* {forward}`TauCeti.SeibergWitten.norm_cutoffCurrent_sub_compContinuousLinearMap_le`: the pointwise
  bound on the anti-$`L`-invariant part of the cutoff current.
* {forward}`TauCeti.SeibergWitten.norm_cutoffCurrent_sub_compContinuousLinearMap_le_of_norm_sub_le`:
  the pointwise bound through the anti-$`J`-invariant curvature, $`\bar\partial_a \alpha` and
  $`\|L - J\|`.
* {forward}`TauCeti.SeibergWitten.norm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le`,
  {forward}`TauCeti.SeibergWitten.eLpNorm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le`: the
  Newton combination of the moment defects of the slices of the cutoff current.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory Metric Finset
open scoped Topology ComplexConjugate ENNReal

namespace TauCeti.SeibergWitten

/-! ### The pointwise bound -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : E → ℂ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {χ : ℝ → ℝ} {x : E}

/-- The algebra behind the pointwise bound: if $`a' = i a + c` and $`b' = i b + d`, then
$`\operatorname{Im}(\operatorname{conj}(a, b)) - \operatorname{Im}(\operatorname{conj}(a', b')) = -\operatorname{Im}(\operatorname{conj}(i(a), d) + \operatorname{conj}(c, i(b)) + \operatorname{conj}(c, d))`.
-/
private theorem im_conj_mul_sub_im_conj_mul (a b c d : ℂ) :
    (conj a * b).im - (conj (I * a + c) * (I * b + d)).im =
      -(conj (I * a) * d + conj c * (I * b) + conj c * d).im := by
  simp only [map_add, map_mul, conj_I, mul_im, mul_re, add_im, add_re, neg_re, neg_im, conj_re,
    conj_im, I_re, I_im]
  ring

/-- *The anti-{lean}`L`-invariant part of the cutoff current.* For a cutoff {lean}`χ` vanishing near
$`0` and differentiable at $`s = |\alpha(x)|^2`, and any continuous real-linear map {lean}`L`, put
$`G = \nabla_a \alpha \circ L - i \nabla_a \alpha`. Then, at {lean}`x`,

$`\|\Theta - L^* \Theta\| \le |1 - \chi(s)| \|F_a - L^* F_a\| + 2 |\chi'(s)| \|G\| (2 \|\nabla_a \alpha\| + \|G\|)`,

where $`\Theta` is the cutoff current, $`i F_a = -db` and
$`L^* \theta = \theta(L\,\cdot, L\,\cdot)`. -/
theorem norm_cutoffCurrent_sub_compContinuousLinearMap_le (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hχ : DifferentiableAt ℝ χ (normSq (α x)))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (L : E →L[ℝ] E) :
    ‖cutoffCurrent χ b α x - (cutoffCurrent χ b α x).compContinuousLinearMap L‖ ≤
      |1 - χ (normSq (α x))| * ‖extDeriv b x - (extDeriv b x).compContinuousLinearMap L‖ +
        2 * |deriv χ (normSq (α x))| *
          (‖(covariantDeriv b α x).comp L - I • covariantDeriv b α x‖ *
            (2 * ‖covariantDeriv b α x‖ +
              ‖(covariantDeriv b α x).comp L - I • covariantDeriv b α x‖)) := by
  set D := covariantDeriv b α x
  set G := D.comp L - I • D
  set F := extDeriv b x
  have hDL (v : E) : D (L v) = I * D v + G v := by
    simp [G]
  refine opNorm_le_bound _ (by positivity) fun m ↦ ?_
  obtain ⟨v, w, rfl⟩ : ∃ v w, m = ![v, w] := ⟨m 0, m 1, by ext i; fin_cases i <;> rfl⟩
  have hF : |F ![v, w] - F ![L v, L w]| ≤ ‖F - F.compContinuousLinearMap L‖ * (‖v‖ * ‖w‖) := by
    have h := (F - F.compContinuousLinearMap L).le_opNorm ![v, w]
    rw [sub_apply, compContinuousLinearMap_apply_vecCons_two,
      Fin.prod_univ_two] at h
    simpa using h
  -- The derivative term: three mixed products, each bounded by the operator norms.
  have hG : |(conj (D v) * D w).im - (conj (D (L v)) * D (L w)).im| ≤
      ‖G‖ * (2 * ‖D‖ + ‖G‖) * (‖v‖ * ‖w‖) := by
    rw [hDL, hDL, im_conj_mul_sub_im_conj_mul, abs_neg]
    refine (abs_im_le_norm _).trans ?_
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, Complex.norm_conj, norm_I, one_mul]
    have hv := D.le_opNorm v
    have hw := D.le_opNorm w
    have hGv := G.le_opNorm v
    have hGw := G.le_opNorm w
    have := mul_le_mul hv hGw (norm_nonneg _) (by positivity)
    have := mul_le_mul hGv hw (norm_nonneg _) (by positivity)
    have := mul_le_mul hGv hGw (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg D, norm_nonneg G, norm_nonneg v, norm_nonneg w]
  have hΘ : (cutoffCurrent χ b α x - (cutoffCurrent χ b α x).compContinuousLinearMap L) ![v, w] =
      -(1 - χ (normSq (α x))) * (F ![v, w] - F ![L v, L w]) +
        2 * deriv χ (normSq (α x)) *
          ((conj (D v) * D w).im - (conj (D (L v)) * D (L w)).im) := by
    rw [sub_apply, compContinuousLinearMap_apply_vecCons_two,
      cutoffCurrent_apply_pair hα hb hχ hχ₀, cutoffCurrent_apply_pair hα hb hχ hχ₀]
    ring
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hΘ, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_two]
  have h1 := mul_le_mul_of_nonneg_left hF (abs_nonneg (1 - χ (normSq (α x))))
  have h2 := mul_le_mul_of_nonneg_left hG
    (mul_nonneg zero_le_two (abs_nonneg (deriv χ (normSq (α x)))))
  nlinarith

end Pointwise

/-! ### Comparison with an almost complex structure -/

section AlmostComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E)

/-- *The anti-{lean}`L`-invariant part of the cutoff current, through {lean}`J`.* For a cutoff
{lean}`χ` vanishing near $`0` and differentiable at $`s = |\alpha(x)|^2`, an almost complex
structure {lean}`J` and a continuous real-linear map {lean}`L` with $`\|L - J\| \le \delta` and
$`\|L\|, \|J\| \le N`, put $`g = 2 \|\bar\partial_a \alpha\| + \|\nabla_a \alpha\| \delta`. Then, at
{lean}`x`,

$`\|\Theta - L^* \Theta\| \le |1 - \chi(s)| (\|F_a - J^* F_a\| + 2 N \delta \|F_a\|) + 2 |\chi'(s)| g (2 \|\nabla_a \alpha\| + g)`,

where $`\Theta` is the cutoff current and $`i F_a = -db`: the anti-{lean}`L`-invariant part of
$`\Theta` is controlled by the anti-{lean}`J`-invariant part of the curvature, by
$`\bar\partial_a \alpha` and by the distance from {lean}`L` to {lean}`J`. -/
theorem norm_cutoffCurrent_sub_compContinuousLinearMap_le_of_norm_sub_le {α : E → ℂ}
    {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {χ : ℝ → ℝ} {x : E} (hα : ContDiffAt ℝ 2 α x)
    (hb : DifferentiableAt ℝ b x) (hχ : DifferentiableAt ℝ χ (normSq (α x)))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {L : E →L[ℝ] E} {δ N : ℝ}
    (hδ : ‖L - LinearMap.toContinuousLinearMap J.toLinearMap‖ ≤ δ) (hL : ‖L‖ ≤ N)
    (hJ : ‖LinearMap.toContinuousLinearMap J.toLinearMap‖ ≤ N) :
    ‖cutoffCurrent χ b α x - (cutoffCurrent χ b α x).compContinuousLinearMap L‖ ≤
      |1 - χ (normSq (α x))| *
          (‖extDeriv b x - (extDeriv b x).compContinuousLinearMap
              (LinearMap.toContinuousLinearMap J.toLinearMap)‖ + 2 * N * δ * ‖extDeriv b x‖) +
        2 * |deriv χ (normSq (α x))| *
          ((2 * ‖covariantDBar J b α x‖ + ‖covariantDeriv b α x‖ * δ) *
            (2 * ‖covariantDeriv b α x‖ +
              (2 * ‖covariantDBar J b α x‖ + ‖covariantDeriv b α x‖ * δ))) := by
  set Jc := LinearMap.toContinuousLinearMap J.toLinearMap
  set F := extDeriv b x
  set D := covariantDeriv b α x
  set G := D.comp L - I • D
  -- The curvature term: compare the pullbacks along `L` and along `J`.
  have hF : ‖F - F.compContinuousLinearMap L‖ ≤
      ‖F - F.compContinuousLinearMap Jc‖ + 2 * N * δ * ‖F‖ := by
    have h := ContinuousAlternatingMap.norm_compContinuousLinearMap_sub_compContinuousLinearMap_le
      F Jc L
    rw [Fintype.card_fin, norm_sub_rev Jc L] at h
    have hmax : max ‖Jc‖ ‖L‖ ≤ N := max_le hJ hL
    have h' : ‖F.compContinuousLinearMap Jc - F.compContinuousLinearMap L‖ ≤ 2 * N * δ * ‖F‖ := by
      have hN : 0 ≤ N := (norm_nonneg L).trans hL
      have hmδ := mul_le_mul hmax hδ (norm_nonneg _) hN
      refine h.trans ?_
      calc ‖F‖ * (2 : ℕ) * max ‖Jc‖ ‖L‖ ^ (2 - 1) * ‖L - Jc‖
          = 2 * ‖F‖ * (max ‖Jc‖ ‖L‖ * ‖L - Jc‖) := by
            norm_num only [Nat.cast_ofNat, pow_one]
            ring
        _ ≤ 2 * ‖F‖ * (N * δ) := by gcongr
        _ = 2 * N * δ * ‖F‖ := by ring
    calc ‖F - F.compContinuousLinearMap L‖
        = ‖(F - F.compContinuousLinearMap Jc) +
            (F.compContinuousLinearMap Jc - F.compContinuousLinearMap L)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right h' _)
  have hG : ‖G‖ ≤ 2 * ‖covariantDBar J b α x‖ + ‖D‖ * δ :=
    (norm_covariantDeriv_comp_sub_I_smul_le J b α x L).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hδ (norm_nonneg _)) _)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  refine (norm_cutoffCurrent_sub_compContinuousLinearMap_le hα hb hχ hχ₀ L).trans ?_
  gcongr

end AlmostComplex

/-! ### The Newton defects of the slices of the cutoff current -/

section Newton

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {α : V × ℂ → ℂ} {b : V × ℂ → (V × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {χ : ℝ → ℝ} {K : Set ℂ} {R : ℝ}

/-- The pointwise bound of the anti-invariant part of the cutoff current along the fibre over
{lean}`z`, for the structures $`L(z, w)`, written as a function of $`w`. It is continuous for a
$`C^1` cutoff, a $`C^1` section and a $`C^1` connection form. -/
private theorem continuous_defectBound (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) {z : V} {L : ℂ → V × ℂ →L[ℝ] V × ℂ} (hL : Continuous L) :
    Continuous fun w ↦
      |1 - χ (normSq (α (z, w)))| *
          ‖extDeriv b (z, w) - (extDeriv b (z, w)).compContinuousLinearMap (L w)‖ +
        2 * |deriv χ (normSq (α (z, w)))| *
          (‖(covariantDeriv b α (z, w)).comp (L w) - I • covariantDeriv b α (z, w)‖ *
            (2 * ‖covariantDeriv b α (z, w)‖ +
              ‖(covariantDeriv b α (z, w)).comp (L w) - I • covariantDeriv b α (z, w)‖)) := by
  have hz : Continuous fun w : ℂ ↦ ((z, w) : V × ℂ) := Continuous.prodMk_right z
  have hs : Continuous fun w ↦ normSq (α (z, w)) :=
    Complex.continuous_normSq.comp (hα.continuous.comp hz)
  have hdbz : Continuous fun w ↦ extDeriv b (z, w) :=
    (contDiff_extDeriv (r := 0) hb (by norm_num)).continuous.comp hz
  have hdb : Continuous fun w ↦
      extDeriv b (z, w) - (extDeriv b (z, w)).compContinuousLinearMap (L w) :=
    hdbz.sub (hdbz.compContinuousLinearMap hL)
  have hD : Continuous fun w ↦ covariantDeriv b α (z, w) :=
    (continuous_covariantDeriv hα hb.continuous).comp hz
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hG : Continuous fun w ↦ (covariantDeriv b α (z, w)).comp (L w) -
      I • covariantDeriv b α (z, w) :=
    (hD.clm_comp hL).sub (hD.const_smul I)
  exact ((continuous_const.sub (hχ.continuous.comp hs)).abs.mul hdb.norm).add
    ((continuous_const.mul (hχ'.comp hs).abs).mul
      (hG.norm.mul ((continuous_const.mul hD.norm).add hG.norm)))

/-- *The Newton defects of the slices of the cutoff current.* Let $`(b, \alpha)` be a pair on
$`V \times \mathbb{C}` with {lean}`α` of class $`C^3` and {lean}`b` of class $`C^2`, and {lean}`χ` a
$`C^2` cutoff vanishing near $`0`, whose cutoff current $`\Theta` vanishes outside $`V \times K`,
for a compact {lean}`K` in the closed disc of radius $`R \ge 0`. Let $`L(z, w)` be the complex
structure of the normal Cauchy–Riemann operator $`D = \bar\partial + \nu W + \mu \bar W`, and
suppose that the slice of $`\Theta` over {lean}`z` has total variation at most {lean}`B`. Then the
Newton combination $`A_j(z)` of the moment defects of the slices of $`\Theta` satisfies

$`\|A_j(z)\| \le j ((B + 1) R)^{j-1} \int_K (|1 - \chi(s)| \|F_a - L^* F_a\| + 2 |\chi'(s)| \|G\| (2 \|\nabla_a \alpha\| + \|G\|))`,

with $`s = |\alpha|^2`, $`i F_a = -db`, $`G = \nabla_a \alpha \circ L - i \nabla_a \alpha` and all
quantities at $`(z, w)`, $`w \in K`. -/
theorem norm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le (hα : ContDiff ℝ 3 α)
    (hb : ContDiff ℝ 2 b) (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hR : 0 ≤ R) (hT : ∀ z, ∀ w ∉ K, cutoffCurrent χ b α (z, w) = 0)
    {z : V} {L : V × ℂ → V × ℂ →L[ℝ] V × ℂ} {ν μ : V → V →L⋆[ℂ] ℂ}
    (hL₁ : ∀ w v, L (z, w) (v, 0) = (I • v, 2 * I * (ν z v * w + μ z v * conj w)))
    (hL₂ : ∀ w n, L (z, w) (0, n) = (0, I * n)) {B : ℝ}
    (hB : ∫ w, |cutoffCurrent χ b α (z, w) ![(0, 1), (0, I)]| ≤ B) (j : ℕ) :
    ‖∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) *
            newtonCoeff (fun k ↦ sliceMoment (cutoffCurrent χ b α) (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment (cutoffCurrent χ b α) (· ^ k)) z +
            (k * sliceMoment (cutoffCurrent χ b α) (· ^ k) z) • ν z +
            (k * sliceMoment (cutoffCurrent χ b α) (fun w ↦ w ^ (k - 1) * conj w) z) • μ z)‖ ≤
      j * ((B + 1) * R) ^ (j - 1) *
        ∫ w in K, (|1 - χ (normSq (α (z, w)))| *
            ‖extDeriv b (z, w) - (extDeriv b (z, w)).compContinuousLinearMap (L (z, w))‖ +
          2 * |deriv χ (normSq (α (z, w)))| *
            (‖(covariantDeriv b α (z, w)).comp (L (z, w)) - I • covariantDeriv b α (z, w)‖ *
              (2 * ‖covariantDeriv b α (z, w)‖ +
                ‖(covariantDeriv b α (z, w)).comp (L (z, w)) -
                  I • covariantDeriv b α (z, w)‖))) := by
  have hTc : ContDiff ℝ 1 (cutoffCurrent χ b α) :=
    contDiff_cutoffCurrent (n := 2) hα hb hχ hχ₀ (by norm_num)
  have hdT : ∀ w, extDeriv (cutoffCurrent χ b α) (z, w) = 0 := fun w ↦ by
    rw [extDeriv_cutoffCurrent hα hb hχ hχ₀, Pi.zero_apply]
  refine (norm_sum_newtonCoeff_sliceMoment_smul_le hK hKR hR hTc hT hdT hL₁ hL₂ hB j).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ?_
  swap
  · -- The coefficient is nonnegative, since the total variation `B` is.
    have hB0 : 0 ≤ B := (integral_nonneg fun _ ↦ abs_nonneg _).trans hB
    positivity
  have hLc : Continuous fun w ↦ L (z, w) :=
    (lipschitzWith_of_apply_inl_eq_of_apply_inr_eq (L := fun w ↦ L (z, w)) hL₁ hL₂).continuous
  have hg := continuous_defectBound (hα.of_le (by norm_num)) (hb.of_le (by norm_num))
    (hχ.of_le (by norm_num)) (z := z) hLc
  -- The integrand vanishes off `K`, where it is bounded by the pointwise bound.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    simp [hT z w hw, ContinuousAlternatingMap.ext_iff]]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (hg.continuousOn.integrableOn_compact hK) (.of_forall fun w ↦ ?_)
  exact norm_cutoffCurrent_sub_compContinuousLinearMap_le (hα.contDiffAt.of_le (by norm_num))
    ((hb.differentiable (by norm_num)) _) ((hχ.differentiable (by norm_num)) _) hχ₀ _

/-- *The $`L^p` bound of the Newton defects of the slices of the cutoff current.* Under the
hypotheses of {name}`TauCeti.SeibergWitten.norm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le`
at every point of a measurable set {lean}`S` of the base, the $`L^p(S)` norm of the Newton
combination $`A_j` of the moment defects of the slices of the cutoff current is at most
$`j ((B + 1) R)^{j-1}` times the $`L^p(S)` norm of the fibre integral over {lean}`K` of

$`|1 - \chi(s)| \|F_a - L^* F_a\| + 2 |\chi'(s)| \|G\| (2 \|\nabla_a \alpha\| + \|G\|)`,

where $`G = \nabla_a \alpha \circ L - i \nabla_a \alpha`. -/
theorem eLpNorm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le [MeasurableSpace V]
    (hα : ContDiff ℝ 3 α) (hb : ContDiff ℝ 2 b) (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hK : IsCompact K) (hKR : K ⊆ closedBall 0 R) (hR : 0 ≤ R)
    (hT : ∀ z, ∀ w ∉ K, cutoffCurrent χ b α (z, w) = 0) {S : Set V} (hS : MeasurableSet S)
    {L : V × ℂ → V × ℂ →L[ℝ] V × ℂ} {ν μ : V → V →L⋆[ℂ] ℂ}
    (hL₁ : ∀ z w v, L (z, w) (v, 0) = (I • v, 2 * I * (ν z v * w + μ z v * conj w)))
    (hL₂ : ∀ z w n, L (z, w) (0, n) = (0, I * n)) {B : ℝ}
    (hB : ∀ z ∈ S, ∫ w, |cutoffCurrent χ b α (z, w) ![(0, 1), (0, I)]| ≤ B) (j : ℕ)
    (p : ℝ≥0∞) (ρ : Measure V)
    (hA : AEStronglyMeasurable (fun z ↦ ∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) *
            newtonCoeff (fun k ↦ sliceMoment (cutoffCurrent χ b α) (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment (cutoffCurrent χ b α) (· ^ k)) z +
            (k * sliceMoment (cutoffCurrent χ b α) (· ^ k) z) • ν z +
            (k * sliceMoment (cutoffCurrent χ b α) (fun w ↦ w ^ (k - 1) * conj w) z) • μ z))
        (ρ.restrict S)) :
    eLpNorm (fun z ↦ ∑ k ∈ Icc 1 j,
        ((-1) ^ (k - 1) *
            newtonCoeff (fun k ↦ sliceMoment (cutoffCurrent χ b α) (· ^ k) z) (j - k) / k) •
          (conjWirtingerDeriv (sliceMoment (cutoffCurrent χ b α) (· ^ k)) z +
            (k * sliceMoment (cutoffCurrent χ b α) (· ^ k) z) • ν z +
            (k * sliceMoment (cutoffCurrent χ b α) (fun w ↦ w ^ (k - 1) * conj w) z) • μ z))
        p (ρ.restrict S) ≤
      ENNReal.ofReal (j * ((B + 1) * R) ^ (j - 1)) *
        eLpNorm (fun z ↦ ∫ w in K, (|1 - χ (normSq (α (z, w)))| *
            ‖extDeriv b (z, w) - (extDeriv b (z, w)).compContinuousLinearMap (L (z, w))‖ +
          2 * |deriv χ (normSq (α (z, w)))| *
            (‖(covariantDeriv b α (z, w)).comp (L (z, w)) - I • covariantDeriv b α (z, w)‖ *
              (2 * ‖covariantDeriv b α (z, w)‖ +
                ‖(covariantDeriv b α (z, w)).comp (L (z, w)) -
                  I • covariantDeriv b α (z, w)‖)))) p (ρ.restrict S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  set c : ℝ := j * ((B + 1) * R) ^ (j - 1)
  have hc : 0 ≤ c := by
    have hB0 : 0 ≤ B := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hB z₀ hz₀)
    positivity
  refine (eLpNorm_mono_ae_real hA ((ae_restrict_iff' hS).2 (.of_forall fun z hz ↦
    norm_sum_newtonCoeff_sliceMoment_cutoffCurrent_smul_le hα hb hχ hχ₀ hK hKR hR hT
      (hL₁ z) (hL₂ z) (hB z hz) j))).trans_eq ?_
  -- The constant factor comes out of the `Lᵖ` norm as `‖c‖ₑ = c`.
  rw [← Real.eNorm_of_nonneg hc, ← eLpNorm_const_smul]
  simp only [Pi.smul_def, smul_eq_mul, c]

end Newton

end TauCeti.SeibergWitten
