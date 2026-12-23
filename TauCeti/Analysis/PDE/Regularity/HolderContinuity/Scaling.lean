/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The scaling of De Giorgi's Hölder estimate is forced

De Giorgi's theorem ({name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative`) bounds the
Hölder constant of a weak solution $`u \in H^1(\Omega)` of $`-\partial_i(a^{ij} \partial_j u) = 0`
on a set $`K` whose closed $`R`-thickening lies in $`\Omega` by

$`C R^{-\alpha - n/2} \|u\|_{L^2(\Omega)}`,

with $`\alpha` and $`C` depending only on $`\lambda`, $`\Lambda`, the dimension $`n` and the
normalization of the additive Haar measure $`\mu`. This file shows that the power
$`R^{-\alpha - n/2}` of the distance to the boundary cannot be changed, and in particular cannot be
dropped.

* On the balls $`B(0, r)` with $`K` the closed ball of radius $`r/2` about $`0`, for every exponent
  $`\alpha \ge 0` and every power $`\beta \ne \alpha + n/2` there is no constant $`C` such that
  every weak solution on $`B(0, r)` is $`\alpha`-Hölder on that closed ball with constant
  $`C r^{-\beta} \|u\|_{L^2(B(0, r))}`
  ({forward}`TauCeti.PDE.not_exists_forall_holderOnWith_preciseRepresentative_closedBall`). This
  holds for every pair of ellipticity constants $`0 < \lambda \le \Lambda`, in every dimension
  $`n \ge 1`.
* Consequently De Giorgi's theorem on compact sets
  ({name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isCompact`) cannot carry a
  constant of the form $`C \|u\|_{L^2(\Omega)}` with $`C` independent of $`\Omega` and $`K`
  ({forward}`TauCeti.PDE.not_exists_forall_holderOnWith_preciseRepresentative_of_isCompact`): its
  constant must depend on the distance from $`K` to $`\partial\Omega`.

The witness is the coordinate function $`u(x) = x_i`, a weak solution of $`-\lambda \Delta u = 0`.
On $`B(0, r)` its $`L^2` norm is at most $`r^{1 + n/2} |B(0, 1)|^{1/2}`, while its values at
$`\pm (r/2) e_i`, at distance $`r`, differ by $`r`. A Hölder bound with constant
$`C r^{-\beta} \|u\|_{L^2}` would therefore force
$`1 \le C |B(0, 1)|^{1/2} r^{\alpha + n/2 - \beta}`, which fails as $`r \to 0` when
$`\beta < \alpha + n/2` and as $`r \to \infty` when $`\beta > \alpha + n/2`. With
$`\beta = \alpha + n/2` the two sides scale alike, as in De Giorgi's theorem.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.22.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {lam Lam : ℝ}

omit [DecidableEq ι] in
/-- The $`L^2` norm of the coordinate function $`x \mapsto x_i` on the ball $`B(0, r)` is at most
$`r^{1 + n/2} |B(0, 1)|^{1/2}`, since $`|x_i| \le r` there and $`|B(0, r)| = r^n |B(0, 1)|`. -/
private theorem sqrt_setIntegral_ball_apply_sq_le {r : ℝ} (hr : 0 < r) (i : ι) :
    √(∫ x in ball (0 : EuclideanSpace ℝ ι) r, x i ^ 2 ∂mu) ≤
      r ^ (1 + (Fintype.card ι : ℝ) / 2) * √(mu.real (ball 0 1)) := by
  have hint : ∫ x in ball (0 : EuclideanSpace ℝ ι) r, x i ^ 2 ∂mu ≤
      r ^ 2 * mu.real (ball 0 r) := by
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
      measure_ball_lt_top fun x hx ↦ ?_))
    rw [Real.norm_eq_abs, abs_pow]
    have hxi : |x i| ≤ r := (PiLp.norm_apply_le x i).trans (mem_ball_zero_iff.1 hx).le
    exact pow_le_pow_left₀ (abs_nonneg _) hxi 2
  -- `|B(0, r)|^(1/2) = r ^ (n/2) |B(0, 1)|^(1/2)`.
  calc √(∫ x in ball (0 : EuclideanSpace ℝ ι) r, x i ^ 2 ∂mu)
      ≤ √(r ^ 2 * mu.real (ball 0 r)) := Real.sqrt_le_sqrt hint
    _ = r * (r ^ ((Fintype.card ι : ℝ) / 2) * √(mu.real (ball 0 1))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le, mu.sqrt_addHaar_real_ball 0 hr,
        finrank_euclideanSpace]
    _ = r ^ (1 + (Fintype.card ι : ℝ) / 2) * √(mu.real (ball 0 1)) := by
      rw [Real.rpow_one_add' hr.le (by positivity), mul_assoc]

/-- *The coordinate function as a weak solution.* On the ball $`B(0, r)`, $`r > 0`, the coordinate
function $`x \mapsto x_i` is a weak solution $`u \in H^1(B(0, r))` of
$`-\partial_j(c \partial_j u) = 0` for the constant coefficient field $`c I`. Its precise
representative is $`x_i` on $`B(0, r)`, and its $`L^2` norm is at most
$`r^{1 + n/2} |B(0, 1)|^{1/2}`. -/
private theorem exists_w1p_eqOn_preciseRepresentative_apply {r : ℝ} (hr : 0 < r) (c : ℝ)
    (i : ι) :
    ∃ u : W1p mu ⟨ball 0 r, isOpen_ball⟩ 2,
      (∀ v : W1p0 mu ⟨ball 0 r, isOpen_ball⟩ 2,
        energyFormH1 (fun _ ↦ c • (1 : Matrix ι ι ℝ)) 0 0 u
          (v : W1p mu ⟨ball 0 r, isOpen_ball⟩ 2) = 0) ∧
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ ι ↦ c • (1 : Matrix ι ι ℝ))
        (mu.restrict (ball 0 r)) ∧
      EqOn (preciseRepresentative mu (W1p.value u)) (fun x ↦ x i) (ball 0 r) ∧
      √(∫ y in ball 0 r, W1p.value u y ^ 2 ∂mu) ≤
        r ^ (1 + (Fintype.card ι : ℝ) / 2) * √(mu.real (ball 0 1)) := by
  let ℓ : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hℓ : (fun x : EuclideanSpace ℝ ι ↦ x i) = ℓ := (EuclideanSpace.coe_proj ℝ).symm
  have hDℓ : fderiv ℝ ℓ = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
  -- The coefficients are constant and the second derivative of a linear function vanishes.
  have heq (x : EuclideanSpace ℝ ι) :
      divMatrixGradient (fun _ ↦ c • (1 : Matrix ι ι ℝ)) (fun x ↦ x i) x = 0 := by
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul
      (a := fun _ ↦ c • (1 : Matrix ι ι ℝ)) (g := fun x ↦ x i)
      (fun _ _ ↦ differentiableAt_const _) (by rw [hℓ, hDℓ]; exact differentiableAt_const _)]
    simp [hℓ, hDℓ]
  have hw : ∃ u : W1p mu ⟨ball 0 r, isOpen_ball⟩ 2,
      W1p.value u =ᵐ[mu.restrict (ball 0 r)] (fun x : EuclideanSpace ℝ ι ↦ x i) ∧
      (∀ v : W1p0 mu ⟨ball 0 r, isOpen_ball⟩ 2,
        energyFormH1 (fun _ ↦ c • (1 : Matrix ι ι ℝ)) 0 0 u
          (v : W1p mu ⟨ball 0 r, isOpen_ball⟩ 2) = 0) ∧
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ ι ↦ c • (1 : Matrix ι ι ℝ))
        (mu.restrict (ball 0 r)) :=
    exists_w1p_weak_ball (mu := mu) (U := ⊤) (b := 0) (c := 0) (x₀ := 0) (R := r)
      (subset_univ _) (fun _ _ ↦ contDiffOn_const) (by rw [hℓ]; exact ℓ.contDiff.contDiffOn)
      (abs_nonneg c) (fun _ _ ↦ abs_dotProduct_smul_one_mulVec_le_of_abs_le le_rfl)
      (memLp_top_const 0) (memLp_top_const 0) (ae_of_all _ fun x ↦ by simp [heq x])
  obtain ⟨u, hu, hweak, ha⟩ := hw
  have hsq : (fun y ↦ W1p.value u y ^ 2) =ᵐ[mu.restrict (ball 0 r)]
      fun y : EuclideanSpace ℝ ι ↦ y i ^ 2 := hu.mono fun x hx ↦ by simp only [hx]
  refine ⟨u, hweak, ha, eqOn_preciseRepresentative_of_continuousOn isOpen_ball
    (W1p.hasWeakFDerivOn u).locallyIntegrableOn hu (PiLp.continuous_apply 2 _ i).continuousOn, ?_⟩
  rw [integral_congr_ae hsq]
  exact sqrt_setIntegral_ball_apply_sq_le hr i

/-- *The scaling of De Giorgi's estimate on balls is forced.* Let $`n \ge 1` be the dimension, let
$`0 < \lambda \le \Lambda`, let $`\alpha \ge 0` and let $`\beta \ne \alpha + n/2`. There is no
constant $`C` such that for every $`r > 0`, every measurable coefficient field $`a` uniformly
elliptic on $`B(0, r)` with constants $`\lambda, \Lambda` and every weak solution
$`u \in H^1(B(0, r))` of $`-\partial_i(a^{ij} \partial_j u) = 0`, the precise representative of $`u`
is {lean}`α`-Hölder on the closed ball of radius $`r/2` about $`0` with constant
$`C r^{-\beta} \|u\|_{L^2(B(0, r))}`.

The coordinate function $`x_i`, a weak solution for $`a = \lambda I`, violates every such bound for
a suitable radius. For the De Giorgi exponent {lean}`α` and $`\beta = \alpha + n/2` such a bound
holds, by {name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative` with $`R = r/4`. -/
theorem not_exists_forall_holderOnWith_preciseRepresentative_closedBall [Nonempty ι]
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {α : ℝ≥0} {β : ℝ}
    (hβ : β ≠ α + (Fintype.card ι : ℝ) / 2) :
    ¬ ∃ C : ℝ, ∀ {r : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu ⟨ball 0 r, isOpen_ball⟩ 2}, 0 < r →
      UniformlyEllipticOn (ball 0 r) a lam Lam →
      AEStronglyMeasurable a (mu.restrict (ball 0 r)) →
      (∀ v : W1p0 mu ⟨ball 0 r, isOpen_ball⟩ 2,
        energyFormH1 a 0 0 u (v : W1p mu ⟨ball 0 r, isOpen_ball⟩ 2) = 0) →
        HolderOnWith (C * r ^ (-β) * √(∫ y in ball 0 r, W1p.value u y ^ 2 ∂mu)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) (closedBall 0 (r / 2)) := by
  rintro ⟨C, hC⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  set K := max C 0 * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) with hK
  set γ : ℝ := α + (Fintype.card ι : ℝ) / 2 - β with hγ
  -- The radius `r = (K + 1) ^ (-γ⁻¹)` has `K r ^ γ = K / (K + 1) < 1`.
  have hK1 : 0 < K + 1 := by positivity
  set r := (K + 1) ^ (-γ⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hK1 _
  have hlt : K * r ^ γ < 1 := by
    rw [← Real.rpow_mul hK1.le, neg_mul, inv_mul_cancel₀ (sub_ne_zero.2 hβ.symm),
      Real.rpow_neg_one]
    field_simp
    linarith
  obtain ⟨u, hweak, ha, hrep, hI⟩ := exists_w1p_eqOn_preciseRepresentative_apply (mu := mu) hr lam i
  have hhol := hC hr (uniformlyEllipticOn_const_smul_one _ hlam le_rfl hlamLam) ha hweak
  -- The values at `± (r/2) eᵢ` differ by `r`, at distance `r`.
  set x₀ : EuclideanSpace ℝ ι := (r / 2) • EuclideanSpace.single i (1 : ℝ)
  have hnorm : ‖x₀‖ = r / 2 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  have hmem : x₀ ∈ closedBall (0 : EuclideanSpace ℝ ι) (r / 2) :=
    mem_closedBall_zero_iff.2 hnorm.le
  have hmem' : -x₀ ∈ closedBall (0 : EuclideanSpace ℝ ι) (r / 2) :=
    mem_closedBall_zero_iff.2 (by rw [norm_neg, hnorm])
  have hball : closedBall (0 : EuclideanSpace ℝ ι) (r / 2) ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith)
  have hval : dist (x₀ i) ((-x₀) i) = r := by
    simp [x₀, Real.dist_eq, abs_of_pos hr]
  have hdx : dist x₀ (-x₀) = r := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hnorm]
    norm_num
    ring
  have hdist := hhol.dist_le hmem hmem'
  rw [hrep (hball hmem), hrep (hball hmem'), hdx, hval, Real.coe_toNNReal'] at hdist
  -- With `‖u‖_{L²} ≤ r ^ (1 + n/2) |B(0, 1)|^(1/2)` this gives `r ≤ K r ^ γ r < r`.
  have hpow : r ^ (-β) * r ^ (1 + (Fintype.card ι : ℝ) / 2) * r ^ (α : ℝ) = r ^ γ * r := by
    rw [← Real.rpow_add_one hr.ne', ← Real.rpow_add hr, ← Real.rpow_add hr, hγ]
    ring_nf
  have hbound : max (C * r ^ (-β) * √(∫ y in ball 0 r, W1p.value u y ^ 2 ∂mu)) 0 ≤
      max C 0 * r ^ (-β) * (r ^ (1 + (Fintype.card ι : ℝ) / 2) * √(mu.real (ball 0 1))) := by
    refine max_le (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) hI
      (Real.sqrt_nonneg _) (by positivity)) ?_
    have := le_max_right C 0
    positivity
  have hle : r ≤ K * r ^ γ * r :=
    hdist.trans ((mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq
      (by rw [hK, mul_assoc _ (r ^ γ), ← hpow]; ring))
  nlinarith

/-- *De Giorgi's estimate on compact sets needs the distance to the boundary.* Let $`n \ge 1` be the
dimension, let $`0 < \lambda \le \Lambda` and let $`\alpha \ge 0`. There is no constant $`C` such
that for every open $`\Omega`, every measurable coefficient field $`a` uniformly elliptic on
$`\Omega` with constants $`\lambda, \Lambda`, every weak solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) = 0` and every compact $`K \subseteq \Omega`, the precise
representative of $`u` is {lean}`α`-Hölder on $`K` with constant $`C \|u\|_{L^2(\Omega)}`.

So the Hölder constant on compact sets in
{name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isCompact` necessarily depends on
$`K` and $`\Omega`; through {name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative` it is
$`C R^{-\alpha - n/2} \|u\|_{L^2(\Omega)}` when the closed $`R`-thickening of $`K` lies in
$`\Omega`. This is the case $`\beta = 0` of
{name}`TauCeti.PDE.not_exists_forall_holderOnWith_preciseRepresentative_closedBall`. -/
theorem not_exists_forall_holderOnWith_preciseRepresentative_of_isCompact [Nonempty ι]
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (α : ℝ≥0) :
    ¬ ∃ C : ℝ, ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      IsCompact K → K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  rintro ⟨C, hC⟩
  have hβ : (0 : ℝ) ≠ α + (Fintype.card ι : ℝ) / 2 :=
    (add_pos_of_nonneg_of_pos α.coe_nonneg (by positivity)).ne
  refine not_exists_forall_holderOnWith_preciseRepresentative_closedBall (mu := mu) hlam hlamLam
    hβ ⟨C, fun {r a u} hr h ha hu ↦ ?_⟩
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact hC h ha hu (isCompact_closedBall 0 (r / 2)) (closedBall_subset_ball (by linarith))

end PDE

end TauCeti
