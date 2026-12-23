/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Schauder
public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Backward
import scripts.DocRoles

set_option doc.verso true

/-!
# A priori estimates in spatially weighted parabolic Hölder classes

On $`\mathbb{R}^n` ({name}`EuclideanSpace` over $`\mathbb{R}` indexed by $`\iota`) let
$`w = \exp \circ \mathcal{l}` be a positive time-independent weight whose logarithm $`\mathcal{l}`
is $`C^2` with bounded $`\alpha`-Hölder first and second partial derivatives $`\partial_i \ell`,
$`\partial_i \partial_j \ell`; $`\mathcal{l}` itself may be unbounded, so $`w` may grow or decay
exponentially at infinity. The *weighted class* consists of the functions $`u = w v` with $`v` in
the bounded order-two parabolic Hölder space $`C_b^{2+\alpha,1+\alpha/2}` on a slab. Such $`u` are
in general unbounded, so the theory of
$`P(u) = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u` in bounded spaces
does not apply to them directly. By the conjugation identity $`P(w v) = w P_w(v)`
({name}`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq`), where $`P_w` has
the same principal coefficients and the bounded Hölder lower-order coefficients $`b_w`, $`c_w`, it
does apply to $`v`. This file transports the a priori theory along this conjugation.

* *The Schauder estimate.* If $`P(u) = w g` and $`u = w v`, then
  $`\|v\|_{2+\alpha,\mathrm{par}} \le C (\|g\|_{\alpha,\mathrm{par}} + \|v(\cdot, 0)\|_{2,\alpha})`,
  that is
  $`\|u / w\|_{2+\alpha,\mathrm{par}} \le C (\|P(u) / w\|_{\alpha,\mathrm{par}} + \|u(\cdot, 0) / w\|_{2,\alpha})`.
  The constant depends only on the dimension, $`\alpha`, the ellipticity constants, a bound on the
  coefficient norms, a bound on the norms of $`\partial_i \ell` and $`\partial_i \partial_j \ell`,
  and a bound on the horizon.
* *The comparison bound in the weighted uniform norm.* For degenerate elliptic $`a`,
  $`c_w \le \gamma` and $`0 \le \gamma`, $`|P u| \le K w` and $`|u(\cdot, t_0)| \le M w` give
  $`|u(x, t)| \le w(x) \exp (\gamma (t - t_0)) (M + (t - t_0) K)`. The sign condition is on $`c_w`,
  not on $`c`: for $`w = \exp x` on the line and constant coefficients, $`c_w = c + a + b`.
* *Uniqueness.* For degenerate elliptic $`a`, with no sign condition on $`c`, an element of the
  weighted class is determined by $`P(u)` and $`u(\cdot, t_0)`. This is uniqueness for the Cauchy
  problem in the weighted class $`w C_b^{2+\alpha,1+\alpha/2}`, whose elements grow at most like
  $`w`, for weights such as $`w = \exp \langle x\rangle` with
  $`\langle x\rangle = \sqrt{1 + \|x\|^2}`. Some growth restriction is necessary: Tychonoff
  constructed a nonzero solution of the heat equation with zero initial data. The weight
  $`\exp \|x\|^2` is not admissible here, since its logarithm has unbounded gradient and the
  conjugated coefficient $`c_w` is then unbounded.
* *Time reversal.* The backward operator
  $`P_{\mathrm{back}}(u) = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u`
  conjugates in the same way, $`P_{\mathrm{back}}(w v) = w P_{\mathrm{back},w}(v)`, with the same
  coefficients $`b_w`, $`c_w`, because $`w` does not depend on time
  ({name}`TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanBackwardParabolicOperatorL_eq`). The
  terminal-value problem therefore has the same comparison bound, again under $`c_w \le \gamma` and
  $`0 \le \gamma` with $`|P_{\mathrm{back}}(u)| \le K w` and $`|u(\cdot, t_1)| \le M w`, and the
  same uniqueness in the weighted class.

## Main declarations

* {forward}`TauCeti.ParabolicC2HolderSpace.exists_norm_le_of_eq_exp_mul`: the weighted Schauder
  estimate.
* {forward}`TauCeti.ParabolicC2HolderSpace.abs_le_exp_mul_exp_mul_mul_add_mul_of_eq_exp_mul`: the
  weighted comparison bound.
* {forward}`TauCeti.ParabolicC2HolderSpace.eq_of_eq_exp_mul`: uniqueness in the weighted class.
* {forward}`TauCeti.ParabolicC2HolderSpace.abs_le_exp_mul_exp_mul_mul_add_mul_of_eq_exp_mul_backward`
  and {forward}`TauCeti.ParabolicC2HolderSpace.eq_of_eq_exp_mul_backward`: the comparison bound and
  uniqueness for the terminal-value problem.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2 (the substitution
  $`u = w v` by a positive weight).
* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4.
* A. N. Tychonoff, _Théorèmes d'unicité pour l'équation de la chaleur_, Mat. Sb. 42 (1935),
  199–216.
-/

public section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime Real
open scoped NNReal

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The forward problem -/

section Forward

/-- *The Schauder estimate in a weighted class.* For $`0 < \alpha < 1`, ellipticity constants
$`\lambda > 0` and $`\Lambda`, a bound {lean}`K` on the Hölder norms of the coefficients, a bound
{lean}`L` on the Hölder norms of the partial derivatives $`\partial_i \ell` and
$`\partial_i \partial_j \ell` of the logarithm of the weight, and a bound {lean}`T₀` on the horizon,
there is a constant $`C` with the following property. On $`\mathbb{R}^n \times [0, T]`,
$`T \le T_0`, let $`u = \exp \mathcal{l} \cdot v` with $`v \in C_b^{2+\alpha,1+\alpha/2}`, and let
$`u` be a classical solution of $`P(u) = \exp \mathcal{l} \cdot g` with
$`g \in C_b^{\alpha,\alpha/2}`, where
$`P(u) = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`. Then
$`\|v\|_{2+\alpha,\mathrm{par}} \le C (\|g\|_{\alpha,\mathrm{par}} + \|v(\cdot, 0)\|_{2,\alpha})`.
-/
theorem exists_norm_le_of_eq_exp_mul (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam : ℝ} (hlam : 0 < lam)
    (K L T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
      ∀ (dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
        (d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ),
        (∀ i, ‖dℓ i‖ ≤ L) → (∀ i j, ‖d2ℓ i j‖ ≤ L) →
      ∀ ℓ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 ℓ →
        (∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x) →
        (∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) = d2ℓ i j x) →
      ∀ (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT)
        (u : EuclideanSpace ℝ ι → ℝ → ℝ)
        (g : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ),
        (∀ y (s : Icc (0 : ℝ) T), u y s = exp (ℓ y) * v (slabMk y s)) →
        (∀ x (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
          (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
            c (slabMk x t) * u x t) = exp (ℓ x) * g (slabMk x t)) →
        ‖v‖ ≤ C * (‖g‖ + ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ v‖) := by
  -- A bound `K'` on the norms of the conjugated coefficients `a`, `b_w` and `c_w`.
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  set K' : ℝ := K + n * (2 * K * L) + n * (n * (K * (L + L * L))) + n * (K * L)
  have hb₀ : 0 ≤ n * (2 * K * L) := by positivity
  have hc₀ : 0 ≤ n * (n * (K * (L + L * L))) := by positivity
  have hd₀ : 0 ≤ n * (K * L) := by positivity
  obtain ⟨C, hC, hest⟩ := exists_norm_le_euclideanParabolicOperatorL (ι := ι) hα₀ hα₁
    (Lam := Lam) hlam K'.toNNReal T₀
  refine ⟨C, hC, fun T hT hTT₀ a b c ha ha' hak hbk hck dℓ d2ℓ hdk hd2k ℓ hℓ hdℓ hd2ℓ v u g hu
    hP ↦ ?_⟩
  have hK' : (K'.toNNReal : ℝ) = K' := Real.coe_toNNReal _ (by positivity)
  have ha'' : ∀ i j, ‖a i j‖ ≤ K'.toNNReal := fun i j ↦ by
    rw [hK']
    linarith [hak i j, hb₀, hc₀, hd₀]
  have hb' : ∀ i, ‖euclideanWeightedFirstOrderCoeff a b dℓ i‖ ≤ K'.toNNReal := fun i ↦ by
    rw [hK']
    linarith [norm_euclideanWeightedFirstOrderCoeff_le_of_le hak hbk hdk i, hc₀, hd₀]
  have hc' : ‖euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ‖ ≤ K'.toNNReal := by
    rw [hK']
    linarith [norm_euclideanWeightedZerothOrderCoeff_le_of_le hak hbk hck hdk hd2k, hb₀]
  -- The classical equation for `u` is the conjugated equation `P_w v = g` for `v`.
  have hPv := (euclideanParabolicOperatorL_weightedCoeff_eq_iff hα₁.le hℓ hdℓ hd2ℓ v hu g).2 hP
  have h := hest T hT hTT₀ a (euclideanWeightedFirstOrderCoeff a b dℓ)
    (euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ) ha ha' ha'' hb' hc' v
  rwa [hPv] at h

variable {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
  {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ}
  {d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ} {ℓ : EuclideanSpace ℝ ι → ℝ}

include hα

/-- *The comparison bound in the weighted uniform norm.* Let {lean}`a` be degenerate elliptic and
let the conjugated zeroth-order coefficient satisfy $`c_w \le \gamma` with $`0 \le \gamma`. If
$`u = \exp \mathcal{l} \cdot v` with $`v \in C_b^{2+\alpha,1+\alpha/2}` on
$`\mathbb{R}^n \times [t_0, t_1]` satisfies $`|P u| \le K \exp \mathcal{l}` and
$`|u(\cdot, t_0)| \le M \exp \mathcal{l}`, then
$`|u(x, t)| \le \exp (\mathcal{l} x) \exp (\gamma (t - t_0)) (M + (t - t_0) K)`. -/
theorem abs_le_exp_mul_exp_mul_mul_add_mul_of_eq_exp_mul
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {γ : ℝ} (hc : ∀ p, euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ p ≤ γ) (hγ : 0 ≤ γ)
    {M K : ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc t₀ t₁), u y s = exp (ℓ y) * v (slabMk y s))
    (hP : ∀ x (t : Icc t₀ t₁), |derivWithin (u x) (Icc t₀ t₁) t -
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u x t)| ≤ K * exp (ℓ x))
    (hinit : ∀ x, |u x t₀| ≤ M * exp (ℓ x)) (x : EuclideanSpace ℝ ι) (t : Icc t₀ t₁) :
    |u x t| ≤ exp (ℓ x) * (exp (γ * (t - t₀)) * (M + (t - t₀) * K)) := by
  have h := abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le hα ha hc hγ v
    (fun p ↦ by
      rw [← slabMk_space_slabTime p]
      have hp := hP (p : ParabolicSpaceTime _).space (slabTime p)
      rwa [← exp_mul_euclideanParabolicOperatorL_eq hα hℓ hdℓ hd2ℓ v hu, abs_mul,
        abs_of_pos (exp_pos _), mul_comm, mul_le_mul_iff_left₀ (exp_pos _)] at hp)
    (fun y ↦ by
      have hy := hinit y
      rwa [hu y ⟨t₀, left_mem_Icc.2 ht.le⟩, abs_mul, abs_of_pos (exp_pos _), mul_comm,
        mul_le_mul_iff_left₀ (exp_pos _)] at hy)
    (slabMk x t)
  rw [slabTime_slabMk] at h
  rw [hu x t, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

/-- *Uniqueness in the weighted class.* Let {lean}`a` be degenerate elliptic. If
$`u_1 = \exp \mathcal{l} \cdot v_1` and $`u_2 = \exp \mathcal{l} \cdot v_2` with
$`v_1, v_2 \in C_b^{2+\alpha,1+\alpha/2}` on $`\mathbb{R}^n \times [t_0, t_1]` have the same
$`P(u) = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u` and the same
initial values, then $`v_1 = v_2`, so {lean}`u₁` and {lean}`u₂` agree on
$`\mathbb{R}^n \times [t_0, t_1]`. No sign condition on {lean}`c` is needed.
-/
theorem eq_of_eq_exp_mul
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hℓ : ContDiff ℝ 2 ℓ) (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    {v₁ v₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
    {u₁ u₂ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu₁ : ∀ y (s : Icc t₀ t₁), u₁ y s = exp (ℓ y) * v₁ (slabMk y s))
    (hu₂ : ∀ y (s : Icc t₀ t₁), u₂ y s = exp (ℓ y) * v₂ (slabMk y s))
    (hP : ∀ x (t : Icc t₀ t₁), derivWithin (u₁ x) (Icc t₀ t₁) t -
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u₁ y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u₁ y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u₁ x t) = derivWithin (u₂ x) (Icc t₀ t₁) t -
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u₂ y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u₂ y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u₂ x t))
    (hinit : ∀ x, u₁ x t₀ = u₂ x t₀) : v₁ = v₂ := by
  -- Both `v₁` and `v₂` solve the conjugated equation with the forcing `P_w v₁`.
  have h₁ := (euclideanParabolicOperatorL_weightedCoeff_eq_iff (a := a) (b := b) (c := c) hα hℓ
    hdℓ hd2ℓ v₁ hu₁ _).1 rfl
  have h₂ := (euclideanParabolicOperatorL_weightedCoeff_eq_iff hα hℓ hdℓ hd2ℓ v₂ hu₂ _).2
    fun x t ↦ (hP x t).symm.trans (h₁ x t)
  refine eq_of_euclideanParabolicOperatorL_eq hα ha h₂.symm fun y ↦ ?_
  have hy := hinit y
  rw [hu₁ y ⟨t₀, left_mem_Icc.2 ht.le⟩, hu₂ y ⟨t₀, left_mem_Icc.2 ht.le⟩] at hy
  exact mul_left_cancel₀ (exp_pos _).ne' hy

end Forward

/-! ### The terminal-value problem -/

section Backward

variable {t₀ t₁ : ℝ} {ht : t₀ < t₁} (hα : α ≤ 1)
  {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ}
  {d2ℓ : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ} {ℓ : EuclideanSpace ℝ ι → ℝ}

include hα

/-- *The terminal-value comparison bound in the weighted uniform norm.* Let {lean}`a` be degenerate
elliptic and $`c_w \le \gamma` with $`0 \le \gamma`. If $`u = \exp \mathcal{l} \cdot v` with
$`v \in C_b^{2+\alpha,1+\alpha/2}` on $`\mathbb{R}^n \times [t_0, t_1]` satisfies
$`|P_{\mathrm{back}}(u)| \le K \exp \ell` and $`|u(\cdot, t_1)| \le M \exp \mathcal{l}`, then
$`|u(x, t)| \le \exp (\mathcal{l} x) \exp (\gamma (t_1 - t)) (M + (t_1 - t) K)`. -/
theorem abs_le_exp_mul_exp_mul_mul_add_mul_of_eq_exp_mul_backward
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {γ : ℝ} (hc : ∀ p, euclideanWeightedZerothOrderCoeff a b c dℓ d2ℓ p ≤ γ) (hγ : 0 ≤ γ)
    {M K : ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc t₀ t₁), u y s = exp (ℓ y) * v (slabMk y s))
    (hP : ∀ x (t : Icc t₀ t₁), |derivWithin (u x) (Icc t₀ t₁) t +
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u x t)| ≤ K * exp (ℓ x))
    (hterm : ∀ x, |u x t₁| ≤ M * exp (ℓ x)) (x : EuclideanSpace ℝ ι) (t : Icc t₀ t₁) :
    |u x t| ≤ exp (ℓ x) * (exp (γ * (t₁ - t)) * (M + (t₁ - t) * K)) := by
  have h :=
    abs_le_exp_mul_mul_add_mul_of_abs_euclideanBackwardParabolicOperatorL_le hα ha hc hγ v
    (fun p ↦ by
      rw [← slabMk_space_slabTime p]
      have hp := hP (p : ParabolicSpaceTime _).space (slabTime p)
      rwa [← exp_mul_euclideanBackwardParabolicOperatorL_eq hα hℓ hdℓ hd2ℓ v hu, abs_mul,
        abs_of_pos (exp_pos _), mul_comm, mul_le_mul_iff_left₀ (exp_pos _)] at hp)
    (fun y ↦ by
      have hy := hterm y
      rwa [hu y ⟨t₁, right_mem_Icc.2 ht.le⟩, abs_mul, abs_of_pos (exp_pos _), mul_comm,
        mul_le_mul_iff_left₀ (exp_pos _)] at hy)
    (slabMk x t)
  rw [slabTime_slabMk] at h
  rw [hu x t, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

/-- *Uniqueness for the terminal-value problem in the weighted class.* Let {lean}`a` be degenerate
elliptic. If $`u_1 = \exp \mathcal{l} \cdot v_1` and $`u_2 = \exp \mathcal{l} \cdot v_2` with
$`v_1, v_2 \in C_b^{2+\alpha,1+\alpha/2}` on $`\mathbb{R}^n \times [t_0, t_1]` have the same
$`P_{\mathrm{back}}(u) = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u` and
the same terminal values, then $`v_1 = v_2`, so {lean}`u₁` and {lean}`u₂` agree on
$`\mathbb{R}^n \times [t_0, t_1]`. -/
theorem eq_of_eq_exp_mul_backward
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (hℓ : ContDiff ℝ 2 ℓ) (hdℓ : ∀ i x, fderiv ℝ ℓ x (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = d2ℓ i j x)
    {v₁ v₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
    {u₁ u₂ : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu₁ : ∀ y (s : Icc t₀ t₁), u₁ y s = exp (ℓ y) * v₁ (slabMk y s))
    (hu₂ : ∀ y (s : Icc t₀ t₁), u₂ y s = exp (ℓ y) * v₂ (slabMk y s))
    (hP : ∀ x (t : Icc t₀ t₁), derivWithin (u₁ x) (Icc t₀ t₁) t +
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u₁ y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u₁ y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u₁ x t) = derivWithin (u₂ x) (Icc t₀ t₁) t +
      (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u₂ y t) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u₂ y t) x (EuclideanSpace.single i 1) +
        c (slabMk x t) * u₂ x t))
    (hterm : ∀ x, u₁ x t₁ = u₂ x t₁) : v₁ = v₂ := by
  -- Both `v₁` and `v₂` solve the conjugated equation with the forcing `P_back,w v₁`.
  have h₁ := (euclideanBackwardParabolicOperatorL_weightedCoeff_eq_iff (a := a) (b := b) (c := c)
    hα hℓ hdℓ hd2ℓ v₁ hu₁ _).1 rfl
  have h₂ := (euclideanBackwardParabolicOperatorL_weightedCoeff_eq_iff hα hℓ hdℓ hd2ℓ v₂ hu₂ _).2
    fun x t ↦ (hP x t).symm.trans (h₁ x t)
  refine eq_of_euclideanBackwardParabolicOperatorL_eq hα ha h₂.symm fun y ↦ ?_
  have hy := hterm y
  rw [hu₁ y ⟨t₁, right_mem_Icc.2 ht.le⟩, hu₂ y ⟨t₁, right_mem_Icc.2 ht.le⟩] at hy
  exact mul_left_cancel₀ (exp_pos _).ne' hy

end Backward

end TauCeti.ParabolicC2HolderSpace
