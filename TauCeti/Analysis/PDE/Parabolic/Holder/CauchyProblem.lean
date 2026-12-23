/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward
public import TauCeti.Analysis.PDE.Parabolic.Holder.Schauder
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The parabolic Cauchy problem with variable coefficients

On $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` and a time slab
$`\mathbb{R}^n \times [0, T]`, $`T > 0`, let

$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`

have coefficients $`a^{ij}`, $`b^i`, $`c` in the bounded parabolic Hölder space
$`C_b^{\alpha,\alpha/2}`, with $`0 < \alpha < 1`, and let $`a` be uniformly elliptic:
$`\mathit{lam}\, \|\xi\|^2 \le \xi^T a(p) \xi` at every point $`p`, with $`0 < \mathit{lam}`. This
file proves that the Cauchy problem

$`P u = f`,  $`u(\cdot, 0) = g`

is well posed in the bounded order-two parabolic Hölder space: the initial-data map
$`u \mapsto (P u, u(\cdot, 0))` is an isomorphism of Banach spaces from $`C_b^{2+\alpha,1+\alpha/2}`
onto $`C_b^{\alpha,\alpha/2} \times C_b^{2,\alpha}`
({forward}`TauCeti.ParabolicC2HolderSpace.isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL`).
Its inverse, the solution operator $`(f, g) \mapsto u`, is bounded uniformly over coefficients with
fixed ellipticity and norm bounds and over horizons $`T \le T_0`, and it depends continuously on the
coefficients in operator norm. No symmetry of $`a` and no sign condition on $`c` is needed. By time
reversal, the terminal-value problem
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = f`, $`u(\cdot, T) = g` is
well posed as well, and its solution operator also depends continuously on the coefficients.

## The argument

This is the method of continuity ({name}`IsPreconnected.isInvertible_of_forall_norm_le`) along the
segment of initial-data maps $`L_s = (1 - s) L_{\mathrm{heat}} + s L_P`, $`s \in [0, 1]`, starting
from the heat operator. Since $`P` is affine in its coefficients
({name (full := TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_lineMap)}`euclideanParabolicOperatorL_lineMap`),
$`L_s` is the initial-data map of the operator with coefficients $`(1 - s) 1 + s a`, $`s b` and
$`s c`. These satisfy the ellipticity bounds $`\min(1, \mathit{lam})` and $`\max(1, \mathit{Lam})`
and the norm bound $`1 + K` uniformly in $`s`, so the global Schauder estimate
({name}`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`) gives the a
priori estimate $`\|u\| \le C \|L_s u\|` with $`C` independent of $`s`. The heat operator is
invertible by the constant-coefficient theory
({name}`TauCeti.ParabolicC2HolderSpace.bijective_euclideanParabolicOperatorL_const_prod_spatialTraceL`),
hence so is $`L_1`, the initial-data map of $`P`.

## Main declarations

All declarations are in the {name}`TauCeti.ParabolicC2HolderSpace` namespace.

* {forward (full := TauCeti.ParabolicC2HolderSpace.isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL)}`isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL`
  and
  {forward (full := TauCeti.ParabolicC2HolderSpace.bijective_euclideanParabolicOperatorL_prod_spatialTraceL)}`bijective_euclideanParabolicOperatorL_prod_spatialTraceL`:
  the initial-data map is an isomorphism.
* {forward (full := TauCeti.ParabolicC2HolderSpace.exists_norm_inverse_euclideanParabolicOperatorL_prod_spatialTraceL_le)}`exists_norm_inverse_euclideanParabolicOperatorL_prod_spatialTraceL_le`:
  the uniform bound on the solution operator.
* {forward (full := TauCeti.ParabolicC2HolderSpace.continuousAt_inverse_euclideanParabolicOperatorL_prod_spatialTraceL)}`continuousAt_inverse_euclideanParabolicOperatorL_prod_spatialTraceL`:
  continuity of the solution operator in the coefficients.
* {forward (full := TauCeti.ParabolicC2HolderSpace.isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL)}`isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL`
  and
  {forward (full := TauCeti.ParabolicC2HolderSpace.bijective_euclideanBackwardParabolicOperatorL_prod_spatialTraceL)}`bijective_euclideanBackwardParabolicOperatorL_prod_spatialTraceL`:
  the terminal-value problem.
* {forward (full := TauCeti.ParabolicC2HolderSpace.continuousAt_inverse_euclideanBackwardParabolicOperatorL_prod_spatialTraceL)}`continuousAt_inverse_euclideanBackwardParabolicOperatorL_prod_spatialTraceL`:
  continuity of the terminal-value solution operator in the coefficients.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4.
* N. V. Krylov, _Lectures on elliptic and parabolic equations in Hölder spaces_, AMS, 1996,
  Chapter 8 (Theorem 8.9.2).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.2 (the method of continuity) and its use in Theorem 6.8.
-/

public section
noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime
open scoped NNReal

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The path from the heat operator -/

section Path

variable {T : ℝ≥0} {hT : (0 : ℝ) < T}

/-- The segment of initial-data operators from the heat operator to $`P` is the initial-data
operator of the segment of coefficients. -/
private theorem lineMap_prod_spatialTraceL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) (s : ℝ) :
    AffineMap.lineMap
        ((euclideanParabolicOperatorL hα
            (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0).prod
          (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩))
        ((euclideanParabolicOperatorL hα a b c).prod
          (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩)) s =
      (euclideanParabolicOperatorL hα
          (AffineMap.lineMap (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) a s)
          (AffineMap.lineMap 0 b s) (AffineMap.lineMap 0 c s)).prod
        (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩) := by
  rw [euclideanParabolicOperatorL_lineMap]
  ext1 u
  simp only [AffineMap.lineMap_apply_module, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.prod_apply, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, sub_add_cancel,
    one_smul]

/-- *The a priori estimate along the method-of-continuity path.* For $`0 < \alpha < 1`,
{lean}`0 < lam` and bounds {lean}`K` and {lean}`T₀`, there is $`C` such that for every horizon
$`T \le T_0`, all coefficients with $`\mathit{lam}\, \|\xi\|^2 \le \xi^T a \xi` and Hölder norms at
most {lean}`K`, and every $`s \in [0, 1]`, the initial-data operator
$`L_s = (1 - s) L_{\mathrm{heat}} + s L_P` satisfies $`\|u\| \le C \|L_s u\|`. -/
private theorem exists_norm_le_lineMap (hα₀ : 0 < α) (hα₁ : α < 1) {lam : ℝ} (hlam : 0 < lam)
    (K T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
          ‖u‖ ≤ C * ‖AffineMap.lineMap
            ((euclideanParabolicOperatorL hα₁.le
                (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0).prod
              (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩))
            ((euclideanParabolicOperatorL hα₁.le a b c).prod
              (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩)) s u‖ := by
  -- An entry bound `K` is the upper ellipticity bound `∑ᵢⱼ K`.
  set Lam : ℝ := ∑ _i : ι, ∑ _j : ι, (K : ℝ)
  obtain ⟨C, hC₀, hC⟩ := exists_norm_le_euclideanParabolicOperatorL (ι := ι) hα₀ hα₁
    (lt_min one_pos hlam) (Lam := max 1 Lam) (1 + K) T₀
  refine ⟨2 * C, by positivity, fun T hT hTT₀ a b c ha hak hbk hck s hs u ↦ ?_⟩
  have ha' := toQuadraticForm'_le_of_norm_coeff_le hak
  -- The closed ball of radius `1 + K` is convex, so it contains the segments of coefficients.
  have hball {x y : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
      (hx : ‖x‖ ≤ 1 + K) (hy : ‖y‖ ≤ 1 + K) : ‖AffineMap.lineMap x y s‖ ≤ 1 + K :=
    norm_lineMap_le_of_norm_le hx hy hs
  have hK : (K : ℝ) ≤ 1 + K := le_add_of_nonneg_left zero_le_one
  -- Along the segment from the identity the ellipticity bounds are `min 1 lam` and `max 1 Lam`.
  have h := hC T hT hTT₀
    (AffineMap.lineMap (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) a s)
    (AffineMap.lineMap 0 b s) (AffineMap.lineMap 0 c s)
    (fun p ξ ↦ by
      rw [HolderSpace.of_lineMap_const_apply]
      exact Matrix.min_one_mul_norm_sq_le_toQuadraticForm'_lineMap hs (ha p ξ))
    (fun p ξ ↦ by
      rw [HolderSpace.of_lineMap_const_apply]
      exact Matrix.toQuadraticForm'_lineMap_le_max_one_mul_norm_sq hs (ha' p ξ))
    (fun i j ↦ by
      push_cast
      exact hball ((HolderSpace.norm_const_le _).trans (by
        rw [Matrix.one_apply]; split_ifs <;> simp [hK.trans' K.val_nonneg])) ((hak i j).trans hK))
    (fun i ↦ by
      push_cast
      exact hball (by simpa using K.val_nonneg.trans hK) ((hbk i).trans hK))
    (by
      push_cast
      exact hball (by simpa using K.val_nonneg.trans hK) (hck.trans hK)) u
  rw [lineMap_prod_spatialTraceL, ContinuousLinearMap.prod_apply, Prod.norm_mk]
  set P := ‖euclideanParabolicOperatorL hα₁.le
    (AffineMap.lineMap (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) a s)
    (AffineMap.lineMap 0 b s) (AffineMap.lineMap 0 c s) u‖
  set G := ‖spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u‖
  refine h.trans ?_
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_left P G, le_max_right P G]) hC₀

end Path

/-! ### Solvability of the forward problem -/

section Forward

variable {T : ℝ≥0}

/-- *The Cauchy problem with variable coefficients is well posed.* For $`0 < \alpha < 1`, a horizon
$`T > 0` and coefficients $`a^{ij}`, $`b^i`, {lean}`c` in
$`C_b^{\alpha,\alpha/2}(\mathbb{R}^n \times [0, T])` with
$`\mathit{lam}\, \|\xi\|^2 \le \xi^T a \xi` and {lean}`0 < lam`, the initial-data map
$`u \mapsto (\partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u, u(\cdot, 0))`
is an isomorphism of Banach spaces from $`C_b^{2+\alpha,1+\alpha/2}` onto
$`C_b^{\alpha,\alpha/2} \times C_b^{2,\alpha}`. No symmetry of {lean}`a` and no sign condition on
{lean}`c` is needed. -/
theorem isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : (0 : ℝ) < T) {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ((euclideanParabolicOperatorL hα₁.le a b c).prod
      (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩)).IsInvertible := by
  -- One bound `K` for all the coefficient norms.
  obtain ⟨K, hak, hbk, hck⟩ := exists_norm_coeff_le a b c
  obtain ⟨C, -, hC⟩ := exists_norm_le_lineMap (ι := ι) hα₀ hα₁ hlam K T
  -- The heat operator is surjective, by the constant-coefficient theory.
  have h₀ := (bijective_euclideanParabolicOperatorL_const_prod_spatialTraceL hα₀ hα₁ one_pos
    (A := (1 : Matrix ι ι ℝ)) (fun ξ ↦ by rw [one_mul, PDE.toQuadraticForm'_one]) hT).2
  have h := isPreconnected_Icc.isInvertible_of_forall_norm_le
    AffineMap.lineMap_continuous.continuousOn (hC T hT le_rfl a b c ha hak hbk hck)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by rwa [AffineMap.lineMap_apply_zero])
  rwa [AffineMap.lineMap_apply_one] at h

/-- *Existence and uniqueness for the Cauchy problem with variable coefficients.* Under the
hypotheses of {name}`isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL`, for every forcing
$`f \in C_b^{\alpha,\alpha/2}` and initial datum $`g \in C_b^{2,\alpha}` there is exactly one
$`u \in C_b^{2+\alpha,1+\alpha/2}` with
$`\partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u = f` and
$`u(\cdot, 0) = g`.
-/
theorem bijective_euclideanParabolicOperatorL_prod_spatialTraceL (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : (0 : ℝ) < T) {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    Function.Bijective ((euclideanParabolicOperatorL hα₁.le a b c).prod
      (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩)) :=
  (isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL hα₀ hα₁ hT b c hlam ha).bijective

/-- *The solution operator of the Cauchy problem is uniformly bounded.* For $`0 < \alpha < 1`,
{lean}`0 < lam` and bounds {lean}`K` and {lean}`T₀`, there is $`C` such that for every horizon
$`0 < T \le T_0` and all coefficients with $`\mathit{lam}\, \|\xi\|^2 \le \xi^T a \xi` and Hölder
norms at most {lean}`K`, the solution operator $`(f, g) \mapsto u` of
$`\partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u = f`, $`u(\cdot, 0) = g`
has norm at most $`C`. -/
theorem exists_norm_inverse_euclideanParabolicOperatorL_prod_spatialTraceL_le (hα₀ : 0 < α)
    (hα₁ : α < 1) {lam : ℝ} (hlam : 0 < lam) (K T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ‖((euclideanParabolicOperatorL hα₁.le a b c).prod
          (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩)).inverse‖ ≤ C := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_le_lineMap (ι := ι) hα₀ hα₁ hlam K T₀
  refine ⟨C, hC₀, fun T hT hTT₀ a b c ha hak hbk hck ↦ ?_⟩
  have hL := isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL hα₀ hα₁ hT b c hlam ha
  have hCL := hC T hT hTT₀ a b c ha hak hbk hck 1 (right_mem_Icc.2 zero_le_one)
  rw [AffineMap.lineMap_apply_one] at hCL
  have h := ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hL.bijective.2 hCL
  -- `h` measures norms through the `NormedAddCommGroup` instances (`Prod.normedAddCommGroup`),
  -- `opNorm_le_bound` through the `SeminormedAddCommGroup` ones (`Prod.seminormedAddCommGroup`).
  -- Unifying the two instance paths directly fails, so `convert` matches them.
  exact ContinuousLinearMap.opNorm_le_bound _ hC₀ fun d ↦ by convert h d using 2

/-- *The solution operator depends continuously on the coefficients.* Under the hypotheses of
{name}`isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL`, the solution operator
$`(f, g) \mapsto u` of
$`\partial_t u - {a'}^{ij} \partial_i \partial_j u - {b'}^{i} \partial_i u - c' u = f`,
$`u(\cdot, 0) = g` is continuous in operator norm as a function of the coefficients $`(a', b', c')`
at $`(a, b, c)`. -/
theorem continuousAt_inverse_euclideanParabolicOperatorL_prod_spatialTraceL (hα₀ : 0 < α)
    (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ContinuousAt (fun abc : (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
        (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
        HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ↦
      ((euclideanParabolicOperatorL hα₁.le abc.1 abc.2.1 abc.2.2).prod
        (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩)).inverse) (a, b, c) := by
  have hL : Continuous fun abc : (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
      (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ↦
      (euclideanParabolicOperatorL hα₁.le abc.1 abc.2.1 abc.2.2).prod
        (spatialTraceL (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((continuous_euclideanParabolicOperatorL hα₁.le).prodMk continuous_const)
  exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
    ((isInvertible_euclideanParabolicOperatorL_prod_spatialTraceL hα₀ hα₁ hT b c hlam
      ha).contDiffAt_map_inverse (n := 0)).continuousAt hL.continuousAt

end Forward

/-! ### The terminal-value problem -/

section Backward

variable {T : ℝ≥0}

/-- *The terminal-value problem with variable coefficients is well posed.* For $`0 < \alpha < 1`, a
horizon $`T > 0` and coefficients $`a^{ij}`, $`b^i`, {lean}`c` in
$`C_b^{\alpha,\alpha/2}(\mathbb{R}^n \times [0, T])` with
$`\mathit{lam}\, \|\xi\|^2 \le \xi^T a \xi` and {lean}`0 < lam`, the terminal-data map
$`u \mapsto (\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u, u(\cdot, T))`
is an isomorphism of Banach spaces from $`C_b^{2+\alpha,1+\alpha/2}` onto
$`C_b^{\alpha,\alpha/2} \times C_b^{2,\alpha}`. -/
theorem isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL (hα₀ : 0 < α)
    (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ((euclideanBackwardParabolicOperatorL hα₁.le a b c).prod
      (spatialTraceL (F := ℝ) (hab := hT) ⟨T, right_mem_Icc.2 hT.le⟩)).IsInvertible := by
  have h₀ : (0 : ℝ) = T - T := (sub_self _).symm
  have h₁ : (T : ℝ) = T - 0 := (sub_zero _).symm
  have h : Function.Bijective ((euclideanBackwardParabolicOperatorL hα₁.le a b c).prod
      (spatialTraceL (F := ℝ) (hab := hT) ⟨T, right_mem_Icc.2 hT.le⟩)) := by
    rw [euclideanBackwardParabolicOperatorL_def,
      bijective_backwardParabolicOperatorL_prod_spatialTraceL_iff (T := T) (ha := h₀) (hb := h₁),
      initialDataL_def, parabolicOperatorL_compLipschitzL_euclidean hα₁.le hT a b c]
    exact bijective_euclideanParabolicOperatorL_prod_spatialTraceL hα₀ hα₁ hT _ _ hlam
      (mul_norm_sq_le_toQuadraticForm'_compLipschitzL _ ha)
  -- A bijective bounded operator between Banach spaces is an isomorphism (open mapping).
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot_of_injective h.1)
    (LinearMap.range_eq_top_of_surjective _ h.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- *Existence and uniqueness for the terminal-value problem with variable coefficients.* Under the
hypotheses of {name}`isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL`, for every
forcing $`f \in C_b^{\alpha,\alpha/2}` and terminal datum $`g \in C_b^{2,\alpha}` there is exactly
one $`u \in C_b^{2+\alpha,1+\alpha/2}` with
$`\partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u = f` and
$`u(\cdot, T) = g`. -/
theorem bijective_euclideanBackwardParabolicOperatorL_prod_spatialTraceL (hα₀ : 0 < α)
    (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    Function.Bijective ((euclideanBackwardParabolicOperatorL hα₁.le a b c).prod
      (spatialTraceL (F := ℝ) (hab := hT) ⟨T, right_mem_Icc.2 hT.le⟩)) :=
  (isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL hα₀ hα₁ hT b c hlam
    ha).bijective

/-- *The solution operator of the terminal-value problem depends continuously on the coefficients.*
Under the hypotheses of {name}`isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL`,
the solution operator $`(f, g) \mapsto u` of
$`\partial_t u + {a'}^{ij} \partial_i \partial_j u + {b'}^{i} \partial_i u + c' u = f`,
$`u(\cdot, T) = g` is continuous in operator norm as a function of the coefficients $`(a', b', c')`
at $`(a, b, c)`. -/
theorem continuousAt_inverse_euclideanBackwardParabolicOperatorL_prod_spatialTraceL
    (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ContinuousAt (fun abc : (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
        (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
        HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ↦
      ((euclideanBackwardParabolicOperatorL hα₁.le abc.1 abc.2.1 abc.2.2).prod
        (spatialTraceL (F := ℝ) (hab := hT) ⟨T, right_mem_Icc.2 hT.le⟩)).inverse) (a, b, c) := by
  have hL : Continuous fun abc : (ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
      (ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) ×
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ↦
      (euclideanBackwardParabolicOperatorL hα₁.le abc.1 abc.2.1 abc.2.2).prod
        (spatialTraceL (F := ℝ) (hab := hT) ⟨T, right_mem_Icc.2 hT.le⟩) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((continuous_euclideanBackwardParabolicOperatorL hα₁.le).prodMk continuous_const)
  exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
    ((isInvertible_euclideanBackwardParabolicOperatorL_prod_spatialTraceL hα₀ hα₁ hT b c hlam
      ha).contDiffAt_map_inverse (n := 0)).continuousAt hL.continuousAt

end Backward

end TauCeti.ParabolicC2HolderSpace
