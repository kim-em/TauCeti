/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DesignCol
public import TauCeti.Statistics.HighDimensional.Lasso.Basic
public import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import scripts.DocRoles

set_option doc.verso true

/-!
# The lasso on the noise event: the cone condition and rates

Let $`y = X\beta + \varepsilon` for a design $`X`, a real matrix with rows indexed by
$`\operatorname{Fin}(n)` and columns indexed by $`\iota`, a parameter $`\beta` and a noise vector
$`\varepsilon`, and let $`\hat{\beta}` be any lasso solution ({name}`TauCeti.IsLassoSolution`) at
penalty level $`\lambda`, with error $`\Delta = \hat{\beta} - \beta`. The noise event says that
$`2 |\langle X_j, \varepsilon \rangle| / n \le \lambda` for every column $`X_j` of $`X`, where
$`\langle X_j, \varepsilon \rangle` is the $`j`-th coordinate of $`X^T\varepsilon`. It is the event
$`\|X^T\varepsilon / n\|_\infty \le \lambda / 2` of the sources, on which the error of the lasso is
controlled deterministically: every probabilistic rate for the lasso is a bound for the probability
of this event combined with the results here.

The rates compare $`\|\Delta_S\|_1` with the prediction error $`\|X\Delta\|^2 / n` through a design
constant on the cone $`C_L(S) = \{\delta \mid \|\delta_{S^c}\|_1 \le L \|\delta_S\|_1\}`, where
$`\|\delta_S\|_1` is the restricted $`\mathcal{l}^1` norm
{forward_lean}`EuclideanSpace.restrictedL1Norm δ S`: the compatibility constant
{name}`Matrix.compatibilityConstant` or the restricted eigenvalue condition
{name}`Matrix.HasRestrictedEigenvalue`, both defined in
{module}`TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue.Basic`.

## Main definitions

* {forward}`TauCeti.LassoNoiseEvent` of $`X`, $`\varepsilon` and $`\lambda`: the noise event
  $`\forall j,\ 2 |(X^T\varepsilon)_j| / n \le \lambda`.

## Main results

* {forward}`TauCeti.lassoNoiseEvent_iff_inner_designCol`: the noise event in terms of the columns
  {forward_lean}`Matrix.designCol X j` of the design.

* {forward}`TauCeti.LassoNoiseEvent.abs_inner_div_le`: on the noise event,
  $`|\langle \varepsilon, Xd \rangle| / n \le (\lambda / 2) \|d\|_1` for every $`d`.
* {forward}`TauCeti.lasso_basic_inequality`: on the noise event,
  $`\|X\Delta\|^2 / n \le (\lambda / 2) \|\Delta\|_1 + \lambda (\|\beta\|_1 - \|\hat{\beta}\|_1)`.
* {forward}`TauCeti.lasso_slow_rate`: on the noise event,
  $`\|X\Delta\|^2 / n \le (3\lambda/2) \|\beta\|_1 - (\lambda/2) \|\hat{\beta}\|_1`, with no
  sparsity or design condition.
* {forward}`TauCeti.lasso_cone`: if $`\beta` vanishes off $`S`, then on the noise event
  $`\|X\Delta\|^2 / n + (\lambda/2) \|\Delta_{S^c}\|_1 \le (3\lambda/2) \|\Delta_S\|_1`; for
  $`\lambda > 0` this places $`\Delta` in the cone $`C_3(S)`
  ({forward}`TauCeti.lasso_restrictedL1Norm_compl_le`).
* {forward}`TauCeti.lasso_compatibility`: if $`\beta` vanishes off $`S`,
  $`\varphi = \varphi(S, 3) > 0` and $`\lambda > 0`, then on the noise event
  $`\|X\Delta\|^2 / n \le 9 \lambda^2 |S| / (4\varphi)` and
  $`\|\Delta\|_1 \le 2 \lambda |S| / \varphi` (van de Geer, Thm 2.1, with her
  $`\lambda_\varepsilon = \lambda / 2`, and the $`\mathcal{l}^1` bound by the argument of her Thm
  2.2).
* {forward}`TauCeti.lasso_restrictedEigenvalue`: under the restricted eigenvalue condition on
  $`C_3(S)` with $`\kappa > 0`, on the noise event
  $`\|\Delta\| \le 3 \lambda \sqrt{|S|} / (2\kappa)` (Wainwright, Thm 7.13(a), by the same argument;
  the printed constant is $`3 \sqrt{s} \lambda / \kappa`).

None of the rates assumes $`n \ge 1`, and no sign of $`\lambda` beyond the stated one: the noise
event forces $`\lambda \ge 0` as soon as there is a coordinate
({forward}`TauCeti.LassoNoiseEvent.nonneg`).

## References

* M. J. Wainwright, _High-Dimensional Statistics: A Non-Asymptotic Viewpoint_, Cambridge
  University Press, 2019, §7.3: Def 7.12 (p. 208), Thm 7.13 (p. 210), Thm 7.20 (p. 217).
* S. van de Geer, _Estimation and Testing Under Sparsity_, Lecture Notes in Mathematics 2159,
  Springer, 2016, §2.4–2.6: Def 2.1 (p. 11), Thm 2.1 (p. 12), Thm 2.2 (p. 14).

The basic inequality, the cone condition and the compatibility bounds also appear in the lean-CKSD
project ({url}`https://github.com/bjbraams/lean-CKSD`), file
[CKSD/Nonparametric/HighDimensional/Lasso.lean](https://github.com/bjbraams/lean-CKSD/blob/HEAD/CKSD/Nonparametric/HighDimensional/Lasso.lean)
(the source's basic prediction bound for a lasso estimator, the source's cone condition for a lasso
estimator, the source's prediction bound under compatibility, the source's $`\mathcal{l}^1` error
bound), stated there for a noise event quantified over all directions, a compatibility condition (a
predicate of that project) in place of the constant, and the $`\mathcal{l}^1` constant $`6` in place
of $`2`. The proofs here are new: they derive everything from the variational inequality
{name}`TauCeti.IsLassoSolution.variational`.
-/

public section

noncomputable section

open Finset EuclideanSpace
open scoped RealInnerProductSpace Matrix

/-! ### The noise event -/

namespace TauCeti

variable {n : ℕ} {ι : Type*} {X : Matrix (Fin n) ι ℝ} {ε : EuclideanSpace ℝ (Fin n)}
  {lam lam' : ℝ}

/-- The noise event of the lasso: $`2 |\langle X_j, \varepsilon \rangle| / n \le \lambda` for every
column $`X_j` of the design, where $`\langle X_j, \varepsilon \rangle` is the $`j`-th coordinate of
$`X^T\varepsilon`. -/
def LassoNoiseEvent (X : Matrix (Fin n) ι ℝ) (ε : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  ∀ j, 2 * |Matrix.toEuclideanLin Xᵀ ε j| / n ≤ lam

/-- The noise event says that $`2 |(X^T\varepsilon)_j| / n \le \lambda` for every $`j`. -/
theorem lassoNoiseEvent_def :
    LassoNoiseEvent X ε lam ↔ ∀ j, 2 * |Matrix.toEuclideanLin Xᵀ ε j| / n ≤ lam :=
  Iff.rfl

/-- The noise event in terms of the columns of the design:
$`2 |\langle X_j, \varepsilon \rangle| / n \le \lambda` for every $`j`. -/
theorem lassoNoiseEvent_iff_inner_designCol :
    LassoNoiseEvent X ε lam ↔ ∀ j, 2 * |⟪X.designCol j, ε⟫| / n ≤ lam := by
  simp only [Matrix.inner_designCol, lassoNoiseEvent_def]

/-- The noise event at $`\lambda` implies the noise event at every larger $`\lambda'`. -/
theorem LassoNoiseEvent.mono (h : LassoNoiseEvent X ε lam) (hle : lam ≤ lam') :
    LassoNoiseEvent X ε lam' :=
  fun j ↦ (h j).trans hle

/-- Zero noise lies in the noise event at every $`\lambda \ge 0`. -/
theorem lassoNoiseEvent_zero (hlam : 0 ≤ lam) : LassoNoiseEvent X 0 lam :=
  fun j ↦ by simpa using hlam

/-- If there is a coordinate, the noise event forces $`\lambda \ge 0`. -/
theorem LassoNoiseEvent.nonneg [Nonempty ι] (h : LassoNoiseEvent X ε lam) : 0 ≤ lam :=
  le_trans (by positivity) (h (Classical.arbitrary ι))

variable [Fintype ι] [DecidableEq ι]

/-- On the noise event, $`|\langle \varepsilon, Xd \rangle| / n \le (\lambda / 2) \|d\|_1` for every
{lean}`d`. -/
theorem LassoNoiseEvent.abs_inner_div_le (h : LassoNoiseEvent X ε lam)
    (d : EuclideanSpace ℝ ι) :
    |⟪ε, Matrix.toEuclideanLin X d⟫| / n ≤ lam / 2 * d.restrictedL1Norm univ := by
  rw [Matrix.inner_toEuclideanLin_eq_sum, restrictedL1Norm_def, mul_sum]
  calc |∑ j, Matrix.toEuclideanLin Xᵀ ε j * d j| / n
      ≤ (∑ j, |Matrix.toEuclideanLin Xᵀ ε j| * |d j|) / n := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ j, |Matrix.toEuclideanLin Xᵀ ε j| / n * |d j| := by
        rw [sum_div]
        exact sum_congr rfl fun j _ ↦ div_mul_eq_mul_div _ _ _ |>.symm
    _ ≤ ∑ j, lam / 2 * |d j| := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hj := h j
        rw [mul_div_assoc] at hj
        linarith

/-! ### Rates on the noise event -/

variable {β βh : EuclideanSpace ℝ ι} {S : Finset ι}

/-- *The basic inequality of the lasso.* On the noise event, every lasso solution $`\hat{\beta}` for
$`y = X\beta + \varepsilon` satisfies
$`\|X(\hat{\beta} - \beta)\|^2 / n \le (\lambda / 2) \|\hat{\beta} - \beta\|_1 + \lambda (\|\beta\|_1 - \|\hat{\beta}\|_1)`.
-/
theorem lasso_basic_inequality (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n ≤
      lam / 2 * (βh - β).restrictedL1Norm univ +
        lam * (β.restrictedL1Norm univ - βh.restrictedL1Norm univ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim βh β]
  have hv := h.variational hε.nonneg β
  rw [add_sub_cancel_left] at hv
  have hle : ⟪ε, Matrix.toEuclideanLin X (βh - β)⟫ / n ≤
      |⟪ε, Matrix.toEuclideanLin X (βh - β)⟫| / n :=
    div_le_div_of_nonneg_right (le_abs_self _) n.cast_nonneg
  linarith [hε.abs_inner_div_le (βh - β)]

/-- *The slow rate of the lasso.* On the noise event, every lasso solution $`\hat{\beta}` for
$`y = X\beta + \varepsilon` satisfies
$`\|X(\hat{\beta} - \beta)\|^2 / n \le (3\lambda/2) \|\beta\|_1 - (\lambda/2) \|\hat{\beta}\|_1`,
with no sparsity or design condition. -/
theorem lasso_slow_rate (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n ≤
      3 * lam / 2 * β.restrictedL1Norm univ - lam / 2 * βh.restrictedL1Norm univ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim βh β, restrictedL1Norm_def]
  have hb := lasso_basic_inequality hε h
  have htri : (βh - β).restrictedL1Norm univ ≤
      βh.restrictedL1Norm univ + β.restrictedL1Norm univ := by
    simpa [sub_eq_add_neg] using βh.restrictedL1Norm_add_le (-β) univ
  linarith [mul_le_mul_of_nonneg_left htri hε.nonneg]

/-- *The cone condition of the lasso.* If {lean}`β` vanishes off {lean}`S`, then on the noise event
every lasso solution $`\hat{\beta}` for $`y = X\beta + \varepsilon` satisfies
$`\|X(\hat{\beta} - \beta)\|^2 / n + (\lambda/2) \|(\hat{\beta} - \beta)_{S^c}\|_1 \le (3\lambda/2) \|(\hat{\beta} - \beta)_S\|_1`.
-/
theorem lasso_cone (hβ : ∀ j ∉ S, β j = 0) (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n + lam / 2 * (βh - β).restrictedL1Norm Sᶜ ≤
      3 * lam / 2 * (βh - β).restrictedL1Norm S := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim βh β]
  have hb := lasso_basic_inequality hε h
  rw [← (βh - β).restrictedL1Norm_add_restrictedL1Norm_compl S] at hb
  have hdec := restrictedL1Norm_univ_add_restrictedL1Norm_compl_le hβ (βh - β)
  rw [add_sub_cancel] at hdec
  linarith [mul_le_mul_of_nonneg_left hdec hε.nonneg]

/-- For $`\lambda > 0`, on the noise event the error of every lasso solution lies in the cone
$`C_3(S)`: $`\|(\hat{\beta} - \beta)_{S^c}\|_1 \le 3 \|(\hat{\beta} - \beta)_S\|_1`, if {lean}`β`
vanishes off {lean}`S`. -/
theorem lasso_restrictedL1Norm_compl_le (hlam : 0 < lam) (hβ : ∀ j ∉ S, β j = 0)
    (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    (βh - β).restrictedL1Norm Sᶜ ≤ 3 * (βh - β).restrictedL1Norm S := by
  have hc := lasso_cone hβ hε h
  have hP : 0 ≤ ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n := by positivity
  refine le_of_mul_le_mul_left ?_ (half_pos hlam)
  linarith

/-! ### Rates under design conditions -/

/-- *Lasso rates under compatibility.* If {lean}`β` vanishes off {lean}`S`,
$`\varphi = \varphi(S, 3) > 0` and $`\lambda > 0`, then on the noise event every lasso solution
$`\hat{\beta}` for $`y = X\beta + \varepsilon` satisfies the prediction bound
$`\|X(\hat{\beta} - \beta)\|^2 / n \le 9 \lambda^2 |S| / (4\varphi)` and the $`\mathcal{l}^1` bound
$`\|\hat{\beta} - \beta\|_1 \le 2 \lambda |S| / \varphi`. -/
theorem lasso_compatibility (hφ : 0 < X.compatibilityConstant S 3) (hβ : ∀ j ∉ S, β j = 0)
    (hlam : 0 < lam) (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n ≤
        9 * lam ^ 2 * #S / (4 * X.compatibilityConstant S 3) ∧
      (βh - β).restrictedL1Norm univ ≤ 2 * lam * #S / X.compatibilityConstant S 3 := by
  have hs : (0 : ℝ) < #S := by
    exact_mod_cast (Matrix.nonempty_of_compatibilityConstant_pos hφ).card_pos
  have hc := lasso_cone hβ hε h
  have hsplit := (βh - β).restrictedL1Norm_add_restrictedL1Norm_compl S
  have hcomp := X.compatibilityConstant_mul_sq_le (lasso_restrictedL1Norm_compl_le hlam hβ hε h)
  set φ := X.compatibilityConstant S 3
  set P := ‖Matrix.toEuclideanLin X (βh - β)‖ ^ 2 / n with hPdef
  set a := (βh - β).restrictedL1Norm S
  set b := (βh - β).restrictedL1Norm Sᶜ
  rw [mul_div_assoc, ← hPdef] at hcomp
  have hP : 0 ≤ P := by positivity
  have hb : 0 ≤ b := restrictedL1Norm_nonneg _ _
  have h1 : P ≤ 3 * lam / 2 * a := by nlinarith
  constructor
  · rcases hP.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    -- Square `P ≤ (3λ/2) a` and use `φ a² ≤ |S| P`.
    have h3 : P ^ 2 * (4 * φ) ≤ 9 * lam ^ 2 * #S * P := by
      calc P ^ 2 * (4 * φ) ≤ (3 * lam / 2 * a) ^ 2 * (4 * φ) := by gcongr
        _ = 9 * lam ^ 2 * (φ * a ^ 2) := by ring
        _ ≤ 9 * lam ^ 2 * (#S * P) := by gcongr
        _ = 9 * lam ^ 2 * #S * P := by ring
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith) hpos
  · -- `2λa ≤ P + λ² |S| / φ`, from `φ a² ≤ |S| P` and the AM-GM inequality.
    have key : 2 * lam * a * φ ≤ P * φ + lam ^ 2 * #S := by
      refine le_of_mul_le_mul_right ?_ hs
      nlinarith [sq_nonneg (φ * a - lam * #S), mul_le_mul_of_nonneg_left hcomp hφ.le]
    rw [← hsplit, le_div_iff₀ hφ]
    refine le_of_mul_le_mul_left ?_ hlam
    nlinarith [mul_le_mul_of_nonneg_right hc hφ.le]

/-- *The lasso rate under a restricted eigenvalue condition.* If {lean}`β` vanishes off {lean}`S`,
{lean}`X` satisfies the restricted eigenvalue condition on $`C_3(S)` with $`\kappa > 0`, and
$`\lambda > 0`, then on the noise event every lasso solution $`\hat{\beta}` for
$`y = X\beta + \varepsilon` satisfies
$`\|\hat{\beta} - \beta\| \le 3 \lambda \sqrt{|S|} / (2\kappa)`. -/
theorem lasso_restrictedEigenvalue {κ : ℝ} (hκ : 0 < κ) (hRE : X.HasRestrictedEigenvalue S 3 κ)
    (hβ : ∀ j ∉ S, β j = 0) (hlam : 0 < lam) (hε : LassoNoiseEvent X ε lam)
    (h : IsLassoSolution X (Matrix.toEuclideanLin X β + ε) lam βh) :
    ‖βh - β‖ ≤ 3 * lam * √(#S : ℝ) / (2 * κ) := by
  have hc := lasso_cone hβ hε h
  have h1 := hRE.mul_norm_sq_le (lasso_restrictedL1Norm_compl_le hlam hβ hε h)
  have h2 := (βh - β).restrictedL1Norm_le_sqrt_card_mul_norm S
  have hb : 0 ≤ (βh - β).restrictedL1Norm Sᶜ := restrictedL1Norm_nonneg _ _
  -- `κ ‖Δ‖² ≤ ‖XΔ‖² / n ≤ (3λ/2) ‖Δ_S‖₁ ≤ (3λ/2) √|S| ‖Δ‖`.
  have h3 : κ * ‖βh - β‖ ^ 2 ≤ 3 * lam / 2 * (√(#S : ℝ) * ‖βh - β‖) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * lam / 2)]
  rw [le_div_iff₀ (by positivity)]
  rcases (norm_nonneg (βh - β)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    positivity
  exact le_of_mul_le_mul_right (by linarith) hpos

end TauCeti
