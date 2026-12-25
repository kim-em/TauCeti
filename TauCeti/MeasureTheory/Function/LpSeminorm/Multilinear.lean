/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` seminorms and continuous multilinear maps

For a continuous multilinear map $`B` and functions $`w l : \alpha \to F l`,
{forward}`ContinuousMultilinearMap.eLpNorm_apply_le_mul_prod_erase` bounds the $`L^p` seminorm of
$`x \mapsto B(w_0(x), \dots, w_{r-1}(x))` by
$`\|B\| \|w_{l_0}\|_{L^p} \prod_{l \ne l_0} \|w_l\|_{L^{\infty}}`: one argument is taken in $`L^p`
and the others in $`L^{\infty}`.

For a field $`H : \alpha \to \operatorname{ContinuousMultilinearMap}(\Bbbk, E, G)` on
finite-dimensional spaces $`E(j)` with bases $`b(j)`,
{forward}`ContinuousMultilinearMap.eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis` bounds the $`L^p`
seminorm of $`H` by the $`L^p` seminorms of its values $`x \mapsto H(x)((b(j)(r(j)))_j)` on tuples
of basis vectors. For the field of $`n`-th derivatives of a function, this controls the full
derivative by the partial derivatives along the basis directions. For an element $`H` of
{name (full := MeasureTheory.Lp)}`Lp` with values in $`n`-linear maps on a single space $`E` with
basis $`b`, {forward}`MeasureTheory.Lp.norm_le_pow_mul_sum_norm_compLpL_apply_basis` restates this
bound for the norms of $`H` and of its evaluations at the words $`b \circ w`,
$`w : \operatorname{Fin}(n) \to \iota`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousMultilinearMap

variable {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ l, SeminormedAddCommGroup (F l)]
  [∀ l, NormedSpace 𝕜 (F l)] {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Hölder's inequality for a continuous multilinear map*, with the argument {lean}`w l₀` in $`L^p`
and the others in $`L^{\infty}`:
$`\|B (w_0, \ldots, w_{r-1})\|_{L^p} \le \|B\| \|w_{l_0}\|_{L^p} \prod_{l \ne l_0} \|w_l\|_{L^{\infty}}`.
-/
theorem eLpNorm_apply_le_mul_prod_erase (B : ContinuousMultilinearMap 𝕜 F G)
    {w : ∀ l, α → F l} (hw : AEStronglyMeasurable (fun x l ↦ w l x) μ) (p : ℝ≥0∞) (l₀ : ι) :
    eLpNorm (fun x ↦ B fun l ↦ w l x) p μ ≤
      ‖B‖ₑ * (eLpNorm (w l₀) p μ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) := by
  have hae : ∀ᵐ x ∂μ, ∀ l, ‖w l x‖ₑ ≤ eLpNorm (w l) ∞ μ :=
    ae_all_iff.2 fun l ↦ ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (B.cont.comp_aestronglyMeasurable hw)
    (g := w l₀) (c := ‖B‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) ?_).trans_eq
    (by ring)
  filter_upwards [hae] with x hx
  calc ‖B fun l ↦ w l x‖ₑ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, ‖w l x‖ₑ) := by
        rw [Finset.mul_prod_erase _ (fun l ↦ ‖w l x‖ₑ) (Finset.mem_univ l₀)]
        exact B.le_opENorm _
    _ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) := by
        gcongr with l
        exact hx l
    _ = _ := by ring

end ContinuousMultilinearMap

namespace ContinuousMultilinearMap

variable {α 𝕜 κ G : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Fintype κ] [DecidableEq κ] {E ι : κ → Type*} [∀ j, Fintype (ι j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- The $`L^p` seminorm, $`1 \le p`, of a field {lean}`H` of continuous multilinear maps on
finite-dimensional spaces $`E(j)` with bases $`b(j)` is at most the product of the norms of the
coordinate isomorphisms {name}`Module.Basis.equivFunL` of $`b(j)` times the sum of the $`L^p`
seminorms of the values of {lean}`H` on all tuples of basis vectors. This is the $`L^p` form of
{name}`ContinuousMultilinearMap.opNorm_le_prod_mul_sum_norm_apply_basis`. -/
theorem eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis {H : α → ContinuousMultilinearMap 𝕜 E G}
    (hH : AEStronglyMeasurable H μ) (b : ∀ j, Module.Basis (ι j) 𝕜 (E j)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm H p μ ≤ (∏ j, ‖((b j).equivFunL : E j →L[𝕜] ι j → 𝕜)‖ₑ) *
      ∑ r : ∀ j, ι j, eLpNorm (fun x ↦ H x fun j ↦ b j (r j)) p μ := by
  -- Each value on a tuple of basis vectors is a continuous image of `H`.
  have hmeas (r : ∀ j, ι j) : AEStronglyMeasurable (fun x ↦ H x fun j ↦ b j (r j)) μ :=
    (continuous_eval_const _).comp_aestronglyMeasurable hH
  set c : ℝ := ∏ j, ‖((b j).equivFunL : E j →L[𝕜] ι j → 𝕜)‖
  calc eLpNorm H p μ ≤ eLpNorm (c • fun x ↦ ∑ r : ∀ j, ι j, ‖H x fun j ↦ b j (r j)‖) p μ :=
        eLpNorm_mono_eNorm hH fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (((H x).opNorm_le_prod_mul_sum_norm_apply_basis b).trans
            (le_abs_self _))
    _ ≤ ‖c‖ₑ * ∑ r : ∀ j, ι j, eLpNorm (fun x ↦ ‖H x fun j ↦ b j (r j)‖) p μ := by
        rw [eLpNorm_const_smul]
        gcongr
        exact (eLpNorm_sum_le hp).trans_eq' (by congr 1; ext x; simp)
    _ = _ := by
        congr 1
        · simp [c, eNorm_eq_nnNorm]
        · exact Finset.sum_congr rfl fun r _ ↦ eLpNorm_congr_eNorm_ae (hmeas r).norm (hmeas r)
            (.of_forall fun _ ↦ by rw [← ofReal_norm, ← ofReal_norm, norm_norm])

end ContinuousMultilinearMap

namespace MeasureTheory.Lp

variable {α 𝕜 ι E G : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Fintype ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

/-- The norm of an element {lean}`H` of {name}`Lp` with values in {lean}`n`-linear maps on a
finite-dimensional space {lean}`E` with basis {lean}`b` is at most
$`\|\operatorname{equivFunL}(b)\|^n` times the sum of the {name}`Lp` norms of the evaluations of
{lean}`H` at all words $`b \circ w` in the basis. This restates
{name}`ContinuousMultilinearMap.eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis` for elements of
{name}`Lp`. -/
theorem norm_le_pow_mul_sum_norm_compLpL_apply_basis (H : Lp (E [×n]→L[𝕜] G) p μ)
    (b : Module.Basis ι 𝕜 E) :
    ‖H‖ ≤ ‖(b.equivFunL : E →L[𝕜] ι → 𝕜)‖ ^ n * ∑ w : Fin n → ι,
      ‖(ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n => E) G (b ∘ w)).compLpL p μ H‖ := by
  -- Each value of `H` on a basis word is the corresponding composite in `Lp`.
  have hw (w : Fin n → ι) : eLpNorm (fun x => H x fun j => b (w j)) p μ =
      ‖(ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n => E) G (b ∘ w)).compLpL p μ H‖ₑ := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p)
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n => E) G (b ∘ w)) H] with x hx
    exact hx.symm
  have key := ContinuousMultilinearMap.eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis
    (Lp.aestronglyMeasurable H) (fun _ : Fin n => b) (Fact.out : 1 ≤ p)
  simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Lp.eNorm_def] at key
  have hpow : 0 ≤ ‖(b.equivFunL : E →L[𝕜] ι → 𝕜)‖ ^ n := pow_nonneg (norm_nonneg _) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpow
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)), ENNReal.ofReal_mul hpow,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simpa only [ofReal_norm] using key

end MeasureTheory.Lp
