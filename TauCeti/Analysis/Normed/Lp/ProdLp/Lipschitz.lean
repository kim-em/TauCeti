/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Componentwise Lipschitz maps of $`\mathcal{l}^p` products

For $`1 \le p \le \infty`, the componentwise map $`(x, y) \mapsto (f x, g y)` of a $`K_1`-Lipschitz
map $`f` and a $`K_2`-Lipschitz map $`g` is $`\max K_1 K_2`-Lipschitz on the $`\mathcal{l}^p`
products {forward_lean}`WithLp p (α × β)` ({forward}`LipschitzWith.withLpProdMap`). This is the
Lipschitz counterpart of Mathlib's {name}`Isometry.withLpProdMap`. A typical instance is a map of
{forward_lean}`WithLp 2 (ℝ × E)` that keeps the first coordinate and moves the second by a Lipschitz
map of $`E`, with constant {forward_lean}`max 1 K`.

The two coordinate projections of {forward_lean}`WithLp p (α × β)` are $`1`-Lipschitz
({forward}`WithLp.prod_lipschitzWith_fst`, {forward}`WithLp.prod_lipschitzWith_snd`), the projection
counterparts of Mathlib's {name}`WithLp.prod_lipschitzWith_ofLp`.
-/

public section

open scoped ENNReal NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α' β' : Type*} [PseudoEMetricSpace α]
  [PseudoEMetricSpace β] [PseudoEMetricSpace α'] [PseudoEMetricSpace β']

/-- The projection of {lean}`WithLp p (α × β)` onto its first factor is $`1`-Lipschitz. -/
theorem WithLp.prod_lipschitzWith_fst : LipschitzWith 1 (WithLp.fst : WithLp p (α × β) → α) :=
  LipschitzWith.of_edist_le WithLp.edist_fst_le

/-- The projection of {lean}`WithLp p (α × β)` onto its second factor is $`1`-Lipschitz. -/
theorem WithLp.prod_lipschitzWith_snd : LipschitzWith 1 (WithLp.snd : WithLp p (α × β) → β) :=
  LipschitzWith.of_edist_le WithLp.edist_snd_le

/-- The componentwise map $`(x, y) \mapsto (f x, g y)` of a {lean}`K₁`-Lipschitz map {lean}`f` and a
{lean}`K₂`-Lipschitz map {lean}`g` is {lean}`max K₁ K₂`-Lipschitz on the $`\mathcal{l}^p` products.
-/
theorem LipschitzWith.withLpProdMap {K₁ K₂ : ℝ≥0} {f : α → α'} {g : β → β'}
    (hf : LipschitzWith K₁ f) (hg : LipschitzWith K₂ g) :
    LipschitzWith (max K₁ K₂) (WithLp.map p (Prod.map f g)) := by
  intro x y
  have hf' := hf.weaken (le_max_left K₁ K₂) x.fst y.fst
  have hg' := hg.weaken (le_max_right K₁ K₂) x.snd y.snd
  set K : ℝ≥0∞ := ((max K₁ K₂ : ℝ≥0) : ℝ≥0∞)
  rcases p.trichotomy with rfl | rfl | hp
  · exact absurd (Fact.out : (1 : ℝ≥0∞) ≤ 0) (by simp)
  · simp only [WithLp.prod_edist_eq_sup, mul_max]
    exact sup_le_sup (by simpa using hf') (by simpa using hg')
  · calc edist (WithLp.map p (Prod.map f g) x) (WithLp.map p (Prod.map f g) y)
        _ = (edist (f x.fst) (f y.fst) ^ p.toReal + edist (g x.snd) (g y.snd) ^ p.toReal) ^
            (1 / p.toReal) := by
          simp [WithLp.prod_edist_eq_add hp]
        _ ≤ ((K * edist x.fst y.fst) ^ p.toReal + (K * edist x.snd y.snd) ^ p.toReal) ^
            (1 / p.toReal) := by gcongr
        _ = K * edist x y := by
          simp [WithLp.prod_edist_eq_add hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← mul_add,
            ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ENNReal.rpow_rpow_inv hp.ne']
