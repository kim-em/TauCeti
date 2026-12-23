/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic lemmas for seminorms

This file collects basic lemmas for {name}`Seminorm` complementing Mathlib:

* {forward}`Seminorm.norm_toSeminormedAddCommGroup`: the norm of the seminormed additive commutative
  group induced by a seminorm agrees with evaluating the seminorm.
* {forward}`Seminorm.sSup_of_not_bddAbove` and {forward}`Seminorm.iSup_of_not_bddAbove`: Mathlib's
  supremum of a set of seminorms is the pointwise supremum when the set is bounded above
  ({name}`Seminorm.sSup_apply`), and the junk value $`\bot` otherwise (after
  {name}`Real.sSup_of_not_bddAbove` and {name}`Real.iSup_of_not_bddAbove`).
* {forward}`Seminorm.mul_norm_add_le_smul_add_apply`: how two weighted bounds $`w \|g\| \le K p_1 u`
  and $`w \|c\| \le p_2 u` combine into a bound of $`w \|g + c\|` by the single seminorm
  $`K \cdot p_1 + p_2`, the step that turns estimates of the parts of a sum into a continuous
  seminorm.
* {forward}`Seminorm.apply_sum_sum_le`: a seminorm of a double sum over a finite type $`\iota` whose
  terms are at most $`B` is at most $`(\operatorname{card} \iota)^2 B`.
-/

public section

namespace Seminorm

/-- The norm of the seminormed additive commutative group induced by {lean}`p` agrees with
evaluating {lean}`p`.
-/
theorem norm_toSeminormedAddCommGroup {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [SMul 𝕜 E]
    (p : Seminorm 𝕜 E) (x : E) :
    @norm E p.toAddGroupSeminorm.toSeminormedAddCommGroup.toNorm x = p x := (rfl)

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The supremum of a set of seminorms that is not bounded above is the junk value $`\bot`. -/
protected theorem sSup_of_not_bddAbove {s : Set (Seminorm 𝕜 E)} (hs : ¬BddAbove s) :
    sSup s = ⊥ :=
  dite_eq_right fun h => (hs (Seminorm.bddAbove_iff.2 h)).elim

/-- The supremum of a family of seminorms that is not bounded above is the junk value $`\bot`. -/
protected theorem iSup_of_not_bddAbove {ι : Sort*} {p : ι → Seminorm 𝕜 E}
    (hp : ¬BddAbove (Set.range p)) : ⨆ i, p i = ⊥ :=
  Seminorm.sSup_of_not_bddAbove hp

/-- *Combining two weighted bounds into one seminorm.* If $`w \|g\| \le K p_1 u` and
$`w \|c\| \le p_2 u`, with $`w, K \ge 0`, then $`w \|g + c\| \le (K \cdot p_1 + p_2) u`. -/
theorem mul_norm_add_le_smul_add_apply {G : Type*} [SeminormedAddCommGroup G]
    (p₁ p₂ : Seminorm 𝕜 E) (u : E) {w K : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K) {g c : G}
    (hg : w * ‖g‖ ≤ K * p₁ u) (hc : w * ‖c‖ ≤ p₂ u) :
    w * ‖g + c‖ ≤ (K.toNNReal • p₁ + p₂) u :=
  calc w * ‖g + c‖ ≤ w * ‖g‖ + w * ‖c‖ := by rw [← mul_add]; gcongr; exact norm_add_le _ _
    _ ≤ K * p₁ u + p₂ u := add_le_add hg hc
    _ = (K.toNNReal • p₁ + p₂) u := by simp [NNReal.smul_def, Real.coe_toNNReal _ hK]

/-- A seminorm of a double sum over a finite type {lean}`ι` whose terms are at most {lean}`B` is at
most $`(\operatorname{card} \iota)^2 B`. -/
theorem apply_sum_sum_le {ι : Type*} [Fintype ι] (p : Seminorm 𝕜 E) (f : ι → ι → E) {B : ℝ}
    (h : ∀ i j, p (f i j) ≤ B) :
    p (∑ i, ∑ j, f i j) ≤ (Fintype.card ι : ℝ) ^ 2 * B :=
  calc p (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, p (f i j) :=
        (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
          (Finset.sum_le_sum fun i _ =>
            Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Seminorm
