/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Interchange between sequence {name}`lp` and finite {name}`PiLp`

For an index type $`\alpha`, a finite index type $`\iota`, and normed groups
$`E : \alpha \to \iota \to \mathrm{Type}`, a sequence $`f : \forall a, \operatorname{PiLp}(q, E(a))`
belongs to $`\operatorname{lp}(a \mapsto \operatorname{PiLp}(q, E(a)), p)` if and only if each
coordinate sequence $`a \mapsto f a i` belongs to $`\operatorname{lp}(a \mapsto E(a, i), p)`
({forward}`TauCeti.memℓp_piLp_iff`). When $`q = p` and $`1 \le p \le \infty`, coordinatewise
evaluation is a linear isometry equivalence {forward}`lp.piLpEquiv` between
$`\operatorname{lp}(a \mapsto \operatorname{PiLp}(p, E(a)), p)` and
$`\operatorname{PiLp}(p, i \mapsto \operatorname{lp}(a \mapsto E(a, i), p))`, commuting with
{name}`lp.single` and {name}`PiLp.single` ({forward}`lp.piLpEquiv_apply`,
{forward}`lp.piLpEquiv_symm_apply`, {forward}`lp.piLpEquiv_single_single`). At $`p = 2` over
$`\mathbb{R}` or $`\mathbb{C}`, this identifies vector-valued $`\mathcal{l}^2` sequences with finite
Hilbert direct sums of fibrewise $`\mathcal{l}^2` spaces.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti

/-- A sequence of finite {name}`PiLp` vectors lies in $`\mathcal{l}^p` iff each coordinate sequence
lies in $`\mathcal{l}^p`. -/
theorem memℓp_piLp_iff {α ι : Type*} [Fintype ι] {E : α → ι → Type*}
    [∀ a i, NormedAddCommGroup (E a i)] {p q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ∀ a, PiLp q (E a)} :
    Memℓp f p ↔ ∀ i, Memℓp (fun a ↦ f a i) p := by
  refine ⟨fun hf i ↦ hf.mono' fun a ↦ PiLp.norm_apply_le (f a) i, fun hf ↦ ?_⟩
  classical
  simpa only [PiLp.univ_sum_single] using Memℓp.finsetSum Finset.univ fun i _ ↦
    (hf i).mono' fun a ↦ (PiLp.norm_single q (E a) i (f a i)).le

end TauCeti

alias ⟨Memℓp.eval_piLp, Memℓp.of_eval_piLp⟩ := TauCeti.memℓp_piLp_iff

namespace lp

variable {α ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜]
  (E : α → ι → Type*) [∀ a i, NormedAddCommGroup (E a i)] [∀ a i, Module 𝕜 (E a i)]
  [∀ a i, IsBoundedSMul 𝕜 (E a i)]

private theorem norm_toLp_eval_eq (f : lp (fun a ↦ PiLp p (E a)) p) :
    ‖WithLp.toLp p (fun i ↦ (⟨fun a ↦ f a i, (lp.memℓp f).eval_piLp i⟩ : lp (fun a ↦ E a i) p))‖ =
      ‖f‖ := by
  set g : ∀ i, lp (fun a ↦ E a i) p := fun i ↦ ⟨fun a ↦ f a i, (lp.memℓp f).eval_piLp i⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hf0 : f = 0 := by ext a i; exact IsEmpty.elim hι i
    simp [hf0, Subsingleton.elim (WithLp.toLp p g) 0]
  rcases eq_or_ne p ∞ with rfl | hp
  · refine le_antisymm (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun i ↦
      lp.norm_le_of_forall_le (norm_nonneg f) fun a ↦
        (PiLp.norm_apply_le (f a) i).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)) ?_
    refine lp.norm_le_of_forall_le (norm_nonneg (WithLp.toLp ∞ g)) fun a ↦ ?_
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_le fun i ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (g i) a).trans
      (le_ciSup (Set.finite_range fun j ↦ ‖g j‖).bddAbove i)
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hpow : ∑ i, ‖g i‖ ^ p.toReal = ‖f‖ ^ p.toReal := calc
      ∑ i, ‖g i‖ ^ p.toReal = ∑ i, ∑' a, ‖f a i‖ ^ p.toReal :=
          Finset.sum_congr rfl fun i _ ↦ norm_rpow_eq_tsum hr _
      _ = ∑' a, ∑ i, ‖f a i‖ ^ p.toReal :=
          (Summable.tsum_finsetSum fun i _ ↦ (lp.memℓp (g i)).summable hr).symm
      _ = ∑' a, ‖f a‖ ^ p.toReal := tsum_congr fun a ↦ (PiLp.norm_rpow_eq_sum hr (f a)).symm
      _ = ‖f‖ ^ p.toReal := (lp.norm_rpow_eq_tsum hr f).symm
    rw [PiLp.norm_eq_sum hr, hpow, ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hr.ne',
      Real.rpow_one]

/-- Coordinatewise evaluation identifies {lean}`lp (fun a ↦ PiLp p (E a)) p` linear-isometrically
with {lean}`PiLp p (fun i ↦ lp (fun a ↦ E a i) p)` for $`1 \le p \le \infty` on a finite index type
{lean}`ι`. -/
def piLpEquiv : lp (fun a ↦ PiLp p (E a)) p ≃ₗᵢ[𝕜] PiLp p (fun i ↦ lp (fun a ↦ E a i) p) where
  toFun f := WithLp.toLp p fun i ↦ ⟨fun a ↦ f a i, (lp.memℓp f).eval_piLp i⟩
  invFun g := ⟨fun a ↦ WithLp.toLp p fun i ↦ g i a, Memℓp.of_eval_piLp fun i ↦ lp.memℓp (g i)⟩
  map_add' _ _ := by ext i a; simp
  map_smul' _ _ := by ext i a; simp
  left_inv _ := by ext a i; simp
  right_inv _ := by ext i a; simp
  norm_map' := norm_toLp_eval_eq p E

variable {p 𝕜 E}

/-- Coordinatewise evaluation of {name}`lp.piLpEquiv`. -/
@[simp] theorem piLpEquiv_apply (f : lp (fun a ↦ PiLp p (E a)) p) (i : ι) (a : α) :
    piLpEquiv p 𝕜 E f i a = f a i := (rfl)

/-- Coordinatewise evaluation of {lean}`(lp.piLpEquiv p 𝕜 E).symm`. -/
@[simp] theorem piLpEquiv_symm_apply (g : PiLp p (fun i ↦ lp (fun a ↦ E a i) p)) (a : α) (i : ι) :
    (piLpEquiv p 𝕜 E).symm g a i = g i a := (rfl)

/-- On {name}`lp.single` $`p`, $`a`, $`v`, the {lean}`i`-th coordinate of {name}`lp.piLpEquiv` is
{name}`lp.single` $`p`, $`a`, $`v(i)`. -/
@[simp] theorem piLpEquiv_single_apply [DecidableEq α] (a : α) (v : PiLp p (E a)) (i : ι) :
    piLpEquiv p 𝕜 E (lp.single p a v) i = lp.single p a (v i) := by
  ext b; rcases eq_or_ne b a with rfl | hba <;> simp [*]

/-- {name}`lp.piLpEquiv` interchanges {name}`lp.single` and {name}`PiLp.single`. -/
@[simp] theorem piLpEquiv_single_single [DecidableEq α] [DecidableEq ι] (a : α) (j : ι)
    (x : E a j) : piLpEquiv p 𝕜 E (lp.single p a (PiLp.single p j x)) =
      PiLp.single p j (lp.single p a x) := by
  ext i : 1; rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- On {name}`PiLp.single` $`p`, $`j`, $`g`, {lean}`(lp.piLpEquiv p 𝕜 E).symm` evaluates at
{lean}`a` to {lean}`PiLp.single p j (g a)`. -/
@[simp] theorem piLpEquiv_symm_single_apply [DecidableEq ι] (j : ι) (g : lp (fun a ↦ E a j) p)
    (a : α) : (piLpEquiv p 𝕜 E).symm (PiLp.single p j g) a = PiLp.single p j (g a) := by
  ext i; rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- {lean}`(lp.piLpEquiv p 𝕜 E).symm` interchanges {name}`PiLp.single` and {name}`lp.single`. -/
@[simp] theorem piLpEquiv_symm_single_single [DecidableEq α] [DecidableEq ι] (j : ι) (a : α)
    (x : E a j) : (piLpEquiv p 𝕜 E).symm (PiLp.single p j (lp.single p a x)) =
      lp.single p a (PiLp.single p j x) :=
  (piLpEquiv p 𝕜 E).symm_apply_eq.mpr (piLpEquiv_single_single (𝕜 := 𝕜) a j x).symm

end lp
