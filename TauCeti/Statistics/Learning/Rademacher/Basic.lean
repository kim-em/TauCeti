/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Statistics.Learning.Risk.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Empirical Rademacher complexity, contraction and Massart's lemma

For an indexed class $`f : T \to Z \to \mathbb{R}` and a sample $`z : \operatorname{Fin}(n) \to Z`,
the empirical Rademacher complexity is the average over the $`2^n` sign vectors
$`\sigma : \operatorname{Fin}(n) \to \operatorname{Bool}` of
$`\sup_t n^{-1} \sum_i \operatorname{labelSign}(\sigma(i)) \, f(t, z(i))`. It is valued in
{name}`EReal`: the empty class has complexity {lean}`(⊥ : EReal)`, and a supremum that is unbounded
above contributes {lean}`(⊤ : EReal)`.

## Main definitions

* {forward_lean}`TauCeti.empiricalRademacherComplexity f z`: the empirical Rademacher complexity.

## Main results

* {forward}`TauCeti.empiricalRademacherComplexity_of_isEmpty`,
  {forward}`TauCeti.empiricalRademacherComplexity_of_unique`,
  {forward}`TauCeti.empiricalRademacherComplexity_of_sample_empty`: the
  empty class has complexity {lean}`(⊥ : EReal)`; a one-member class, and a nonempty class on the
  empty sample, have complexity $`0`.
* {forward}`TauCeti.sum_iSup_add_sum_labelSign_mul_le`,
  {forward}`TauCeti.sum_iSup_sum_labelSign_mul_le`: the comparison principle for Rademacher sums,
  with and without an offset. If each coordinate of one family of vectors has increments bounded by
  the absolute increments of the same coordinate of another, then the summed Rademacher suprema of
  the first are at most those of the second.
* {forward}`TauCeti.empiricalRademacherComplexity_comp_le`: the contraction inequality. Composing
  the class with maps $`\varphi w` that are $`L`-Lipschitz multiplies the complexity by at most
  $`L`; no condition $`\varphi w 0 = 0` is needed.
* {forward}`TauCeti.sum_exp_sum_labelSign_mul_le`: the exponential moment of a Rademacher sum,
  $`\sum_\sigma \exp(\sum_i \sigma(i) x(i)) \le 2^{|\iota|} \exp(\sum_i x(i)^2 / 2)` over sign
  vectors $`\sigma : \iota \to \operatorname{Bool}`.
* {forward}`TauCeti.empiricalRademacherComplexity_le_massart`: Massart's lemma. A finite class whose
  vectors of values on the sample have Euclidean norm at most $`r` has complexity at most
  $`r \sqrt{2 \log |T|} / n`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, _Foundations of Machine Learning_, 2nd ed., MIT
  Press, 2018: Def. 3.1 (p. 30), Thm. 3.7 (Massart's lemma, p. 35), Lemma 5.7 (Talagrand's
  contraction lemma, p. 93).
* V. Koltchinskii, *Oracle Inequalities in Empirical Risk Minimization and Sparse Recovery
  Problems*, Springer, 2011, Thm. 2.2 (p. 20).

The contraction inequality is adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Learning/Generalization/Contraction.lean:
the one-coordinate step
{forward (full := TauCeti.sum_bool_iSup_add_labelSign_mul_le)}`sum_bool_iSup_add_labelSign_mul_le`
from the source's Lipschitz lemma for sums of two suprema, and the comparison principle
{forward (full := TauCeti.sum_iSup_add_sum_labelSign_mul_le)}`sum_iSup_add_sum_labelSign_mul_le`
(through which
{forward (full := TauCeti.empiricalRademacherComplexity_comp_le)}`empiricalRademacherComplexity_comp_le`
is proved) from the source's Rademacher comparison lemma for suprema, with the induction recast over
$`n`; both here for arbitrary classes with suprema in {name}`EReal`.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-! ### The definition -/

/-- The empirical Rademacher complexity $`E_\sigma \sup_t n^{-1} \sum_i \sigma_i f(t, z(i))` of an
indexed class $`f : T \to Z \to \mathbb{R}` on a sample {lean}`z : Fin n → Z`: the average over the
$`2^n` sign vectors $`\sigma : \operatorname{Fin}(n) \to \operatorname{Bool}`, with signs
$`\operatorname{labelSign}(\sigma(i))`. It is valued in {name}`EReal`; it is {lean}`(⊥ : EReal)` for
an empty class, and {lean}`(⊤ : EReal)` as soon as one of the suprema is unbounded above. -/
def empiricalRademacherComplexity (f : T → Z → ℝ) (z : Fin n → Z) : EReal :=
  (((2 : ℝ) ^ n)⁻¹ : ℝ) *
    ∑ σ : Fin n → Bool, ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)

/-- The defining formula of {name}`empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_def (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity f z = (((2 : ℝ) ^ n)⁻¹ : ℝ) *
      ∑ σ : Fin n → Bool, ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
  (rfl)

/-- The empty class has empirical Rademacher complexity {lean}`(⊥ : EReal)`. -/
@[simp]
theorem empiricalRademacherComplexity_of_isEmpty [IsEmpty T] (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity f z = ⊥ := by
  rw [empiricalRademacherComplexity_def]
  simp only [iSup_of_empty]
  rw [Fintype.sum_eq_add_sum_compl (fun _ => true), EReal.bot_add]
  exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))

/-- A one-member class has empirical Rademacher complexity $`0`: a fixed Rademacher sum averages
to $`0`. -/
@[simp]
theorem empiricalRademacherComplexity_of_unique [Unique T] (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity f z = 0 := by
  have h : ∑ σ : Fin n → Bool, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f default (z i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [← Finset.sum_mul, sum_labelSign_apply]
  rw [empiricalRademacherComplexity_def]
  simp only [iSup_unique]
  rw [← EReal.coe_finsetSum, h, EReal.coe_zero, mul_zero]

/-- On the empty sample a nonempty class has empirical Rademacher complexity $`0`. -/
@[simp]
theorem empiricalRademacherComplexity_of_sample_empty [Nonempty T] (f : T → Z → ℝ)
    (z : Fin 0 → Z) : empiricalRademacherComplexity f z = 0 := by
  simp [empiricalRademacherComplexity_def]

/-! ### Contraction -/

/-- The one-coordinate comparison step: if the increments of {lean}`u` are bounded by the absolute
increments of {lean}`v`, then replacing {lean}`u` by {lean}`v` in $`a(t) + s\,u(t)` does not
decrease the sum over both signs $`s = \pm1` of the suprema over $`t`. -/
theorem sum_bool_iSup_add_labelSign_mul_le (a u v : T → ℝ)
    (h : ∀ s t, u s - u t ≤ |v s - v t|) :
    ∑ b : Bool, ⨆ t, ((a t + labelSign b * u t : ℝ) : EReal) ≤
      ∑ b : Bool, ⨆ t, ((a t + labelSign b * v t : ℝ) : EReal) := by
  simp only [Fintype.sum_bool, labelSign_true, labelSign_false, one_mul, neg_one_mul]
  refine EReal.add_le_of_forall_lt fun x hx y hy => ?_
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hx
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 hy
  refine (add_le_add hs.le ht.le).trans ?_
  rw [← EReal.coe_add]
  rcases le_total (v t) (v s) with hv | hv
  · refine le_trans ?_ (add_le_add (le_iSup _ s) (le_iSup _ t))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [h s t, abs_of_nonneg (sub_nonneg.2 hv)]
  · refine le_trans ?_ (add_le_add (le_iSup _ t) (le_iSup _ s))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [h s t, abs_of_nonpos (sub_nonpos.2 hv)]

/-- The comparison principle for Rademacher sums. Let {lean}`G` and {lean}`G'` be families of
vectors in $`\mathbb{R}^n` indexed by {lean}`T`, such that in each coordinate $`i` the increments
$`G(s, i) - G(t, i)` are at most the absolute increments $`|G'(s, i) - G'(t, i)|`. Then, for every
offset $`a : T \to \mathbb{R}`, the sum over all sign vectors of
$`\sup_t (a(t) + \sum_i \sigma_i G(t, i))` is at most the same sum for {lean}`G'`. -/
theorem sum_iSup_add_sum_labelSign_mul_le (a : T → ℝ) (G G' : T → Fin n → ℝ)
    (h : ∀ i s t, G s i - G t i ≤ |G' s i - G' t i|) :
    ∑ σ : Fin n → Bool, ⨆ t, ((a t + ∑ i, labelSign (σ i) * G t i : ℝ) : EReal) ≤
      ∑ σ : Fin n → Bool, ⨆ t, ((a t + ∑ i, labelSign (σ i) * G' t i : ℝ) : EReal) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsplit (H : T → Fin (n + 1) → ℝ) :
        ∑ σ : Fin (n + 1) → Bool, ⨆ t, ((a t + ∑ i, labelSign (σ i) * H t i : ℝ) : EReal) =
          ∑ ρ : Fin n → Bool, ∑ b : Bool, ⨆ t, (((a t + ∑ i, labelSign (ρ i) * H t i.succ) +
            labelSign b * H t 0 : ℝ) : EReal) := by
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun ρ => Fintype.sum_congr _ _ fun b => ?_
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      congr! 3
      ring
    rw [hsplit G, hsplit G']
    calc ∑ ρ : Fin n → Bool, ∑ b : Bool, ⨆ t, (((a t + ∑ i, labelSign (ρ i) * G t i.succ) +
            labelSign b * G t 0 : ℝ) : EReal)
        ≤ ∑ ρ : Fin n → Bool, ∑ b : Bool, ⨆ t, (((a t + ∑ i, labelSign (ρ i) * G' t i.succ) +
            labelSign b * G t 0 : ℝ) : EReal) := by
          simp only [add_right_comm _ _ (labelSign _ * G _ 0)]
          exact Finset.sum_comm.trans_le ((Finset.sum_le_sum fun b _ =>
            ih (fun t => a t + labelSign b * G t 0) _ _ fun i => h i.succ).trans_eq
              Finset.sum_comm)
      _ ≤ _ := Finset.sum_le_sum fun ρ _ =>
            sum_bool_iSup_add_labelSign_mul_le _ _ _ (h 0)

/-- The comparison principle for Rademacher sums without offset: if in each coordinate $`i` the
increments $`G(s, i) - G(t, i)` are at most the absolute increments $`|G'(s, i) - G'(t, i)|`, then
the sum over all sign vectors of $`\sup_t \sum_i \sigma_i G(t, i)` is at most the same sum for
{lean}`G'`. -/
theorem sum_iSup_sum_labelSign_mul_le (G G' : T → Fin n → ℝ)
    (h : ∀ i s t, G s i - G t i ≤ |G' s i - G' t i|) :
    ∑ σ : Fin n → Bool, ⨆ t, ((∑ i, labelSign (σ i) * G t i : ℝ) : EReal) ≤
      ∑ σ : Fin n → Bool, ⨆ t, ((∑ i, labelSign (σ i) * G' t i : ℝ) : EReal) := by
  simpa using sum_iSup_add_sum_labelSign_mul_le 0 G G' h

/-- *Talagrand's contraction inequality.* If $`\varphi w` is {lean}`L`-Lipschitz for every $`w`, the
class {lean}`fun t w ↦ φ w (f t w)` has empirical Rademacher complexity at most {lean}`L` times that
of {lean}`f`. No condition $`\varphi w 0 = 0` is needed for this signed complexity. -/
theorem empiricalRademacherComplexity_comp_le (f : T → Z → ℝ) (φ : Z → ℝ → ℝ) (L : NNReal)
    (hφ : ∀ w, LipschitzWith L (φ w)) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ φ w (f t w)) z ≤
      ((L : ℝ) : EReal) * empiricalRademacherComplexity f z := by
  -- the factor `n⁻¹` moves inside the Rademacher sum
  have hscale (c : ℝ) (σ : Fin n → Bool) (x : Fin n → ℝ) :
      c * ∑ i, labelSign (σ i) * x i = ∑ i, labelSign (σ i) * (c * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  -- the comparison principle for the scaled values of `φ ∘ f` and of `L • f`
  have hcomp := sum_iSup_sum_labelSign_mul_le (fun t i => (n : ℝ)⁻¹ * φ (z i) (f t (z i)))
    (fun t i => (n : ℝ)⁻¹ * (L * f t (z i))) fun i s t => by
      have h1 := (hφ (z i)).dist_le_mul (f s (z i)) (f t (z i))
      rw [Real.dist_eq, Real.dist_eq] at h1
      calc (n : ℝ)⁻¹ * φ (z i) (f s (z i)) - (n : ℝ)⁻¹ * φ (z i) (f t (z i))
          ≤ (n : ℝ)⁻¹ * (L * |f s (z i) - f t (z i)|) := by
            rw [← mul_sub]
            gcongr
            exact (le_abs_self _).trans h1
        _ = |(n : ℝ)⁻¹ * (L * f s (z i)) - (n : ℝ)⁻¹ * (L * f t (z i))| := by
            simp [← mul_sub, abs_mul]
  -- the factor `L` comes out of each supremum
  have hL (σ : Fin n → Bool) :
      ⨆ t, ((∑ i, labelSign (σ i) * ((n : ℝ)⁻¹ * (L * f t (z i))) : ℝ) : EReal) ≤
        ((L : ℝ) : EReal) * ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
    iSup_le fun t => by
      have hsum : ∑ i, labelSign (σ i) * ((n : ℝ)⁻¹ * (L * f t (z i))) =
          L * ((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) := by
        rw [hscale, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left
        (le_iSup (fun t => (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)) t)
        (EReal.coe_nonneg.2 L.coe_nonneg)
  calc empiricalRademacherComplexity (fun t w ↦ φ w (f t w)) z
      = (((2 : ℝ) ^ n)⁻¹ : ℝ) * ∑ σ : Fin n → Bool,
          ⨆ t, ((∑ i, labelSign (σ i) * ((n : ℝ)⁻¹ * φ (z i) (f t (z i))) : ℝ) : EReal) := by
        simp only [empiricalRademacherComplexity_def, hscale]
    _ ≤ (((2 : ℝ) ^ n)⁻¹ : ℝ) * ∑ σ : Fin n → Bool, ((L : ℝ) : EReal) *
          ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left (hcomp.trans (Finset.sum_le_sum fun σ _ => hL σ))
          (EReal.coe_nonneg.2 (by positivity))
    _ = ((L : ℝ) : EReal) * empiricalRademacherComplexity f z := by
        rw [empiricalRademacherComplexity_def, ← EReal.mul_sum_of_nonneg_of_ne_top
          (EReal.coe_nonneg.2 L.coe_nonneg) (EReal.coe_ne_top _)]
        exact mul_left_comm _ _ _

/-! ### Massart's lemma -/

/-- The exponential moment of a Rademacher sum: summed over all sign vectors
$`\sigma : \iota \to \operatorname{Bool}`, $`\exp(\sum_i \sigma_i x(i))` is at most
$`2^{|\iota|} \exp(\sum_i x(i)^2 / 2)`, since each coordinate contributes
$`2 \cosh(x(i)) \le 2 \exp(x(i)^2 / 2)`. -/
theorem sum_exp_sum_labelSign_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ∑ σ : ι → Bool, Real.exp (∑ i, labelSign (σ i) * x i) ≤
      2 ^ Fintype.card ι * Real.exp (∑ i, x i ^ 2 / 2) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun i b => Real.exp (labelSign b * x i))]
  have hcosh (y : ℝ) : ∑ b : Bool, Real.exp (labelSign b * y) = 2 * Real.cosh y := by
    simp only [Fintype.sum_bool, labelSign_true, labelSign_false, one_mul, neg_one_mul,
      Real.cosh_eq]
    ring
  simp_rw [hcosh]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
    mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) zero_le_two

/-- The exponential-moment step of Massart's lemma: for a selection {lean}`τ` of a member of a
finite class for each sign vector, and every real $`\lambda`,
$`\lambda E \le \log |T| + \lambda^2 r^2 / 2`, where $`E` is the average over the sign vectors of
the Rademacher sum of the selected member. -/
private theorem mul_inv_two_pow_mul_sum_le [Fintype T] (a : T → Fin n → ℝ)
    (τ : (Fin n → Bool) → T) {r : ℝ} (hr : ∀ t, ∑ i, a t i ^ 2 ≤ r ^ 2) (l : ℝ) :
    l * (((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * a (τ σ) i) ≤
      Real.log (Fintype.card T) + l ^ 2 * r ^ 2 / 2 := by
  have hT : Nonempty T := ⟨τ fun _ => true⟩
  set w : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hw : ∑ _σ : Fin n → Bool, w = 1 := by simp [w]
  have hJ := (convexOn_exp.map_sum_le (t := univ) (w := fun _ => w)
    (p := fun σ => l * ∑ i, labelSign (σ i) * a (τ σ) i) (fun _ _ => by positivity) hw
    fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hbound : ∑ σ : Fin n → Bool, w * Real.exp (l * ∑ i, labelSign (σ i) * a (τ σ) i) ≤
      Fintype.card T * Real.exp (l ^ 2 * r ^ 2 / 2) := by
    calc _ ≤ ∑ σ : Fin n → Bool, w * ∑ t, Real.exp (l * ∑ i, labelSign (σ i) * a t i) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun t => Real.exp (l * ∑ i, labelSign (σ i) * a t i))
            (fun _ _ => by positivity) (Finset.mem_univ _)) (by positivity)
      _ = ∑ t, w * ∑ σ : Fin n → Bool, Real.exp (∑ i, labelSign (σ i) * (l * a t i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_left_comm (labelSign _) l]
      _ ≤ ∑ _t : T, Real.exp (l ^ 2 * r ^ 2 / 2) := Finset.sum_le_sum fun t _ => by
          have hquad : ∑ i, (l * a t i) ^ 2 / 2 ≤ l ^ 2 * r ^ 2 / 2 := by
            calc ∑ i, (l * a t i) ^ 2 / 2 = l ^ 2 * (∑ i, a t i ^ 2) / 2 := by
                   simp [mul_pow, Finset.mul_sum, Finset.sum_div]
              _ ≤ l ^ 2 * r ^ 2 / 2 := by gcongr; exact hr t
          refine (mul_le_mul_of_nonneg_left (sum_exp_sum_labelSign_mul_le _) (by positivity)).trans
            ?_
          simpa [w, Fintype.card_fin, ← mul_assoc] using Real.exp_le_exp.2 hquad
      _ = _ := by simp
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hpos]
  refine (Real.exp_le_exp.2 (le_of_eq ?_)).trans (hJ.trans hbound)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Massart's lemma for an arbitrary selection: if every member of a finite class has Euclidean norm
$`\sqrt{\sum_i a(t, i)^2}` at most {lean}`r`, then for every choice $`\tau \sigma` of a member for
each sign vector the average over the sign vectors of $`\sum_i \sigma_i a(\tau(\sigma), i)` is at
most $`r \sqrt{2 \log |T|}`. -/
theorem inv_two_pow_mul_sum_sum_labelSign_mul_le [Fintype T] (a : T → Fin n → ℝ)
    (τ : (Fin n → Bool) → T) {r : ℝ} (hr : ∀ t, √(∑ i, a t i ^ 2) ≤ r) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * a (τ σ) i ≤
      r * √(2 * Real.log (Fintype.card T)) := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans (hr (τ fun _ => true))
  have hr2 : ∀ t, ∑ i, a t i ^ 2 ≤ r ^ 2 := fun t => (Real.sqrt_le_left hr0).1 (hr t)
  have hT : Nonempty T := ⟨τ fun _ => true⟩
  have hlog : 0 ≤ Real.log (Fintype.card T) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  -- optimising the exponential-moment step over `λ` gives `√(2 r² log |T|)`
  have h := (le_sqrt_two_mul_iff_forall_mul_le hlog (sq_nonneg r)).2 fun l _ =>
    (mul_inv_two_pow_mul_sum_le a τ hr2 l).trans_eq (by ring)
  rwa [mul_comm 2 (r ^ 2), mul_assoc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0] at h

/-- *Massart's lemma.* A finite class whose vectors of values on the sample have Euclidean norm
$`\sqrt{\sum_i f(t, z(i))^2}` at most {lean}`r` has empirical Rademacher complexity at most
$`r \sqrt{2 \log |T|} / n` (both sides are $`0` for $`n = 0` and a nonempty class, and the left side
is {lean}`(⊥ : EReal)` for the empty class). -/
theorem empiricalRademacherComplexity_le_massart [Fintype T] (f : T → Z → ℝ) (z : Fin n → Z)
    (r : ℝ) (hr : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ r) :
    empiricalRademacherComplexity f z ≤
      ((r * √(2 * Real.log (Fintype.card T)) / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr _ =>
    choose τ hτ using fun σ : Fin n → Bool =>
      Finite.exists_max fun t => (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)
    have hsup (σ : Fin n → Bool) : ⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) :
        EReal) = (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f (τ σ) (z i) : ℝ) : EReal) :=
      le_antisymm (iSup_le fun t => EReal.coe_le_coe_iff.2 (hτ σ t)) (le_iSup_of_le (τ σ) le_rfl)
    rw [empiricalRademacherComplexity_def]
    simp_rw [hsup]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    -- the factor `n⁻¹` comes out of the average over the sign vectors
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ σ, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f (τ σ) (z i)
        = (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * f (τ σ) (z i)) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (n : ℝ)⁻¹ * (r * √(2 * Real.log (Fintype.card T))) := mul_le_mul_of_nonneg_left
          (inv_two_pow_mul_sum_sum_labelSign_mul_le (fun t i => f t (z i)) τ hr) (by positivity)
      _ = r * √(2 * Real.log (Fintype.card T)) / n := by ring

end TauCeti
