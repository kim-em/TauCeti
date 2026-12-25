/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.ApproximationClass
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.WeightedIndex
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.DiophantineApproximation.Roth.ValueBounds
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.MvPolynomial.Abv.Taylor
import scripts.DocRoles

set_option doc.verso true

/-!
# The key inequality of Roth's theorem over a number field

Let $`K` be a number field, $`F` a field extension of $`K`, and fix finite sets $`\mathrm{Sinf}` of
infinite places and $`\mathrm{Sfin}` of finite places of $`K`, and at each such place $`v` an
absolute value $`w(v)` of $`F` lying over $`v`. Let $`Q` be a polynomial over $`K` in variables
indexed by $`\iota`, with partial degrees $`\operatorname{degreeOf}(j, Q) \le d(j)`, and let
$`\beta : \iota \to K` be a point with $`Q(\beta) \ne 0`. Suppose that at every place $`v` of
$`\mathrm{Sinf}` and $`\mathrm{Sfin}` the image of $`Q` over $`F` has weighted index at least $`t`,
with the weights $`d`, at a point $`(\alpha j v)_j` of targets in $`F`, and that every coordinate
$`\beta j` is close to its target there: its local approximation factor
$`\min(1, w(v)(\beta(j) - \alpha(j, v)))^{\operatorname{mult}}` is at most
$`H(\beta j)^{-\theta v}`, where $`H` is the relative height. If $`D \le d j h(\beta j)` for every
$`j`, then

```
t D ∑ v, θ v ≤ h(Q) + ∑ j, d j h(β j) + 2 ∑ j, d j ∑ v, mult v log (2 max(w v (α j v), 1))
              + 2 [K : ℚ] ∑ j, log (d j + 1)
```

in relative logarithmic heights
({forward}`NumberField.mul_mul_sum_le_logHeight_add_of_le_weightedIndex`). This is Bombieri–Gubler's
comparison of an upper bound for $`Q(\beta)` at every place with the product formula, Steps III–V of
the proof of Theorem 6.4.1. At a place of $`\mathrm{Sinf}` or $`\mathrm{Sfin}` the value $`Q(\beta)`
is bounded through the Taylor expansion of $`Q` at the target point, where only multi-indices of
weight at least $`t` survive; at every other place it is bounded trivially. Both bounds carry the
local factor of the coefficients of $`Q` and the factors $`\max (v (\beta j), 1)^d j`, so their
product over all places is $`H(Q) \prod_j H(\beta(j))^{d(j)}` by the product formula, and no height
is charged twice.

In Roth's proof the polynomial $`Q` is a Hasse derivative of an auxiliary polynomial $`P` with a
large index at the targets, chosen not to vanish at $`\beta` and of order the index of $`P` at
$`\beta`. {forward}`NumberField.mul_mul_sum_le_logHeight_add_of_weightedIndex_le` states the
inequality for $`P` itself: if $`P` has index at least $`t` at the targets and at most $`s` at
$`\beta`, then $`t - s` takes the place of $`t`, at the cost of
$`[K : \mathbb{Q}] \log 2 \sum_j d(j)` in the height.

With $`\theta v = \kappa c v / N` for an approximation class $`c` of side $`1 / N`, the sum
$`\sum_v \theta(v)` is at least $`(1 - |S| / N) \kappa`, while $`t` is close to half the number of
variables and the remaining terms are small against $`D`; for $`\kappa > 2` this is the
contradiction that proves Roth's theorem.

## Main results

* {forward}`NumberField.mul_mul_sum_le_logHeight_add_of_le_weightedIndex`: the key inequality for a
  polynomial that does not vanish at $`\beta`.
* {forward}`NumberField.mul_mul_sum_le_logHeight_add_of_weightedIndex_le`: the key inequality for a
  polynomial of index at most $`s` at $`\beta`.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press
  (2006), Theorem 6.4.1, Steps III–V of the proof.
-/

public section

open Finset Real Height Module MvPolynomial
open scoped NNReal

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-! ### The multiplication table of the coefficients and the monomials -/

section Table

variable {Q : MvPolynomial ι K} {d : ι → ℕ} {β : ι → K}

/-- The local sup norm of the multiplication table $`(c_s \prod_j \beta(j)^{e(j)})_{s, e}`, with
$`s` running over the monomials of {lean}`Q` and $`e \le d`, is at least the largest coefficient of
{lean}`Q` times {lean}`∏ j, max (v (β j), 1) ^ d j`. -/
private theorem iSup_coeff_mul_prod_le (v : AbsoluteValue K ℝ) :
    (⨆ s : Q.support, v (Q.coeff s)) * ∏ j, max (v (β j)) 1 ^ d j ≤
      ⨆ p : Q.support × (∀ j, Fin (d j + 1)), v (Q.coeff p.1 * ∏ j, β j ^ (p.2 j : ℕ)) := by
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun s : Q.support ↦ Q.coeff s)
    (fun e : ∀ j, Fin (d j + 1) ↦ ∏ j, β j ^ (e j : ℕ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  simp_rw [map_prod]
  rw [Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass v (x := fun j (k : Fin (d j + 1)) ↦
    β j ^ (k : ℕ))]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  rcases le_total (v (β j)) 1 with h | h
  · rw [max_eq_right h, one_pow]
    exact Finite.le_ciSup_of_le 0 (by simp)
  · rw [max_eq_left h]
    exact Finite.le_ciSup_of_le (Fin.last (d j)) (by simp [map_pow])

variable [Height.AdmissibleAbsValues K]

/-- The multiplication table $`(c_s \prod_j \beta(j)^{e(j)})_{s, e}` of the coefficients of
$`Q \ne 0` and the monomials $`e \le d` at {lean}`β` has height $`H(Q) \prod_j H(\beta(j))^{d(j)}`.
-/
private theorem mulHeight_coeff_mul_prod (hQ : Q ≠ 0) :
    mulHeight (fun p : Q.support × (∀ j, Fin (d j + 1)) ↦ Q.coeff p.1 * ∏ j, β j ^ (p.2 j : ℕ)) =
      Q.mulHeight * ∏ j, mulHeight₁ (β j) ^ d j := by
  obtain ⟨s, hs⟩ := support_nonempty.2 hQ
  have hc : (fun s : Q.support ↦ Q.coeff s) ≠ 0 :=
    Function.ne_iff.2 ⟨⟨s, hs⟩, mem_support_iff.1 hs⟩
  have hpow (j : ι) : (fun k : Fin (d j + 1) ↦ β j ^ (k : ℕ)) ≠ 0 :=
    Function.ne_iff.2 ⟨0, by simp⟩
  have hm : (fun e : ∀ j, Fin (d j + 1) ↦ ∏ j, β j ^ (e j : ℕ)) ≠ 0 :=
    Function.ne_iff.2 ⟨0, by simp⟩
  rw [mulHeight_fun_mul_eq hc hm, mulHeight_fun_prod_eq hpow, ← mulHeight_eq_support]
  simp_rw [mulHeight_pow_range]

end Table

/-! ### The local bounds -/

section Local

variable {F : Type*} [Field F] [Algebra K F]

/-- If $`\min 1 (w (\beta j - a j))^n \le H(\beta j)^{-\theta}` for every $`j`, with
$`D \le d j h(\beta j)`, then every multi-index $`\mu \le d` of weight {lean}`∑ j, μ j / d j ≥ t`
has
$`\prod_j w(\beta(j) - a(j))^{\mu(j)} \le \prod_j (2 \max(v(\beta(j)), 1) \max(w(a(j)), 1))^{d(j)} \cdot \exp(-(\theta / n) t D)`.
-/
private theorem prod_apply_sub_pow_le [NumberField K] {v : AbsoluteValue K ℝ}
    {w : AbsoluteValue F ℝ} [w.LiesOver v] {n : ℕ} (hn : 0 < n) {d : ι → ℕ} {β : ι → K}
    {a : ι → F} {θ t D : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j))
    (hβ : ∀ j, min 1 (w (algebraMap K F (β j) - a j)) ^ n ≤ mulHeight₁ (β j) ^ (-θ))
    {μ : ι →₀ ℕ} (hμd : ∀ j, μ j ≤ d j) (hμt : t ≤ ∑ j, (μ j : ℝ) / d j) :
    ∏ j, w (algebraMap K F (β j) - a j) ^ μ j ≤
      (∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j) * exp (-(θ / n * (t * D))) := by
  set u : ι → ℝ := fun j ↦ w (algebraMap K F (β j) - a j)
  have hu (j : ι) : 0 ≤ u j := w.nonneg _
  -- The part of `u j` above `1` is at most `2 max (v (β j), 1) max (w (a j), 1)`.
  have hmax (j : ι) : max 1 (u j) ^ μ j ≤ (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j := by
    have hβj : w (algebraMap K F (β j)) = v (β j) := AbsoluteValue.LiesOver.apply_algebraMap v _
    have h₁ : u j ≤ 2 * max (v (β j)) 1 * max (w (a j)) 1 := by
      have := (w.sub_le_add (algebraMap K F (β j)) (a j)).trans_eq (by rw [hβj])
      nlinarith [le_max_left (v (β j)) 1, le_max_right (v (β j)) 1, le_max_left (w (a j)) 1,
        le_max_right (w (a j)) 1, w.nonneg (a j), v.nonneg (β j)]
    have h₂ : 1 ≤ 2 * max (v (β j)) 1 * max (w (a j)) 1 := by
      nlinarith [le_max_right (v (β j)) 1, le_max_right (w (a j)) 1]
    exact (pow_le_pow_right₀ (le_max_left _ _) (hμd j)).trans
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le h₂ h₁) _)
  -- The part of `u j` below `1` is at most `H(β j) ^ (-θ / n)`.
  have hmin (j : ι) : min 1 (u j) ^ μ j ≤ exp (-(θ / n) * (μ j * logHeight₁ (β j))) := by
    have hH := mulHeight₁_pos (β j)
    have h₀ : 0 ≤ min 1 (u j) := le_min zero_le_one (hu j)
    have h₁ : min 1 (u j) ≤ mulHeight₁ (β j) ^ (-θ / n) := by
      calc min 1 (u j) = (min 1 (u j) ^ n) ^ ((n : ℝ)⁻¹) :=
            (pow_rpow_inv_natCast h₀ hn.ne').symm
        _ ≤ (mulHeight₁ (β j) ^ (-θ)) ^ ((n : ℝ)⁻¹) :=
            rpow_le_rpow (pow_nonneg h₀ _) (hβ j) (by positivity)
        _ = mulHeight₁ (β j) ^ (-θ / n) := by rw [← rpow_mul hH.le, div_eq_mul_inv]
    refine (pow_le_pow_left₀ h₀ h₁ _).trans_eq ?_
    rw [← rpow_natCast, ← rpow_mul hH.le, rpow_def_of_pos hH, logHeight₁_eq_log_mulHeight₁]
    ring_nf
  have hsum := TauCeti.mul_le_sum_mul_of_le_sum_div hD hDβ hμd hμt
  calc ∏ j, u j ^ μ j = (∏ j, min 1 (u j) ^ μ j) * ∏ j, max 1 (u j) ^ μ j := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [← mul_pow, min_mul_max, one_mul]
    _ ≤ exp (∑ j, -(θ / n) * (μ j * logHeight₁ (β j))) *
          ∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j := by
        rw [exp_sum]
        exact mul_le_mul (prod_le_prod₀ (fun j _ ↦ pow_nonneg (le_min zero_le_one (hu j)) _)
          fun j _ ↦ hmin j) (prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ hmax j)
          (by positivity) (by positivity)
    _ ≤ exp (-(θ / n * (t * D))) * ∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j := by
        refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ θ / n)
        rw [← mul_sum]
        linarith
    _ = _ := mul_comm _ _

variable [NumberField K] {v : AbsoluteValue K ℝ} {w : AbsoluteValue F ℝ} [w.LiesOver v] {n : ℕ}
  {Q : MvPolynomial ι K} {d : ι → ℕ} {a : ι → F} {t : ℝ} {β : ι → K} {θ D : ℝ}

/-- *The value of {lean}`Q` at {lean}`β` at a place of $`S`.* If the image of {lean}`Q` over
{lean}`F` has weighted index at least {lean}`t` at {lean}`a`, and {lean}`β` approximates {lean}`a`
at {lean}`w` as in {name}`prod_apply_sub_pow_le`, then $`v (Q(\beta))` is at most the largest
coefficient of {lean}`Q` times {lean}`∏ j, max (v (β j), 1) ^ d j`, times
$`(\prod_j (d(j) + 1))^2 (\prod_j (2 \max(w(a(j)), 1))^{d(j)})^2 \cdot \exp(-(\theta / n) t D)`. -/
private theorem apply_eval_le_of_liesOver (hn : 0 < n) (hd : ∀ j, Q.degreeOf j ≤ d j)
    (ht : ENNReal.ofReal t ≤ weightedIndex d a (Q.map (algebraMap K F))) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j))
    (hβ : ∀ j, min 1 (w (algebraMap K F (β j) - a j)) ^ n ≤ mulHeight₁ (β j) ^ (-θ)) :
    v (eval β Q) ≤ ((⨆ s : Q.support, v (Q.coeff s)) * ∏ j, max (v (β j)) 1 ^ d j) *
      ((∏ j, ((d j : ℝ) + 1)) ^ 2 *
        ((∏ j, (2 * max (w (a j)) 1) ^ d j) ^ 2 * exp (-(θ / n * (t * D))))) := by
  refine (AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex w v hd
    (abv_coeff_le_iSup_support v Q) ht β (by positivity)
    fun μ hμd hμt ↦ prod_apply_sub_pow_le (v := v) hn hθ hD hDβ hβ hμd hμt).trans_eq ?_
  simp only [mul_pow, prod_mul_distrib]
  ring

/-- *The value of {lean}`Q` at {lean}`β` at a nonarchimedean place of $`S`*, as
{name}`apply_eval_le_of_liesOver` without the factor {lean}`(∏ j, (d j + 1)) ^ 2`. -/
private theorem apply_eval_le_of_liesOver_of_isNonarchimedean (hw : IsNonarchimedean w)
    (hn : 0 < n) (hd : ∀ j, Q.degreeOf j ≤ d j)
    (ht : ENNReal.ofReal t ≤ weightedIndex d a (Q.map (algebraMap K F))) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j))
    (hβ : ∀ j, min 1 (w (algebraMap K F (β j) - a j)) ^ n ≤ mulHeight₁ (β j) ^ (-θ)) :
    v (eval β Q) ≤ ((⨆ s : Q.support, v (Q.coeff s)) * ∏ j, max (v (β j)) 1 ^ d j) *
      ((∏ j, (2 * max (w (a j)) 1) ^ d j) ^ 2 * exp (-(θ / n * (t * D)))) := by
  refine (AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex_of_isNonarchimedean hw v hd
    (abv_coeff_le_iSup_support v Q) ht β (by positivity)
    fun μ hμd hμt ↦ prod_apply_sub_pow_le (v := v) hn hθ hD hDβ hβ hμd hμt).trans ?_
  have hB : 0 ≤ ⨆ s : Q.support, v (Q.coeff s) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hle : ∏ j, max (w (a j)) 1 ^ d j ≤ ∏ j, (2 * max (w (a j)) 1) ^ d j :=
    prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) one_le_two) _
  calc (⨆ s : Q.support, v (Q.coeff s)) * (∏ j, max (w (a j)) 1 ^ d j) *
        ((∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j) * exp (-(θ / n * (t * D))))
      ≤ (⨆ s : Q.support, v (Q.coeff s)) * (∏ j, (2 * max (w (a j)) 1) ^ d j) *
        ((∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j) * exp (-(θ / n * (t * D)))) := by
        gcongr
    _ = _ := by
        simp only [mul_pow, prod_mul_distrib]
        ring

end Local

/-! ### The product formula -/

section ProductFormula

variable [NumberField K]

/-- The bounds of the key inequality at the places, with a factor {lean}`c` at every infinite place
and a factor $`G(a)` at every place $`a` of {lean}`Sinf` and {lean}`Sfin`, multiply to
$`c^{[K : \mathbb{Q}]} \prod_a G(a)^{\operatorname{weight}}`. -/
private theorem prod_pow_mult_mul_prod_eq {Sinf : Finset (InfinitePlace K)}
    {Sfin : Finset (FinitePlace K)} [DecidablePred (· ∈ Sinf)] [DecidablePred (· ∈ Sfin)] (c : ℝ)
    (G : Sinf ⊕ Sfin → ℝ) :
    (∏ v : InfinitePlace K, (c * if h : v ∈ Sinf then G (.inl ⟨v, h⟩) else 1) ^ v.mult) *
        ∏ v ∈ Sfin, (if h : v ∈ Sfin then G (.inr ⟨v, h⟩) else 1) =
      c ^ finrank ℚ K * ∏ a, G a ^ sPlaceWeight Sinf Sfin a := by
  have hinf : ∏ v : InfinitePlace K, (if h : v ∈ Sinf then G (.inl ⟨v, h⟩) else 1) ^ v.mult =
      ∏ v : Sinf, G (.inl v) ^ v.val.mult := by
    rw [← prod_subset (subset_univ Sinf) fun v _ hv ↦ by simp [hv], ← prod_coe_sort Sinf]
    exact prod_congr rfl fun v _ ↦ by simp [v.property]
  have hfin :
      ∏ v ∈ Sfin, (if h : v ∈ Sfin then G (.inr ⟨v, h⟩) else 1) = ∏ v : Sfin, G (.inr v) := by
    rw [← prod_coe_sort Sfin]
    exact prod_congr rfl fun v _ ↦ by simp [v.property]
  simp_rw [mul_pow, prod_mul_distrib]
  rw [hinf, hfin, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Fintype.prod_sum_type]
  simp only [sPlaceWeight_inl, sPlaceWeight_inr, pow_one]
  ring

end ProductFormula

/-! ### The key inequality -/

variable [NumberField K] {F : Type*} [Field F] [Algebra K F]
  {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
  (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)

omit [Algebra K F] in
/-- The Taylor bound at a selected place, without the monomial count at infinite places. -/
private noncomputable def keyLocalBound (α : ι → AbsoluteValue K ℝ → F) (d : ι → ℕ)
    (θ : Sinf ⊕ Sfin → ℝ) (t D : ℝ) (a : Sinf ⊕ Sfin) : ℝ :=
  (∏ j, (2 * max (w (sPlaceAbsValue Sinf Sfin a)
    (α j (sPlaceAbsValue Sinf Sfin a))) 1) ^ d j) ^ 2 *
      exp (-(θ a / sPlaceWeight Sinf Sfin a * (t * D)))

omit [Algebra K F] in
private theorem keyLocalBound_pos (α : ι → AbsoluteValue K ℝ → F) (d : ι → ℕ)
    (θ : Sinf ⊕ Sfin → ℝ) (t D : ℝ) (a : Sinf ⊕ Sfin) :
    0 < keyLocalBound w α d θ t D a := by
  unfold keyLocalBound
  positivity

omit [Algebra K F] in
private theorem mul_log_keyLocalBound (α : ι → AbsoluteValue K ℝ → F) (d : ι → ℕ)
    (θ : Sinf ⊕ Sfin → ℝ) (t D : ℝ) (a : Sinf ⊕ Sfin) :
    sPlaceWeight Sinf Sfin a * log (keyLocalBound w α d θ t D a) =
      2 * ∑ j, d j * (sPlaceWeight Sinf Sfin a *
        log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α j (sPlaceAbsValue Sinf Sfin a))) 1)) -
        θ a * (t * D) := by
  have hn : (sPlaceWeight Sinf Sfin a : ℝ) ≠ 0 := by
    rcases a with v | v <;> simp [InfinitePlace.mult_ne_zero]
  simp (disch := first | positivity | intro j _; positivity) only [keyLocalBound, log_mul,
    log_exp, log_pow, log_prod]
  simp_rw [mul_left_comm (d _ : ℝ) (sPlaceWeight Sinf Sfin a : ℝ), ← mul_sum]
  field_simp
  push_cast
  ring

omit [Algebra K F] in
private theorem log_mulHeight_mul_pow_mul_prod (Q : MvPolynomial ι K) (d : ι → ℕ) (β : ι → K)
    (α : ι → AbsoluteValue K ℝ → F) (θ : Sinf ⊕ Sfin → ℝ) (t D : ℝ) :
    log ((Q.mulHeight * ∏ j, mulHeight₁ (β j) ^ d j) *
      (((∏ j, ((d j : ℝ) + 1)) ^ 2) ^ finrank ℚ K *
        ∏ a, keyLocalBound w α d θ t D a ^ sPlaceWeight Sinf Sfin a)) =
      Q.logHeight + ∑ j, d j * logHeight₁ (β j) +
        2 * finrank ℚ K * ∑ j, log (d j + 1) +
          ∑ a, sPlaceWeight Sinf Sfin a * log (keyLocalBound w α d θ t D a) := by
  have hQ := Q.mulHeight_pos
  have hG : 0 < ∏ a, keyLocalBound w α d θ t D a ^ sPlaceWeight Sinf Sfin a :=
    prod_pos fun a _ ↦ pow_pos (keyLocalBound_pos w α d θ t D a) _
  simp (disch := first | positivity |
    (intro a _; first | positivity | exact (pow_pos (keyLocalBound_pos w α d θ t D _) _).ne'))
    only [log_mul, log_prod, log_pow,
    ← MvPolynomial.logHeight_eq_log_mulHeight, ← logHeight₁_eq_log_mulHeight₁]
  ring

/-- *The product formula against the local bounds for $`Q(\beta)`.* Under the hypotheses of the key
inequality, $`1` is at most $`H(Q) \prod_j H(\beta(j))^{d(j)}` times
$`(\prod_j (d(j) + 1))^{2 [K : \mathbb{Q}]}` times the product over the places $`v` of {lean}`Sinf`
and {lean}`Sfin` of
$`((\prod_j (2 \max(w(v)(\alpha(j, v)), 1))^{d(j)})^2 \exp(-(\theta(v) / \operatorname{weight}(v)) t D))^{\operatorname{weight}(v)}`.
-/
private theorem one_le_mulHeight_mul_pow_mul_prod
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : ι → AbsoluteValue K ℝ → F) {Q : MvPolynomial ι K} {d : ι → ℕ}
    (hd : ∀ j, Q.degreeOf j ≤ d j) {t : ℝ}
    (ht : ∀ a, ENNReal.ofReal t ≤
      weightedIndex d (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) (Q.map (algebraMap K F)))
    {β : ι → K} (hQβ : eval β Q ≠ 0) {θ : Sinf ⊕ Sfin → ℝ} (hθ : ∀ a, 0 ≤ θ a)
    (hβ : ∀ j a, approxFactor Sinf Sfin w (α j) (β j) a ≤ mulHeight₁ (β j) ^ (-θ a))
    {D : ℝ} (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j)) :
    1 ≤ (Q.mulHeight * ∏ j, mulHeight₁ (β j) ^ d j) *
      (((∏ j, ((d j : ℝ) + 1)) ^ 2) ^ finrank ℚ K *
        ∏ a, keyLocalBound w α d θ t D a ^ sPlaceWeight Sinf Sfin a) := by
  classical
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hQβ (map_zero _)
  rw [← mulHeight_coeff_mul_prod hQ, ← prod_pow_mult_mul_prod_eq]
  have hC : 1 ≤ ∏ j, ((d j : ℝ) + 1) := one_le_prod₀ fun j _ ↦ by simp
  set x := fun p : Q.support × (∀ j, Fin (d j + 1)) ↦ Q.coeff p.1 * ∏ j, β j ^ (p.2 j : ℕ)
    with hx_def
  have hx (v : AbsoluteValue K ℝ) :=
    iSup_coeff_mul_prod_le (Q := Q) (d := d) (β := β) v
  refine one_le_mulHeight_mul_prod_of_apply_le (x := x) hQβ Sfin
    (fun v ↦ (∏ j, ((d j : ℝ) + 1)) ^ 2 *
      if h : v ∈ Sinf then keyLocalBound w α d θ t D (.inl ⟨v, h⟩) else 1)
    (fun v ↦ if h : v ∈ Sfin then keyLocalBound w α d θ t D (.inr ⟨v, h⟩) else 1)
    (fun v ↦ ?_) (fun v hv ↦ ?_)
    fun v _ ↦ ?_
  · by_cases h : v ∈ Sinf
    · have := hwInf v h
      have ht' := ht (.inl ⟨v, h⟩)
      simp only [sPlaceAbsValue_inl] at ht'
      simp only [h, ↓reduceDIte, keyLocalBound, sPlaceAbsValue_inl, sPlaceWeight_inl]
      exact (apply_eval_le_of_liesOver (v := v.val) (w := w v.val) InfinitePlace.mult_pos hd
        ht' (hθ _) hD hDβ fun j ↦ by simpa using hβ j (.inl ⟨v, h⟩)).trans
        ((mul_le_mul_of_nonneg_right (hx v.val) (by positivity)).trans_eq
          (by simp only [hx_def, InfinitePlace.coe_apply]; ring))
    · simp only [h, ↓reduceDIte, mul_one]
      refine (v.val.apply_eval_le hd (abv_coeff_le_iSup_support v.val Q) β).trans ?_
      rw [mul_right_comm]
      refine (mul_le_mul_of_nonneg_right (hx v.val) (by positivity)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero)
        (Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
  · have := hwFin v hv
    have ht' := ht (.inr ⟨v, hv⟩)
    simp only [sPlaceAbsValue_inr] at ht'
    simp only [hv, ↓reduceDIte, keyLocalBound, sPlaceAbsValue_inr, sPlaceWeight_inr]
    have hw : IsNonarchimedean (w v.val) :=
      AbsoluteValue.isNonarchimedean_of_liesOver (u := v.val) v.add_le
    refine (apply_eval_le_of_liesOver_of_isNonarchimedean (v := v.val) hw one_pos hd
      ht' (hθ _) hD hDβ fun j ↦ by simpa using hβ j (.inr ⟨v, hv⟩)).trans
      ((mul_le_mul_of_nonneg_right (hx v.val) (by positivity)).trans_eq
        (by simp only [hx_def, FinitePlace.coe_apply]; ring))
  · have hv' : IsNonarchimedean v.val := v.add_le
    exact (hv'.apply_eval_le hd (abv_coeff_le_iSup_support v.val Q) β).trans (hx v.val)

/-- *The key inequality of Roth's theorem over a number field* (Bombieri–Gubler, Theorem 6.4.1,
Steps III–V of the proof). Let $`w(v)` lie over $`v` at every place of {lean}`Sinf` and
{lean}`Sfin`, and let {lean}`Q` have partial degrees $`\operatorname{degreeOf}(j, Q) \le d(j)` and
its image over {lean}`F` weighted index at least {lean}`t` at the point $`(\alpha j v)_j` of targets
at every such place $`v`. Let $`\beta : \iota \to K` with $`Q(\beta) \ne 0` approximate the targets:
$`\operatorname{approxFactor}(\alpha(j), \beta(j), v) \le H(\beta(j))^{-\theta(v)}` with
$`\theta v \ge 0`, at every place $`v` and for every $`j`. If $`0 \le D \le d j h(\beta j)` for
every $`j`, then, in relative logarithmic heights, $`t D \sum_v \theta(v)` is at most
$`h(Q) + \sum_j d(j) h(\beta(j)) + 2 \sum_j d(j) \sum_v \operatorname{mult}(v) \log(2 \max(w(v)(\alpha(j, v)), 1)) + 2 [K : \mathbb{Q}] \sum_j \log(d(j) + 1)`,
the sum over $`v` running over the places of {lean}`Sinf` and {lean}`Sfin` with weight
$`\operatorname{mult}(v)` at an infinite place and $`1` at a finite one. -/
theorem mul_mul_sum_le_logHeight_add_of_le_weightedIndex
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : ι → AbsoluteValue K ℝ → F) {Q : MvPolynomial ι K} {d : ι → ℕ}
    (hd : ∀ j, Q.degreeOf j ≤ d j) {t : ℝ}
    (ht : ∀ a, ENNReal.ofReal t ≤
      weightedIndex d (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) (Q.map (algebraMap K F)))
    {β : ι → K} (hQβ : eval β Q ≠ 0) {θ : Sinf ⊕ Sfin → ℝ} (hθ : ∀ a, 0 ≤ θ a)
    (hβ : ∀ j a, approxFactor Sinf Sfin w (α j) (β j) a ≤ mulHeight₁ (β j) ^ (-θ a))
    {D : ℝ} (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j)) :
    t * D * ∑ a, θ a ≤ Q.logHeight + ∑ j, d j * logHeight₁ (β j) +
      2 * ∑ j, d j * ∑ a, sPlaceWeight Sinf Sfin a *
        log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α j (sPlaceAbsValue Sinf Sfin a))) 1) +
      2 * finrank ℚ K * ∑ j, log (d j + 1) := by
  have hmain := one_le_mulHeight_mul_pow_mul_prod w hwInf hwFin α hd ht hQβ hθ hβ hD hDβ
  have hlog := log_nonneg hmain
  rw [log_mulHeight_mul_pow_mul_prod w Q d β α θ t D] at hlog
  simp_rw [mul_log_keyLocalBound, sum_sub_distrib, ← mul_sum] at hlog
  rw [sum_comm] at hlog
  simp_rw [← mul_sum] at hlog
  rw [← sum_mul, mul_comm (∑ a, θ a)] at hlog
  linarith


/-- *The key inequality of Roth's theorem over a number field, for the auxiliary polynomial*
(Bombieri–Gubler, Theorem 6.4.1, Steps III–V of the proof). Let $`w(v)` lie over $`v` at every place
of {lean}`Sinf` and {lean}`Sfin`, and let {lean}`P` have partial degrees
$`\operatorname{degreeOf}(j, P) \le d(j)`, its image over {lean}`F` weighted index at least
{lean}`t` at the point $`(\alpha j v)_j` of targets at every such place $`v`, and weighted index at
most {lean}`s` at $`\beta : \iota \to K`. Let {lean}`β` approximate the targets:
$`\operatorname{approxFactor}(\alpha(j), \beta(j), v) \le H(\beta(j))^{-\theta(v)}` with
$`\theta v \ge 0`, at every place $`v` and for every $`j`. If $`0 \le D \le d j h(\beta j)` for
every $`j`, then, in relative logarithmic heights, $`(t - s) D \sum_v \theta(v)` is at most
$`h(P) + [K : \mathbb{Q}] \log 2 \sum_j d(j) + \sum_j d(j) h(\beta(j)) + 2 \sum_j d(j) \sum_v \operatorname{mult}(v) \log(2 \max(w(v)(\alpha(j, v)), 1)) + 2 [K : \mathbb{Q}] \sum_j \log(d(j) + 1)`.
-/
theorem mul_mul_sum_le_logHeight_add_of_weightedIndex_le
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : ι → AbsoluteValue K ℝ → F) {P : MvPolynomial ι K} {d : ι → ℕ}
    (hd : ∀ j, P.degreeOf j ≤ d j) {t : ℝ}
    (ht : ∀ a, ENNReal.ofReal t ≤
      weightedIndex d (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) (P.map (algebraMap K F)))
    {β : ι → K} {s : ℝ≥0} (hs : weightedIndex d β P ≤ s) {θ : Sinf ⊕ Sfin → ℝ}
    (hθ : ∀ a, 0 ≤ θ a)
    (hβ : ∀ j a, approxFactor Sinf Sfin w (α j) (β j) a ≤ mulHeight₁ (β j) ^ (-θ a))
    {D : ℝ} (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j)) :
    (t - s) * D * ∑ a, θ a ≤ P.logHeight + finrank ℚ K * (∑ j, d j) * log 2 +
      ∑ j, d j * logHeight₁ (β j) +
      2 * ∑ j, d j * ∑ a, sPlaceWeight Sinf Sfin a *
        log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α j (sPlaceAbsValue Sinf Sfin a))) 1) +
      2 * finrank ℚ K * ∑ j, log (d j + 1) := by
  -- Choose a Hasse derivative `Q` of `P` of order the index of `P` at `β` with `Q(β) ≠ 0`.
  obtain ⟨μ, hμβ, hμ⟩ := exists_weightedIndex_eq_weight (r := d)
    (mt (weightedIndex_eq_top_of_taylor_eq_zero d) (ne_top_of_le_ne_top ENNReal.coe_ne_top hs))
  have ht' (a : Sinf ⊕ Sfin) : ENNReal.ofReal (t - s) ≤ weightedIndex d
      (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) ((hasseDeriv μ P).map (algebraMap K F)) := by
    have h := weightedIndex_le_weightedIndex_hasseDeriv_add d
      (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) μ (P.map (algebraMap K F))
    rw [hasseDeriv_map, ← hμ] at h
    calc ENNReal.ofReal (t - s) = ENNReal.ofReal t - s := by
          rw [ENNReal.ofReal_sub _ s.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ _ - weightedIndex d β P := tsub_le_tsub (ht a) hs
      _ ≤ _ := tsub_le_iff_right.2 h
  have hkey := mul_mul_sum_le_logHeight_add_of_le_weightedIndex w hwInf hwFin α
    (degreeOf_hasseDeriv_le_of_le hd μ) ht' hμβ hθ hβ hD hDβ
  -- The height of `Q` exceeds that of `P` by at most `[K : ℚ] log 2 ∑ j, d j`.
  have htot : P.totalDegree ≤ ∑ j, d j := by
    refine Finset.sup_le fun m hm ↦ ?_
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact sum_le_sum fun j _ ↦ (monomial_le_degreeOf j hm).trans (hd j)
  have hQ := logHeight_hasseDeriv_le μ P
  rw [totalWeight_eq_finrank] at hQ
  have : (P.totalDegree : ℝ) * log 2 ≤ (∑ j, d j : ℕ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast htot) (log_nonneg one_le_two)
  push_cast at this hkey ⊢
  nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (finrank ℚ K))]

end NumberField
