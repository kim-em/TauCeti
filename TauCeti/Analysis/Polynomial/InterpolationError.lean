/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Polynomial.LebesgueConstant

import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.LinearAlgebra.Lagrange
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrange interpolation error

{forward}`TauCeti.exists_sub_eval_interpolate_eq` proves Cauchy’s remainder formula for Lagrange
interpolation by specializing {name}`TauCeti.exists_sub_eval_eq_hermite` to nodes of multiplicity
one. {forward}`TauCeti.exists_sub_linear_interpolation_eq` is its case of two nodes, written out
explicitly: the error of linear interpolation.

For inexact data, the error splits into the exact interpolation remainder and a polynomial
controlled by the nodal errors and the Lebesgue constant on the reference interval.

## Main results

* {forward}`TauCeti.exists_sub_eval_interpolate_eq`: the interpolation error for distinct nodes.
* {forward}`ContDiffOn.abs_sub_eval_le_of_nodal_error_le`: a uniform bound on a cell for
  interpolation with inexact nodal values.
* {forward}`TauCeti.exists_sub_linear_interpolation_eq`: for distinct $`a, b \in [l, r]` and
  $`x \in [l, r]`,
  $`f(x) - (f(b) + (f(b) - f(a)) / (b - a) \cdot (x - b)) = f''(\xi) / 2 \cdot ((x - a) \cdot (x - b))`
  for some $`\xi \in [l, r]`.
-/

public section

open Set Polynomial Lagrange
open scoped Nat

namespace TauCeti

/-- *Cauchy’s interpolation error formula.* Let the nodes $`v(i)`, $`i \in s`, be distinct points of
{lean}`Icc a b` and let {lean}`f` be {lean}`s.card` times continuously differentiable there. At
{lean}`x ∈ Icc a b`, the Lagrange interpolation error is the node polynomial evaluated at {lean}`x`
times the {lean}`s.card`-th derivative of {lean}`f` within {lean}`Icc a b` at some point of that
interval, divided by {lean}`s.card !`. -/
theorem exists_sub_eval_interpolate_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ s.card f (Icc a b))
    (hv : InjOn v s) (hvab : ∀ i ∈ s, v i ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, f x - (interpolate s v (f ∘ v)).eval x =
      iteratedDerivWithin s.card f (Icc a b) ξ / (s.card ! : ℝ) * (nodal s v).eval x := by
  have hcard : (∑ _ ∈ s, (1 : ℕ)) = s.card := (Finset.card_eq_sum_ones s).symm
  have hfit : ∀ i ∈ s, ∀ k < (1 : ℕ),
      iteratedDerivWithin k f (Icc a b) (v i) =
        (derivative^[k] (interpolate s v (f ∘ v))).eval (v i) := by
    intro i hi k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp only [iteratedDerivWithin_zero, Function.iterate_zero_apply,
      eval_interpolate_at_node (f ∘ v) hv hi, Function.comp_apply]
  have hdegree : (interpolate s v (f ∘ v)).degree < (s.card : WithBot ℕ) :=
    degree_interpolate_lt (f ∘ v) hv
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_eq_hermite hv (fun _ ↦ 1) hvab
    (by simpa only [hcard] using hf) (by simpa only [hcard] using hdegree) hfit hx
  exact ⟨ξ, hξ, by simpa only [hcard, pow_one, eval_nodal] using herr⟩

/-- *The error of linear interpolation.* Let {lean}`f` be twice continuously differentiable on
$`[l, r]` and let $`a \ne b` and {lean}`x` lie in $`[l, r]`. The error at {lean}`x` of the line
through {lean}`(a, f a)` and {lean}`(b, f b)` is $`f''(\xi) / 2 \cdot ((x - a) \cdot (x - b))` for
some $`\xi \in [l, r]`, with the second derivative taken within $`[l, r]`. -/
theorem exists_sub_linear_interpolation_eq {f : ℝ → ℝ} {l r a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l r)) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≠ b)
    (hx : x ∈ Icc l r) :
    ∃ ξ ∈ Icc l r, f x - (f b + (f b - f a) / (b - a) * (x - b)) =
      iteratedDerivWithin 2 f (Icc l r) ξ / 2 * ((x - a) * (x - b)) := by
  -- The two nodes `![a, b]`, each of multiplicity one: the total multiplicity is `2`.
  have hsum : (∑ _ : Fin 2, (1 : ℕ)) = 2 := by simp
  have hv : InjOn ![a, b] (Finset.univ : Finset (Fin 2)) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hvab : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![a, b] i ∈ Icc l r := by
    intro i _
    fin_cases i
    exacts [ha, hb]
  -- The interpolating line `p = f b + (f b - f a) / (b - a) * (X - b)`.
  set p : ℝ[X] := C (f b) + C ((f b - f a) / (b - a)) * (X - C b) with hp
  have hpeval (y : ℝ) : p.eval y = f b + (f b - f a) / (b - a) * (y - b) := by simp [hp]
  have hdeg : p.degree < ((∑ _ : Fin 2, (1 : ℕ) : ℕ) : WithBot ℕ) := by
    rw [hsum, hp]
    compute_degree!
  have hfit : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ k < (fun _ ↦ 1 : Fin 2 → ℕ) i,
      iteratedDerivWithin k f (Icc l r) (![a, b] i) = (derivative^[k] p).eval (![a, b] i) := by
    intro i _ k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [iteratedDerivWithin_zero, Function.iterate_zero_apply, hpeval]
    fin_cases i
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp
  obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_hermite hv (fun _ ↦ 1) hvab
    (by rwa [hsum]) hdeg hfit hx
  refine ⟨ξ, hξ, ?_⟩
  -- Write out the sum and product over the two nodes.
  simpa [hsum, hpeval, Fin.prod_univ_two] using he

/-- Error on a closed cell $`[a, b]` with inexact interpolation data. Let $`n = \#s` and let
{lean}`f` be $`C^n` on an enclosing interval. Suppose its $`n`-th derivative within that interval is
bounded in absolute value by {lean}`M` on $`[a, b]`. Let {lean}`q` have degree less than $`n`. If
{lean}`q` fits {lean}`f` within {lean}`ε` at the affine images of the distinct nodes {lean}`v` in
$`[0, 1]`, then the error is at most $`M (b - a)^n / n! + n \Lambda \varepsilon`, where $`\Lambda`
is the Lebesgue constant on $`[0, 1]`. -/
theorem _root_.ContDiffOn.abs_sub_eval_le_of_nodal_error_le {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → ℝ} {a b l r M ε : ℝ} {f : ℝ → ℝ} {q : ℝ[X]}
    (hf : ContDiffOn ℝ s.card f (Icc l r))
    (hM : ∀ x ∈ Icc a b, |iteratedDerivWithin s.card f (Icc l r) x| ≤ M)
    (hv : InjOn v s) (hv01 : ∀ i ∈ s, v i ∈ Icc (0 : ℝ) 1)
    (hsub : Icc a b ⊆ Icc l r) (hq : q.degree < s.card)
    (he : ∀ i ∈ s, |f (a + v i * (b - a)) - q.eval (a + v i * (b - a))| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f x - q.eval x| ≤ M / (s.card ! : ℝ) * (b - a) ^ s.card +
      s.card * lebesgueConstant 0 1 s v * ε := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · have hxa := le_antisymm hx.2 hx.1
    subst x
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hq0 : q = 0 := (eq_interpolate hv hq).trans (interpolate_empty _)
      simpa [hq0] using hM a hx
    have hΛ := one_le_lebesgueConstant hv hs zero_le_one
    have hpos := Finset.card_pos.mpr hs
    obtain ⟨i, hi⟩ := hs
    have he' : |f a - q.eval a| ≤ ε := by simpa using he i hi
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hpos
    simpa [zero_pow hpos.ne'] using
      he'.trans (le_mul_of_one_le_left ((abs_nonneg _).trans he')
        (one_le_mul_of_one_le_of_one_le hc hΛ))
  let u (i : ι) := a + v i * (b - a)
  have hu : InjOn u s := fun i hi j hj hij ↦
    hv hi hj (mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hij))
  have hmem (i : ι) (hi : i ∈ s) : u i ∈ Icc a b := by
    simpa only [u, smul_eq_mul] using (convex_Icc a b).add_smul_sub_mem
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) (hv01 i hi)
  let p := interpolate s u (f ∘ u)
  obtain ⟨ξ, hξ, herr⟩ := exists_sub_eval_interpolate_eq (hf.mono hsub) hu hmem hx
  obtain ⟨hla, hbr⟩ := (Icc_subset_Icc_iff hab.le).mp hsub
  have hlr := hla.trans_lt (hab.trans_le hbr)
  rw [hf.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Icc hab)
    (uniqueDiffOn_Icc hlr) hξ] at herr
  refine (abs_sub_le (f x) (p.eval x) (q.eval x)).trans (add_le_add ?_ ?_)
  · have hM₀ := (abs_nonneg _).trans (hM ξ hξ)
    have hprod : |(nodal s u).eval x| ≤ (b - a) ^ s.card := by
      refine abs_eval_nodal_le fun i hi ↦ ?_
      rw [← Real.dist_eq]
      exact Real.dist_le_of_mem_Icc hx (hmem i hi)
    unfold p
    rw [herr, abs_mul, abs_div, Nat.abs_cast]
    gcongr
    exact hM ξ hξ
  · have hdeg : (p - q).degree < s.card :=
      (degree_sub_le _ _).trans_lt (max_lt (degree_interpolate_lt _ hu) hq)
    rw [← eval_sub]
    refine (abs_eval_le_lebesgueConstant_mul_sum_abs_eval hv hab hdeg hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ ε fun i hi ↦ ?_)
      lebesgueConstant_nonneg).trans_eq (by rw [nsmul_eq_mul]; ring)
    rw [eval_sub, eval_interpolate_at_node (f ∘ u) hu hi, Function.comp_apply]
    exact he i hi

end TauCeti
