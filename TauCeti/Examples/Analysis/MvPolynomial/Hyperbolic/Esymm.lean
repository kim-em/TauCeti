/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Esymm
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: hyperbolic polynomials and the cones $`\Gamma_k`

* $`x^2 + y^2` is positive at $`(1, 0)` but not hyperbolic in that direction: on the line through
  $`(0, 1)` it is $`t^2 + 1`, with no real root
  ({forward (full := TauCeti.HyperbolicChecks.not_isHyperbolic_sq_add_sq)}`not_isHyperbolic_sq_add_sq`).
* In $`\mathbb{R}^3`, $`\lambda = (3, 3, -1)` has $`\sigma_1 = 5`, $`\sigma_2 = 3`,
  $`\sigma_3 = -9`, so it lies in $`\Gamma_2 = \Gamma(\sigma_2, e)` but not in
  $`\Gamma_3 = \Gamma(\sigma_3, e)`
  ({forward (full := TauCeti.HyperbolicChecks.mem_gardingCone_esymm_two)}`mem_gardingCone_esymm_two`,
  {forward (full := TauCeti.HyperbolicChecks.notMem_gardingCone_esymm_three)}`notMem_gardingCone_esymm_three`).
* $`\sigma_2(-e) = 3 > 0` in $`\mathbb{R}^3`, but $`-e \notin \Gamma_2` since $`\sigma_1(-e) = -3`;
  as $`\sigma_2(0) = 0`, the set $`\{\sigma_2 > 0\}` contains $`e` and $`-e` but not their midpoint,
  so $`\Gamma_2` needs the condition on $`\sigma_1`
  ({forward (full := TauCeti.HyperbolicChecks.eval_neg_one_esymm_two)}`eval_neg_one_esymm_two`,
  {forward (full := TauCeti.HyperbolicChecks.neg_one_notMem_gardingCone_esymm_two)}`neg_one_notMem_gardingCone_esymm_two`).
* $`\lambda = (2, 2, -1)` has $`\sigma_1 = 3` and $`\sigma_2 = 0`, so it is not in $`\Gamma_2`,
  while $`\sigma_2(\lambda + \varepsilon e) = 6\varepsilon + 3\varepsilon^2 > 0` and
  $`\sigma_1(\lambda + \varepsilon e) = 3 + 3\varepsilon > 0` for $`\varepsilon > 0`; so $`\lambda`
  lies on the boundary of $`\Gamma_2`
  ({forward (full := TauCeti.HyperbolicChecks.notMem_gardingCone_esymm_two_two_two)}`notMem_gardingCone_esymm_two_two_two`,
  {forward (full := TauCeti.HyperbolicChecks.add_smul_one_mem_gardingCone_esymm_two)}`add_smul_one_mem_gardingCone_esymm_two`,
  {forward (full := TauCeti.HyperbolicChecks.mem_frontier_gardingCone_esymm_two)}`mem_frontier_gardingCone_esymm_two`).
* The set $`\{\sigma_2 > 0\}` in $`\mathbb{R}^3` is not convex
  ({forward (full := TauCeti.HyperbolicChecks.not_convex_setOf_eval_esymm_two_pos)}`not_convex_setOf_eval_esymm_two_pos`).
* For $`n = 2`, $`(1, -1/2)` lies in the half-plane $`\Gamma_1` but not in the quadrant $`\Gamma_2`
  ({forward (full := TauCeti.HyperbolicChecks.mem_gardingCone_esymm_one_two)}`mem_gardingCone_esymm_one_two`,
  {forward (full := TauCeti.HyperbolicChecks.notMem_gardingCone_esymm_two_two)}`notMem_gardingCone_esymm_two_two`).
-/

public section

open MvPolynomial

namespace TauCeti.HyperbolicChecks

/-- $`x^2 + y^2` is not hyperbolic in the direction $`(1, 0)`, although it is positive there. -/
theorem not_isHyperbolic_sq_add_sq :
    ¬ IsHyperbolic (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 2 ![1, 0] := by
  intro h
  have hcard := h.card_roots ![0, 1]
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hcard]; norm_num)
  have h0 := Polynomial.isRoot_of_mem_roots hr
  rw [Polynomial.IsRoot.def, eval_aeval_C_add_C_mul_X] at h0
  simp only [map_add, map_pow, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  norm_num at h0
  nlinarith [sq_nonneg r]

/-- $`\sigma_2` in three variables, written out. -/
theorem eval_esymm_two_fin_three (x : Fin 3 → ℝ) :
    eval x (esymm (Fin 3) ℝ 2) = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  have h : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  simp (config := { decide := true }) only [esymm, h, Finset.sum_insert, Finset.prod_insert,
    Finset.sum_singleton, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
  simp [add_assoc]

/-- $`\sigma_2(3, 3, -1) = 3`. -/
theorem eval_esymm_two : eval ![(3 : ℝ), 3, -1] (esymm (Fin 3) ℝ 2) = 3 := by
  rw [eval_esymm_two_fin_three]
  norm_num

/-- $`\sigma_3(3, 3, -1) = -9`. -/
theorem eval_esymm_three : eval ![(3 : ℝ), 3, -1] (esymm (Fin 3) ℝ 3) = -9 := by
  have h : esymm (Fin 3) ℝ 3 = ∏ i, X i := by simpa using esymm_card (Fin 3) ℝ
  norm_num [h, Fin.prod_univ_three]

/-- $`\sigma_1(3, 3, -1) = 5`. -/
theorem eval_esymm_one : eval ![(3 : ℝ), 3, -1] (esymm (Fin 3) ℝ 1) = 5 := by
  norm_num [Fin.sum_univ_three]

/-- $`(3, 3, -1) \in \Gamma_2`. -/
theorem mem_gardingCone_esymm_two : ![(3 : ℝ), 3, -1] ∈ gardingCone (esymm (Fin 3) ℝ 2) 1 := by
  rw [gardingCone_esymm _]
  intro j hj1 hj2
  interval_cases j
  · rw [eval_esymm_one]
    norm_num
  · rw [eval_esymm_two]
    norm_num

/-- $`(3, 3, -1) \notin \Gamma_3`, since $`\sigma_3(3, 3, -1) = -9 < 0`. -/
theorem notMem_gardingCone_esymm_three :
    ![(3 : ℝ), 3, -1] ∉ gardingCone (esymm (Fin 3) ℝ 3) 1 := by
  rw [gardingCone_esymm _]
  intro h
  have := h 3 (by norm_num) le_rfl
  rw [eval_esymm_three] at this
  norm_num at this

/-- $`\sigma_2(-e) = 3` in $`\mathbb{R}^3`. -/
theorem eval_neg_one_esymm_two : eval (-1 : Fin 3 → ℝ) (esymm (Fin 3) ℝ 2) = 3 := by
  rw [eval_esymm_two_fin_three]
  norm_num

/-- $`-e \notin \Gamma_2` in $`\mathbb{R}^3`, since $`\sigma_1(-e) = -3`. -/
theorem neg_one_notMem_gardingCone_esymm_two :
    (-1 : Fin 3 → ℝ) ∉ gardingCone (esymm (Fin 3) ℝ 2) 1 := by
  rw [gardingCone_esymm _]
  intro h
  have := h 1 le_rfl (by norm_num)
  norm_num [Fin.sum_univ_three] at this

/-- $`\sigma_1(2, 2, -1) = 3`. -/
theorem eval_esymm_one_two_two : eval ![(2 : ℝ), 2, -1] (esymm (Fin 3) ℝ 1) = 3 := by
  norm_num [Fin.sum_univ_three]

/-- $`\sigma_2(2, 2, -1) = 0`. -/
theorem eval_esymm_two_two_two : eval ![(2 : ℝ), 2, -1] (esymm (Fin 3) ℝ 2) = 0 := by
  rw [eval_esymm_two_fin_three]
  norm_num

/-- $`(2, 2, -1) \notin \Gamma_2`, since $`\sigma_2(2, 2, -1) = 0`. -/
theorem notMem_gardingCone_esymm_two_two_two :
    ![(2 : ℝ), 2, -1] ∉ gardingCone (esymm (Fin 3) ℝ 2) 1 := by
  rw [gardingCone_esymm _]
  intro h
  have := h 2 (by norm_num) le_rfl
  rw [eval_esymm_two_two_two] at this
  exact lt_irrefl _ this

/-- $`(2, 2, -1) + \varepsilon e \in \Gamma_2` for $`\varepsilon > 0`:
$`\sigma_1 = 3 + 3\varepsilon` and $`\sigma_2 = 6\varepsilon + 3\varepsilon^2`. -/
theorem add_smul_one_mem_gardingCone_esymm_two {ε : ℝ} (hε : 0 < ε) :
    ![(2 : ℝ), 2, -1] + ε • 1 ∈ gardingCone (esymm (Fin 3) ℝ 2) 1 := by
  have h : ![(2 : ℝ), 2, -1] + ε • 1 = ![2 + ε, 2 + ε, -1 + ε] := by
    ext i
    fin_cases i <;> simp
  rw [h, gardingCone_esymm _]
  intro j hj1 hj2
  interval_cases j
  · norm_num [Fin.sum_univ_three]
    linarith
  · rw [eval_esymm_two_fin_three]
    norm_num
    nlinarith

/-- *$`(2, 2, -1)` lies on the boundary of $`\Gamma_2`*: it is a limit of the points
$`(2, 2, -1) + \varepsilon e` of $`\Gamma_2` and is not in the open cone $`\Gamma_2`. -/
theorem mem_frontier_gardingCone_esymm_two :
    ![(2 : ℝ), 2, -1] ∈ frontier (gardingCone (esymm (Fin 3) ℝ 2) 1) := by
  have hp := isHyperbolic_esymm (σ := Fin 3) (k := 2) (by simp)
  rw [frontier, (isOpen_gardingCone hp.isHomogeneous hp.eval_pos.ne').interior_eq]
  refine ⟨mem_closure_of_tendsto (f := fun ε : ℝ ↦ ![(2 : ℝ), 2, -1] + ε • 1)
    (b := nhdsWithin 0 (Set.Ioi 0)) ?_ ?_, notMem_gardingCone_esymm_two_two_two⟩
  · have : Filter.Tendsto (fun ε : ℝ ↦ ![(2 : ℝ), 2, -1] + ε • 1) (nhds 0)
        (nhds (![(2 : ℝ), 2, -1] + (0 : ℝ) • 1)) :=
      tendsto_const_nhds.add (Filter.tendsto_id.smul_const _)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact add_smul_one_mem_gardingCone_esymm_two hε

/-- *$`\{\sigma_2 > 0\}` is not convex* in $`\mathbb{R}^3`: it contains $`e` and $`-e` but not their
midpoint $`0`. -/
theorem not_convex_setOf_eval_esymm_two_pos :
    ¬ Convex ℝ {x : Fin 3 → ℝ | 0 < eval x (esymm (Fin 3) ℝ 2)} := by
  intro h
  have h1 : (1 : Fin 3 → ℝ) ∈ {x : Fin 3 → ℝ | 0 < eval x (esymm (Fin 3) ℝ 2)} := by
    simp only [Set.mem_ofPred_eq, eval_esymm_two_fin_three]
    norm_num
  have h2 : (-1 : Fin 3 → ℝ) ∈ {x : Fin 3 → ℝ | 0 < eval x (esymm (Fin 3) ℝ 2)} := by
    simp only [Set.mem_ofPred_eq, eval_neg_one_esymm_two]
    norm_num
  have h0 := h h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, eval_esymm_two_fin_three] at h0
  norm_num at h0

/-- $`(1, -1/2) \in \Gamma_1` for $`n = 2`. -/
theorem mem_gardingCone_esymm_one_two :
    ![(1 : ℝ), -1 / 2] ∈ gardingCone (esymm (Fin 2) ℝ 1) 1 := by
  rw [gardingCone_esymm _]
  intro j hj1 hj2
  obtain rfl : j = 1 := by omega
  norm_num [Fin.sum_univ_two]

/-- $`(1, -1/2) \notin \Gamma_2` for $`n = 2`, since $`\sigma_2(1, -1/2) = -1/2`. -/
theorem notMem_gardingCone_esymm_two_two :
    ![(1 : ℝ), -1 / 2] ∉ gardingCone (esymm (Fin 2) ℝ 2) 1 := by
  rw [gardingCone_esymm _]
  intro h
  have := h 2 (by norm_num) le_rfl
  have h2 : esymm (Fin 2) ℝ 2 = ∏ i, X i := by simpa using esymm_card (Fin 2) ℝ
  norm_num [h2, Fin.prod_univ_two] at this

end TauCeti.HyperbolicChecks
