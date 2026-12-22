/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Positivity

import TauCeti.Algebra.TemperleyLieb.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of the Markov trace at negative and nonzero real loop parameters

For a negative real loop parameter $`\delta < 0`, the unnormalized Markov trace form
$`(x, y) \mapsto \operatorname{tr}(n, x^{\star} y)` cannot be positive semidefinite on one strand,
where $`tr 1 1 = \delta < 0`. Instead, the sign star-algebra isomorphism
$`s : \operatorname{TemperleyLieb}(\mathbb{C}, \delta, n) \simeq_{\star a[\mathbb{C}]}
\operatorname{TemperleyLieb}(\mathbb{C}, -\delta, n)`
({name}`TauCeti.TemperleyLieb.signStarAlgEquiv`) of
{module}`TauCeti.Algebra.TemperleyLieb.Sign` carries the signed Hermitian form
$`(-1)^n \operatorname{tr}(n, x^{\star} x)` at $`\delta` to the unsigned Hermitian form
$`\operatorname{tr}'(n, s(x)^{\star} s(x))` of a Markov trace $`\operatorname{tr}'` at
$`-\delta > 0`. Combining this transport with Jones's positivity theorem
({name}`TauCeti.TemperleyLieb.IsMarkovTrace.forall_map_star_mul_self_nonneg_iff`) classifies
positivity at negative loop parameters:

* For $`\delta < 0`, the signed forms $`(-1)^n \operatorname{tr}(n, x^{\star} x)` are real and
  nonnegative at every level if and only if
  $`-\delta \in \operatorname{jonesLoopParameters} = \{2 \cos(\pi / m) : m \ge 3\} \cup [2, \infty)`
  ({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.forall_neg_one_pow_mul_map_star_mul_self_nonneg_iff)}`IsMarkovTrace.forall_neg_one_pow_mul_map_star_mul_self_nonneg_iff`,
  {forward (full := TauCeti.TemperleyLieb.markovTrace_neg_one_pow_nonneg_iff)}`markovTrace_neg_one_pow_nonneg_iff`).
* When $`\delta < 0` and
  {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`-δ ∉ jonesLoopParameters`, positivity
  of $`(-1)^n \operatorname{tr}(n, x^{\star} x)` fails on every level
  $`n \ge \lfloor \pi / \arccos(-\delta / 2) \rfloor_{+}`
  ({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.exists_neg_one_pow_mul_map_star_mul_self_neg)}`IsMarkovTrace.exists_neg_one_pow_mul_map_star_mul_self_neg`,
  {forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.lt_floor_of_forall_neg_one_pow_nonneg)}`IsMarkovTrace.lt_floor_of_forall_neg_one_pow_nonneg`).
* Equivalently, for arbitrary real $`\delta \ne 0`, the normalized trace forms
  $`(\delta^{-1})^n \operatorname{tr}(n, x^{\star} x)` are real and nonnegative at every level if
  and only if {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`|δ| ∈ jonesLoopParameters`
  ({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.forall_inv_pow_mul_map_star_mul_self_nonneg_iff)}`IsMarkovTrace.forall_inv_pow_mul_map_star_mul_self_nonneg_iff`,
  {forward (full := TauCeti.TemperleyLieb.markovTrace_inv_pow_nonneg_iff)}`markovTrace_inv_pow_nonneg_iff`).
* At $`\delta = 0`, both $`\operatorname{tr}(n, x^{\star} x)` and
  $`(-1)^n \operatorname{tr}(n, x^{\star} x)` are nonnegative for every $`n` and $`x` (proved in
  {module}`TauCeti.Algebra.TemperleyLieb.Positivity`:
  {name (full := TauCeti.TemperleyLieb.IsMarkovTrace.map_star_mul_self_nonneg_of_eq_zero)}`IsMarkovTrace.map_star_mul_self_nonneg_of_eq_zero`
  and
  {name (full := TauCeti.TemperleyLieb.IsMarkovTrace.neg_one_pow_mul_map_star_mul_self_nonneg_of_eq_zero)}`IsMarkovTrace.neg_one_pow_mul_map_star_mul_self_nonneg_of_eq_zero`),
  while {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`0 ∉ jonesLoopParameters`
  ({name (full := TauCeti.TemperleyLieb.zero_notMem_jonesLoopParameters)}`zero_notMem_jonesLoopParameters`),
  showing that $`0 < \delta`, $`\delta < 0`, and $`\delta \ne 0` cannot be dropped.

## Main results

* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.exists_neg_one_pow_mul_map_star_mul_self_neg`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.lt_floor_of_forall_neg_one_pow_nonneg`: failure of
  signed positivity from level $`\lfloor \pi / \arccos(-\delta / 2) \rfloor_{+}` onward when
  $`\delta < 0` and $`-\delta` is inadmissible.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.forall_neg_one_pow_mul_map_star_mul_self_nonneg_iff`,
  {forward}`TauCeti.TemperleyLieb.markovTrace_neg_one_pow_nonneg_iff`: *positivity at negative loop
  parameters*.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.forall_inv_pow_mul_map_star_mul_self_nonneg_iff`,
  {forward}`TauCeti.TemperleyLieb.markovTrace_inv_pow_nonneg_iff`: *positivity of the normalized
  Markov trace* for real $`\delta \ne 0`.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25.
* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4, Theorem 4.3.17 and Facts 4.4.14 (TB6).
-/

public section

namespace TauCeti.TemperleyLieb

open Real

namespace IsMarkovTrace

open scoped ComplexOrder

variable {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}

/-- *Failure of signed positivity from level $`k` on.* Let $`\delta < 0` with $`-\delta`
inadmissible, and put {forward_lean}`k = ⌊π / arccos (-δ / 2)⌋`. On every number $`n \ge k` of
strands the signed Hermitian form $`(-1)^n \operatorname{tr}(n, x^{\star} x)` of a Markov trace
takes a negative value. -/
theorem exists_neg_one_pow_mul_map_star_mul_self_neg (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
    (hδ : δ < 0) (hδJ : -δ ∉ jonesLoopParameters) {n : ℕ}
    (hn : ⌊π / arccos (-δ / 2)⌋₊ ≤ n) :
    ∃ x : TemperleyLieb ℂ (δ : ℂ) n, (-1 : ℂ) ^ n * tr n (star x * x) < 0 := by
  have hadd : ((-δ : ℝ) : ℂ) + (δ : ℂ) = 0 := by push_cast; ring
  have hadd' : (δ : ℂ) + ((-δ : ℝ) : ℂ) = 0 := by push_cast; ring
  have htr' := htr.neg_one_pow_smul_comp_signEquivOfAddEqZero hadd
  obtain ⟨y, hy⟩ := htr'.exists_map_star_mul_self_neg (neg_pos.mpr hδ) hδJ hn
  refine ⟨signEquivOfAddEqZero hadd n y, ?_⟩
  rwa [← htr.map_signEquivOfAddEqZero htr' hadd', map_mul, signEquivOfAddEqZero_star,
    signEquivOfAddEqZero_apply_self]

/-- *Necessity at negative loop parameters.* If $`\delta < 0` and the signed Hermitian forms
$`(-1)^n \operatorname{tr}(n, x^{\star} x)` of a Markov trace are nonnegative on every number of
strands, then $`-\delta` is an admissible Jones loop parameter. -/
theorem neg_mem_jonesLoopParameters_of_forall_neg_one_pow_nonneg
    (htr : IsMarkovTrace ℂ (δ : ℂ) tr) (hδ : δ < 0)
    (h : ∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n), 0 ≤ (-1 : ℂ) ^ n * tr n (star x * x)) :
    -δ ∈ jonesLoopParameters := by
  by_contra hδJ
  obtain ⟨x, hx⟩ := htr.exists_neg_one_pow_mul_map_star_mul_self_neg hδ hδJ le_rfl
  exact (h _ x).not_gt hx

/-- At an inadmissible negative loop parameter ($`\delta < 0` and {lean}`-δ ∉ jonesLoopParameters`),
the signed Hermitian form $`(-1)^n \operatorname{tr}(n, x^{\star} x)` on {lean}`n` strands can be
nonnegative only below level {lean}`⌊π / arccos (-δ / 2)⌋`. -/
theorem lt_floor_of_forall_neg_one_pow_nonneg (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
    (hδ : δ < 0) (hδJ : -δ ∉ jonesLoopParameters) {n : ℕ}
    (h : ∀ x : TemperleyLieb ℂ (δ : ℂ) n, 0 ≤ (-1 : ℂ) ^ n * tr n (star x * x)) :
    n < ⌊π / arccos (-δ / 2)⌋₊ := by
  by_contra hn
  obtain ⟨x, hx⟩ := htr.exists_neg_one_pow_mul_map_star_mul_self_neg hδ hδJ (not_lt.1 hn)
  exact (h x).not_gt hx

/-- *Positivity at negative loop parameters.* For $`\delta < 0`, the signed Hermitian forms
$`(x, y) \mapsto (-1)^n \operatorname{tr}(n, x^{\star} y)` of a Markov trace are positive
semidefinite on every number of strands if and only if $`-\delta` is an admissible Jones loop
parameter, $`-\delta = 2 \cos (\pi / m)` for some $`m \ge 3` or $`2 \le -\delta`. -/
theorem forall_neg_one_pow_mul_map_star_mul_self_nonneg_iff
    (htr : IsMarkovTrace ℂ (δ : ℂ) tr) (hδ : δ < 0) :
    (∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n),
        0 ≤ (-1 : ℂ) ^ n * tr n (star x * x)) ↔
      -δ ∈ jonesLoopParameters := by
  have hadd : ((-δ : ℝ) : ℂ) + (δ : ℂ) = 0 := by push_cast; ring
  have hadd' : (δ : ℂ) + ((-δ : ℝ) : ℂ) = 0 := by push_cast; ring
  have htr' := htr.neg_one_pow_smul_comp_signEquivOfAddEqZero hadd
  rw [← htr'.forall_map_star_mul_self_nonneg_iff (neg_pos.mpr hδ)]
  refine forall_congr' fun n ↦ ?_
  rw [(signEquivOfAddEqZero hadd' n).surjective.forall]
  refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, smul_eq_mul,
    ← signEquivOfAddEqZero_star, ← map_mul, signEquivOfAddEqZero_apply_self]

/-- *Positivity of the normalized Markov trace* for arbitrary real $`\delta \ne 0`: the normalized
forms $`(\delta^{-1})^n \operatorname{tr}(n, x^{\star} x)` are real and nonnegative on every number
of strands if and only if $`|\delta|` is an admissible Jones loop parameter. -/
theorem forall_inv_pow_mul_map_star_mul_self_nonneg_iff
    (htr : IsMarkovTrace ℂ (δ : ℂ) tr) (hδ : δ ≠ 0) :
    (∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n),
        0 ≤ (δ : ℂ)⁻¹ ^ n * tr n (star x * x)) ↔
      |δ| ∈ jonesLoopParameters := by
  have hscale : ∀ {r : ℝ}, 0 < r → ∀ z : ℂ, 0 ≤ (r : ℂ) * z ↔ 0 ≤ z := by
    intro r hr z
    simp [Complex.nonneg_iff, mul_nonneg_iff_of_pos_left hr, hr.ne', eq_comm]
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [abs_of_neg hneg, ← htr.forall_neg_one_pow_mul_map_star_mul_self_nonneg_iff hneg]
    refine forall_congr' fun n ↦ forall_congr' fun x ↦ ?_
    have hpow : (δ : ℂ)⁻¹ ^ n = ((((-δ)⁻¹ ^ n : ℝ) : ℂ)) * (-1 : ℂ) ^ n := by
      have hd : (δ : ℂ) = (((-δ : ℝ) : ℂ)) * (-1 : ℂ) := by push_cast; ring
      rw [hd, mul_inv, inv_neg, inv_one, mul_pow]
      push_cast
      rfl
    rw [hpow, mul_assoc]
    exact hscale (pow_pos (inv_pos.mpr (neg_pos.mpr hneg)) n) _
  · rw [abs_of_pos hpos, ← htr.forall_map_star_mul_self_nonneg_iff hpos]
    refine forall_congr' fun n ↦ forall_congr' fun x ↦ ?_
    have hpow : (δ : ℂ)⁻¹ ^ n = (((δ⁻¹ ^ n : ℝ) : ℂ)) := by push_cast; rfl
    rw [hpow]
    exact hscale (pow_pos (inv_pos.mpr hpos) n) _

end IsMarkovTrace

open scoped ComplexOrder in
/-- *Positivity at negative loop parameters* for the spin-model Markov trace. Let $`\delta < 0` and
let {lean}`q` be a unit with $`\delta = -(q + q^{-1})`. Then $`(-1)^n` times
{lean}`markovTrace q hq` applied to $`x^{\star} x` on $`n` strands is real and nonnegative for every
number of strands and every $`x` if and only if $`-\delta` is an admissible Jones loop parameter
($`-\delta \in \{2 \cos(\pi / m) : m \ge 3\} \cup [2, \infty)`). -/
theorem markovTrace_neg_one_pow_nonneg_iff {δ : ℝ} (hδ : δ < 0) (q : ℂˣ)
    (hq : (δ : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ))) :
    (∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n),
        0 ≤ (-1 : ℂ) ^ n * markovTrace q hq (star x * x)) ↔
      -δ ∈ jonesLoopParameters :=
  (isMarkovTrace_markovTrace q hq).forall_neg_one_pow_mul_map_star_mul_self_nonneg_iff hδ

open scoped ComplexOrder in
/-- *Positivity of the normalized spin-model Markov trace* for real $`\delta \ne 0`:
$`(\delta^{-1})^n` times {lean}`markovTrace q hq` applied to $`x^{\star} x` on $`n` strands is real
and nonnegative for every number of strands and every $`x` if and only if $`|\delta|` is an
admissible Jones loop parameter. -/
theorem markovTrace_inv_pow_nonneg_iff {δ : ℝ} (hδ : δ ≠ 0) (q : ℂˣ)
    (hq : (δ : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ))) :
    (∀ (n : ℕ) (x : TemperleyLieb ℂ (δ : ℂ) n),
        0 ≤ (δ : ℂ)⁻¹ ^ n * markovTrace q hq (star x * x)) ↔
      |δ| ∈ jonesLoopParameters :=
  (isMarkovTrace_markovTrace q hq).forall_inv_pow_mul_map_star_mul_self_nonneg_iff hδ

end TauCeti.TemperleyLieb
