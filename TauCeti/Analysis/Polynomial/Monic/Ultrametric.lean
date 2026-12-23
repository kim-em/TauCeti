/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Polynomial.Norm
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.Analysis.Polynomial.SupNorm.Ultrametric
import TauCeti.Analysis.Polynomial.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# Ultrametric coefficient bounds for monic polynomial factors

Over an ultrametric normed ring $`R` with multiplicative norm, monic-factor monotonicity of
{name}`Polynomial.supNorm` ({name}`Polynomial.supNorm_le_supNorm_mul_of_monic`) shows that
multiplying a polynomial $`p` by a monic polynomial $`q` cannot decrease its coefficient sup norm,
so any coefficient bound $`\le \eta` or $`< \eta` on $`p \cdot q` transfers back to $`p`
({forward}`Polynomial.Monic.norm_coeff_le_of_mul`,
{forward}`Polynomial.Monic.norm_coeff_lt_of_mul`).

Over an ultrametric normed field $`K`, combining this with the strict ultrametric evaluation bound
on the closed unit ball ({name}`Polynomial.norm_eval_lt_of_forall_norm_coeff_lt`) yields an
integral-multiple criterion: if $`q` is monic, $`r` has coefficients of norm at most $`1`,
$`p \cdot q` and $`p' \cdot q` are both congruent to $`r` coefficientwise modulo
$`\{a \in K \mid \|a\| < 1\}`, and $`1 \le \|p'(x)\|` at a point $`x` with $`\|x\| \le 1`, then $`p`
divides a polynomial $`e` with coefficients of norm at most $`1` and $`e(x) = 1`
({forward}`Polynomial.Monic.exists_dvd_eval_eq_one`).

## Main results

* {forward}`Polynomial.Monic.norm_coeff_le_of_mul` and
  {forward}`Polynomial.Monic.norm_coeff_lt_of_mul`: cancelling a monic factor in ultrametric
  coefficient bounds.
* {forward}`Polynomial.Monic.exists_dvd_eval_eq_one`: integral multiple of $`p` taking value $`1` at
  $`x` from a coefficientwise congruence $`p \cdot q \equiv r \equiv p' \cdot q`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean][AttachedRepresentations] (the source's
lemma bounding the coefficient norms of a factor of a product with a monic polynomial) and
[grh/src/New/Congruences/FirstOrder/HeckeStrings.lean][HeckeStrings] (the source's strict version of
that coefficient bound, the source's lemma producing an integral multiple that evaluates to one),
generalized from {name (scope := "Mathlib.NumberTheory.Padics.Complex")}`PadicAlgCl` ℓ and
{forward_lean (ns := Polynomial.Monic)}`eval 1` to ultrametric normed rings with multiplicative norm
(for monic factor cancellation), arbitrary ultrametric normed fields $`K`, arbitrary thresholds
$`\eta`, and arbitrary points $`\|x\| \le 1`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[AttachedRepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean
[HeckeStrings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/HeckeStrings.lean
-/

public section

namespace Polynomial.Monic

open IsUltrametricDist

section NormedRing

variable {R : Type*} [NormedRing R] [NormMulClass R] [IsUltrametricDist R]

/-- Over an ultrametric normed ring with multiplicative norm, if {lean}`q` is monic and every
coefficient of $`p \cdot q` has norm at most {lean}`η`, then every coefficient of {lean}`p` has norm
at most {lean}`η`. -/
theorem norm_coeff_le_of_mul {p q : R[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i, ‖(p * q).coeff i‖ ≤ η) (i : ℕ) : ‖p.coeff i‖ ≤ η :=
  (p.le_supNorm i).trans ((supNorm_le_supNorm_mul_of_monic hq).trans (supNorm_le_iff.mpr h))

/-- Over an ultrametric normed ring with multiplicative norm, if {lean}`q` is monic and every
coefficient of $`p \cdot q` has norm strictly less than {lean}`η`, then every coefficient of
{lean}`p` has norm strictly less than {lean}`η`. -/
theorem norm_coeff_lt_of_mul {p q : R[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i, ‖(p * q).coeff i‖ < η) (i : ℕ) : ‖p.coeff i‖ < η := by
  obtain ⟨j, hj⟩ := (p * q).exists_eq_supNorm
  exact (hq.norm_coeff_le_of_mul (fun k ↦ hj ▸ (p * q).le_supNorm k) i).trans_lt (h j)

end NormedRing

/-- Over an ultrametric normed field, if {lean}`q` is monic, {lean}`r` has coefficients of norm at
most $`1`, $`p \cdot q` and $`p' \cdot q` are both coefficientwise within $`< 1` of {lean}`r`, and
{lean}`1 ≤ ‖p'.eval x‖` at a point {lean}`x` with $`\|x\| \le 1`, then {lean}`p` divides a
polynomial $`e` with coefficients of norm at most $`1` and $`e(x) = 1`. -/
theorem exists_dvd_eval_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p p' q r : K[X]} (hq : q.Monic) (hr : ∀ i, ‖r.coeff i‖ ≤ 1)
    (hpq : ∀ i, ‖(p * q - r).coeff i‖ < 1) (hp'q : ∀ i, ‖(p' * q - r).coeff i‖ < 1)
    {x : K} (hx : ‖x‖ ≤ 1) (hp' : 1 ≤ ‖p'.eval x‖) :
    ∃ e : K[X], p ∣ e ∧ (∀ i, ‖e.coeff i‖ ≤ 1) ∧ e.eval x = 1 := by
  have hpq_le (i : ℕ) : ‖(p * q).coeff i‖ ≤ 1 := by
    simpa using (norm_add_le_max ((p * q - r).coeff i) (r.coeff i)).trans (max_le (hpq i).le (hr i))
  have hp_le (i : ℕ) : ‖p.coeff i‖ ≤ 1 := hq.norm_coeff_le_of_mul hpq_le i
  have hdiff_prod (i : ℕ) : ‖((p' - p) * q).coeff i‖ < 1 := by
    rw [show (p' - p) * q = (p' * q - r) - (p * q - r) by ring, coeff_sub, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans_lt (by rw [norm_neg]; exact max_lt (hp'q i) (hpq i))
  have hdiff_x : ‖(p' - p).eval x‖ < 1 :=
    (p' - p).norm_eval_lt_of_forall_norm_coeff_lt hx (hq.norm_coeff_lt_of_mul hdiff_prod)
  have hp_x : 1 ≤ ‖p.eval x‖ := by
    by_contra! hlt
    refine hp'.not_gt ?_
    simpa using (norm_add_le_max ((p' - p).eval x) (p.eval x)).trans_lt (max_lt hdiff_x hlt)
  have hp_ne : p.eval x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hp_x)
  refine ⟨p * C (p.eval x)⁻¹, dvd_mul_right _ _, fun i ↦ ?_, by simp [hp_ne]⟩
  rw [coeff_mul_C, norm_mul, norm_inv]
  simpa [mul_inv_le_iff₀ (norm_pos_iff.2 hp_ne)] using (hp_le i).trans hp_x

end Polynomial.Monic
