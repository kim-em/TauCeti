/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissible exponents for real Cauchy–Riemann operators with Sobolev coefficients

A real Cauchy–Riemann operator of class $`W^{\mathcal{l}-1,p}` on a surface, for an integer
$`\mathcal{l} \ge 1` and a finite exponent $`p > 2`, is realized as a bounded operator
$`W^{k,q} \to W^{k-1,q}` for the exponent pairs $`(k, q)` of McDuff–Salamon Theorem C.1.10: integers
$`1 \le k \le \mathcal{l}` and reals $`q > 1` with $`k - 2/q \le \mathcal{l} - 2/p`. This file
records that condition as {forward}`TauCeti.IsAdmissibleRealizationExponent` and the arithmetic
about it, independently of any operator.

## Main results

* {forward}`TauCeti.isAdmissibleRealizationExponent_iff`: the defining conditions.
* {forward}`TauCeti.isAdmissibleRealizationExponent_self_iff`: at the top order $`k = \mathcal{l}`
  the condition is exactly $`1 < q \le p`.
* {forward}`TauCeti.isAdmissibleRealizationExponent_one_iff`: for $`\mathcal{l} = 1` the only order
  is $`k = 1`, and the condition is $`1 < q \le p`.
* {forward}`TauCeti.isAdmissibleRealizationExponent_of_lt`: below the top order, $`k < \mathcal{l}`,
  every $`q > 1` is admissible when $`p > 2`. In particular a $`W^{1,p}` operator
  ($`\mathcal{l} = 2`) has a realization $`W^{1,q} \to L^q` for every $`q > 1`.
* {forward}`TauCeti.not_forall_isAdmissibleRealizationExponent_imp_le`: the rule "$`q \le p` for
  every $`k`" is wrong.

The exponent bookkeeping for the compactness of multiplication by $`\alpha \in L^p` from $`W^{1,q}`
to $`L^q` in dimension two is
{name (scope := "TauCeti.Data.ENNReal.Inv")}`ENNReal.exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff`
in {module -checked}`TauCeti.Data.ENNReal.Inv`.

## References

D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
Definition C.1.5, Theorem C.1.10 and Lemma C.2.2.
-/

public section

namespace TauCeti

/-- The exponent pair $`(k, q)` is admissible for a real Cauchy–Riemann operator of class
$`W^{\mathcal{l}-1,p}` (McDuff–Salamon, Theorem C.1.10): $`1 \le k \le \mathcal{l}`, $`1 < q` and
$`k - 2/q \le \mathcal{l} - 2/p`. The operator is then realized as a bounded operator
$`W^{k,q} \to W^{k-1,q}`. -/
def IsAdmissibleRealizationExponent (ℓ : ℕ) (p : ℝ) (k : ℕ) (q : ℝ) : Prop :=
  1 ≤ k ∧ k ≤ ℓ ∧ 1 < q ∧ (k : ℝ) - 2 / q ≤ ℓ - 2 / p

/-- The defining conditions of an admissible exponent pair: $`1 \le k \le \mathcal{l}`, $`1 < q` and
$`k - 2/q \le \mathcal{l} - 2/p`. -/
theorem isAdmissibleRealizationExponent_iff {ℓ : ℕ} {p : ℝ} {k : ℕ} {q : ℝ} :
    IsAdmissibleRealizationExponent ℓ p k q ↔
      1 ≤ k ∧ k ≤ ℓ ∧ 1 < q ∧ (k : ℝ) - 2 / q ≤ ℓ - 2 / p :=
  Iff.rfl

/-- At the top order $`k = \mathcal{l}` the admissibility condition is exactly $`1 < q \le p`. For
$`\mathcal{l} = 2` this says that the realization $`W^{2,q} \to W^{1,q}` needs $`q \le p`. -/
@[simp]
theorem isAdmissibleRealizationExponent_self_iff {ℓ : ℕ} {p q : ℝ} (hp : 0 < p) :
    IsAdmissibleRealizationExponent ℓ p ℓ q ↔ 1 ≤ ℓ ∧ 1 < q ∧ q ≤ p := by
  rw [isAdmissibleRealizationExponent_iff]
  constructor
  · rintro ⟨hℓ, -, hq, hle⟩
    have hq0 : 0 < q := by linarith
    refine ⟨hℓ, hq, ?_⟩
    have h : 2 / p ≤ 2 / q := by linarith
    rwa [div_le_div_iff_of_pos_left two_pos hp hq0] at h
  · rintro ⟨hℓ, hq, hqp⟩
    have hq0 : 0 < q := by linarith
    have h : 2 / p ≤ 2 / q := div_le_div_of_nonneg_left zero_le_two hq0 hqp
    exact ⟨hℓ, le_rfl, hq, by linarith⟩

/-- For $`\mathcal{l} = 1` the only admissible order is $`k = 1`, at the exponents $`1 < q \le p`.
-/
@[simp]
theorem isAdmissibleRealizationExponent_one_iff {k : ℕ} {p q : ℝ} (hp : 0 < p) :
    IsAdmissibleRealizationExponent 1 p k q ↔ k = 1 ∧ 1 < q ∧ q ≤ p := by
  constructor
  · intro h
    have hk : k = 1 := le_antisymm h.2.1 h.1
    subst hk
    exact ⟨rfl, ((isAdmissibleRealizationExponent_self_iff hp).1 h).2⟩
  · rintro ⟨rfl, hq⟩
    exact (isAdmissibleRealizationExponent_self_iff hp).2 ⟨le_rfl, hq⟩

/-- Below the top order every $`q > 1` is admissible when $`p > 2`: from $`k \le \mathcal{l} - 1`
and $`2/p < 1` one gets $`k - 2/q < k \le \mathcal{l} - 1 < \mathcal{l} - 2/p`. For
$`\mathcal{l} = 2`, $`k = 1` this is the realization $`W^{1,q} \to L^q` of a $`W^{1,p}` operator at
every $`q > 1`, including $`q > p`. -/
theorem isAdmissibleRealizationExponent_of_lt {ℓ k : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hkℓ : k < ℓ)
    (hp : 2 < p) (hq : 1 < q) : IsAdmissibleRealizationExponent ℓ p k q := by
  refine ⟨hk, hkℓ.le, hq, ?_⟩
  have hkℓ' : (k : ℝ) + 1 ≤ ℓ := by exact_mod_cast hkℓ
  have hq' : 0 < 2 / q := div_pos two_pos (by linarith)
  have hp' : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
  linarith

/-- The plausible rule "$`q \le p` at every order $`k`" is wrong: for $`\mathcal{l} = 2`, $`p = 3`
the pair $`(k, q) = (1, 4)` is admissible although $`q > p`. -/
theorem not_forall_isAdmissibleRealizationExponent_imp_le :
    ¬ ∀ (ℓ : ℕ) (p : ℝ) (k : ℕ) (q : ℝ),
      2 < p → IsAdmissibleRealizationExponent ℓ p k q → q ≤ p := by
  intro h
  have := h 2 3 1 4 (by norm_num)
    (isAdmissibleRealizationExponent_of_lt le_rfl one_lt_two (by norm_num) (by norm_num))
  norm_num at this

end TauCeti
