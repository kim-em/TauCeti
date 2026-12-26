/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.Pade.Baker
public import TauCeti.RingTheory.PowerSeries.Pade.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Square blocks of the Padé table

Let $`r = \hat{p} / \hat{q} \ne 0` be a rational function in lowest terms, of exact type
$`(\lambda, \mu)` ($`\deg \hat{p} = \lambda`, $`\deg \hat{q} = \mu`), and suppose that
$`\hat{p} - f \hat{q}` has exact order $`\lambda + \mu + k + 1` for a power series $`f`. Then $`r`
occupies a $`(k + 1) \times (k + 1)` square block of the Padé table of $`f`: the Padé approximant
$`r_{mn}` equals $`r` exactly when $`\lambda \le m \le \lambda + k` and $`\mu \le n \le \mu + k`;
and on that block the Baker approximant $`[m/n]` exists exactly when $`m + n \le \lambda + \mu + k`,
that is, on and above the antidiagonal of the block (Trefethen, Theorem 27.2; Baker and
Graves-Morris, Theorem 1.4.3). Every nonzero entry $`r_{m_0n_0}` of the table satisfies the
hypothesis for some $`k` unless $`\hat{p} = f \hat{q}`, when the order is infinite.

Both statements are arithmetic once the order conditions are known: by the characterization of the
Padé approximant by its order of contact ({name}`PowerSeries.eq_pade_iff`), $`r = r_{mn}` exactly
when $`r` has type $`(m, n)` and $`m + n + 1 - d \le \lambda + \mu + k + 1`, where
$`d = \min(m - \lambda, n - \mu)` is the defect of $`r` in $`R_{mn}`; and the Baker approximant
exists exactly when the order is at least $`m + n + 1`
({name}`PowerSeries.exists_isBakerPade_iff_X_pow_dvd`).

## Main results

* {forward}`PowerSeries.pade_eq_iff_mem_block`: the block structure of the Padé table and the
  existence of the Baker approximant on a block.

## References

* L. N. Trefethen, _Approximation Theory and Approximation Practice_, SIAM, 2013, Chapter 27,
  Theorem 27.2.
* G. A. Baker, Jr. and P. Graves-Morris, _Padé Approximants_, 2nd ed., Cambridge University Press,
  1996, Theorem 1.4.3, p. 28.
-/

public section

open Polynomial RatFunc

namespace PowerSeries

variable {K : Type*} [Field K]

/-- *The square blocks of the Padé table* (Trefethen, Theorem 27.2; Baker and Graves-Morris, Theorem
1.4.3). Let $`r = \hat{p} / \hat{q} \ne 0` in lowest terms have exact type $`(\lambda, \mu)`, and
let $`\hat{p} - f \hat{q}` have exact order $`\lambda + \mu + k + 1`. Then the Padé approximant
$`r_{mn}` of {lean}`f` is {lean}`r` exactly when $`\lambda \le m \le \lambda + k` and
$`\mu \le n \le \mu + k`, and for such $`(m, n)` the Baker approximant $`[m/n]` exists exactly when
$`m + n \le \lambda + \mu + k`. -/
theorem pade_eq_iff_mem_block (f : PowerSeries K) {r : RatFunc K} {k : ℕ} (hr : r ≠ 0)
    (hord : ((r.num : PowerSeries K) - f * (r.denom : PowerSeries K)).order =
      (r.num.natDegree + r.denom.natDegree + k + 1 : ℕ)) (m n : ℕ) :
    (pade f m n = r ↔
      (r.num.natDegree ≤ m ∧ m ≤ r.num.natDegree + k ∧
        r.denom.natDegree ≤ n ∧ n ≤ r.denom.natDegree + k)) ∧
    (pade f m n = r →
      ((∃ A B : K[X], IsBakerPade f m n A B) ↔
        m + n ≤ r.num.natDegree + r.denom.natDegree + k)) := by
  -- `X ^ j` divides `p̂ - f q̂` exactly when `j` is at most its order `λ + μ + k + 1`.
  have hdvd (j : ℕ) : PowerSeries.X ^ j ∣ (r.num : PowerSeries K) - f * (r.denom : PowerSeries K) ↔
      j ≤ r.num.natDegree + r.denom.natDegree + k + 1 := by
    rw [X_pow_dvd_iff, ← nat_le_order_iff, hord, Nat.cast_le]
  have hd := rationalDefect_of_ne_zero m n hr
  refine ⟨⟨fun h ↦ ?_, fun ⟨h₁, _, h₃, _⟩ ↦ ?_⟩, fun h ↦ ?_⟩
  · have hnum : r.num.natDegree ≤ m := h ▸ natDegree_num_pade_le f m n
    have hden : r.denom.natDegree ≤ n := h ▸ natDegree_denom_pade_le f m n
    have h' := (eq_pade_iff f m n hnum hden).1 h.symm
    rw [hdvd, hd] at h'
    omega
  · refine ((eq_pade_iff f m n h₁ h₃).2 ?_).symm
    rw [hdvd, hd]
    omega
  · rw [exists_isBakerPade_iff_X_pow_dvd, h, hdvd]
    omega

end PowerSeries
