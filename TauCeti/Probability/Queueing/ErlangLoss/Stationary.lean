/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.BirthDeath
public import TauCeti.Probability.Queueing.ErlangLoss
import scripts.DocRoles

set_option doc.verso true

/-!
# The stationary law of the Erlang loss system

The Erlang loss system M/M/c/c has $`c` servers and no waiting room. Customers arrive as a Poisson
process of rate $`\lambda`, a customer who finds every server busy is lost, and the service times
are independent exponential times of rate $`\mu`, independent of the arrivals. The number of busy
servers is a birth-death chain on $`\{0, 1, \ldots, c\}` with birth rates $`\lambda` and death rates
$`n \mu`. For $`\lambda \ge 0` and $`\mu > 0`, its stationary law is the truncated Poisson law
$`\operatorname{erlangLaw}(c, \lambda / \mu)`.

## Main results

* {forward}`TauCeti.productWeight_erlang`: the product weights of this generator are
  $`(\lambda / \mu)^n / n!`.
* {forward}`TauCeti.stationary_iff_eq_erlangLaw`: for $`\lambda \ge 0` and $`\mu > 0`, the truncated
  Poisson law with load $`\lambda / \mu` is the unique stationary probability vector of the
  birth-death generator with birth rates $`\lambda` and death rates $`n \mu`.

## References

* M. Zukerman, _Introduction to Queueing Theory and Stochastic Teletraffic Models_,
  arXiv:1307.2968, §8.2 (the truncated Poisson law, equations (339)-(344)).
* I. Adan and J. Resing, _Queueing Systems_, lecture notes, Eindhoven University of Technology,
  §11.2 (Example 11.2.1 and equation (11.2)).
* The proofs follow the Engset precedents in {module -checked}`TauCeti.Probability.Queueing.Engset`:
  {forward}`TauCeti.stationary_iff_eq_erlangLaw` follows
  {name (scope := "TauCeti.Probability.Queueing.Engset")}`TauCeti.stationary_iff_eq_engsetLaw`, and
  {forward}`TauCeti.productWeight_erlang` comes from {name}`TauCeti.productWeight_linear_death`, as
  {name (scope := "TauCeti.Probability.Queueing.Engset")}`TauCeti.productWeight_engset` does.
-/

public noncomputable section

open Matrix
open scoped Nat

namespace TauCeti

variable {c : ℕ}

/-- The product weights of the Erlang birth-death generator, with birth rates $`\lambda` and death
rates $`n \mu`, are $`(\lambda / \mu)^n / n!`; for $`\mu = 0` both sides vanish beyond the state
$`0`. -/
@[simp]
theorem productWeight_erlang (l μ : ℝ) (n : ℕ) :
    productWeight (fun _ ↦ l) (fun k ↦ (k : ℝ) * μ) n = (l / μ) ^ n / n ! := by
  rw [productWeight_linear_death, Finset.prod_const, Finset.card_range]

/-- *Stationary law of the Erlang loss system.* With arrivals at rate $`\lambda \ge 0` and {lean}`c`
servers of rate $`\mu > 0`, the truncated Poisson law with load $`\lambda / \mu` is the unique
stationary probability vector of the birth-death generator on $`\{0, 1, \ldots, c\}` with birth
rates $`\lambda` and death rates $`n \mu`. -/
theorem stationary_iff_eq_erlangLaw {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 < μ) (π : Fin (c + 1) → ℝ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
        π ᵥ* birthDeathGenerator c (fun _ ↦ l) (fun k ↦ (k : ℝ) * μ) = 0) ↔
      π = fun i : Fin (c + 1) ↦ erlangLaw c (l / μ) i := by
  rw [stationary_iff_eq_birthDeathLaw (fun _ _ ↦ hl)
    (fun k hk _ ↦ mul_pos (by exact_mod_cast hk) hμ)]
  refine Eq.congr_right (funext fun i ↦ ?_)
  rw [birthDeathLaw_apply, erlangLaw_of_le (Nat.lt_succ_iff.1 i.isLt)]
  simp only [productWeight_erlang, ← Fin.sum_univ_eq_sum_range]

end TauCeti
