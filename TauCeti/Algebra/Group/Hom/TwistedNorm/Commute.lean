/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted norms of elements with commuting iterates

Let $`\tau`, a monoid homomorphism from $`M` to $`M`, be an endomorphism of a monoid and write
$`N_n(\delta) = \delta * \tau(\delta) * \cdots * \tau^{n - 1}(\delta)` for the twisted norm
{forward_lean}`MonoidHom.twistedNorm τ n δ`. This file records what commutation between the iterates
$`\tau^i \delta` gives.

## Main results

* {forward}`MonoidHom.commute_twistedNorm_right`: an element commuting with $`\tau^i \delta` for all
  $`i < n` commutes with $`N_n(\delta)`.
* {forward}`MonoidHom.twistedNorm_mul_of_commute`:
  $`N_n(\delta \cdot \varepsilon) = N_n(\delta) \cdot N_n(\varepsilon)` when $`\tau^i \delta`
  commutes with $`\tau^j \varepsilon` for all $`j < i < n`.
* {forward}`MonoidHom.apply_twistedNorm_eq_self`: $`\tau` fixes $`N_n(\delta)` when
  $`\tau^n \delta = \delta` and $`\delta` commutes with its iterates $`\tau^i \delta`, $`i < n`.

The last statement is how fixed points of an endomorphism are produced from an orbit of pairwise
commuting subgroups: the twisted norm of an element of one of them, taken over the length of the
orbit, is fixed.
-/

public section

namespace MonoidHom

variable {M : Type*} [Monoid M]

/-- An element commuting with the iterates $`\tau^i \delta`, $`i < n`, commutes with the twisted
norm $`N_n(\delta)`. -/
theorem commute_twistedNorm_right (τ : M →* M) {n : ℕ} {x δ : M}
    (h : ∀ i < n, Commute x ((⇑τ)^[i] δ)) : Commute x (τ.twistedNorm n δ) := by
  rw [twistedNorm_eq_list_prod_iterate]
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact h i (List.mem_range.mp hi)

/-- The twisted norm is multiplicative on a pair of elements whose iterates commute:
$`N_n(\delta \cdot \varepsilon) = N_n(\delta) \cdot N_n(\varepsilon)` when $`\tau^i \delta` commutes
with $`\tau^j \varepsilon` for all $`j < i < n`. -/
theorem twistedNorm_mul_of_commute (τ : M →* M) {n : ℕ} {δ ε : M}
    (h : ∀ i < n, ∀ j < i, Commute ((⇑τ)^[i] δ) ((⇑τ)^[j] ε)) :
    τ.twistedNorm n (δ * ε) = τ.twistedNorm n δ * τ.twistedNorm n ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hε : Commute ε (τ (τ.twistedNorm n δ)) := by
      rw [map_twistedNorm τ (fun _ => rfl)]
      exact commute_twistedNorm_right τ fun i hi => by
        simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
          (h (i + 1) (Nat.succ_lt_succ hi) 0 (Nat.succ_pos i)).symm
    rw [twistedNorm_succ, twistedNorm_succ, twistedNorm_succ,
      ih fun i hi j hj => h i (Nat.lt_succ_of_lt hi) j hj, map_mul, mul_assoc δ, mul_assoc δ,
      ← mul_assoc ε, hε.eq, mul_assoc]

/-- If $`\tau^n \delta = \delta` and {lean}`δ` commutes with its iterates $`\tau^i \delta` for
$`i < n`, then {lean}`τ` fixes the twisted norm $`N_n(\delta)`. -/
theorem apply_twistedNorm_eq_self (τ : M →* M) {n : ℕ} {δ : M} (hδ : (⇑τ)^[n] δ = δ)
    (hcomm : ∀ i < n, Commute δ ((⇑τ)^[i] δ)) :
    τ (τ.twistedNorm n δ) = τ.twistedNorm n δ := by
  cases n with
  | zero => simp
  | succ n =>
    -- `δ` commutes with `τ (N_n(δ))`, the product of the iterates `τ^i δ` with `0 < i ≤ n`.
    have h : Commute δ (τ (τ.twistedNorm n δ)) := by
      rw [map_twistedNorm τ (fun _ => rfl)]
      exact commute_twistedNorm_right τ fun i hi => by
        simpa only [Function.iterate_succ_apply] using hcomm (i + 1) (Nat.succ_lt_succ hi)
    calc τ (τ.twistedNorm (n + 1) δ) = τ (τ.twistedNorm n δ) * (⇑τ)^[n + 1] δ := by
          rw [twistedNorm_succ', map_mul, Function.iterate_succ_apply']
      _ = τ.twistedNorm (n + 1) δ := by rw [hδ, ← h.eq, twistedNorm_succ]

end MonoidHom
