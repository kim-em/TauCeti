/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Order.Filter.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Eventually periodic sequences on $`\mathbb{N}`

A sequence $`a : \mathbb{N} \to \alpha` with $`a(n + p) = a(n)` for all $`n \ge N` is periodic of
period $`p` beyond the preperiod $`N`. This file reduces its values beyond $`N` to the window
$`[N, N + p)`, the eventually periodic variant of Mathlib's {name}`Function.Periodic.map_mod_nat`.

## Main results

* {forward}`TauCeti.Nat.apply_eq_apply_add_sub_mod`: beyond the preperiod $`N`, the value at $`n` is
  the value at $`N + (n - N) \bmod p`.
* {forward}`Function.Periodic.eventuallyEq_comp_of_eventually_mod`: if $`f : \mathbb{N} \to \alpha`
  is $`d`-periodic and $`a(m) \bmod d = b \bmod d` eventually along a filter $`l`, then $`f(a(m))`
  is eventually equal to $`f(b)`.
-/

public section

namespace TauCeti.Nat

/-- Beyond the preperiod {lean}`N`, an eventually periodic sequence takes at {lean}`n` its value at
the representative of {lean}`n` modulo {lean}`p` in $`[N, N + p)`. -/
theorem apply_eq_apply_add_sub_mod {α : Type*} {a : ℕ → α} {N p : ℕ}
    (h : ∀ n, N ≤ n → a (n + p) = a n) {n : ℕ} (hn : N ≤ n) : a n = a (N + (n - N) % p) := by
  have hper : Function.Periodic (fun m ↦ a (N + m)) p := fun m ↦
    (congrArg a (Nat.add_assoc N m p).symm).trans (h _ (Nat.le_add_right N m))
  simpa [Nat.add_sub_cancel' hn] using (hper.map_mod_nat (n - N)).symm

end TauCeti.Nat

/-- If $`f : \mathbb{N} \to \alpha` is {lean}`d`-periodic and $`a(m) \bmod d = b \bmod d` eventually
along a filter {lean}`l`, then $`f(a(m))` is eventually equal to {lean}`f b` along {lean}`l`. -/
theorem Function.Periodic.eventuallyEq_comp_of_eventually_mod {α β : Type*} {f : ℕ → α} {d : ℕ}
    (hd : Function.Periodic f d) {l : Filter β} {a : β → ℕ} {b : ℕ}
    (ha : ∀ᶠ m in l, a m % d = b % d) :
    (fun m ↦ f (a m)) =ᶠ[l] fun _ ↦ f b :=
  l.sets_of_superset ha fun m (hm : a m % d = b % d) ↦
    (hd.map_mod_nat (a m)).symm.trans <| (congrArg f hm).trans (hd.map_mod_nat b)
