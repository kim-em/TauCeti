/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending functions on {forward_lean}`Fin t` along {name}`Fin.val`

A function {forward_lean}`(f : Fin n → α)` extends along {forward_lean}`(Fin.val : Fin n → ℕ)` with
a fallback $`g : \mathbb{N} \to \alpha`. Inside the range the extension is $`f` (Mathlib's
{name}`Function.Injective.extend_apply` with {name}`Fin.val_injective`); outside the range it is
$`g`.

A function on {forward_lean}`Fin t` is often the restriction
$`(s : \operatorname{Fin}(t)) \mapsto f(s)` of a function $`f` on $`\mathbb{N}`, for instance the
history of a sequence before time $`t`. Extending it back to $`\mathbb{N}` along {name}`Fin.val`
with a fallback $`g` recovers $`f` below $`t`.

## Main results

* {forward}`Fin.extend_val_apply_of_lt`: the extension of
  $`(s : \operatorname{Fin}(t)) \mapsto f(s)` along {name}`Fin.val` agrees with $`f` at every
  $`s < t`, whatever the fallback.
* {forward}`Fin.extend_val_apply_of_le`: for $`n \le y`,
  {forward_lean}`Function.extend Fin.val f g y = g y`.
-/

public section

namespace Fin

/-- Extending the restriction {lean}`fun s : Fin t ↦ f s` of $`f : \mathbb{N} \to \alpha` along
{name}`Fin.val`, with any fallback {lean}`g`, recovers {lean}`f s` at every $`s < t`. -/
theorem extend_val_apply_of_lt {α : Sort*} (f g : ℕ → α) {s t : ℕ} (hs : s < t) :
    Function.extend Fin.val (fun s : Fin t ↦ f s) g s = f s :=
  Fin.val_injective.extend_apply (fun s : Fin t ↦ f s) g ⟨s, hs⟩

/-- At a natural number {lean}`y` with $`n \le y`, outside the range of {name}`Fin.val`, the
extension of {lean}`f : Fin n → α` along {name}`Fin.val` takes the value {lean}`g y` of the fallback
function. -/
@[simp]
theorem extend_val_apply_of_le {α : Sort*} {n : ℕ} (f : Fin n → α) (g : ℕ → α) {y : ℕ}
    (h : n ≤ y) : Function.extend Fin.val f g y = g y :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ by
    rw [← ha] at h
    exact absurd a.isLt (Nat.not_lt.2 h)

end Fin
