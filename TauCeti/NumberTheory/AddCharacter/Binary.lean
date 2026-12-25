/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.FieldTheory.Finite.ArtinSchreier
import scripts.DocRoles

set_option doc.verso true

/-!
# Artin–Schreier fibers and the binary additive character

Over a finite field $`F` of characteristic two, the fibers of the map $`t \mapsto t^2 + t` have size
two or zero according to the absolute trace. A trace character
$`s \mapsto \psi_0(\operatorname{Tr} s)`, for a nontrivial character $`\psi_0` of {lean}`ZMod 2`
with values in a domain, records these sizes as $`1 + \psi_0(\operatorname{Tr} s)`; so does the
canonical additive character. Summing over the fibers, a sum of $`f(t^2 + t)` over $`t \in F` is the
sum of $`(1 + \psi_0(\operatorname{Tr} s)) f(s)` over $`s \in F`.

## Main results

* {forward}`TauCeti.FiniteField.natCard_sq_add_self_eq_one_add_apply_trace`: the fiber of
  $`t \mapsto t^2 + t` over $`s` has $`1 + \psi_0(\operatorname{Tr} s)` elements.
* {forward}`TauCeti.FiniteField.sum_comp_sq_add_self`:
  $`\sum_{t \in F} f(t^2 + t) = \sum_{s \in F} (1 + \psi_0(\operatorname{Tr} s)) f(s)`.
* {forward}`TauCeti.FiniteField.natCard_sq_add_self_eq_one_add_stdAddChar`: the same count for the
  canonical additive character.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [Field F] [Finite F]

section TraceCharacter

variable [Algebra (ZMod 2) F] {K : Type*} [CommRing K] [IsDomain K]
  {ψ₀ : AddChar (ZMod 2) K}

/-- *Artin–Schreier fibers.* Over a finite field {lean}`F` of characteristic two, for a nontrivial
character {lean}`ψ₀` of {lean}`ZMod 2` with values in a domain, the equation $`t^2 + t = s` has
$`1 + \psi_0(\operatorname{Tr} s)` solutions in {lean}`F`, where $`\operatorname{Tr}` is the trace
to {lean}`ZMod 2`: two if $`\operatorname{Tr} s = 0`, none otherwise. -/
theorem natCard_sq_add_self_eq_one_add_apply_trace (hψ₀ : ψ₀ ≠ 1) (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : K) = 1 + ψ₀ (Algebra.trace (ZMod 2) F s) := by
  have := charP_two_of_algebra_zmod_two F
  -- the relative Artin–Schreier map over `ZMod 2` is `t ↦ t ^ 2 - t = t ^ 2 + t`, and the sum
  -- over `ZMod 2 = {0, 1}` is `ψ₀ 0 + ψ₀ (Tr s)`
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  simpa [CharTwo.sub_eq_add, ZMod.card, huniv] using
    natCard_pow_card_sub_eq_sum_addChar (E := F) hψ₀ s

/-- *Summation over Artin–Schreier fibers.* Over a finite field {lean}`F` of characteristic two, for
a nontrivial character {lean}`ψ₀` of {lean}`ZMod 2` with values in a domain and any $`f : F \to K`,
$`\sum_{t \in F} f(t^2 + t) = \sum_{s \in F} (1 + \psi_0(\operatorname{Tr} s)) f(s)`. -/
theorem sum_comp_sq_add_self [Fintype F] (hψ₀ : ψ₀ ≠ 1) (f : F → K) :
    ∑ t : F, f (t ^ 2 + t) = ∑ s : F, (1 + ψ₀ (Algebra.trace (ZMod 2) F s)) * f s := by
  classical
  rw [← sum_card_filter_nsmul_eq_sum_comp (fun t _ ↦ Finset.mem_univ (t ^ 2 + t)) f]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [nsmul_eq_mul, ← natCard_sq_add_self_eq_one_add_apply_trace hψ₀, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end TraceCharacter

/-- An Artin–Schreier fiber over a binary field has size one plus the canonical character. -/
theorem natCard_sq_add_self_eq_one_add_stdAddChar [CharP F 2] (s : F) :
    (Nat.card {t : F // t ^ 2 + t = s} : ℂ) = 1 + stdAddChar F s := by
  let := ZMod.algebra F 2
  rw [natCard_sq_add_self_eq_one_add_apply_trace (stdAddChar_zmod 2 ▸ stdAddChar_ne_one _),
    stdAddChar_apply (p := 2)]

end TauCeti.FiniteField
