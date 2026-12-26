/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Ideal.Defs
import TauCeti.Algebra.Ring.Divisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideals from idempotent-gluing predicates

In a commutative ring $`A` where any two elements become comparable for divisibility after splitting
along an idempotent ({lean}`∀ a b, ∃ e, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a`, as holds
in every test ring), any predicate $`P : A \to \mathrm{Prop}` holding at $`0`, upward-closed under
divisibility, and gluing across orthogonal idempotents ($`P(e \cdot a)` and $`P((1 - e) \cdot a)`
imply $`P(a)`) defines an ideal {forward}`TauCeti.idealOfIdempotentGlue`.

## Main definitions and results

* {forward}`TauCeti.idealOfIdempotentGlue`: the ideal $`\{a \in A \mid P(a)\}` of an
  idempotent-gluing predicate.
* {forward}`TauCeti.mem_idealOfIdempotentGlue_iff`: membership in
  {forward (full := TauCeti.idealOfIdempotentGlue)}`idealOfIdempotentGlue` is $`P`.

## Provenance

Adapted and generalized from [grh-lean](https://github.com/lsernau/grh-lean) at commit
[cf8d579][grh-commit] (Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Cohomology/ProperBaseChange/Theorem.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/Cohomology/ProperBaseChange/Theorem.lean)
(the source's lemma that the images of unit points under the ι-sum vanish, the source's unit
vanishing ideal of a variety).

[grh-commit]: https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A]
variable (P : A → Prop) (h0 : P 0) (hdvd : ∀ {a b : A}, a ∣ b → P a → P b)
  (hglue : ∀ {a e : A}, IsIdempotentElem e → P (e * a) → P ((1 - e) * a) → P a)

/-- On an idempotent-comparable commutative ring {lean}`A`, a divisibility-closed predicate
{lean}`P : A → Prop` holding at $`0` that glues across orthogonal idempotents defines an ideal
{lean}`{a : A | P a}`. -/
def idealOfIdempotentGlue
    (h_comp : ∀ a b : A, ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) : Ideal A where
  carrier := {a : A | P a}
  zero_mem' := h0
  add_mem' {a b} ha hb := by
    obtain ⟨e, he, hab, hba⟩ := h_comp a b
    exact hglue he (hdvd (dvd_mul_add_of_dvd_mul hab) ha)
      (hdvd (by simpa only [add_comm] using dvd_mul_add_of_dvd_mul hba) hb)
  smul_mem' r _ ha := hdvd (dvd_mul_left _ r) ha

/-- Membership in {name}`idealOfIdempotentGlue` is the predicate {lean}`P`. -/
@[simp]
theorem mem_idealOfIdempotentGlue_iff
    {h_comp : ∀ a b : A, ∃ e : A, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a} {a : A} :
    a ∈ idealOfIdempotentGlue P h0 hdvd hglue h_comp ↔ P a :=
  Iff.rfl

end TauCeti
