/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.LinearFormExponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Mahler classification: U-numbers

{forward}`TauCeti.IsUNumber` means that some Mahler exponent is infinite.
{forward}`Liouville.isUNumber` uses the degree-one criterion
{name}`TauCeti.mahlerExponent_one_eq_top_iff` from
{module}`TauCeti.NumberTheory.DiophantineApproximation.LinearFormExponent`.
-/

public section

namespace TauCeti

/-- A real number is a Mahler U-number if {forward_lean}`mahlerExponent n ξ` is infinite for some
$`n`. See Bugeaud, _Approximation by Algebraic Numbers_, Chapter 3. -/
def IsUNumber (ξ : ℝ) : Prop :=
  ∃ n : ℕ, mahlerExponent n ξ = ⊤

/-- Membership in the Mahler class {name}`IsUNumber` is equivalent to having an infinite exponent.
This is deliberately not tagged {attr}`@[simp]`: simplification should preserve the named predicate.
-/
theorem isUNumber_iff {ξ : ℝ} : IsUNumber ξ ↔ ∃ n : ℕ, mahlerExponent n ξ = ⊤ :=
  (Iff.rfl)

/-- A {name}`Liouville` number is a Mahler {name}`IsUNumber`, witnessed by degree one. -/
theorem _root_.Liouville.isUNumber {ξ : ℝ} (h : Liouville ξ) : IsUNumber ξ :=
  isUNumber_iff.2 ⟨1, (mahlerExponent_one_eq_top_iff ξ).2 h⟩

end TauCeti
