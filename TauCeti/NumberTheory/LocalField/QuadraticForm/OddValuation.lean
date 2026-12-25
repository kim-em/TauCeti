/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import TauCeti.NumberTheory.LocalField.QuadraticForm.UnramifiedClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic norms for a radicand of odd valuation

Let $`K` be a nonarchimedean local field with $`2 \ne 0`, and let $`a \in K^x` have odd normalized
valuation $`v_K(a)`, so that $`K(\sqrt{a})/K` is ramified. This file exhibits an explicit non-norm
from $`K(\sqrt{a})`, in every residue characteristic. If $`\Delta` is the unramified class, whose
norms are exactly the elements of even valuation ({name}`TauCeti.exists_unramified_class`), then
$`(\Delta, a)_K = (-1)^{v_K(a)} = -1`, and by symmetry $`(a, \Delta)_K = -1`. So $`\Delta`, a unit,
is not a norm from $`K(\sqrt{a})`. This is the explicit witness for the nondegeneracy of the Hilbert
symbol at a radicand of odd valuation.

## Main results

* {forward}`TauCeti.hilbertSymbol_eq_neg_one_of_unramified_class_of_odd`: $`(a, \Delta)_K = -1` for
  the unramified class $`\Delta`.
* {forward}`TauCeti.exists_hilbertSymbol_eq_neg_one_of_odd`: there is a $`b \in K^x` of valuation
  zero, the unramified class, with $`(a, b)_K = -1`.

The index theorem for every nonsquare radicand, and the resulting bimultiplicativity of the Hilbert
symbol, are in {module -checked}`TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity`.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §63A.
* J.-P. Serre, _A Course in Arithmetic_, Chapter III, §1.
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- *An odd-valuation radicand against the unramified class.* If $`v_K(a)` is odd and the norms
from $`K(\sqrt{\Delta})` are exactly the elements of even valuation, as for the class of
{name}`TauCeti.exists_unramified_class`, then $`(a, \Delta)_K = -1`. -/
theorem hilbertSymbol_eq_neg_one_of_unramified_class_of_odd (h2 : (2 : K) ≠ 0) {a Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd)
    (ha : Odd (normalizedValuation K a).toAdd) :
    hilbertSymbol a Δ = -1 := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  rw [hilbertSymbol_comm, hilbertSymbol_unramified hΔ]
  simp only [Int.not_even_iff_odd.mpr ha, ↓reduceIte]

/-- *Nondegeneracy for a radicand of odd valuation.* If $`v_K(a)` is odd, there is $`b \in K^x` of
valuation zero with $`(a, b)_K = -1`, namely the unramified class. -/
theorem exists_hilbertSymbol_eq_neg_one_of_odd (h2 : (2 : K) ≠ 0) {a : Kˣ}
    (ha : Odd (normalizedValuation K a).toAdd) :
    ∃ b : Kˣ, (normalizedValuation K b).toAdd = 0 ∧ hilbertSymbol a b = -1 := by
  obtain ⟨Δ, -, hΔ0, -, hΔ⟩ := exists_unramified_class h2
  exact ⟨Δ, hΔ0, hilbertSymbol_eq_neg_one_of_unramified_class_of_odd h2 hΔ ha⟩

end TauCeti
