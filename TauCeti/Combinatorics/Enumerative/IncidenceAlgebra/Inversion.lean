/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Möbius inversion with finite principal order ideals

Let $`\alpha` be a locally finite partial order in which every principal order ideal
{name}`Finset.Iic` $`x` is finite. No bottom element is assumed. Then lower sums are inverted by the
Möbius function of $`\alpha`, and the inversion is an equivalence. Mathlib's
{name}`IncidenceAlgebra.moebius_inversion_bot` is the forward implication for orders with a bottom
element.

## Main results

* {forward}`IncidenceAlgebra.sum_Iic_eq_iff`: $`g x = \sum_{y \le x} f y` for all $`x` if and only
  if $`f x = \sum_{y \le x} \mu(y, x) g y` for all $`x`.
* {forward}`IncidenceAlgebra.sum_Ici_eq_iff`: the dual form, for finite principal order filters
  {name}`Finset.Ici` $`x`.

## References

* R. P. Stanley, _Enumerative Combinatorics, Volume 1_, 2nd ed., Propositions 3.7.1 and 3.7.2,
  pp. 264–265.
* B. Braams, [lean-COMB](https://github.com/bjbraams/lean-COMB), file
  COMB/GeneratingFunctions/Mobius.lean, {url}`https://github.com/bjbraams/lean-COMB`.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {𝕜 α : Type*} [NonAssocRing 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- *Möbius inversion* in a locally finite partial order whose principal order ideals
{name}`Finset.Iic` $`x` are finite, with no bottom element assumed: $`g x = \sum_{y \le x} f y` for
all $`x` if and only if $`f x = \sum_{y \le x} \mu(y, x) g y` for all $`x`. -/
theorem sum_Iic_eq_iff [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Iic x, f y) ↔ ∀ x, f x = ∑ y ∈ Iic x, mu 𝕜 y x * g y := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simp_rw [h, mul_sum]
    rw [sum_comm' (t' := Iic x) (s' := fun z ↦ Icc z x) (by grind [le_trans])]
    have hsum (z : α) : ∑ y ∈ Icc z x, mu 𝕜 y x = if z = x then 1 else 0 := by
      simp_rw [← map_mu (Int.castAddHom 𝕜) (by simp), ← map_sum, sum_Icc_mu_left]
      split <;> simp
    simp [← sum_mul, hsum]
  · simp_rw [h, sum_Iic_sum_Iic_mu_mul]

/-- *Möbius inversion*, dual form, in a locally finite partial order whose principal order filters
{name}`Finset.Ici` $`x` are finite: $`g x = \sum_{y \ge x} f y` for all $`x` if and only if
$`f x = \sum_{y \ge x} \mu(x, y) g y` for all $`x`. -/
theorem sum_Ici_eq_iff [LocallyFiniteOrderTop α] (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Ici x, f y) ↔ ∀ x, f x = ∑ y ∈ Ici x, mu 𝕜 x y * g y := by
  have hdual (a b : α) : mu 𝕜 (OrderDual.toDual a) (OrderDual.toDual b) = mu 𝕜 b a := by
    rw [← map_mu (Int.castAddHom 𝕜) (by simp), mu_toDual, map_mu _ (by simp)]
  simpa [OrderDual.forall, Iic_toDual, hdual] using
    sum_Iic_eq_iff (f ∘ OrderDual.ofDual) (g ∘ OrderDual.ofDual)

end IncidenceAlgebra
