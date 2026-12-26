/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Uniform
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition

import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# $`A\langle X_1, \ldots, X_k\rangle / (X_i^2)` is not uniform

Let $`A` be a nonzero Hausdorff Tate ring and $`A\langle X_1, \ldots, X_k\rangle` the ring of
restricted power series over it. For each variable $`X_i` the quotient
$`A\langle X_1, \ldots, X_k\rangle / (X_i^2)`, with the quotient topology, is not uniform.

The class of $`X_i` is nilpotent, while in a uniform Tate ring every nilpotent lies in the closure
of zero ({name}`TauCeti.Huber.IsUniform.nilradical_le_closure_bot`): every rescaling
$`\varpi^{-n} X_i` is nilpotent, hence power-bounded. But the coefficient of the monomial $`X_i` is
continuous and vanishes on $`(X_i^2)`, so $`X_i` is not in the closure of $`(X_i^2)`.

## Main results

* {forward}`TauCeti.Huber.not_isUniform_quotient_span_weightedX_sq`: $`A\langle X\rangle / (X_i^2)`
  is not uniform for every nonzero Hausdorff Tate ring $`A`.

## References

* D. Hansen, K. S. Kedlaya, _Sheafiness criteria for Huber rings_, Definition 2.3.
-/

public section

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [T0Space A] {k : ℕ}

/-- Every element of $`\operatorname{closure}(X_i^2)` in $`A\langle X_1, \ldots, X_k\rangle` has
zero coefficient at the monomial $`X_i`: every multiple of $`X_i^2` does, and that coefficient is
continuous with closed zero set. -/
private theorem coeff_single_eq_zero_of_mem_closure_span_weightedX_sq (i : Fin k)
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : f ∈ closure (Ideal.span
      {weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight i ^ 2} : Set _)) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f : MvPowerSeries (Fin k) A) = 0 := by
  refine closure_minimal (fun g hg ↦ ?_) (isClosed_singleton.preimage
    (continuous_coeff_one_weight (Finsupp.single i 1))) hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hg
  simp [coe_weightedX, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial]

/-- *$`A\langle X_1, \ldots, X_k\rangle / (X_i^2)` is not uniform* over a nonzero Hausdorff Tate
ring {lean}`A`. The class of $`X_i` is nilpotent, so in a uniform Tate ring it would lie in the
closure of zero; but every element of the closure of $`(X_i^2)` has zero coefficient at $`X_i`. -/
theorem not_isUniform_quotient_span_weightedX_sq [Nontrivial A] (i : Fin k) :
    ¬ IsUniform (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight ⧸
        Ideal.span
          {weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight i ^ 2}) := by
  intro h
  set J := Ideal.span {weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight i ^ 2}
  have hX : Ideal.Quotient.mk J (weightedX _ isWeightFamily_one_weight i) ∈
      (⊥ : Ideal _).closure := h.nilradical_le_closure_bot (mem_nilradical.mpr ⟨2, by
    rw [← map_pow (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl⟩)
  rw [← SetLike.mem_coe, Ideal.coe_closure, Submodule.bot_coe, ← Set.mem_preimage,
    (QuotientRing.isOpenQuotientMap_mk J).isOpenMap.preimage_closure_eq_closure_preimage
      continuous_quot_mk] at hX
  have := coeff_single_eq_zero_of_mem_closure_span_weightedX_sq i
    (closure_mono (fun _ ↦ Ideal.Quotient.eq_zero_iff_mem.mp) hX)
  simp [coe_weightedX, MvPowerSeries.coeff_X] at this

end TauCeti.Huber
