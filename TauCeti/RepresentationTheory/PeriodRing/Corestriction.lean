/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic
public import TauCeti.GroupTheory.TransversalWord

import TauCeti.RepresentationTheory.PeriodRing.Restrict

set_option doc.verso true

/-!
# Corestriction of period-trivialized cocycles

If $`c'` in {name}`Representation.periodCocycles` for $`B` and the restriction of $`\rho` to $`U` is
a $`B`-trivialized cocycle of a finite-index subgroup $`U \le \Gamma` with period
$`Y \in B \otimes_{R} T`, then for any transversal $`t : \Gamma / U \to \Gamma`, the transversal sum
$`g \mapsto \sum_{x \in \Gamma / U} \rho(t(x))\bigl(c'(\operatorname{lWord}(U, t, x, g))\bigr)` lies
in $`\operatorname{periodCocycles}_B(\rho)` with period
$`\sum_{x \in \Gamma / U} \operatorname{periodAction}(\rho, B, t(x), Y)`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/BlochKato.lean][BlochKato]
(the source's theorem on corestrictions of potentially crystalline representations).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/

public section

open scoped TensorProduct

namespace Representation

variable {R Γ B T : Type*} [CommRing R] [Group Γ] [CommRing B] [Algebra R B]
  [MulSemiringAction Γ B] [SMulCommClass Γ R B] [AddCommGroup T] [Module R T]

/-- Transversal sum sends a {lean}`B`-trivialized cocycle of a finite-index subgroup $`U \le \Gamma`
to a {lean}`B`-trivialized cocycle of {lean}`Γ` (with period
$`\sum_{x} \operatorname{periodAction}(\rho, B, t(x), Y)`). -/
theorem sum_lWord_mem_periodCocycles
    (ρ : Representation R Γ T) (U : Subgroup Γ) [Fintype (Γ ⧸ U)]
    (t : Γ ⧸ U → Γ) (ht : ∀ x : Γ ⧸ U, (QuotientGroup.mk (t x) : Γ ⧸ U) = x)
    {c' : U → T} (hc' : c' ∈ Representation.periodCocycles B (ρ.comp U.subtype)) :
    (fun g : Γ ↦ ∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) ∈
      ρ.periodCocycles B := by
  rw [mem_periodCocycles_iff] at hc' ⊢
  obtain ⟨Y, hY⟩ := hc'
  refine ⟨∑ x : Γ ⧸ U, ρ.periodAction B (t x) Y, fun g ↦ ?_⟩
  have hsum : (1 : B) ⊗ₜ[R] (∑ x : Γ ⧸ U,
      ρ (t x) (c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩)) =
      ∑ x : Γ ⧸ U, ρ.periodAction B (t x)
        ((1 : B) ⊗ₜ[R] c' ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩) := by
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [periodAction_tmul]
  have hreindex : ∑ x : Γ ⧸ U, ρ.periodAction B g (ρ.periodAction B (t x) Y) =
      ∑ x : Γ ⧸ U, ρ.periodAction B g (ρ.periodAction B (t (g⁻¹ • x)) Y) :=
    ((MulAction.bijective g⁻¹).sum_comp _).symm
  rw [hsum, map_sum, hreindex, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hY ⟨TauCeti.lWord U t x g, TauCeti.lWord_mem U t ht x g⟩,
    periodAction_comp ρ U.subtype (fun _ _ ↦ rfl), Subgroup.coe_subtype, map_sub,
    ← ρ.periodAction_mul_apply, ← ρ.periodAction_mul_apply, TauCeti.transversal_mul_lWord]

end Representation
