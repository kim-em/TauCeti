/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import TauCeti.LinearAlgebra.TensorProduct.Eventual
import TauCeti.RepresentationTheory.PeriodRing.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Inertia criteria and descent for linear extensions on filter-based period invariants

For a representation $`\rho` of $`G` on an $`F`-vector space $`V`, a period ring $`B`, a subring
$`E` of invariant scalars, and a filter $`l` on $`G`, we establish the inertia criteria for
$`B`-linear endomorphisms $`\beta \in \operatorname{End}_B(B \otimes_{F} V)` agreeing with
{name}`Representation.periodAction` of ρ at $`B` and $`s` on period invariants:

* {forward}`Representation.eventually_forall_apply_eq_of_periodComparisonFilter_surjective`,
  {forward}`Representation.eventually_eq_one_of_periodComparisonFilter_surjective`, and
  {forward}`Representation.eventually_eq_one_of_periodComparisonFilter_surjective_of_commute`:
  $`B`-admissibility along $`l` fixes any finite set of tensors for $`l`-almost all $`g`, and with
  finiteness over $`B` or a commuting ring $`R` forces $`\beta = 1` for $`l`-almost all $`g`.
* {forward}`Representation.periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia`
  and {forward}`Representation.periodComparison_surjective_iff_forall_eq_one_of_inertia`: if $`\rho`
  is $`B`-admissible along $`l` and $`l` satisfies finite-index Galois descent along
  $`I \trianglelefteq G` and $`L \subseteq B`, then global $`B`-admissibility is equivalent to
  $`\beta s = 1` for all $`s \in j^{-1}(I)`.

## References

* J.-M. Fontaine, _Représentations ℓ-adiques potentiellement semi-stables_, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009),
  Chapter 5.
* Adapted from the grh-lean project (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/Crystalline/Regularity.lean][Regularity] (the source's lemma that the
  linear Frobenius of a crystalline representation is one, the source's lemma that for a potentially
  crystalline representation the linear Frobenius is eventually one, the source's lemma that a
  potentially crystalline representation whose inertia acts trivially is crystalline).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Regularity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Regularity.lean
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F B E V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

section Monoid

variable {G : Type*} [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- If {lean}`ρ` is {lean}`B`-admissible along {lean}`l` and {lean}`T` is any finite set of tensors
in $`B \otimes_{F} V`, then for {lean}`l`-almost all $`g`, every {lean}`B`-linear endomorphism
agreeing with {lean}`ρ.periodAction B` applied to $`g` on $`D_{B, l}(V)` fixes every element of
{lean}`T`. -/
theorem eventually_forall_apply_eq_of_periodComparisonFilter_surjective (ρ : Representation F G V)
    (l : Filter G) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (T : Finset (B ⊗[F] V)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) →
        ∀ t ∈ T, β t = t := by
  exact Filter.eventually_forall_apply_eq_of_subset_span (B := B) (fun g ↦ ρ.periodAction B g)
    (fun _ hd ↦ (mem_periodInvariantsFilter_iff ρ l).mp hd) T
    (by rw [(ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj]
        exact fun _ _ ↦ Submodule.mem_top)

/-- If {lean}`ρ` is {lean}`B`-admissible along {lean}`l` and $`B \otimes_{F} V` is finitely
generated over {lean}`B`, then for {lean}`l`-almost all $`g`, every {lean}`B`-linear endomorphism of
$`B \otimes_{F} V` agreeing with {lean}`ρ.periodAction B` applied to $`g` on $`D_{B, l}(V)` equals
$`1`. -/
theorem eventually_eq_one_of_periodComparisonFilter_surjective [Module.Finite B (B ⊗[F] V)]
    (ρ : Representation F G V) (l : Filter G)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) → β = 1 := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := B ⊗[F] V)
  filter_upwards [ρ.eventually_forall_apply_eq_of_periodComparisonFilter_surjective l hsurj S]
    with g hg β hβ
  exact LinearMap.ext_on hS fun s hs ↦ by rw [hg β hβ s hs, one_apply_eq_self]

/-- If {lean}`ρ` is {lean}`B`-admissible along {lean}`l` and {lean}`V` is finitely generated over a
commuting coefficient ring {lean}`R`, then for {lean}`l`-almost all $`g`, every {lean}`B`-linear
endomorphism of $`B \otimes_{F} V` commuting with the {lean}`R`-action on {lean}`V` and agreeing
with {lean}`ρ.periodAction B` applied to $`g` on $`D_{B, l}(V)` equals $`1`. -/
theorem eventually_eq_one_of_periodComparisonFilter_surjective_of_commute {R : Type*} [Semiring R]
    [Module R V] [SMulCommClass R F V] [Module.Finite R V] (ρ : Representation F G V)
    (l : Filter G) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ r : R, Commute ((DistribSMul.toLinearMap F V r).baseChange B) β) →
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) → β = 1 := by
  exact Filter.eventually_eq_one_of_span_eq_top_of_commute (A := F) (R := R)
    ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj) (fun g ↦ ρ.periodAction B g)
    (fun _ hd ↦ (mem_periodInvariantsFilter_iff ρ l).mp hd)

end Monoid

section Descent

variable {Γ G L : Type*} [Group Γ] [Group G] [MulSemiringAction Γ B] [SMulCommClass Γ F B]
  [SMulCommClass Γ E B] [Field L] [Algebra L B] [SMulCommClass F L B] [MulDistribMulAction G L]

/-- *Galois descent from inertia for filter-based period invariants.* If {lean}`ρ` is
{lean}`B`-admissible along a filter {lean}`l` such that for every $`S \in l` there is a subgroup
$`V' \le G` with $`j^{-1}(I \sqcup V')` of finite index,
$`\operatorname{fixingSubgroup}_G(\operatorname{fixedPoints}_{I \sqcup V'}(L)) \le I \sqcup V'`, and
{forward_lean}`(V' : Set G) ⊆ j '' S`, and every $`s \in j^{-1}(I)` fixes $`D_{B, l}(V)` pointwise,
then {lean}`ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia
    (ρ : Representation F Γ V) (j : Γ →* G) (I : Subgroup G) [I.Normal] (l : Filter Γ)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hl : ∀ S ∈ l, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧ (V' : Set G) ⊆ j '' S)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (hI : ∀ s : Γ, j s ∈ I → ∀ x ∈ ρ.periodInvariantsFilter B E l, ρ.periodAction B s x = x) :
    Function.Surjective (ρ.periodComparison B E) :=
  periodComparison_surjective_of_normal_fixing E ρ j I hL
    ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj)
    (fun x hx g hg ↦ hI g hg x hx) fun x hx ↦
      let ⟨V', hfin, hU, hsub⟩ :=
        hl {t : Γ | ρ.periodAction B t x = x} ((mem_periodInvariantsFilter_iff ρ l).mp hx)
      ⟨V', hfin, hU, fun _ hv ↦ hsub hv⟩

/-- *Inertia criterion for global {lean}`B`-admissibility.* Assuming {lean}`hL`, finite-index Galois
descent {lean}`hl` along $`I \trianglelefteq G` and $`L \subseteq B`, and {lean}`B`-admissibility
along {lean}`l` ({lean}`hsurj`), if $`\beta s hs` is a {lean}`B`-linear extension of
$`\operatorname{periodAction}_{\rho}(B, s)` on $`D_{B, l}(V)` for every $`s` with $`j s \in I`, then
{lean}`ρ.periodComparison B E` is surjective if and only if $`\beta s hs = 1` for all such $`s`. -/
theorem periodComparison_surjective_iff_forall_eq_one_of_inertia
    (ρ : Representation F Γ V) (j : Γ →* G) (I : Subgroup G) [I.Normal] (l : Filter Γ)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hl : ∀ S ∈ l, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧ (V' : Set G) ⊆ j '' S)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (β : (s : Γ) → j s ∈ I → Module.End B (B ⊗[F] V))
    (hβ : ∀ (s : Γ) (hs : j s ∈ I), ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β s hs x = ρ.periodAction B s x) :
    Function.Surjective (ρ.periodComparison B E) ↔ ∀ (s : Γ) (hs : j s ∈ I), β s hs = 1 :=
  ⟨fun hglob s hs ↦ ρ.eq_one_of_periodComparison_surjective s hglob fun x hx ↦
      hβ s hs x (ρ.periodInvariantsFilter_antitone le_top
        ((ρ.periodInvariantsFilter_top (B := B) (E := E)).symm ▸ hx)),
    fun h1 ↦ periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia
      ρ j I l hL hl hsurj fun s hs x hx ↦ by rw [← hβ s hs x hx, h1 s hs, one_apply_eq_self]⟩

end Descent

end Representation
