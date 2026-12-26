/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.RepresentationTheory.GaloisDescent.FiniteIndex
import TauCeti.RepresentationTheory.PeriodRing.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois descent for period invariants and admissibility

For a commutative $`F`-algebra $`B` with a $`\Gamma`-action by $`F`-algebra automorphisms, a
homomorphism $`j` from $`\Gamma` to $`G`, and a field $`L` of scalars in $`B` with a compatible
$`G`-action, finite-index semilinear Galois descent
({name}`TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex`) shows that every vector in
$`B \otimes_{F} V` fixed by $`j^{-1}(U)` (for $`U \le G` with $`[\Gamma : j^{-1}(U)] < \infty` and
$`\operatorname{fixingSubgroup}(G, L^U) \le U`) lies in the $`L`-span of $`D_B(V)`. Consequently,
surjectivity and (for regular period rings) bijectivity of Fontaine's comparison map descend from
$`j^{-1}(U)` to $`\Gamma`, while surjectivity also follows from a $`B`-spanning set of
$`j^{-1}(I)`-fixed vectors ($`I \lhd G`) whose stabilizers cover subgroups $`V' \le G` with
$`I \sqcup V'` satisfying the finite-index Galois condition.

## Main results

* {forward}`Representation.periodRepresentation_smul_of_algebraMap`
* {forward}`Representation.mem_span_periodInvariants_of_finiteIndex`
* {forward}`Representation.periodComparison_surjective_of_finiteIndex`,
  {forward}`Representation.periodComparison_bijective_iff_comp_subtype_of_finiteIndex`
* {forward}`Representation.periodComparison_surjective_of_normal_fixing`

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5;
  J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque 223 (1994), 113–184.
* Adapted from [grh-lean](https://github.com/lsernau/grh-lean) at commit
  [647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe)
  (Apache 2.0, Copyright 2026 Anthropic, PBC),
  [src/Lib/PadicHodge/Crystalline/Regularity.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/PadicHodge/Crystalline/Regularity.lean)
  (the source's theorem that a potentially crystalline representation is crystalline when inertia
  fixes it), generalized to arbitrary period rings and finite-index Galois subgroups.
-/

public section

open TensorProduct
open scoped TensorProduct

namespace Representation

variable {F Γ B V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]

section Monoid
variable {G : Type*} [Monoid Γ] [MulSemiringAction Γ B] [SMulCommClass Γ F B]

/-- {name}`periodRepresentation` is semilinear over a scalar ring {lean}`L` of {lean}`B` along
{lean}`j : Γ →* G`. -/
theorem periodRepresentation_smul_of_algebraMap {L : Type*} [Monoid G] [CommSemiring L]
    [Algebra L B] [SMulCommClass F L B] [SMul G L] (ρ : Representation F Γ V) (j : Γ →* G)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (g : Γ) (a : L) (y : B ⊗[F] V) :
    ρ.periodRepresentation B g (a • y) = (j g • a) • ρ.periodRepresentation B g y := by
  rw [← algebraMap_smul B a y, ρ.periodRepresentation_smul g, hL, algebraMap_smul]

end Monoid

section Descent
variable {G L : Type*} [Group Γ] [Group G] [MulSemiringAction Γ B] [SMulCommClass Γ F B]
  [Field L] [Algebra L B] [SMulCommClass F L B] [MulDistribMulAction G L]
variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]

/-- *Finite-index Galois descent for period invariants.* Every element of $`B \otimes_{F} V` fixed
by $`j^{-1}(U)` lies in the {lean}`L`-span of $`D_B(V)`. -/
theorem mem_span_periodInvariants_of_finiteIndex (ρ : Representation F Γ V) (j : Γ →* G)
    (U : Subgroup G) [(U.comap j).FiniteIndex]
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hU : fixingSubgroup G (MulAction.fixedPoints U L) ≤ U)
    {x : B ⊗[F] V} (hx : ∀ g : Γ, j g ∈ U → ρ.periodAction B g x = x) :
    x ∈ Submodule.span L (ρ.periodInvariants B E : Set (B ⊗[F] V)) := by
  rw [← ρ.coe_invariants_periodRepresentation B E]
  exact TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex (k := F)
    (τ := ρ.periodRepresentation B) j U hU
    (periodRepresentation_smul_of_algebraMap ρ j hL)
    (fun g hg ↦ (ρ.periodRepresentation_apply g x).trans (hx g hg))

/-- *Finite-index Galois descent of surjectivity of Fontaine's comparison map.* If
$`[\Gamma : j^{-1}(U)] < \infty`, $`\operatorname{fixingSubgroup}(G, L^U) \le U`, the
{lean}`Γ`-action on {lean}`B` is compatible with the {lean}`G`-action on {lean}`L` along {lean}`j`,
and the comparison map of the restriction of {lean}`ρ` to $`j^{-1}(U)` is surjective, then
{lean}`ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_finiteIndex (ρ : Representation F Γ V) (E' : Type*)
    [CommSemiring E'] [Algebra E' B] [SMulCommClass F E' B] (j : Γ →* G) (U : Subgroup G)
    [(U.comap j).FiniteIndex] [SMulCommClass (U.comap j) E' B]
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hU : fixingSubgroup G (MulAction.fixedPoints U L) ≤ U)
    (hsurj : Function.Surjective (periodComparison B (ρ.comp (U.comap j).subtype) E')) :
    Function.Surjective (ρ.periodComparison B E) := by
  rw [periodComparison_surjective_iff_span_eq_top, eq_top_iff,
    ← (periodComparison_surjective_iff_span_eq_top B _ E').mp hsurj, Submodule.span_le]
  intro x hx
  refine Submodule.span_subset_span L B _
    (mem_span_periodInvariants_of_finiteIndex E ρ j U hL hU fun g hg ↦ ?_)
  have hfix := (mem_periodInvariants_iff (ρ.comp (U.comap j).subtype)).mp hx ⟨g, hg⟩
  rwa [periodAction_comp ρ (U.comap j).subtype (fun _ _ ↦ rfl)] at hfix

/-- *Equivalence of admissibility under a finite-index Galois subgroup.* When {lean}`B` is regular
for both {lean}`Γ` and $`j^{-1}(U)`, {lean}`ρ` is {lean}`B`-admissible iff its restriction to
$`j^{-1}(U)` is {lean}`B`-admissible. -/
theorem periodComparison_bijective_iff_comp_subtype_of_finiteIndex {E E' : Type*}
    [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]
    [Field E'] [Algebra E' B] [SMulCommClass F E' B] (ρ : Representation F Γ V) (j : Γ →* G)
    (U : Subgroup G) [(U.comap j).FiniteIndex] [SMulCommClass (U.comap j) E' B]
    (h : TauCeti.IsRegularPeriodRing F E Γ B)
    (h' : TauCeti.IsRegularPeriodRing F E' (U.comap j) B)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hU : fixingSubgroup G (MulAction.fixedPoints U L) ≤ U) :
    Function.Bijective (ρ.periodComparison B E) ↔
      Function.Bijective (periodComparison B (ρ.comp (U.comap j).subtype) E') :=
  ⟨fun hbij ↦
      periodComparison_bijective_comp ρ (U.comap j).subtype (fun _ _ ↦ rfl) E h' hbij.surjective,
    fun hbij ↦ ⟨ρ.periodComparison_injective h,
      periodComparison_surjective_of_finiteIndex E ρ E' j U hL hU hbij.surjective⟩⟩

/-- *Descent of surjectivity of Fontaine's comparison map from a normal subgroup.* If $`I \lhd G` is
normal and {lean}`S` spans $`B \otimes_{F} V` over {lean}`B`, with every $`x \in S` fixed by
$`j^{-1}(I)` and admitting $`V' \le G` whose elements lift to $`x`-fixing elements of {lean}`Γ` with
$`I \sqcup V'` satisfying the finite-index Galois condition, then {lean}`ρ.periodComparison B E` is
surjective. -/
theorem periodComparison_surjective_of_normal_fixing (ρ : Representation F Γ V) (j : Γ →* G)
    (I : Subgroup G) [I.Normal]
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    {S : Set (B ⊗[F] V)} (hS : Submodule.span B S = ⊤)
    (hI : ∀ x ∈ S, ∀ g : Γ, j g ∈ I → ρ.periodAction B g x = x)
    (hV : ∀ x ∈ S, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧
      ∀ v ∈ V', ∃ t : Γ, ρ.periodAction B t x = x ∧ j t = v) :
    Function.Surjective (ρ.periodComparison B E) := by
  rw [periodComparison_surjective_iff_span_eq_top, eq_top_iff, ← hS, Submodule.span_le]
  intro x hx
  obtain ⟨V', hfin, hU, hVx⟩ := hV x hx
  exact Submodule.span_subset_span L B _
    (mem_span_periodInvariants_of_finiteIndex E ρ j (I ⊔ V') hL hU fun g hg ↦ by
      let : MulAction Γ (B ⊗[F] V) := MulAction.compHom (B ⊗[F] V) (ρ.periodRepresentation B)
      have hsmul (γ : Γ) (y : B ⊗[F] V) : γ • y = ρ.periodAction B γ y := by
        rw [MulAction.compHom_smul_def, Module.End.smul_def, ρ.periodRepresentation_apply]
      rw [← hsmul]
      exact MulAction.smul_eq_self_of_mem_sup_of_normal j
        (fun g' hg' ↦ (hsmul g' x).trans (hI x hx g' hg'))
        (fun v hv ↦ let ⟨t, ht, hjt⟩ := hVx v hv
          ⟨t, (hsmul t x).trans ht, hjt⟩)
        hg)

end Descent

end Representation
