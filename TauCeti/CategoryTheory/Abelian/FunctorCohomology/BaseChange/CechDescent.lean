/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.ShortExact
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech descent for flat base change in functor cohomology

For a relation a subfunctor $`R` of $`V \otimes L` (a {name}`CategoryTheory.Subfunctor`) on
$`C \to \operatorname{Type}_w` for which every point of $`V` admits a witness in $`L`, the witnessed
chain complex ({forward}`CategoryTheory.Witnessed`) yields short exact sequences relating the
cokernels of the boundary maps in successive degrees to the free abelian functors on
$`\operatorname{Witnessed.functor}(R, m + 1)` ({name}`CategoryTheory.Witnessed.functor`).
By induction on {name}`TauCeti.BijectiveUpTo` using the stepwise four-lemma
{name}`CategoryTheory.Functor.bijectiveUpTo_extBaseChange_X₃_of_shortExact`, if every
$`\operatorname{Witnessed.functor}(R, m + 1) \ggg \operatorname{AddCommGrpCat.free}` has flat
base change, then so does $`V \ggg \operatorname{AddCommGrpCat.free}`
({forward}`CategoryTheory.Functor.hasFlatBaseChange_free_of_witnessed`).

## Main results

* {forward}`CategoryTheory.Functor.hasFlatBaseChange_free_of_witnessed`: Čech descent for
  {name (full := CategoryTheory.Functor.HasFlatBaseChange)}`HasFlatBaseChange` along a relation
  $`R`, a {name}`CategoryTheory.Subfunctor` of $`V \otimes L`, with everywhere-existent witnesses.

## Provenance

Adapted and generalized from the source's Čech descent step lemma and the source's lemma that all
comparisons are bijective for free abelian functors on Čech ranges in
[src/Lib/Cohomology/Etale/BijectiveComparisons.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Cohomology/Etale/BijectiveComparisons.lean)
of {lit}`grh-lean` (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), specialized to {name}`CategoryTheory.Functor.HasFlatBaseChange` via
{forward}`CategoryTheory.Witnessed` and {name}`TauCeti.BijectiveUpTo`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory TauCeti

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- *Čech descent for flat base change.* If {lean}`R : Subfunctor (V ⊗ L)` is a relation for which
every point $`v \in V(A)` admits a witness $`l \in L(A)` with $`(v, l) \in R(A)`, and the free
abelian functor on {name}`CategoryTheory.Witnessed.functor` applied to $`R` and $`m + 1` has flat
base change for every $`m`, then {lean}`V ⋙ AddCommGrpCat.free` has flat base change. -/
theorem hasFlatBaseChange_free_of_witnessed {V L : C ⥤ Type w} (R : Subfunctor (V ⊗ L))
    (hR : ∀ (A : C) (v : V.obj A), ∃ l : L.obj A, (v, l) ∈ R.obj A)
    (hW : ∀ m : ℕ, HasFlatBaseChange.{t} (Witnessed.functor R (m + 1) ⋙ AddCommGrpCat.free)) :
    HasFlatBaseChange.{t} (V ⋙ AddCommGrpCat.free) := by
  have : IsIso (Witnessed.boundaryFromCoker R 0) := Witnessed.isIso_boundaryFromCoker_zero R hR
  have e0 : cokernel (Witnessed.boundary R 1) ≅ V ⋙ AddCommGrpCat.free :=
    asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free
  refine HasFlatBaseChange.of_iso.{t} e0
    ((hasFlatBaseChange_iff.{t} _).mpr fun S _ M _ _ _ Φ n ↦ ?_)
  have hcok (r : ℕ) : ∀ m : ℕ,
      BijectiveUpTo (fun k ↦ (extBaseChange.{t} M (cokernel (Witnessed.boundary R (m + 1))) Φ k :
        _ → _)) r := by
    induction r with
    | zero => exact fun _ ↦ bijectiveUpTo_zero _
    | succ r ih =>
      intro m
      refine bijectiveUpTo_extBaseChange_X₃_of_shortExact.{t} M Φ
        (Witnessed.shortExact_boundaryFromCoker (R := R) (m + 1)) ?_ (ih (m + 1))
      exact forall_bijective_iff_forall_bijectiveUpTo.mp ((hW m).bijective S M Φ) (r + 1)
  exact (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ hcok r 0) n

end CategoryTheory.Functor
