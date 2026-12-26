/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.IndexTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TrivialF2
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The index-two exact sequence of restriction and corestriction

Let $`U` be an open subgroup of index two in a profinite group $`G`, and let $`M` be a discrete
$`G`-module killed by two. The coinduction unit and the trace form the short exact sequence
$`0 \to M \to \operatorname{Coind}_U^G M \to M \to 0`
({name}`TauCeti.DiscreteCoind.indexTwoShortExact`). Shapiro's isomorphism
$`H^n(G, \operatorname{Coind}_U^G M) \cong H^n(U, M)` turns the coefficient map of the unit into
restriction and the coefficient map of the trace into corestriction, so the long exact sequence of
continuous cohomology becomes

```
⋯ → Hⁿ(G, M) --res--> Hⁿ(U, M) --cor--> Hⁿ(G, M) --δ--> Hⁿ⁺¹(G, M) --res--> Hⁿ⁺¹(U, M) → ⋯
```

in every degree, where $`\delta` is the connecting map of the coefficient sequence. This file proves
exactness at its three repeating nodes and specializes exactness at $`H^n(U, M)` to trivial
$`\mathbb{F}_2` coefficients. On the explicit low-degree model, the degree-zero connecting map of
the same sequence sends $`1 \in H^0(G, \mathbb{F}_2)` to the character of $`G` with kernel $`U`
({name}`TauCeti.ContCohomology.indexTwoShortExact_explicitDelta0`).

Index exactly two is needed: at index two the kernel of the trace on $`\operatorname{Coind}_U^G M`
is the image of the unit ({name}`TauCeti.DiscreteCoind.trace_eq_zero_iff_exists_unit_of_index_two`),
which fails at larger index. For $`S_3 \supseteq C_2` with trivial $`\mathbb{F}_2` coefficients,
restriction and corestriction in degree one are both surjective, so the composite sequence cannot be
exact at $`H^1(C_2, \mathbb{F}_2)`.

## Main results

* {forward}`TauCeti.ContinuousCohomology.exact_res_corestriction_of_index_two`: exactness at
  $`H^n(U, M)`, the image of restriction is the kernel of corestriction.
* {forward}`TauCeti.ContinuousCohomology.exact_corestriction_delta_of_index_two`: exactness at
  $`H^n(G, M)`, the image of corestriction is the kernel of $`\delta`.
* {forward}`TauCeti.ContinuousCohomology.exact_delta_res_of_index_two`: exactness at
  $`H^{n+1}(G, M)`, the image of $`\delta` is the kernel of restriction.
* {forward}`TauCeti.exact_trivialF2ResMap_trivialF2CorMap_of_index_two`: exactness at
  $`H^n(U, \mathbb{F}_2)` for trivial $`\mathbb{F}_2` coefficients.

## References

* J. Kr. Arason, _Cohomologische Invarianten quadratischer Formen_, J. Algebra *36* (1975),
  448–491, the exact sequence of a quadratic extension.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_,
  Proc. Amer. Math. Soc. *91* (1984), 309–313, Lemma 2.4.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.3.2).
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G))
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- *Exactness at $`H^n(U, M)`* for an open subgroup {lean}`U` of index two and a discrete
{lean}`G`-module {lean}`M` killed by two: a class of $`H^n(U, M)` has zero corestriction exactly
when it is a restriction. -/
theorem exact_res_corestriction_of_index_two (hU2 : U.index = 2) (hM : ∀ m : M, 2 • m = 0)
    (n : ℕ) :
    letI : U.FiniteIndex := ⟨by omega⟩
    Function.Exact (res U (ofDiscreteModule ℤ G M) n) (corestriction U M hU n) := by
  let _ : U.FiniteIndex := ⟨by omega⟩
  rw [← coeffMap_unit_comp_shapiroMap, corestriction_def,
    ← shapiroIso_hom U (U.isClosed_of_isOpen hU)]
  have h := (DiscreteCoind.indexTwoShortExact G U M hU2 hU hM).longExact_exact₂ n
  simp only [DiscreteCoind.indexTwoShortExact_incl, DiscreteCoind.indexTwoShortExact_proj] at h
  exact (LinearEquiv.conj_exact_iff_exact _ _
    (shapiroIso U (U.isClosed_of_isOpen hU) M n).toContinuousLinearEquiv.toLinearEquiv).2 h

/-- *Exactness at $`H^n(G, M)`* for an open subgroup {lean}`U` of index two and a discrete
{lean}`G`-module {lean}`M` killed by two: a class of $`H^n(G, M)` is a corestriction exactly when
the connecting map $`\delta` of the coefficient sequence
$`0 \to M \to \operatorname{Coind}_U^G M \to M \to 0` kills it. -/
theorem exact_corestriction_delta_of_index_two (hU2 : U.index = 2) (hM : ∀ m : M, 2 • m = 0)
    (n : ℕ) :
    letI : U.FiniteIndex := ⟨by omega⟩
    Function.Exact (corestriction U M hU n)
      ((DiscreteCoind.indexTwoShortExact G U M hU2 hU hM).delta n) := by
  let _ : U.FiniteIndex := ⟨by omega⟩
  rw [corestriction_def]
  have h := (DiscreteCoind.indexTwoShortExact G U M hU2 hU hM).longExact_exact₃ n
  simp only [DiscreteCoind.indexTwoShortExact_proj] at h
  exact (LinearEquiv.precomp_exact_iff_exact (e := (shapiroIso U (U.isClosed_of_isOpen hU) M
    n).symm.toContinuousLinearEquiv.toLinearEquiv)).2 h

/-- *Exactness at $`H^{n+1}(G, M)`* for an open subgroup {lean}`U` of index two and a discrete
{lean}`G`-module {lean}`M` killed by two: a class of $`H^{n+1}(G, M)` restricts to zero on {lean}`U`
exactly when it is in the image of the connecting map $`\delta` of the coefficient sequence
$`0 \to M \to \operatorname{Coind}_U^G M \to M \to 0`. -/
theorem exact_delta_res_of_index_two (hU2 : U.index = 2) (hM : ∀ m : M, 2 • m = 0) (n : ℕ) :
    letI : U.FiniteIndex := ⟨by omega⟩
    Function.Exact ((DiscreteCoind.indexTwoShortExact G U M hU2 hU hM).delta n)
      (res U (ofDiscreteModule ℤ G M) (n + 1)) := by
  let _ : U.FiniteIndex := ⟨by omega⟩
  rw [← coeffMap_unit_comp_shapiroMap, ← shapiroIso_hom U (U.isClosed_of_isOpen hU)]
  have h := (DiscreteCoind.indexTwoShortExact G U M hU2 hU hM).longExact_exact₁ n
  simp only [DiscreteCoind.indexTwoShortExact_incl] at h
  exact (LinearEquiv.postcomp_exact_iff_exact (e := (shapiroIso U (U.isClosed_of_isOpen hU) M
    (n + 1)).toContinuousLinearEquiv.toLinearEquiv)).2 h

end TauCeti.ContinuousCohomology

namespace TauCeti

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : Subgroup G) (hU : IsOpen (U : Set G))

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- *Exactness at $`H^n(U, \mathbb{F}_2)`* for an open subgroup {lean}`U` of index two and trivial
$`\mathbb{F}_2` coefficients: a class of $`H^n(U, \mathbb{F}_2)` has zero corestriction exactly when
it is a restriction. -/
theorem exact_trivialF2ResMap_trivialF2CorMap_of_index_two (hU2 : U.index = 2) (n : ℕ) :
    letI : U.FiniteIndex := ⟨by omega⟩
    Function.Exact (trivialF2ResMap G U n) (trivialF2CorMap G U hU n) := by
  let _ : U.FiniteIndex := ⟨by omega⟩
  -- Generalize the coefficient object over `G`, so that its identification with
  -- `ofDiscreteModule ℤ G (trivialF2 G).V` can be substituted away; the claim is then
  -- `exact_res_corestriction_of_index_two`. After restriction, `res_ofDiscreteModule` lands the
  -- transport in `continuousCohomology n (ofDiscreteModule ℤ U _)`, the domain of corestriction.
  have key : ∀ (X : TopRep ℤ G) (hX : ofDiscreteModule ℤ G (trivialF2 G).V = X),
      Function.Exact (ContinuousCohomology.res U X n ≫
          eqToHom ((congrArg (fun Z => continuousCohomology n (TopRep.res U.subtype Z))
            hX.symm).trans (congrArg (continuousCohomology n) (res_ofDiscreteModule (R := ℤ) U))))
        (ContinuousCohomology.corestriction U (trivialF2 G).V hU n ≫
          eqToHom (congrArg (continuousCohomology n) hX)) := by
    rintro X rfl
    simp only [eqToHom_refl, Category.comp_id]
    exact ContinuousCohomology.exact_res_corestriction_of_index_two U hU _ hU2
      (trivialF2_two_nsmul_eq_zero G) n
  -- Over `U`, the identification of `ofDiscreteModule ℤ U (trivialF2 G).V` with `trivialF2 U`
  -- replaces the middle object.
  have h := (LinearEquiv.conj_exact_iff_exact _ _ (eqToIso (congrArg (continuousCohomology n)
    (ofDiscreteModule_subgroup_trivialF2 G U))).toContinuousLinearEquiv.toLinearEquiv).2
    (key _ (ofDiscreteModule_trivialF2 G))
  -- The two `eqToHom`s after restriction meet at `continuousCohomology n (ofDiscreteModule ℤ U _)`
  -- and compose to the one in `trivialF2ResMap`.
  have hres : (ContinuousCohomology.res U (trivialF2 G) n ≫
        eqToHom ((congrArg (fun Z => continuousCohomology n (TopRep.res U.subtype Z))
          (ofDiscreteModule_trivialF2 G).symm).trans
            (congrArg (continuousCohomology n) (res_ofDiscreteModule (R := ℤ) U)))) ≫
      eqToHom (congrArg (continuousCohomology n) (ofDiscreteModule_subgroup_trivialF2 G U)) =
        trivialF2ResMap G U n := by
    rw [Category.assoc, eqToHom_trans, trivialF2ResMap_def]
  rw [← hres, trivialF2CorMap_def]
  exact h

end TauCeti
