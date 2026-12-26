/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Ribet.Lemma
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.ClassTriangleCost
import scripts.DocRoles

set_option doc.verso true

/-!
# Ribet's lemma to first order, with hypotheses on character classes

Ribet's lemma to first order over a discrete valuation ring,
{name}`TauCeti.exists_isCommonRibetElement_addVal_le`, takes its hypothesis on the characters on
every module of character cocycles ({name}`TauCeti.IsCharacterCocycle`): a triangle cost
({name}`Submodule.HasTriangleCost`) and detection by the $`s(i)` ({name}`Submodule.IsDetectedBy`).
This file states the same lemma with that hypothesis on the character classes: for each character
$`\xi t`, acting on $`O / (p)` through a representation $`\vartheta t`, the Ribet classes whose
evaluations at the $`\delta v` vanish ({name}`TauCeti.ribetClassesKerEval`) have class triangle cost
$`(\{j \mid \operatorname{ty}(j) = t\}, C, C'(t), b(t))` ({name}`Submodule.HasClassTriangleCost`)
and are detected by $`(a; \operatorname{range}(s) \setminus \{a\})`
({name}`Submodule.IsClassDetectedBy`), where $`a` is one of the $`s(i)`.

The hypotheses on the modules of character cocycles follow from those on the classes by
{name}`TauCeti.hasTriangleCost_of_hasClassTriangleCost_of_dvd` and
{name}`TauCeti.isDetectedBy_of_isClassDetectedBy_of_dvd`. Their side conditions are stated modulo
$`p`: the $`\varphi (j, \beta)` act trivially on $`O / (p)` through $`\xi(\operatorname{ty}(j))`,
$`\xi t a - 1` divides every $`\xi t g - 1` modulo $`p`, and $`C' t \mid C`, with
$`(\xi t a - 1) C' t \mid C` unless $`\xi t` is trivial modulo $`p`.

## Main results

* {forward}`TauCeti.exists_isCommonRibetElement_addVal_le_of_hasClassTriangleCost`: Ribet's lemma to
  first order, with the hypothesis on the characters stated on character classes.

## Provenance

grh-lean (https://github.com/lsernau/grh-lean, at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC) states Ribet's lemma [New.Selmer.exists\_isCommonRibetElement\_addVal\_le][RibetLemma-551] (in
[src/New/Congruences/FirstOrder/RibetLemma.lean][RibetLemma]) with hypotheses on the modules of
character cocycles. Here the hypothesis on the characters is taken on classes instead, and passed to
the modules of character cocycles by {name}`TauCeti.hasTriangleCost_of_hasClassTriangleCost_of_dvd`
and {name}`TauCeti.isDetectedBy_of_isClassDetectedBy_of_dvd`. The bound on the length of the Ribet
cocycles ($`hb_0`) stays in the cocycle form of
{name}`TauCeti.exists_isCommonRibetElement_addVal_le`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RibetLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetLemma.lean
[RibetLemma-551]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetLemma.lean#L551
-/

public section

universe u

open Finset Matrix groupCohomology
open scoped Matrix.Module

namespace TauCeti

variable {O G : Type u} [CommRing O] [Group G] {p : O}

/-- *Ribet's lemma to first order, with hypotheses on character classes.* The setting is that of
{name}`TauCeti.exists_isCommonRibetElement_addVal_le`; in addition {lean}`G` is a group and
$`\vartheta t` is the representation of {lean}`G` on $`O / (p)` by the character $`\xi t`. Suppose
that the $`\varphi (j, \beta)` act trivially through $`\xi(\operatorname{ty}(j))` modulo {lean}`p`;
that $`\xi t a - 1` divides every $`\xi t g - 1` modulo {lean}`p`; that $`C' t \mid C`, with
$`(\xi t a - 1) C' t \mid C` unless $`\xi t` is trivial modulo {lean}`p`; that {lean}`a` is one of
the $`s(i)`; and that, for every $`t`, the character classes of $`\xi t` (the Ribet classes relative
to the $`u(x)` whose evaluations at the $`\delta v` vanish) have class triangle cost
$`(\{j \mid \operatorname{ty}(j) = t\}, C, C'(t), b(t))` for $`\tau(j, \mathrm{true})`,
$`\tau(j, \mathrm{false})`, $`\varphi(j, \mathrm{true})`, $`\varphi(j, \mathrm{false})` and are
detected by $`(a; \operatorname{range}(s) \setminus \{a\})`.

Then the determinants $`\det\left(\sum_g \theta_g (u(x)(g) - 1)\right)`, read over {lean}`L`, have a
common Ribet element at {name}`π` with coefficient the image of some $`c \in O` with
$`v(c) \le b_0 + \sum_t b(t) + \#T \left(\sum_v v(o(v)(1)) + 2 \#\iota\, v(C)\right) + (\#J + 1) v(C)`.
-/
theorem exists_isCommonRibetElement_addVal_le_of_hasClassTriangleCost {L Y J W T σ r ι : Type*}
    [IsDomain O] [IsDiscreteValuationRing O] [CommRing L] [Algebra O L] [Finite Y]
    [Fintype J] [LinearOrder J] [Fintype W] [Fintype T] [LinearOrder T]
    [Fintype σ] [DecidableEq σ] [Fintype r] [DecidableEq r] [Fintype ι]
    {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    {S : Subalgebra O (Y → MvPolynomial J L)} {𝒥 : Submodule S (Y → MvPolynomial J L)}
    {u : Y → G →* Matrix σ σ O} {τ φ : J × Bool → G} {ε : J → Polynomial O}
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ Prod.fst ε)
    (hp : p ≠ 0) {𝓧 : Set Y} (π : 𝓧) {e : r ⊕ T ≃ σ} {ρ : 𝓧 → G →* Matrix r r O}
    {ξ : T → G →* O}
    (hu : ∀ (x : 𝓧) g, u x g = reindex e e (fromBlocks (ρ x g) 0 0 (diagonal fun t ↦ ξ t g)))
    (hρ : Submodule.span O (Set.range (ρ π)) = ⊤) {t₀ : T} (hξ₀ : ξ t₀ = 1) {γ : 𝓧 → G}
    {y : 𝓧 → O} (hργ : ∀ x, ρ x (γ x) = y x • 1) (hy : ∀ x, IsUnit (y x - 1))
    (hξγ : ∀ x t, ξ t (γ x) = 1) (hε : ∀ t k, p ∣ (ε k.1).eval (ξ t (φ k)) - 1) {a : G} {C : O}
    (hC : ∀ t, ∏ t' ∈ {t}ᶜ, (ξ t a - ξ t' a) ∣ C) (ty : J →o T) {b₀ : ℕ∞}
    (hb₀ : Module.length O (ribetCocycles O (r → K ⧸ LinearMap.range (Algebra.linearMap O K))
      (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ρ π) (insert (γ π) (Set.range τ))) ≤ b₀)
    {δ : W → G} {o : W → Polynomial O} (hξδ : ∀ t v, ξ t (δ v) = 1)
    (hδ : ∀ x v, Polynomial.aeval (u x (δ v)) (o v * (Polynomial.X - 1)) = 0) {s : ι → G}
    {b : T → ℕ∞} {ϑ : T → Representation O G (O ⧸ Ideal.span {p})}
    (hϑ : ∀ t g v, ϑ t g v = ξ t g • v) (hφ : ∀ j β, p ∣ ξ (ty j) (φ (j, β)) - 1)
    (hdvd : ∀ t g, ∃ c : O, p ∣ ξ t g - 1 - c * (ξ t a - 1)) {C' : T → O}
    (hC' : ∀ t, C' t ∣ C) (haC : ∀ t, (∀ g, p ∣ ξ t g - 1) ∨ (ξ t a - 1) * C' t ∣ C)
    (ha : a ∈ Set.range s)
    (h_cost : ∀ t, (ribetClassesKerEval (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ϑ t)
      (Set.range δ)).HasClassTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false))
        (fun j ↦ φ (j, true)) (fun j ↦ φ (j, false)) {j | ty j = t} C (C' t) (b t))
    (h_detect : ∀ t, (ribetClassesKerEval (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ϑ t)
      (Set.range δ)).IsClassDetectedBy a (Set.range s \ {a})) :
    ∃ (c : O) (f : S), IsCommonRibetElement 𝒥 (fun (θ : G →₀ O) x ↦
        (Finsupp.linearCombination O (fun g ↦ (u x g).map (algebraMap O L) - 1) θ).det) π
        (algebraMap O L c) f ∧
      IsDiscreteValuationRing.addVal O c ≤ b₀ + ∑ t, b t + Fintype.card T •
        (∑ v, IsDiscreteValuationRing.addVal O ((o v).eval 1) +
          (2 * Fintype.card ι) • IsDiscreteValuationRing.addVal O C) +
        (Fintype.card J + 1) • IsDiscreteValuationRing.addVal O C := by
  refine exists_isCommonRibetElement_addVal_le h𝒥 hp π hu hρ hξ₀ hργ hy hξγ hε hC ty hb₀ hξδ hδ
    (s := s) (b := b) (fun t Z hZ ↦ ?_)
    fun t Z hZ ↦ isDetectedBy_of_isClassDetectedBy_of_dvd (hϑ t) hZ (hdvd t) ha (h_detect t)
  have hφt (β : Bool) (j : J) (hj : j ∈ ({j | ty j = t} : Finset J)) :
      p ∣ ξ t (φ (j, β)) - 1 :=
    (mem_filter.1 hj).2 ▸ hφ j β
  exact hasTriangleCost_of_hasClassTriangleCost_of_dvd (hϑ t) hZ (hξγ π t) (hφt true) (hφt false)
    (hC' t) (haC t) (h_cost t)

end TauCeti
