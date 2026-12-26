/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
public import TauCeti.RingTheory.PolylogLieCoalgebra.Relations

set_option doc.verso true

/-!
# The weight-four presentation $`L_4(F)`

Goncharov and Rudenko define the weight-four part $`L_4(F)` of their polylogarithmic Lie coalgebra
of a field $`F` by generators and relations. The generators are the single symbols $`S_4(x)` and
the double symbols $`D_{31}(x, y)` for $`x, y \in F^\times`, the raw symbols
{name}`TauCeti.RawPolylogSymbols.single` and {name}`TauCeti.RawPolylogSymbols.double`. The
relations are

* for every seven pairwise distinct points $`x_1, \ldots, x_7` of $`\mathbb{P}^1(F)`, the
  _heptagon relation_
  ```
  Q₄(x₁,…,x₇) = Cyc₇( −D₃₁(s(x₁,x₂,x₃,x₄), s(x₄,x₆,x₇,x₁))
                      + D₃₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₇,x₁))
                      − D₃₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₆,x₁))
                      − S₄(s(x₁,x₂,x₄,x₆)) + 3·S₄(Z(x₁,…,x₆)) ),
  ```
  where $`\operatorname{Cyc}_7` is the full sum over the seven cyclic rotations of the points,
  $`s(a, b, c, d) = \frac{(a - b)(c - d)}{(a - d)(c - b)}` and
  $`Z(x_1, \ldots, x_6) = -\frac{(x_1 - x_2)(x_3 - x_4)(x_5 - x_6)}{(x_2 - x_3)(x_4 - x_5)(x_6 - x_1)}`
  is the six-point function of the first six points;
* every specialization of these relations along a one-parameter family over $`F(t)`, iterated.

Unlike the weight-three presentation
{name (scope := "TauCeti.RingTheory.PolylogLieCoalgebra.WeightThree")}`TauCeti.PolylogWeightThree`
no symmetry of the double symbols is imposed. Goncharov and Rudenko show that $`D_{31}` is
antisymmetric modulo single symbols as a consequence of the relations; this file does not prove
it.

As in weight three, the points are points of the projective line $`\mathbb{P}^1(F)`, the
{name}`Projectivization` of $`\mathrm{Fin}\ 2 \to F`, so a point at infinity is allowed, and
$`s` and $`Z` are evaluated in homogeneous coordinates. In terms of
{name}`Projectivization.crossRatio`, which is normalized by
$`\operatorname{crossRatio}(0, \infty, 1, x) = x`, the function $`s` is
$`s(a, b, c, d) = \operatorname{crossRatio}(c, a, b, d)` (for finite points by
{name}`Projectivization.crossRatio_mk_one`), and
$`Z(x_1, \ldots, x_6) = s(x_1, x_2, x_3, x_4) \cdot s(x_1, x_4, x_5, x_6)`. For pairwise distinct
points all these values are nonzero, and the symbols {name}`TauCeti.RawPolylogSymbols.single₀` and
{name}`TauCeti.RawPolylogSymbols.double₀` of nonzero arguments are the generators.

The relations, closed under specialization, are
{name}`TauCeti.RawPolylogSymbols.specializedRelations` of the generating relations
{forward}`TauCeti.RawPolylogSymbols.weightFourGeneratingRelations` in weight four, and $`L_4(F)` is
the quotient {forward}`TauCeti.PolylogWeightFour` of $`F`, the presented group
{name}`TauCeti.PolylogPresentation` of these relations. Its API applies to $`L_4(F)`: the classes
{name}`TauCeti.PolylogPresentation.single` of $`x` of $`S_4(x)` and
{name}`TauCeti.PolylogPresentation.double` of $`x` and $`y` of $`D_{31}(x, y)`; a linear map out of
$`\operatorname{Raw}(F)` descends to $`L_4(F)` exactly when it kills every relation
({name}`TauCeti.PolylogPresentation.exists_comp_mk_eq_iff`), uniquely
({name}`TauCeti.PolylogPresentation.hom_ext`); the $`t`-adic specialization in weight four descends
to a map $`L_4(F(t)) \to L_4(F)` ({name}`TauCeti.PolylogPresentation.specialization`); and a field
embedding $`f` induces the map {name}`TauCeti.PolylogPresentation.map` applied to $`f` and to the
compatibility proof
{forward}`TauCeti.RawPolylogSymbols.map_mem_specializedRelations_of_mem_weightFourGeneratingRelations`

## Main definitions

* {forward}`TauCeti.RawPolylogSymbols.weightFourGenericRelation` of $`x`: the heptagon relation
  $`Q_4` of a configuration $`x` of seven points of the projective line.
* {forward}`TauCeti.RawPolylogSymbols.weightFourGeneratingRelations` of $`F`: the relations
  $`Q_4` of configurations of seven pairwise distinct points.
* {forward}`TauCeti.PolylogWeightFour` of $`F`: the quotient $`L_4(F)`.

## Main results

* {forward}`TauCeti.PolylogWeightFour.mk_weightFourGenericRelation`: $`Q_4` vanishes in $`L_4(F)`.
* The theorem
  {forward}`TauCeti.RawPolylogSymbols.map_mem_specializedRelations_weightFourGeneratingRelations`
  states that field embeddings preserve the relations, specializations included.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ\_F(4)*, §1.2, Definition 1.11 and relation (32).
-/

public section

noncomputable section

universe u

open Function
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace RawPolylogSymbols

section Generic

variable {F K : Type*} [Field F] [Field K]

/-- The summand of the cyclic sum in the heptagon relation $`Q_4` of seven points
$`x 0, \ldots, x 6` of the projective line:
$`-D_{31}(s_{0123}, s_{3560}) + D_{31}(s_{0123}, s_{3460}) - D_{31}(s_{0123}, s_{3450}) - S_4(s_{0135}) + 3 S_4(Z_{012345})`,
where $`s_{abcd} = s(x(a), x(b), x(c), x(d))` $`=`
{forward_lean}`Projectivization.crossRatio (x c) (x a) (x b) (x d)` and
$`Z_{012345} = s_{0123} \cdot s_{0345}` is the six-point function of the first six points. -/
def weightFourCyclicTerm (x : Fin 7 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  -double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 6) (x 3) (x 5) (x 0)) +
    double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 6) (x 3) (x 4) (x 0)) -
    double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
    single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 5)) +
    (3 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
      Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5))

/-- The weight-four *generic relation* $`Q_4` of seven points $`x 0, \ldots, x 6` of the projective
line, the heptagon relation: the sum of {name}`TauCeti.RawPolylogSymbols.weightFourCyclicTerm` over
the seven cyclic rotations of the points. -/
def weightFourGenericRelation (x : Fin 7 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  ∑ k : Fin 7, weightFourCyclicTerm (fun i ↦ x (i + k))

theorem weightFourCyclicTerm_def (x : Fin 7 → ℙ F (Fin 2 → F)) :
    weightFourCyclicTerm x =
      -double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 6) (x 3) (x 5) (x 0)) +
        double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 6) (x 3) (x 4) (x 0)) -
        double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
        single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 5)) +
        (3 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
          Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5)) :=
  (rfl)

theorem weightFourGenericRelation_def (x : Fin 7 → ℙ F (Fin 2 → F)) :
    weightFourGenericRelation x = ∑ k : Fin 7, weightFourCyclicTerm (fun i ↦ x (i + k)) :=
  (rfl)

/-- A field embedding carries the cyclic summand of $`Q_4` of seven points to the cyclic summand of
their images. -/
theorem map_weightFourCyclicTerm (f : F →+* K) (x : Fin 7 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightFourCyclicTerm x) = weightFourCyclicTerm (f.mapProjective ∘ x) := by
  simp [weightFourCyclicTerm, map_single₀ (f := (f : F →* K)) (map_zero f),
    map_double₀ (f := (f : F →* K)) (map_zero f)]

/-- A field embedding carries the heptagon relation $`Q_4` of seven points to the heptagon relation
of their images. -/
theorem map_weightFourGenericRelation (f : F →+* K) (x : Fin 7 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightFourGenericRelation x) =
      weightFourGenericRelation (f.mapProjective ∘ x) := by
  simp only [weightFourGenericRelation, map_sum, map_weightFourCyclicTerm]
  simp [Function.comp_def]

end Generic

variable {F K : Type u} [Field F] [Field K]

variable (F) in
/-- The generating relations of $`L_4(F)`: the heptagon relations $`Q_4` of configurations of seven
pairwise distinct points of the projective line. -/
def weightFourGeneratingRelations : Set (RawPolylogSymbols F) :=
  {r | ∃ p : Fin 7 → ℙ F (Fin 2 → F), Injective p ∧ weightFourGenericRelation p = r}

theorem mem_weightFourGeneratingRelations_iff {r : RawPolylogSymbols F} :
    r ∈ weightFourGeneratingRelations F ↔
      ∃ p : Fin 7 → ℙ F (Fin 2 → F), Injective p ∧ weightFourGenericRelation p = r :=
  Iff.rfl

theorem weightFourGenericRelation_mem_weightFourGeneratingRelations {p : Fin 7 → ℙ F (Fin 2 → F)}
    (hp : Injective p) : weightFourGenericRelation p ∈ weightFourGeneratingRelations F :=
  ⟨p, hp, rfl⟩

/-- Field embeddings carry the generating relations of $`L_4` to relations: they carry $`Q_4` of
distinct points to $`Q_4` of their images. This is the hypothesis of
{name}`TauCeti.PolylogPresentation.map`. -/
theorem map_mem_specializedRelations_of_mem_weightFourGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F} (hr : r ∈ weightFourGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .four weightFourGeneratingRelations K := by
  obtain ⟨p, hp, rfl⟩ := hr
  rw [map_weightFourGenericRelation f p]
  exact subset_specializedRelations
    (weightFourGenericRelation_mem_weightFourGeneratingRelations
      (f.mapProjective_injective.comp hp))

/-- *Field embeddings preserve the weight-four relations*, specializations included. -/
theorem map_mem_specializedRelations_weightFourGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F}
    (hr : r ∈ specializedRelations .four weightFourGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .four weightFourGeneratingRelations K :=
  specializedRelations_le_comap_map
    map_mem_specializedRelations_of_mem_weightFourGeneratingRelations f hr

end RawPolylogSymbols

open RawPolylogSymbols PolylogPresentation

/-- The *weight-four polylogarithmic group* $`L_4(F)` of Goncharov and Rudenko: the raw symbol
module modulo the heptagon relations $`Q_4` of configurations of seven distinct points of the
projective line and all their iterated weight-four specializations. It is the presented group
{name}`TauCeti.PolylogPresentation` of the generating relations
{name}`TauCeti.RawPolylogSymbols.weightFourGeneratingRelations` in weight four, whose API (classes
{name}`TauCeti.PolylogPresentation.single` and {name}`TauCeti.PolylogPresentation.double`, descent
{tactic}`lift`, specialization, maps induced by field embeddings) applies to it. -/
abbrev PolylogWeightFour (F : Type u) [Field F] : Type u :=
  PolylogPresentation .four weightFourGeneratingRelations F

namespace PolylogWeightFour

variable {F : Type u} [Field F]

/-- The heptagon relation $`Q_4` of seven pairwise distinct points of the projective line vanishes
in $`L_4(F)`. -/
@[simp]
theorem mk_weightFourGenericRelation {p : Fin 7 → ℙ F (Fin 2 → F)} (hp : Injective p) :
    mk .four weightFourGeneratingRelations F (weightFourGenericRelation p) = 0 :=
  mk_eq_zero_of_isSpecializedRelation
    (.of (weightFourGenericRelation_mem_weightFourGeneratingRelations hp))

end PolylogWeightFour

end TauCeti
