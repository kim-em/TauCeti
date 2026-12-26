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
# The weight-three presentation $`L_3(F)`

Goncharov and Rudenko define the weight-three part $`L_3(F)` of their polylogarithmic Lie coalgebra
of a field $`F` by generators and relations. The generators are the single symbols $`S_3(x)` and the
double symbols $`D_{21}(x, y)` for $`x, y \in F^\times`, the raw symbols
{name}`TauCeti.RawPolylogSymbols.single` and {name}`TauCeti.RawPolylogSymbols.double`. The
relations are

* the symmetry $`D_{21}(x, y) = D_{21}(y, x)`;
* for every six pairwise distinct points $`x_1, \ldots, x_6` of $`\mathbb{P}^1(F)`, the relation
  ```
  Q₃(x₁,…,x₆) = Cyc₆( D₂₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₆,x₁)) − S₃(s(x₁,x₂,x₄,x₅))
                      + 2·S₃(s(x₁,x₃,x₄,x₅)) ) − 4·S₃(Z(x₁,…,x₆)),
  ```
  where $`\operatorname{Cyc}_6` is the full sum over the six cyclic rotations of the points,
  $`s(a, b, c, d) = (a - b)(c - d) / ((a - d)(c - b))` and
  $`Z(x_1,\ldots,x_6) = -(x_1 - x_2)(x_3 - x_4)(x_5 - x_6) / ((x_2 - x_3)(x_4 - x_5)(x_6 - x_1))`;
* every specialization of these relations along a one-parameter family over $`F(t)`, iterated.

The points are points of the projective line $`\mathbb{P}(F^2)` ({name}`Projectivization` of
$`F^2`), so a point at infinity is allowed, and $`s` and $`Z` are evaluated in homogeneous
coordinates. In terms of {name}`Projectivization.crossRatio`, which is normalized by
$`\operatorname{crossRatio}(0, \infty, 1, x) = x`, the function $`s` is
$`s(a, b, c, d) = \operatorname{crossRatio}(c, a, b, d)` (for finite points by
{name}`Projectivization.crossRatio_mk_one`), and
$`Z(x_1,\ldots,x_6) = s(x_1,x_2,x_3,x_4) \cdot s(x_1,x_4,x_5,x_6)`.
For pairwise distinct points all these values are nonzero, and the symbols
{name}`TauCeti.RawPolylogSymbols.single₀` and {name}`TauCeti.RawPolylogSymbols.double₀` of nonzero
arguments are the generators.

The relations, closed under specialization, are
{name}`TauCeti.RawPolylogSymbols.specializedRelations` of the generating relations
{forward}`TauCeti.RawPolylogSymbols.weightThreeGeneratingRelations` in weight three, and $`L_3(F)`
is the quotient {forward}`TauCeti.PolylogWeightThree` of $`F`, the presented group
{name}`TauCeti.PolylogPresentation` of these relations. Its API applies to $`L_3(F)`: the classes
{name}`TauCeti.PolylogPresentation.single` of $`S_3(x)` and
{name}`TauCeti.PolylogPresentation.double` of $`D_{21}(x, y)`; a linear map out of
$`\operatorname{Raw}(F)` descends to $`L_3(F)` exactly when it kills every relation
({name}`TauCeti.PolylogPresentation.exists_comp_mk_eq_iff`), uniquely
({name}`TauCeti.PolylogPresentation.hom_ext`); the $`t`-adic specialization descends to a map
$`L_3(F(t)) \to L_3(F)` ({name}`TauCeti.PolylogPresentation.specialization`); and a field
embedding $`f` induces the map {name}`TauCeti.PolylogPresentation.map` along $`f`, whose
hypothesis that embeddings preserve the relations is
{forward}`RawPolylogSymbols.map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations`.

## Main definitions

* {forward}`TauCeti.RawPolylogSymbols.weightThreeGenericRelation`: the relation $`Q_3` of a
  configuration $`x` of six points of the projective line.
* {forward}`TauCeti.RawPolylogSymbols.weightThreeGeneratingRelations`: the symmetry relations and
  the relations $`Q_3` of configurations of six pairwise distinct points.
* {forward}`TauCeti.PolylogWeightThree`: the quotient $`L_3(F)`.

## Main results

* {forward}`TauCeti.PolylogWeightThree.double_comm`: $`D_{21}(x, y) = D_{21}(y, x)` in $`L_3(F)`.
* {forward}`TauCeti.PolylogWeightThree.mk_weightThreeGenericRelation`: $`Q_3` vanishes in
  $`L_3(F)`.
* The theorem
  {forward}`TauCeti.RawPolylogSymbols.map_mem_specializedRelations_weightThreeGeneratingRelations`
  states that field embeddings preserve the relations, specializations included.

## References

* A. B. Goncharov and D. Rudenko, _Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ\_F(4)_, §1.2, Definition 1.10 and relation (28).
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

/-- The summand of the cyclic sum in the relation $`Q_3` of six points $`x 0, \ldots, x 5` of the
projective line: $`D_{21}(s_{0123}, s_{3450}) - S_3(s_{0134}) + 2 S_3(s_{0234})`, where
$`s_{abcd} = s(x(a), x(b), x(c), x(d))`, which is {name}`Projectivization.crossRatio` applied to
$`x(c), x(a), x(b), x(d)`. -/
def weightThreeCyclicTerm (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
    single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 4)) +
    (2 : ℚ) • single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4))

/-- The weight-three *generic relation* $`Q_3` of six points $`x 0, \ldots, x 5` of the projective
line: the sum of {name}`TauCeti.RawPolylogSymbols.weightThreeCyclicTerm` over the six cyclic
rotations of the points, minus $`4 S_3(Z)`, where
$`Z = s(x 0, x 1, x 2, x 3) \cdot s(x 0, x 3, x 4, x 5)` is the six-point function. -/
def weightThreeGenericRelation (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) -
    (4 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
      Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5))

theorem weightThreeCyclicTerm_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    weightThreeCyclicTerm x =
      double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
        single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 4)) +
        (2 : ℚ) • single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4)) :=
  (rfl)

theorem weightThreeGenericRelation_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    weightThreeGenericRelation x =
      ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) -
        (4 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
          Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5)) :=
  (rfl)

/-- A field embedding carries the cyclic summand of $`Q_3` of six points to the cyclic summand of
their images. -/
theorem map_weightThreeCyclicTerm (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightThreeCyclicTerm x) = weightThreeCyclicTerm (f.mapProjective ∘ x) := by
  simp [weightThreeCyclicTerm, map_single₀ (f := (f : F →* K)) (map_zero f),
    map_double₀ (f := (f : F →* K)) (map_zero f)]

/-- A field embedding carries the relation $`Q_3` of six points to the relation $`Q_3` of their
images. -/
theorem map_weightThreeGenericRelation (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightThreeGenericRelation x) =
      weightThreeGenericRelation (f.mapProjective ∘ x) := by
  simp only [weightThreeGenericRelation, map_sub, map_sum, map_smul, map_weightThreeCyclicTerm,
    map_single₀ (f := (f : F →* K)) (map_zero f)]
  simp [Function.comp_def]

end Generic

variable {F K : Type u} [Field F] [Field K]

variable (F) in
/-- The generating relations of $`L_3(F)`: the symmetry relations $`D_{21}(x, y) - D_{21}(y, x)` and
the relations $`Q_3` of configurations of six pairwise distinct points of the projective line. -/
def weightThreeGeneratingRelations : Set (RawPolylogSymbols F) :=
  {r | (∃ x y : Fˣ, double x y - double y x = r) ∨
    ∃ p : Fin 6 → ℙ F (Fin 2 → F), Injective p ∧ weightThreeGenericRelation p = r}

theorem mem_weightThreeGeneratingRelations_iff {r : RawPolylogSymbols F} :
    r ∈ weightThreeGeneratingRelations F ↔ (∃ x y : Fˣ, double x y - double y x = r) ∨
      ∃ p : Fin 6 → ℙ F (Fin 2 → F), Injective p ∧ weightThreeGenericRelation p = r :=
  Iff.rfl

theorem double_sub_double_mem_weightThreeGeneratingRelations (x y : Fˣ) :
    double x y - double y x ∈ weightThreeGeneratingRelations F :=
  .inl ⟨x, y, rfl⟩

theorem weightThreeGenericRelation_mem_weightThreeGeneratingRelations {p : Fin 6 → ℙ F (Fin 2 → F)}
    (hp : Injective p) : weightThreeGenericRelation p ∈ weightThreeGeneratingRelations F :=
  .inr ⟨p, hp, rfl⟩

/-- Field embeddings carry the generating relations of $`L_3` to relations: they carry symmetry
relations to symmetry relations and $`Q_3` of distinct points to $`Q_3` of their images. This is the
hypothesis of {name}`TauCeti.PolylogPresentation.map`. -/
theorem map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F} (hr : r ∈ weightThreeGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .three weightThreeGeneratingRelations K := by
  refine subset_specializedRelations ?_
  obtain ⟨x, y, rfl⟩ | ⟨p, hp, rfl⟩ := hr
  · simpa using double_sub_double_mem_weightThreeGeneratingRelations (Units.map f.toMonoidHom x)
      (Units.map f.toMonoidHom y)
  · rw [map_weightThreeGenericRelation f p]
    exact weightThreeGenericRelation_mem_weightThreeGeneratingRelations
      (f.mapProjective_injective.comp hp)

/-- *Field embeddings preserve the weight-three relations*, specializations included. -/
theorem map_mem_specializedRelations_weightThreeGeneratingRelations (f : F →+* K)
    {r : RawPolylogSymbols F}
    (hr : r ∈ specializedRelations .three weightThreeGeneratingRelations F) :
    map (f : F →* K) r ∈ specializedRelations .three weightThreeGeneratingRelations K :=
  specializedRelations_le_comap_map
    map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations f hr

end RawPolylogSymbols

open RawPolylogSymbols PolylogPresentation

/-- The *weight-three polylogarithmic group* $`L_3(F)` of Goncharov and Rudenko: the raw symbol
module modulo the symmetry of double symbols, the relations $`Q_3` of configurations of six distinct
points of the projective line, and all their iterated specializations. It is the presented group
{name}`TauCeti.PolylogPresentation` of the generating relations
{name}`TauCeti.RawPolylogSymbols.weightThreeGeneratingRelations` in weight three, whose API (classes
{name (full := TauCeti.PolylogPresentation.single)}`single` and
{name (full := TauCeti.PolylogPresentation.double)}`double`, descent {tactic}`lift`, specialization,
maps induced by field embeddings) applies to it. -/
abbrev PolylogWeightThree (F : Type u) [Field F] : Type u :=
  PolylogPresentation .three weightThreeGeneratingRelations F

namespace PolylogWeightThree

variable {F : Type u} [Field F]

/-- The double symbol is symmetric in $`L_3(F)`. -/
theorem double_comm (x y : Fˣ) :
    (PolylogPresentation.double x y : PolylogWeightThree F) = PolylogPresentation.double y x := by
  rw [← sub_eq_zero, ← mk_double, ← mk_double, ← map_sub]
  exact mk_eq_zero_of_isSpecializedRelation
    (.of (double_sub_double_mem_weightThreeGeneratingRelations x y))

/-- The relation $`Q_3` of six pairwise distinct points of the projective line vanishes in
$`L_3(F)`. -/
@[simp]
theorem mk_weightThreeGenericRelation {p : Fin 6 → ℙ F (Fin 2 → F)} (hp : Injective p) :
    mk .three weightThreeGeneratingRelations F (weightThreeGenericRelation p) = 0 :=
  mk_eq_zero_of_isSpecializedRelation
    (.of (weightThreeGenericRelation_mem_weightThreeGeneratingRelations hp))

end PolylogWeightThree

end TauCeti
