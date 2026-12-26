/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.GroupWithZero.Units.UnitVector
public import TauCeti.RingTheory.BlochGroup.PreBloch
public import TauCeti.RingTheory.PolylogLieCoalgebra.WeightThree

set_option doc.verso true

/-!
# The raw weight-four cobracket

Goncharov and Rudenko define the cobracket of their weight-four symbols on the raw symbol module
$`\operatorname{Raw}_4(F)` of a field $`F`, before imposing any relation. Its target is
$`(L_3(F) \otimes U(F)) \oplus \Lambda^2 B_2(F)`, where $`L_3(F)` is the weight-three
presentation {name}`TauCeti.PolylogWeightThree` of $`F`, $`U(F) = \mathbb{Q} \otimes F^\times`
is the rationalized unit group and $`B_2(F) = \mathbb{Q} \otimes P(F)` is the rational pre-Bloch
group, with symbols $`[x]_2 = 1 \otimes [x]` and $`[0]_2 = [1]_2 = 0`. On the generators it is

```
δS₄(x)     = S₃(x) ⊗ x,
δD₃₁(x, y) = D₂₁(x, y) ⊗ (x/y) + S₃(x/y) ⊗ ((1−x)/(1−y)) + S₃(x) ⊗ (1−1/y) − S₃(y) ⊗ (1−1/x)
             + [x]₂ ∧ [y]₂,
```

where a product or ratio in the unit slot stands for the signed sum of the vectors
{name}`TauCeti.unitVector` of its factors, the vector of $`0` being $`0`. So the slot
$`(1-x)/(1-y)` is $`u(1-x) - u(1-y)`, also when $`x = 1` or $`y = 1`, and the formula needs no
separate cases at the degenerate arguments $`1`
({forward}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double_one_right`,
{forward}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double_one_left`).

The two components are $`\delta_{31} : \operatorname{Raw}_4(F) \to L_3(F) \otimes U(F)`,
{forward}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne`, and
$`\delta_{22} : \operatorname{Raw}_4(F) \to \Lambda^2 B_2(F)`,
{forward}`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo`, which vanishes on single
symbols. Both commute with the maps induced by field embeddings.

The descent of this map to the weight-four presentation $`L_4(F)` is a theorem of Goncharov and
Rudenko, proved through cluster polylogarithms on Stasheff polytopes; this file only constructs
the map on raw symbols.

## Main definitions

* {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne`: the component
  $`\delta_{31}` in $`L_3(F) \otimes U(F)`.
* {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo`: the component $`\delta_{22}`
  in $`\Lambda^2 B_2(F)`.
* {forward}`TauCeti.RawPolylogSymbols.weightFourCobracket`: the raw weight-four cobracket
  $`\delta = (\delta_{31}, \delta_{22})`.

## Main results

* {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_single`,
  {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne_double`,
  {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo_single` and
  {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo_double`: the values on
  generators.
* {forward}`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo_double_swap`: the
  $`\Lambda^2 B_2` component of $`\delta D_{31}(x, y) + \delta D_{31}(y, x)` vanishes.
* {forward}`TauCeti.RawPolylogSymbols.weightFourCobracket_double_one_one`:
  $`\delta D_{31}(1, 1) = 0`.
* {forward}`TauCeti.RawPolylogSymbols.map_comp_weightFourCobracket`: the cobracket commutes with
  the maps induced by a field embedding.

## References

* A. B. Goncharov and D. Rudenko, _Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ\_F(4)_, §1.2, item 3, (37)–(38).
-/

public section

noncomputable section

universe u

open TensorProduct

namespace TauCeti.RawPolylogSymbols

section TwoTwo

variable {F K : Type*} [Field F] [Field K]

/-- The $`\Lambda^2B_2` component $`\delta_{22} : \operatorname{Raw}_4(F) \to \Lambda^2 B_2(F)` of
the raw weight-four cobracket, where $`B_2(F) = \mathbb{Q} \otimes P(F)` is the rational pre-Bloch
group: it vanishes on single symbols and sends the double symbol $`D_{31}(x, y)` to
$`[x]_2 \land [y]_2`, with $`[x]_2 = 1 \otimes [x]`.
-/
def weightFourCobracketTwoTwo : RawPolylogSymbols F →ₗ[ℚ] ⋀[ℚ]^2 (ℚ ⊗[ℤ] preBloch F) :=
  lift 0 fun x y ↦
    exteriorPower.ιMulti ℚ 2 ![(1 : ℚ) ⊗ₜ preBlochSymbol (x : F), (1 : ℚ) ⊗ₜ preBlochSymbol (y : F)]

@[simp]
theorem weightFourCobracketTwoTwo_single (x : Fˣ) :
    weightFourCobracketTwoTwo (single x) = 0 := by
  simp [weightFourCobracketTwoTwo, lift_single]

@[simp]
theorem weightFourCobracketTwoTwo_double (x y : Fˣ) :
    weightFourCobracketTwoTwo (double x y) =
      exteriorPower.ιMulti ℚ 2
        ![(1 : ℚ) ⊗ₜ preBlochSymbol (x : F), (1 : ℚ) ⊗ₜ preBlochSymbol (y : F)] :=
  lift_double _ _ _ _

/-- The $`\Lambda^2B_2` component is antisymmetric on double symbols,
$`[y]_2 \land [x]_2 = -[x]_2 \land [y]_2`, so $`\delta D_{31}(x, y) + \delta D_{31}(y, x)` has zero
$`\Lambda^2B_2` component. -/
theorem weightFourCobracketTwoTwo_double_swap (x y : Fˣ) :
    weightFourCobracketTwoTwo (double y x) = -weightFourCobracketTwoTwo (double x y) := by
  rw [weightFourCobracketTwoTwo_double, weightFourCobracketTwoTwo_double,
    ← AlternatingMap.map_swap _ _ (show (0 : Fin 2) ≠ 1 by decide)]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The $`\Lambda^2B_2` component vanishes on the diagonal double symbols $`D_{31}(x, x)`. -/
@[simp high]
theorem weightFourCobracketTwoTwo_double_self (x : Fˣ) :
    weightFourCobracketTwoTwo (double x x) = 0 := by
  rw [weightFourCobracketTwoTwo_double]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)

/-- The $`\Lambda^2B_2` component commutes with the maps induced by a field embedding
{lean}`f : F →+* K` on the raw symbols and on $`\Lambda^2B_2`. -/
theorem map_comp_weightFourCobracketTwoTwo (f : F →+* K) :
    exteriorPower.map 2 (LinearMap.baseChange ℚ (preBloch.map f).toIntLinearMap) ∘ₗ
        weightFourCobracketTwoTwo =
      weightFourCobracketTwoTwo ∘ₗ map (f : F →* K) := by
  refine hom_ext (fun x ↦ by simp) fun x y ↦ ?_
  simp only [LinearMap.comp_apply, weightFourCobracketTwoTwo_double, map_double,
    exteriorPower.map_apply_ιMulti]
  congr 1
  ext i
  fin_cases i <;> simp

end TwoTwo

section ThreeOne

variable {F K : Type u} [Field F] [Field K]

/-- The $`L_3 \otimes U` component $`\delta_{31} : \operatorname{Raw}_4(F) \to L_3(F) \otimes U(F)`
of the raw weight-four cobracket, with $`U(F) = \mathbb{Q} \otimes F^x`. It sends the single symbol
$`S_4(x)` to $`S_3(x) \otimes x` and the double symbol $`D_{31}(x, y)` to
$`D_{21}(x, y) \otimes (x/y) + S_3(x/y) \otimes (u(1-x) - u(1-y)) + S_3(x) \otimes u(1-1/y) - S_3(y) \otimes u(1-1/x)`,
where $`u` is {name}`TauCeti.unitVector`, so $`u(0) = 0`. -/
def weightFourCobracketThreeOne :
    RawPolylogSymbols F →ₗ[ℚ] PolylogWeightThree F ⊗[ℚ] (ℚ ⊗[ℤ] Additive Fˣ) :=
  lift (fun x ↦ PolylogPresentation.single x ⊗ₜ ((1 : ℚ) ⊗ₜ Additive.ofMul x)) fun x y ↦
    PolylogPresentation.double x y ⊗ₜ ((1 : ℚ) ⊗ₜ Additive.ofMul (x / y)) +
      PolylogPresentation.single (x / y) ⊗ₜ (unitVector (1 - (x : F)) - unitVector (1 - (y : F))) +
      PolylogPresentation.single x ⊗ₜ unitVector (1 - (y : F)⁻¹) -
      PolylogPresentation.single y ⊗ₜ unitVector (1 - (x : F)⁻¹)

@[simp]
theorem weightFourCobracketThreeOne_single (x : Fˣ) :
    weightFourCobracketThreeOne (single x) =
      (PolylogPresentation.single x : PolylogWeightThree F) ⊗ₜ ((1 : ℚ) ⊗ₜ Additive.ofMul x) :=
  lift_single _ _ _

@[simp]
theorem weightFourCobracketThreeOne_double (x y : Fˣ) :
    weightFourCobracketThreeOne (double x y) =
      (PolylogPresentation.double x y : PolylogWeightThree F) ⊗ₜ
          ((1 : ℚ) ⊗ₜ Additive.ofMul (x / y)) +
        (PolylogPresentation.single (x / y) : PolylogWeightThree F) ⊗ₜ
          (unitVector (1 - (x : F)) - unitVector (1 - (y : F))) +
        (PolylogPresentation.single x : PolylogWeightThree F) ⊗ₜ unitVector (1 - (y : F)⁻¹) -
        (PolylogPresentation.single y : PolylogWeightThree F) ⊗ₜ unitVector (1 - (x : F)⁻¹) :=
  lift_double _ _ _ _

/-- The $`L_3 \otimes U` component at the degenerate second argument $`1`:
$`\delta_{31}D_{31}(x, 1) = D_{21}(x, 1) \otimes x + S_3(x) \otimes u(1-x) - S_3(1) \otimes u(1-1/x)`.
-/
theorem weightFourCobracketThreeOne_double_one_right (x : Fˣ) :
    weightFourCobracketThreeOne (double x 1) =
      (PolylogPresentation.double x 1 : PolylogWeightThree F) ⊗ₜ
          ((1 : ℚ) ⊗ₜ Additive.ofMul x) +
        (PolylogPresentation.single x : PolylogWeightThree F) ⊗ₜ unitVector (1 - (x : F)) -
        (PolylogPresentation.single 1 : PolylogWeightThree F) ⊗ₜ unitVector (1 - (x : F)⁻¹) := by
  simp

/-- The $`L_3 \otimes U` component at the degenerate first argument $`1`:
$`\delta_{31}D_{31}(1, y) = -D_{21}(1, y) \otimes y - S_3(1/y) \otimes u(1-y) + S_3(1) \otimes u(1-1/y)`.
-/
theorem weightFourCobracketThreeOne_double_one_left (y : Fˣ) :
    weightFourCobracketThreeOne (double 1 y) =
      -(PolylogPresentation.double 1 y : PolylogWeightThree F) ⊗ₜ
          ((1 : ℚ) ⊗ₜ Additive.ofMul y) -
        (PolylogPresentation.single y⁻¹ : PolylogWeightThree F) ⊗ₜ unitVector (1 - (y : F)) +
        (PolylogPresentation.single 1 : PolylogWeightThree F) ⊗ₜ unitVector (1 - (y : F)⁻¹) := by
  simp only [weightFourCobracketThreeOne_double, one_div, ofMul_inv, tmul_neg, Units.val_one,
    sub_self, unitVector_zero, zero_sub, inv_one, tmul_zero, sub_zero]
  abel

/-- The $`L_3 \otimes U` component commutes with the maps induced by a field embedding
{lean}`f : F →+* K` on the raw symbols, on $`L_3` ({name}`TauCeti.PolylogPresentation.map`) and on
$`U`. -/
theorem map_comp_weightFourCobracketThreeOne (f : F →+* K) :
    TensorProduct.map (PolylogPresentation.map
          map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations f)
        (LinearMap.baseChange ℚ (MonoidHom.toAdditive (Units.map (f : F →* K))).toIntLinearMap) ∘ₗ
        weightFourCobracketThreeOne =
      weightFourCobracketThreeOne ∘ₗ map (f : F →* K) := by
  refine hom_ext (fun x ↦ by simp) fun x y ↦ ?_
  simp [map_sub]

end ThreeOne

variable {F K : Type u} [Field F] [Field K]

/-- The *raw weight-four cobracket*
$`\delta : \operatorname{Raw}_4(F) \to (L_3(F) \otimes U(F)) \oplus \Lambda^2 B_2(F)` of Goncharov
and Rudenko, with components {name}`TauCeti.RawPolylogSymbols.weightFourCobracketThreeOne` and
{name}`TauCeti.RawPolylogSymbols.weightFourCobracketTwoTwo`: $`\delta S_4(x) = S_3(x) \otimes x` and
$`\delta D_{31}(x, y) = D_{21}(x, y) \otimes (x/y) + S_3(x/y) \otimes ((1-x)/(1-y)) + S_3(x) \otimes (1-1/y) - S_3(y) \otimes (1-1/x) + [x]_2 \land [y]_2`.
-/
def weightFourCobracket :
    RawPolylogSymbols F →ₗ[ℚ]
      (PolylogWeightThree F ⊗[ℚ] (ℚ ⊗[ℤ] Additive Fˣ)) × ⋀[ℚ]^2 (ℚ ⊗[ℤ] preBloch F) :=
  weightFourCobracketThreeOne.prod weightFourCobracketTwoTwo

@[simp]
theorem weightFourCobracket_apply (s : RawPolylogSymbols F) :
    weightFourCobracket s = (weightFourCobracketThreeOne s, weightFourCobracketTwoTwo s) :=
  (rfl)

/-- The raw weight-four cobracket vanishes on $`D_{31}(1, 1)`. -/
theorem weightFourCobracket_double_one_one :
    weightFourCobracket (double (1 : Fˣ) 1) = 0 := by
  simp

/-- *Functoriality.* The raw weight-four cobracket commutes with the maps induced by a field
embedding {lean}`f : F →+* K`, in both components. -/
theorem map_comp_weightFourCobracket (f : F →+* K) :
    LinearMap.prodMap
        (TensorProduct.map (PolylogPresentation.map
          map_mem_specializedRelations_of_mem_weightThreeGeneratingRelations f)
          (LinearMap.baseChange ℚ (MonoidHom.toAdditive (Units.map (f : F →* K))).toIntLinearMap))
        (exteriorPower.map 2 (LinearMap.baseChange ℚ (preBloch.map f).toIntLinearMap)) ∘ₗ
        weightFourCobracket =
      weightFourCobracket ∘ₗ map (f : F →* K) := by
  simp only [weightFourCobracket, LinearMap.prodMap_comp_prod, LinearMap.prod_comp,
    map_comp_weightFourCobracketThreeOne, map_comp_weightFourCobracketTwoTwo]

end TauCeti.RawPolylogSymbols
