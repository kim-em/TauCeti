/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.CoefficientMap
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.RingTheory.PolylogLieCoalgebra.RawSymbol

set_option doc.verso true

/-!
# One-parameter specialization of raw polylogarithm symbols

Goncharov and Rudenko impose on their weight-three and weight-four symbols not only a generic
functional equation but also all its _specializations_: given a family of relations over the
rational function field $`F(t)`, one lets $`t \to 0`. On raw symbols this is the linear map
$`\operatorname{Sp} : \operatorname{Raw}(F(t)) \to \operatorname{Raw}(F)` defined by the
following table, where $`x = t^a u` and $`y = t^b v` with $`u, v` regular and nonzero at
$`t = 0`, and $`u_0 = u(0)`, $`v_0 = v(0)`:

```
               a = 0                     otherwise
{x}       ↦   {u₀}                       0

              a=b=0       a>0, b=0   a=0, b>0   a=b<0           otherwise
{x, y}  ↦    {u₀, v₀}    ε·{v₀}     −{u₀}      m·{u₀/v₀}        0
```

with $`\varepsilon = -1, m = 2` in weight three (double symbols $`\{x, y\}_{2,1}`) and
$`\varepsilon = 1, m = 3` in weight four (double symbols $`\{x, y\}_{3,1}`).

The table only uses the order $`a` and the leading unit $`u_0` of each argument, so it is defined
here for an arbitrary pair of functions $`\operatorname{ord} : K^\times \to \mathbb{Z}` and
$`\operatorname{res} : K^\times \to k^\times`
({forward}`TauCeti.RawPolylogSymbols.specializeAlong`); the $`t`-adic specialization
{forward}`TauCeti.RawPolylogSymbols.specialization` takes for them the order at the place
$`t = 0` ({name}`TauCeti.Place.ord` of {name}`TauCeti.Place.adicOfIrreducible` applied to
{name}`Polynomial.irreducible_X`) and the leading coefficient of the Laurent expansion at
$`t = 0` ({name}`RatFunc.leadingCoeffAtZero`). Reading the same table along the order and
reduced unit part of any other discrete valuation ({name}`Valuation.unitPartResidue`) is
the specialization at that valuation.

## Main definitions

* {forward}`TauCeti.RawPolylogSymbols.Weight`: the two weights, three and four, with their
  coefficients $`\varepsilon` ({forward}`TauCeti.RawPolylogSymbols.Weight.zeroUnitCoeff`) and
  $`m` ({forward}`TauCeti.RawPolylogSymbols.Weight.equalPoleCoeff`).
* {forward}`TauCeti.RawPolylogSymbols.specializeAlong` of $`w`, $`\operatorname{ord}` and
  $`\operatorname{res}`: the specialization table along $`\operatorname{ord}` and
  $`\operatorname{res}`.
* {forward}`TauCeti.RawPolylogSymbols.specialization` of $`w`: the $`t`-adic specialization
  $`\operatorname{Raw}(F(t)) \to \operatorname{Raw}(F)`.

## Main results

* {forward}`TauCeti.RawPolylogSymbols.specializeAlong_single` and the five lemmas
  {forward}`TauCeti.RawPolylogSymbols.specializeAlong_double_of_eq_zero_of_eq_zero`, …,
  {forward}`TauCeti.RawPolylogSymbols.specializeAlong_double_eq_zero`: the table, case by case.
* {forward}`TauCeti.RawPolylogSymbols.specialization_comp_map_C`: the $`t`-adic specialization
  fixes the symbols of constant arguments.
* {forward}`TauCeti.RawPolylogSymbols.map_comp_specializeAlong` and
  {forward}`TauCeti.RawPolylogSymbols.map_comp_specialization`: specialization is natural, in
  particular it commutes with the maps induced by a field embedding $`F \to K` and its
  coefficient map $`F(t) \to K(t)`.
* {forward}`TauCeti.RawPolylogSymbols.specialization_single_C_mul_X_zpow` and
  {forward}`TauCeti.RawPolylogSymbols.specialization_double_C_mul_X_zpow`: the table on
  monomial arguments $`c t^n`.

## References

* A. B. Goncharov and D. Rudenko, _Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ\_F(4)_, §1.2, table (26).
-/

public section

noncomputable section

namespace TauCeti.RawPolylogSymbols

/-- The two weights of the Goncharov–Rudenko raw symbol modules: weight three, with double symbols
$`\{x, y\}_{2,1}`, and weight four, with double symbols $`\{x, y\}_{3,1}`. They differ in their
specialization tables. -/
inductive Weight
  | /-- Weight three. -/ three
  | /-- Weight four. -/ four

namespace Weight

/-- The coefficient $`\varepsilon` of $`\{v_0\}` in the specialization of a double symbol
$`\{x, y\}` whose first argument vanishes and whose second argument is a unit at the special point:
$`-1` in weight three and $`1` in weight four. -/
def zeroUnitCoeff : Weight → ℚ
  | three => -1
  | four => 1

/-- The coefficient $`m` of $`\{u_0/v_0\}` in the specialization of a double symbol $`\{x, y\}`
whose two arguments have poles of the same order: $`2` in weight three and $`3` in weight four. -/
def equalPoleCoeff : Weight → ℚ
  | three => 2
  | four => 3

@[simp] theorem zeroUnitCoeff_three : zeroUnitCoeff three = -1 := (rfl)
@[simp] theorem zeroUnitCoeff_four : zeroUnitCoeff four = 1 := (rfl)
@[simp] theorem equalPoleCoeff_three : equalPoleCoeff three = 2 := (rfl)
@[simp] theorem equalPoleCoeff_four : equalPoleCoeff four = 3 := (rfl)

end Weight

section SpecializeAlong

variable {K k : Type*} [Monoid K] [Monoid k]

/-- The Goncharov–Rudenko specialization table in weight {lean}`w`, read along an order function
$`\operatorname{ord} : K^x \to \mathbb{Z}` and a leading-unit function {lean}`res : Kˣ → kˣ`. It
sends $`\{x\}` to $`\{\operatorname{res}(x)\}` when $`\operatorname{ord} x = 0` and to $`0`
otherwise, and $`\{x, y\}`, with $`a = \operatorname{ord} x`, $`b = \operatorname{ord} y`,
$`u_0 = \operatorname{res}(x)`, $`v_0 = \operatorname{res}(y)`, to $`\{u_0, v_0\}` if $`a = b = 0`,
to $`\varepsilon \{v_0\}` if $`a > 0 = b`, to $`-\{u_0\}` if $`a = 0 < b`, to $`m \{u_0 / v_0\}` if
$`a = b < 0`, and to $`0` otherwise, where $`\varepsilon` and $`m` are the coefficients of
{lean}`w`. -/
def specializeAlong (w : Weight) (ord : Kˣ → ℤ) (res : Kˣ → kˣ) :
    RawPolylogSymbols K →ₗ[ℚ] RawPolylogSymbols k :=
  lift (fun x ↦ if ord x = 0 then single (res x) else 0) fun x y ↦
    if ord x = 0 ∧ ord y = 0 then double (res x) (res y)
    else if 0 < ord x ∧ ord y = 0 then w.zeroUnitCoeff • single (res y)
    else if ord x = 0 ∧ 0 < ord y then -single (res x)
    else if ord x = ord y ∧ ord x < 0 then w.equalPoleCoeff • single (res x / res y)
    else 0

variable (w : Weight) (ord : Kˣ → ℤ) (res : Kˣ → kˣ)

theorem specializeAlong_single (x : Kˣ) :
    specializeAlong w ord res (single x) = if ord x = 0 then single (res x) else 0 :=
  lift_single _ _ _

theorem specializeAlong_double (x y : Kˣ) :
    specializeAlong w ord res (double x y) =
      if ord x = 0 ∧ ord y = 0 then double (res x) (res y)
      else if 0 < ord x ∧ ord y = 0 then w.zeroUnitCoeff • single (res y)
      else if ord x = 0 ∧ 0 < ord y then -single (res x)
      else if ord x = ord y ∧ ord x < 0 then w.equalPoleCoeff • single (res x / res y)
      else 0 :=
  lift_double _ _ _ _

variable {w ord res}

theorem specializeAlong_single_of_eq_zero {x : Kˣ} (hx : ord x = 0) :
    specializeAlong w ord res (single x) = single (res x) := by
  simp [specializeAlong_single, hx]

theorem specializeAlong_single_of_ne_zero {x : Kˣ} (hx : ord x ≠ 0) :
    specializeAlong w ord res (single x) = 0 := by
  simp [specializeAlong_single, hx]

/-- Both arguments are units at the special point. -/
theorem specializeAlong_double_of_eq_zero_of_eq_zero {x y : Kˣ} (hx : ord x = 0)
    (hy : ord y = 0) :
    specializeAlong w ord res (double x y) = double (res x) (res y) := by
  rw [specializeAlong_double]
  split_ifs <;> first | rfl | omega

/-- The first argument vanishes and the second is a unit at the special point. -/
theorem specializeAlong_double_of_pos_of_eq_zero {x y : Kˣ} (hx : 0 < ord x) (hy : ord y = 0) :
    specializeAlong w ord res (double x y) = w.zeroUnitCoeff • single (res y) := by
  rw [specializeAlong_double]
  split_ifs <;> first | rfl | omega

/-- The first argument is a unit and the second vanishes at the special point. -/
theorem specializeAlong_double_of_eq_zero_of_pos {x y : Kˣ} (hx : ord x = 0) (hy : 0 < ord y) :
    specializeAlong w ord res (double x y) = -single (res x) := by
  rw [specializeAlong_double]
  split_ifs <;> first | rfl | omega

/-- Both arguments have poles of the same order at the special point. -/
theorem specializeAlong_double_of_eq_of_neg {x y : Kˣ} (hxy : ord x = ord y) (hx : ord x < 0) :
    specializeAlong w ord res (double x y) = w.equalPoleCoeff • single (res x / res y) := by
  rw [specializeAlong_double]
  split_ifs <;> first | rfl | omega

/-- In all remaining order configurations a double symbol specializes to zero. -/
theorem specializeAlong_double_eq_zero {x y : Kˣ} (h₁ : ¬(ord x = 0 ∧ ord y = 0))
    (h₂ : ¬(0 < ord x ∧ ord y = 0)) (h₃ : ¬(ord x = 0 ∧ 0 < ord y))
    (h₄ : ¬(ord x = ord y ∧ ord x < 0)) :
    specializeAlong w ord res (double x y) = 0 := by
  rw [specializeAlong_double]
  split_ifs
  rfl

/-- If {lean}`f : k →* K` takes units to units of order zero and {lean}`res` is a retraction of
{lean}`f` on units, then the specialization table along {lean}`ord` and {lean}`res` is a retraction
of the induced map of raw modules. -/
theorem specializeAlong_comp_map {f : k →* K} (hord : ∀ x, ord (Units.map f x) = 0)
    (hres : ∀ x, res (Units.map f x) = x) :
    (specializeAlong w ord res).comp (map f) = LinearMap.id := by
  ext <;>
    simp [specializeAlong_single_of_eq_zero, specializeAlong_double_of_eq_zero_of_eq_zero,
      hord, hres]

theorem specializeAlong_map {f : k →* K} (hord : ∀ x, ord (Units.map f x) = 0)
    (hres : ∀ x, res (Units.map f x) = x) (s : RawPolylogSymbols k) :
    specializeAlong w ord res (map f s) = s :=
  LinearMap.congr_fun (specializeAlong_comp_map hord hres) s

/-- *Naturality of the specialization table.* If {lean}`φ : K →* K'` preserves the order function
and carries the leading unit along {lean}`g : k →* k'`, then specializing and then applying
{lean}`g` agrees with applying {lean}`φ` and then specializing. -/
theorem map_comp_specializeAlong {K' k' : Type*} [Monoid K'] [Monoid k'] {ord' : K'ˣ → ℤ}
    {res' : K'ˣ → k'ˣ} {φ : K →* K'} {g : k →* k'} (hord : ∀ x, ord' (Units.map φ x) = ord x)
    (hres : ∀ x, res' (Units.map φ x) = Units.map g (res x)) :
    (map g).comp (specializeAlong w ord res) = (specializeAlong w ord' res').comp (map φ) := by
  ext x
  · simp only [LinearMap.comp_apply, map_single, specializeAlong_single, hord, hres]
    split_ifs <;> simp
  · simp only [LinearMap.comp_apply, map_double, specializeAlong_double, hord, hres]
    split_ifs <;> simp [map_div]

end SpecializeAlong

section RatFunc

open _root_.RatFunc

variable {F : Type*} [Field F]

/-- The *one-parameter specialization*
$`\operatorname{Sp} : \operatorname{Raw}(F(t)) \to \operatorname{Raw}(F)` of Goncharov and Rudenko
in weight {lean}`w`: the specialization table read along the order at $`t = 0` and the leading
coefficient of the Laurent expansion at $`t = 0`. -/
def specialization (w : Weight) : RawPolylogSymbols (RatFunc F) →ₗ[ℚ] RawPolylogSymbols F :=
  specializeAlong w (fun x ↦ (Place.adicOfIrreducible (Polynomial.irreducible_X (R := F))).ord x)
    (Units.map leadingCoeffAtZero.toMonoidHom)

theorem specialization_def (w : Weight) :
    specialization (F := F) w = specializeAlong w
      (fun x ↦ (Place.adicOfIrreducible (Polynomial.irreducible_X (R := F))).ord x)
      (Units.map leadingCoeffAtZero.toMonoidHom) :=
  (rfl)

/-- The $`t`-adic specialization fixes the symbols of constant arguments: it is a retraction of the
map induced by the inclusion of constants $`F \to F(t)`. -/
theorem specialization_comp_map_C (w : Weight) :
    (specialization w).comp (map ((C : F →+* RatFunc F) : F →* RatFunc F)) = LinearMap.id :=
  specializeAlong_comp_map
    (fun x ↦ by simpa using Place.ord_adicOfIrreducible_X_C_mul_X_zpow x.ne_zero 0)
    fun x ↦ Units.ext (by simp)

@[simp]
theorem specialization_map_C (w : Weight) (s : RawPolylogSymbols F) :
    specialization w (map ((C : F →+* RatFunc F) : F →* RatFunc F) s) = s :=
  LinearMap.congr_fun (specialization_comp_map_C w) s

open scoped Polynomial nonZeroDivisors in
/-- *Specialization commutes with field embeddings.* For a field embedding {lean}`f : F →+* K`,
specializing a symbol over $`F(t)` and applying {lean}`f` agrees with applying the coefficient map
$`F(t) \to K(t)` and specializing over $`K(t)`. -/
theorem map_comp_specialization {K : Type*} [Field K] (w : Weight) (f : F →+* K)
    (hf : F[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f)) :
    (map (f : F →* K)).comp (specialization w) =
      (specialization w).comp
        (map ((mapRingHom (Polynomial.mapRingHom f) hf : RatFunc F →+* RatFunc K) :
          RatFunc F →* RatFunc K)) :=
  map_comp_specializeAlong (fun x ↦ Place.ord_adicOfIrreducible_X_mapRingHom f hf x)
    fun x ↦ Units.ext (leadingCoeffAtZero_mapRingHom f hf x)

open scoped Polynomial nonZeroDivisors in
/-- Applying a field embedding to the specialization of a symbol over $`F(t)` is the specialization
of its image under the coefficient map $`F(t) \to K(t)`. -/
theorem map_specialization {K : Type*} [Field K] (w : Weight) (f : F →+* K)
    (hf : F[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f)) (s : RawPolylogSymbols (RatFunc F)) :
    map (f : F →* K) (specialization w s) =
      specialization w
        (map ((mapRingHom (Polynomial.mapRingHom f) hf : RatFunc F →+* RatFunc K) :
          RatFunc F →* RatFunc K) s) :=
  LinearMap.congr_fun (map_comp_specialization w f hf) s

/-- On a single symbol of a monomial argument $`c t^n`, the specialization is $`\{c\}` if $`n = 0`
and $`0` otherwise. -/
theorem specialization_single_C_mul_X_zpow (w : Weight) {x : (RatFunc F)ˣ} {c : Fˣ} {n : ℤ}
    (hx : (x : RatFunc F) = C (c : F) * X ^ n) :
    specialization w (single x) = if n = 0 then single c else 0 := by
  simp [specialization_def, specializeAlong_single, hx,
    Place.ord_adicOfIrreducible_X_C_mul_X_zpow c.ne_zero,
    units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow hx]

/-- The specialization table on double symbols of monomial arguments $`x = u t^a` and $`y = v t^b`.
-/
theorem specialization_double_C_mul_X_zpow (w : Weight) {x y : (RatFunc F)ˣ} {u v : Fˣ}
    {a b : ℤ} (hx : (x : RatFunc F) = C (u : F) * X ^ a)
    (hy : (y : RatFunc F) = C (v : F) * X ^ b) :
    specialization w (double x y) =
      if a = 0 ∧ b = 0 then double u v
      else if 0 < a ∧ b = 0 then w.zeroUnitCoeff • single v
      else if a = 0 ∧ 0 < b then -single u
      else if a = b ∧ a < 0 then w.equalPoleCoeff • single (u / v)
      else 0 := by
  simp only [specialization_def, specializeAlong_double, hx, hy,
    Place.ord_adicOfIrreducible_X_C_mul_X_zpow u.ne_zero,
    Place.ord_adicOfIrreducible_X_C_mul_X_zpow v.ne_zero,
    units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow hx,
    units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow hy]

end RatFunc

end TauCeti.RawPolylogSymbols
