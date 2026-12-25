/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
public import TauCeti.NumberTheory.Multiquadratic.MinusTwentyOne.Basic
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
import TauCeti.NumberTheory.Multiquadratic.MinusTwentyOne.ClassNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`2`-rank of the class group of $`\mathbb{Q}(\sqrt{-}21)`

Applying the genus-theoretic $`2`-rank formula $`2-\operatorname{rank} \operatorname{Cl}(K) = t - 1`
to $`K = \mathbb{Q}(\sqrt{-}21)`. The fundamental discriminant is
$`-84 = (-4) \cdot (-3) \cdot (-7)`, a product of three prime discriminants, so $`t = 3` rational
primes ramify ($`2`, $`3` and $`7`) and the $`2`-rank of the class group is $`2`.

Combined with $`\operatorname{classNumber}(\mathbb{Q}(\sqrt{-21})) = 4`
({module}`TauCeti.NumberTheory.Multiquadratic.MinusTwentyOne.ClassNumber`), this determines the
group structure: a commutative group of order $`4` and $`2`-rank $`2` is a Klein four-group
({name}`TauCeti.isKleinFour_of_card_eq_four_of_twoRank_eq_two`), so
$`\operatorname{Cl} \cong (\mathbb{Z}/2\mathbb{Z})^2`. This is not an independent check — the
class-number proof itself uses the ramified-prime lower bound
{name (full := TauCeti.Multiquadratic.ncard_ramifiedPrimes_sub_one_le_twoRank)}`ncard_ramifiedPrimes_sub_one_le_twoRank`
to get divisibility by $`4`.

## Main results

* {forward}`TauCeti.Multiquadratic.twoRank_eq_two_of_minpoly_eq_X_sq_add_twenty_one`: the
  presentation-independent statement.
* {forward}`TauCeti.Multiquadratic.twoRank_adjoinRoot_sqrt_neg_twenty_one_eq_two`: on the concrete
  model $`\operatorname{AdjoinRoot}(X^2 + 21)`.
* {forward}`TauCeti.Multiquadratic.nonempty_classGroup_adjoinRoot_sqrt_neg_twenty_one_mulEquiv_zmod_two_sq`:
  on the concrete model, the class group is isomorphic to $`(\mathbb{Z}/2\mathbb{Z})^2`.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- *The $`2`-rank of the class group of $`\mathbb{Q}(\sqrt{-}21)` is $`2`.* Its fundamental
discriminant $`-84` factors as $`(-4) \cdot (-3) \cdot (-7)` into three prime discriminants, so
three rational primes ramify ($`t = 3`) and $`2-\operatorname{rank} \operatorname{Cl} = t - 1 = 2`.
With $`\operatorname{classNumber}(\mathbb{Q}(\sqrt{-21})) = 4` this pins down
$`\operatorname{Cl} \cong (\mathbb{Z}/2\mathbb{Z})^2`. -/
theorem twoRank_eq_two_of_minpoly_eq_X_sq_add_twenty_one
    (hmin : minpoly ℤ θ = X ^ 2 - C (-21 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ClassGroup.twoRank (𝓞 K) = 2 := by
  have hs : ∀ P ∈ ({-4, -3, -7} : Finset ℤ), IsPrimeDiscriminant P := by
    intro P hP
    fin_cases hP
    · exact isPrimeDiscriminant_neg_four
    · simpa [oddPrimeDiscriminant_of_mod_four_eq_three (by norm_num : 3 % 4 = 3)]
        using isPrimeDiscriminant_oddPrimeDiscriminant (p := 3) (by decide) (by decide)
    · simpa [oddPrimeDiscriminant_of_mod_four_eq_three (by norm_num : 7 % 4 = 3)]
        using isPrimeDiscriminant_oddPrimeDiscriminant (p := 7) (by decide) (by decide)
  have hprod : ∏ P ∈ ({-4, -3, -7} : Finset ℤ), P = fundamentalDiscriminant (-21 : ℤ) := by
    rw [Finset.prod_insert (by decide : (-4 : ℤ) ∉ ({-3, -7} : Finset ℤ)),
      Finset.prod_insert (by decide : (-3 : ℤ) ∉ ({-7} : Finset ℤ)), Finset.prod_singleton,
      fundamentalDiscriminant_of_mod_four_ne_one (by decide : (-21 : ℤ) % 4 ≠ 1)]
    ring
  have hncard : (ramifiedPrimes K).ncard = 3 := by
    rw [ncard_ramifiedPrimes_eq_card hmin hgen squarefree_neg_twenty_one hs hprod,
      Finset.card_insert_of_notMem (by decide : (-4 : ℤ) ∉ ({-3, -7} : Finset ℤ)),
      Finset.card_insert_of_notMem (by decide : (-3 : ℤ) ∉ ({-7} : Finset ℤ)),
      Finset.card_singleton]
  rw [twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen squarefree_neg_twenty_one (by norm_num),
    hncard]

/-- *Worked example.* The concrete number field $`\operatorname{AdjoinRoot}(X^2 + 21)`, modelling
$`\mathbb{Q}(\sqrt{-}21)`, has class-group $`2`-rank $`2`. Not {attr}`@[simp]`: the {attr}`@[simp]`
lemma {name}`twoRank_def` unfolds the left-hand side
{lean}`ClassGroup.twoRank (𝓞 (AdjoinRoot (X ^ 2 - C (-21 : ℚ))))`, so this closed form is not in
simp-normal form ({name}`Batteries.Linter.simpNF` rejects it), unlike the non-unfolded
{name}`classNumber` companion. -/
theorem twoRank_adjoinRoot_sqrt_neg_twenty_one_eq_two :
    ClassGroup.twoRank (𝓞 (AdjoinRoot (X ^ 2 - C (-21 : ℚ)))) = 2 := by
  obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_minpoly_eq_X_sq_add_twenty_one_and_adjoin_eq_top
  exact twoRank_eq_two_of_minpoly_eq_X_sq_add_twenty_one hmin hgen

/-- *The class group of $`\mathbb{Q}(\sqrt{-}21)` is $`(\mathbb{Z}/2\mathbb{Z})^2`.* For any
presentation by an integral generator with minimal polynomial $`X^2 + 21`, its ideal class group is
isomorphic to the Klein four group. -/
theorem nonempty_classGroup_mulEquiv_zmod_two_sq_of_minpoly_eq_X_sq_add_twenty_one
    (hmin : minpoly ℤ θ = X ^ 2 - C (-21 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Nonempty (ClassGroup (𝓞 K) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hcard : Nat.card (ClassGroup (𝓞 K)) = 4 := by
    simpa [NumberField.classNumber] using
      NumberField.classNumber_eq_four_of_minpoly_eq_X_sq_add_twenty_one hmin hgen
  have hrank : TauCeti.twoRank (ClassGroup (𝓞 K)) = 2 := by
    rw [TauCeti.twoRank_def, ← ClassGroup.twoRank_def]
    exact twoRank_eq_two_of_minpoly_eq_X_sq_add_twenty_one hmin hgen
  have := TauCeti.isKleinFour_of_card_eq_four_of_twoRank_eq_two hcard hrank
  exact IsKleinFour.nonempty_mulEquiv

/-- *Worked example.* The ideal class group of the concrete number-field model
$`\operatorname{AdjoinRoot}(X^2 + 21)` is isomorphic to $`(\mathbb{Z}/2\mathbb{Z})^2`. -/
theorem nonempty_classGroup_adjoinRoot_sqrt_neg_twenty_one_mulEquiv_zmod_two_sq :
    Nonempty
      (ClassGroup (𝓞 (AdjoinRoot (X ^ 2 - C (-21 : ℚ)))) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) := by
  obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_minpoly_eq_X_sq_add_twenty_one_and_adjoin_eq_top
  exact nonempty_classGroup_mulEquiv_zmod_two_sq_of_minpoly_eq_X_sq_add_twenty_one hmin hgen

end TauCeti.Multiquadratic
