/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
public import TauCeti.NumberTheory.Multiquadratic.MinusFive.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`2`-rank of the class group of $`\mathbb{Q}(\sqrt{-}5)`

Applying the genus-theoretic $`2`-rank formula $`2-\operatorname{rank} \operatorname{Cl}(K) = t - 1`
to $`K = \mathbb{Q}(\sqrt{-}5)`. The fundamental discriminant is $`-20 = (-4) \cdot 5`, a product of
two prime discriminants, so $`t = 2` rational primes ramify ($`2` and $`5`) and the $`2`-rank of the
class group is $`1`.

This corroborates the independently proved $`\operatorname{classNumber}(\mathbb{Q}(\sqrt{-5})) = 2`
({module -checked}`TauCeti.NumberTheory.Multiquadratic.MinusFive.ClassNumber`): the class group is
$`\mathbb{Z}/2\mathbb{Z}`, whose $`2`-rank is indeed $`1`, so genus theory (predicting $`t - 1 = 1`
purely from ramification) and the direct class-number computation agree.

## Main results

* {forward}`TauCeti.Multiquadratic.twoRank_eq_one_of_minpoly_eq_X_sq_add_five`:
  presentation-independent.
* {forward}`TauCeti.Multiquadratic.twoRank_adjoinRoot_sqrt_neg_five_eq_one`: on the concrete model
  $`\operatorname{AdjoinRoot}(X^2 + 5)`.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- *The $`2`-rank of the class group of $`\mathbb{Q}(\sqrt{-}5)` is $`1`.* Its fundamental
discriminant $`-20` factors as $`(-4) \cdot 5` into two prime discriminants, so two rational primes
ramify ($`t = 2`) and $`2-\operatorname{rank} \operatorname{Cl} = t - 1 = 1`. This corroborates
$`\operatorname{classNumber}(\mathbb{Q}(\sqrt{-5})) = 2`
($`\operatorname{Cl} \cong \mathbb{Z}/2\mathbb{Z}`). -/
theorem twoRank_eq_one_of_minpoly_eq_X_sq_add_five
    (hmin : minpoly ℤ θ = X ^ 2 - C (-5 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ClassGroup.twoRank (𝓞 K) = 1 := by
  have hsf : Squarefree (-5 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  have hs : ∀ P ∈ ({-4, 5} : Finset ℤ), IsPrimeDiscriminant P := by
    intro P hP
    fin_cases hP
    · exact isPrimeDiscriminant_neg_four
    · simpa [oddPrimeDiscriminant_of_mod_four_eq_one (by norm_num : 5 % 4 = 1)]
        using isPrimeDiscriminant_oddPrimeDiscriminant (p := 5) (by decide) (by decide)
  have hprod : ∏ P ∈ ({-4, 5} : Finset ℤ), P = fundamentalDiscriminant (-5 : ℤ) := by
    rw [Finset.prod_insert (by decide : (-4 : ℤ) ∉ ({5} : Finset ℤ)), Finset.prod_singleton,
      fundamentalDiscriminant_of_mod_four_ne_one (by decide : (-5 : ℤ) % 4 ≠ 1)]
    ring
  have hncard : (ramifiedPrimes K).ncard = 2 := by
    rw [ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod,
      Finset.card_pair (show (-4 : ℤ) ≠ 5 by decide)]
  rw [twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf (by norm_num), hncard]

/-- *Worked example.* The concrete number field $`\operatorname{AdjoinRoot}(X^2 + 5)`, modelling
$`\mathbb{Q}(\sqrt{-}5)`, has class-group $`2`-rank $`1`. Not {attr}`@[simp]`: the {attr}`@[simp]`
lemma {name}`twoRank_def` unfolds the left-hand side
{lean}`ClassGroup.twoRank (𝓞 (AdjoinRoot (X ^ 2 - C (-5 : ℚ))))`, so this closed form is not in
simp-normal form ({name}`Batteries.Linter.simpNF` rejects it), unlike the non-unfolded
{name}`classNumber` companion. -/
theorem twoRank_adjoinRoot_sqrt_neg_five_eq_one :
    ClassGroup.twoRank (𝓞 (AdjoinRoot (X ^ 2 - C (-5 : ℚ)))) = 1 := by
  obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_minpoly_eq_X_sq_add_five_and_adjoin_eq_top
  exact twoRank_eq_one_of_minpoly_eq_X_sq_add_five hmin hgen

end TauCeti.Multiquadratic
