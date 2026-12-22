/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.PowerSeries
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Poincare.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler formal power series of unbounded bigraded Ext

For an internally finite pair $`(X, Y)` in a $`k`-linear abelian category equipped with a shift
autoequivalence $`e`, {name}`TauCeti.bigradedExtPoincarePowerSeries` packages all dimensions
$`\dim_k \operatorname{Ext}^n(X, Y\{j\})` into a formal power series over $`\mathbb{Z}[q,q^{-1}]`,
with no uniform cohomological vanishing bound.

This file identifies the two specializations from {module}`TauCeti.Algebra.Bigraded.PowerSeries` on
that series:

* When negative internal shifts have no Ext and each nonnegative internal shift $`(X, Y\{a\})` is
  Ext-bounded (with a bound allowed to grow with $`a`), the bigraded Poincaré power series satisfies
  {name}`TauCeti.Bigraded.HasEulerPowerSeries`, and the $`a`-th coefficient of its Alexander-graded
  Euler power series is the ordinary Ext-Euler characteristic $`\chi(X, Y\{a\})`.
* Its Maslov-graded Euler power series has $`n`-th coefficient
  $`(-1)^n \dim_k \left(\bigoplus_j \operatorname{Ext}^n(X, Y\{j\})\right)`, specializing on
  diagonally supported Ext to the signed diagonal Ext formal power series
  $`\sum_n (-1)^n \dim_k \operatorname{Ext}^n(X, Y\{n\}) t^n`.
* When Ext vanishes strictly below the diagonal ($`j < n`), equality of the two Euler power series
  is equivalent to off-diagonal Ext vanishing $`\operatorname{Ext}^n(X, Y\{j\}) = 0` for all
  $`n \ne j`.

## Main results

* {forward}`TauCeti.hasEulerPowerSeries_bigradedExtPoincarePowerSeries`: slicewise Ext-boundedness
  in nonnegative internal degrees and vanishing in negative internal degrees supply
  {name (full := TauCeti.Bigraded.HasEulerPowerSeries)}`Bigraded.HasEulerPowerSeries`.
* {forward}`TauCeti.coeff_eulerPowerSeries_bigradedExtPoincarePowerSeries`: the $`a`-th coefficient
  of the Alexander-graded Euler power series is {name}`TauCeti.extEuler` applied to $`k` and the
  admissibility hypothesis $`ha` for $`Y\{a\}`.
* {forward}`TauCeti.maslovEulerPowerSeries_bigradedExtPoincarePowerSeries` and
  {forward}`TauCeti.maslovEulerPowerSeries_bigradedExtPoincarePowerSeries_of_diagonal`: explicit
  formulas for the Maslov-graded Euler power series in general and on diagonal Ext.
* {forward}`TauCeti.eulerPowerSeries_eq_maslovEulerPowerSeries_bigradedExtPoincarePowerSeries_iff`:
  agreement of the two Euler formal power series detects off-diagonal Ext vanishing without a
  cohomological bound.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, _Koszul duality patterns in representation theory_,
  Sections 1.2 and 2.11.
-/

public section

open scoped DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C]
  {k : Type t} [Field k] [Linear k C] [HasExt.{w} C]
  {e : C ≌ C} {X Y : C}

/-- If $`\operatorname{Ext}^n(X, Y\{j\})` vanishes for $`j < 0` and each nonnegative internal slice
$`(X, Y\{a\})` is Ext-bounded (with no uniformity required across $`a`), then
{name}`bigradedExtPoincarePowerSeries` satisfies {name}`Bigraded.HasEulerPowerSeries`. -/
theorem hasEulerPowerSeries_bigradedExtPoincarePowerSeries
    (h : IsGradedExtInternallyFinite.{w} k e X Y)
    (hneg : ∀ (n : ℕ) {j : ℤ}, j < 0 → Subsingleton (GradedExt.{w} e X Y n j))
    (hbound : ∀ a : ℕ, IsExtBounded.{w} X ((e ^ (a : ℤ)).functor.obj Y)) :
    Bigraded.HasEulerPowerSeries (bigradedExtPoincarePowerSeries k e h) where
  coeff_eq_zero_of_neg n a ha := by
    let _ := hneg n ha
    rw [coeff_coeff_bigradedExtPoincarePowerSeries, Module.finrank_zero_of_subsingleton,
      Nat.cast_zero]
  finite_support a := by
    obtain ⟨N, hN⟩ := (hbound a).exists_bound
    refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, coeff_coeff_bigradedExtPoincarePowerSeries] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    let _ := hN.subsingleton (Nat.le_of_not_lt hge)
    exact hn (by simp [Module.finrank_zero_of_subsingleton])

/-- Each coefficient of the Alexander-graded Euler formal power series of
{name}`bigradedExtPoincarePowerSeries` is the ordinary Ext-Euler characteristic $`\chi(X, Y\{a\})`
of the corresponding internal target shift. -/
theorem coeff_eulerPowerSeries_bigradedExtPoincarePowerSeries
    (h : IsGradedExtInternallyFinite.{w} k e X Y)
    (hP : Bigraded.HasEulerPowerSeries (bigradedExtPoincarePowerSeries k e h)) (a : ℕ)
    (ha : IsEulerAdmissible.{w} k X ((e ^ (a : ℤ)).functor.obj Y)) :
    PowerSeries.coeff a (Bigraded.eulerPowerSeries hP) = extEuler.{w} k ha := by
  obtain ⟨N, hN⟩ := ha.isExtBounded.exists_bound
  rw [Bigraded.coeff_eulerPowerSeries_eq_sum hP a N (fun n hn ↦ by
      let _ := hN.subsingleton hn
      rw [coeff_coeff_bigradedExtPoincarePowerSeries, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero]),
    extEuler_eq k ha hN, truncatedExtEuler_def]
  simp only [coeff_coeff_bigradedExtPoincarePowerSeries]

/-- The Maslov-graded Euler formal power series of {name}`bigradedExtPoincarePowerSeries` has
$`n`-th coefficient $`(-1)^n \dim_k \left(\bigoplus_j \operatorname{Ext}^n(X, Y\{j\})\right)`. -/
theorem maslovEulerPowerSeries_bigradedExtPoincarePowerSeries
    (h : IsGradedExtInternallyFinite.{w} k e X Y) :
    Bigraded.maslovEulerPowerSeries (bigradedExtPoincarePowerSeries k e h) =
      PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n * Module.finrank k (⨁ j, GradedExt.{w} e X Y n j) := by
  rw [Bigraded.maslovEulerPowerSeries_apply, map_laurentEval_one_bigradedExtPoincarePowerSeries,
    PowerSeries.rescale_mk]

/-- On a diagonally supported Ext Poincaré series, {name}`Bigraded.maslovEulerPowerSeries`
specializes to the signed formal power series of diagonal Ext dimensions
$`(-1)^n \dim_k \operatorname{Ext}^n(X, Y\{n\})`. -/
theorem maslovEulerPowerSeries_bigradedExtPoincarePowerSeries_of_diagonal
    (h : IsGradedExtInternallyFinite.{w} k e X Y)
    (hdiag : ∀ (n : ℕ) (j : ℤ), (n : ℤ) ≠ j →
      (PowerSeries.coeff n (bigradedExtPoincarePowerSeries k e h)).coeff j = 0) :
    Bigraded.maslovEulerPowerSeries (bigradedExtPoincarePowerSeries k e h) =
      PowerSeries.rescale (-1 : ℤ)
        (PowerSeries.mk fun n ↦ (Module.finrank k (GradedExt.{w} e X Y n n) : ℤ)) := by
  rw [Bigraded.maslovEulerPowerSeries_apply,
    map_laurentEval_one_bigradedExtPoincarePowerSeries_of_diagonal h hdiag]

/-- When $`\operatorname{Ext}^n(X, Y\{j\})` vanishes strictly below the diagonal ($`j < n`), the
Alexander-graded and Maslov-graded Euler formal power series of
{name}`bigradedExtPoincarePowerSeries` coincide if and only if all off-diagonal Ext groups vanish.
-/
theorem eulerPowerSeries_eq_maslovEulerPowerSeries_bigradedExtPoincarePowerSeries_iff
    (h : IsGradedExtInternallyFinite.{w} k e X Y)
    (hP : Bigraded.HasEulerPowerSeries (bigradedExtPoincarePowerSeries k e h))
    (hl : ∀ (n : ℕ) (j : ℤ), j < n →
      (PowerSeries.coeff n (bigradedExtPoincarePowerSeries k e h)).coeff j = 0) :
    Bigraded.eulerPowerSeries hP =
        Bigraded.maslovEulerPowerSeries (bigradedExtPoincarePowerSeries k e h) ↔
      ∀ (n : ℕ) (j : ℤ), (n : ℤ) ≠ j → Subsingleton (GradedExt.{w} e X Y n j) := by
  rw [Bigraded.eulerPowerSeries_eq_maslovEulerPowerSeries_iff hP
      (fun n j ↦ by
        rw [coeff_coeff_bigradedExtPoincarePowerSeries]
        exact Int.natCast_nonneg _)
      hl,
    diagonal_bigradedExtPoincarePowerSeries_iff]

end TauCeti
