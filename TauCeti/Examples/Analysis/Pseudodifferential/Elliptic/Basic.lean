/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.DeRham.Symbol
public import TauCeti.Analysis.Pseudodifferential.Elliptic
public import TauCeti.Analysis.Sobolev.BesselPotential.Holder
public import TauCeti.Examples.Analysis.Pseudodifferential.HomogeneousSymbol
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for elliptic symbols and elliptic regularity

These examples cover three themes.

* Elliptic homogeneous symbols ({name}`TauCeti.HomogeneousSymbol.IsElliptic`) and their inverses
  ({name}`TauCeti.HomogeneousSymbol.inverse`), the leading term of a parametrix. Each of these
  checks pins down a condition that a weaker definition would get wrong.
* The symbol of the exterior derivative $`d` on functions, in dimensions two and one.
* The exponents $`3 \to 12 \to 6` of the four-dimensional nonlinear bootstrap, and the Hölder
  embedding of $`W^{1,6}(\mathbb{R}^4)` that they lead to.

*The inverse of $`\xi^2`.* On $`\mathbb{R}`, with values in $`\mathbb{C}`, the scalar principal term
$`\xi^2` is the homogeneous symbol
{forward_lean (ns := TauCeti.EllipticExample)}`HomogeneousSymbol.normRpow ℝ ℝ ℂ 2` of degree $`2`.
It is elliptic, and its inverse is $`\xi^{-2}`, of degree $`-2`
({forward (full := TauCeti.EllipticExample.coefficient_inverse_normRpow_two)}`coefficient_inverse_normRpow_two`):

* at $`\xi = 2` the symbol is $`4`
  ({name}`TauCeti.HomogeneousSymbolExample.coefficient_normRpow_two`) and its inverse is $`1 / 4`
  ({forward (full := TauCeti.EllipticExample.coefficient_inverse_normRpow_two_two)}`coefficient_inverse_normRpow_two_two`),
  and both products are $`1`
  ({forward (full := TauCeti.EllipticExample.coefficient_normRpow_two_comp_coefficient_inverse_two)}`coefficient_normRpow_two_comp_coefficient_inverse_two`,
  {forward (full := TauCeti.EllipticExample.coefficient_inverse_normRpow_two_comp_coefficient_two)}`coefficient_inverse_normRpow_two_comp_coefficient_two`);
* at $`\xi = 0` the inverse is assigned the value $`0`, like every homogeneous symbol
  ({forward (full := TauCeti.EllipticExample.coefficient_inverse_normRpow_two_zero)}`coefficient_inverse_normRpow_two_zero`).
  No inverse equation is asserted there: the product with the symbol is $`0`, not $`1`
  ({forward (full := TauCeti.EllipticExample.coefficient_normRpow_two_comp_coefficient_inverse_zero_ne)}`coefficient_normRpow_two_comp_coefficient_inverse_zero_ne`).

*Ellipticity and the ranks of the fibres.* Ellipticity asks for invertibility at the nonzero
frequencies only.

* In positive dimension it is substantive: the zero endomorphism of the nonzero fibre $`\mathbb{C}`
  is not elliptic
  ({forward (full := TauCeti.EllipticExample.not_isElliptic_zero_complex)}`not_isElliptic_zero_complex`),
  and no symbol from $`\mathbb{C}` to $`\mathbb{C} \times \mathbb{C}`, of ranks $`1` and $`2`, is
  elliptic
  ({forward (full := TauCeti.EllipticExample.not_isElliptic_complex_prod)}`not_isElliptic_complex_prod`).
* On a zero-dimensional base there is no nonzero covector, so ellipticity is vacuous. The zero
  symbol from $`\mathbb{C}` to $`\mathbb{C} \times \mathbb{C}` is elliptic there
  ({forward (full := TauCeti.EllipticExample.isElliptic_zero_complex_prod_fin_zero)}`isElliptic_zero_complex_prod_fin_zero`),
  although the ranks $`1` and $`2` differ
  ({forward (full := TauCeti.EllipticExample.finrank_complex_ne_finrank_complex_prod)}`finrank_complex_ne_finrank_complex_prod`):
  ellipticity does not force equal ranks without a nonzero frequency.

*The symbol of $`d` on functions.* In the Fourier convention the exterior derivative on functions
has the symbol $`\sigma(d)(\xi) c = i c \xi`, with $`\xi` read as a $`1`-form
({name}`TauCeti.HomogeneousSymbol.coefficient_extDeriv_zero_toLp_ofReal_one`).

* On $`\mathbb{R}^2`, at $`\xi = (1, 0)`, the image of $`\sigma(d)(\xi)` is the line spanned by
  {forward (full := TauCeti.EllipticExample.dx)}`dx`
  ({forward (full := TauCeti.EllipticExample.range_coefficient_extDeriv_zero_single_zero)}`range_coefficient_extDeriv_zero_single_zero`),
  of dimension $`1` rather than the dimension $`2` of the complex $`1`-forms
  ({forward (full := TauCeti.EllipticExample.finrank_range_coefficient_extDeriv_zero_single_zero)}`finrank_range_coefficient_extDeriv_zero_single_zero`,
  {forward (full := TauCeti.EllipticExample.finrank_complexification_oneForm)}`finrank_complexification_oneForm`),
  so $`\sigma(d)(\xi)` is not onto
  ({forward (full := TauCeti.EllipticExample.not_surjective_coefficient_extDeriv_zero_single_zero)}`not_surjective_coefficient_extDeriv_zero_single_zero`)
  and $`d` on functions is not elliptic
  ({forward (full := TauCeti.EllipticExample.not_isElliptic_extDeriv_zero_coordinateSpace_two)}`not_isElliptic_extDeriv_zero_coordinateSpace_two`).
* On $`\mathbb{R}`, at $`\xi = 1`, the symbol sends $`1` to $`i\, dx`
  ({forward (full := TauCeti.EllipticExample.coefficient_extDeriv_zero_real_one)}`coefficient_extDeriv_zero_real_one`)
  and is invertible
  ({forward (full := TauCeti.EllipticExample.isInvertible_coefficient_extDeriv_zero_real_one)}`isInvertible_coefficient_extDeriv_zero_real_one`):
  $`d` on functions is elliptic in dimension one
  ({forward (full := TauCeti.EllipticExample.isElliptic_extDeriv_zero_real)}`isElliptic_extDeriv_zero_real`).

*The exponents of the nonlinear bootstrap.* For a first-order elliptic $`D` on a four-dimensional
manifold and $`D f = Q(f, f)` with $`f \in W^{1,3}`, the bootstrap of
{module -checked}`TauCeti.Analysis.Pseudodifferential.NonlinearRegularity` uses the exponents
$`3 \to 12 \to 6`.

* The Sobolev embedding $`H^{1,3}(\mathbb{R}^4) \subseteq L^{12} = H^{0,12}`, since
  $`1 / 12 = 1 / 3 - 1 / 4`, is
  {name (scope := "TauCeti.Analysis.Pseudodifferential.NonlinearRegularity")}`TemperedDistribution.MemSobolev.zero_twelve_of_one_three`
  in that file.
* Hölder's inequality for bilinear maps, $`L^{12} \times L^{12} \to L^6`, since
  $`1 / 6 = 1 / 12 + 1 / 12`, is Mathlib's {name}`ContinuousLinearMap.memLp_of_bilin` with the
  instance
  {name (scope := "TauCeti.Data.ENNReal.Holder")}`ENNReal.HolderTriple.instTwelveTwelveSix`, as used
  in that file.
* The Hölder embedding $`W^{1,6}(\mathbb{R}^4) \subseteq C^{0,1/3}`, of margin
  $`1 - 4 / 6 = 1 / 3 > 0`
  ({forward (full := TauCeti.EllipticExample.exists_continuousLinearMap_wkp_one_six_ckHolderSpace_zero_one_third)}`exists_continuousLinearMap_wkp_one_six_ckHolderSpace_zero_one_third`).
  By contrast $`W^{1,3}(\mathbb{R}^4)` has the negative margin $`1 - 4 / 3`, so it does not meet the
  hypothesis $`\alpha \le 1 - n / p` of the Hölder embedding
  {name (full := TauCeti.Wkp.toCkHolderSpace)}`Wkp.toCkHolderSpace` for any exponent $`\alpha \ge 0`
  ({forward (full := TauCeti.EllipticExample.not_le_one_sub_finrank_div_three)}`not_le_one_sub_finrank_div_three`).

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (4.1)–(4.6), and Lecture II, (5.1)–(5.8).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.12.
-/

public section

open MeasureTheory Module
open scoped ENNReal NNReal

namespace TauCeti.EllipticExample

open HomogeneousSymbol

/-! ### The inverse of $`\xi^2` -/

section Inverse

/-- Away from $`\xi = 0`, the inverse of the symbol $`\xi^2` on $`\mathbb{R}` is $`\xi^{-2}` times
the identity. -/
theorem coefficient_inverse_normRpow_two {x ξ : ℝ} (hξ : ξ ≠ 0) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, ξ) =
      (ξ ^ 2)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_inverse, HomogeneousSymbolExample.coefficient_normRpow_two hξ,
    ContinuousLinearMap.inverse_smul_of_isScalarTower, ContinuousLinearMap.inverse_id]

/-- At $`\xi = 2` the inverse of $`\xi^2` is $`1 / 4`. -/
theorem coefficient_inverse_normRpow_two_two (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_inverse_normRpow_two two_ne_zero]
  norm_num

/-- At $`\xi = 2`, the symbol $`\xi^2` composed with its inverse is $`4 \cdot (1 / 4) = 1`. -/
theorem coefficient_normRpow_two_comp_coefficient_inverse_two (x : ℝ) :
    (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) ∘L
        ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) =
      ContinuousLinearMap.id ℂ ℂ := by
  rw [HomogeneousSymbolExample.coefficient_normRpow_two two_ne_zero,
    coefficient_inverse_normRpow_two_two]
  ext
  norm_num

/-- At $`\xi = 2`, the inverse of $`\xi^2` composed with $`\xi^2` is $`(1 / 4) \cdot 4 = 1`. -/
theorem coefficient_inverse_normRpow_two_comp_coefficient_two (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) ∘L
        (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) =
      ContinuousLinearMap.id ℂ ℂ := by
  rw [HomogeneousSymbolExample.coefficient_normRpow_two two_ne_zero,
    coefficient_inverse_normRpow_two_two]
  ext
  norm_num

/-- At $`\xi = 0` the inverse of $`\xi^2` is assigned the value $`0`. -/
theorem coefficient_inverse_normRpow_two_zero (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 0) = 0 :=
  zero_covector _ x

/-- At $`\xi = 0` no inverse equation holds: $`\xi^2` composed with its inverse is $`0`, not $`1`.
-/
theorem coefficient_normRpow_two_comp_coefficient_inverse_zero_ne (x : ℝ) :
    (normRpow ℝ ℝ ℂ 2).coefficient (x, 0) ∘L
        ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 0) ≠
      ContinuousLinearMap.id ℂ ℂ := fun h ↦ by
  simpa using congr($h 1)

end Inverse

/-! ### Ellipticity and the ranks of the fibres -/

section Rank

variable {m : ℝ}

/-- In positive dimension, the zero endomorphism of the nonzero fibre $`\mathbb{C}` is not elliptic.
-/
theorem not_isElliptic_zero_complex : ¬(0 : HomogeneousSymbol ℝ ℝ ℂ ℂ m).IsElliptic :=
  not_isElliptic_zero

/-- The fibres $`\mathbb{C}` and $`\mathbb{C} \times \mathbb{C}` have the different ranks $`1` and
$`2`. -/
theorem finrank_complex_ne_finrank_complex_prod :
    Module.finrank ℂ ℂ ≠ Module.finrank ℂ (ℂ × ℂ) := by
  simp [Module.finrank_prod]

/-- In positive dimension, no symbol from $`\mathbb{C}` to $`\mathbb{C} \times \mathbb{C}` is
elliptic, since the ranks differ. -/
theorem not_isElliptic_complex_prod (a : HomogeneousSymbol ℝ ℝ ℂ (ℂ × ℂ) m) : ¬a.IsElliptic :=
  fun ha ↦ finrank_complex_ne_finrank_complex_prod ha.finrank_eq

/-- On a zero-dimensional base there are no nonzero covectors, so the zero symbol from $`\mathbb{C}`
to $`\mathbb{C} \times \mathbb{C}` is elliptic, although the ranks of the fibres differ. -/
theorem isElliptic_zero_complex_prod_fin_zero :
    (0 : HomogeneousSymbol (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) ℂ (ℂ × ℂ)
      m).IsElliptic :=
  isElliptic_of_subsingleton _

end Rank

/-! ### The symbol of the exterior derivative on functions -/

section DeRham

/-- The $`1`-form {name}`dx` on $`\mathbb{R}^2`, the covector $`(1, 0)` read as a complex $`1`-form.
-/
noncomputable abbrev dx : WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace 2))) :=
  WithLp.toLp 2 (Complexification.ofReal
    ((exteriorPower.oneEquiv ℝ (CoordinateSpace 2)).symm (EuclideanSpace.single 0 1)))

/-- *On $`\mathbb{R}^2`, the image of the symbol of $`d` on functions at $`\xi = (1, 0)` is spanned
by {name}`dx`.* -/
theorem range_coefficient_extDeriv_zero_single_zero (x : CoordinateSpace 2) :
    LinearMap.range ((extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).coefficient
      (x, EuclideanSpace.single 0 1)).toLinearMap = ℂ ∙ dx :=
  range_coefficient_extDeriv_zero x _

/-- On $`\mathbb{R}^2`, the image of the symbol of $`d` on functions at $`\xi = (1, 0)` has
dimension $`1`. -/
theorem finrank_range_coefficient_extDeriv_zero_single_zero (x : CoordinateSpace 2) :
    finrank ℂ (LinearMap.range ((extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).coefficient
      (x, EuclideanSpace.single 0 1)).toLinearMap) = 1 :=
  finrank_range_coefficient_extDeriv_zero (by simp)

/-- The complex $`1`-forms on $`\mathbb{R}^2` form a space of dimension $`2`. -/
theorem finrank_complexification_oneForm :
    finrank ℂ (WithLp 2 (Complexification (⋀[ℝ]^1 (CoordinateSpace 2)))) = 2 := by
  rw [WithLp.finrank_complexification, (exteriorPower.oneEquiv ℝ (CoordinateSpace 2)).finrank_eq]
  simp

/-- On $`\mathbb{R}^2`, the symbol of $`d` on functions at $`\xi = (1, 0)` is not onto the
$`1`-forms. -/
theorem not_surjective_coefficient_extDeriv_zero_single_zero (x : CoordinateSpace 2) :
    ¬Function.Surjective ((extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).coefficient
      (x, EuclideanSpace.single 0 1)) := by
  intro h
  have h' := finrank_range_coefficient_extDeriv_zero_single_zero x
  rw [LinearMap.range_eq_top.2 h, finrank_top] at h'
  exact absurd (h'.symm.trans finrank_complexification_oneForm) (by norm_num)

/-- On $`\mathbb{R}^2`, $`d` on functions is not elliptic. -/
theorem not_isElliptic_extDeriv_zero_coordinateSpace_two :
    ¬(extDeriv (CoordinateSpace 2) (CoordinateSpace 2) 0).IsElliptic := by
  rw [isElliptic_extDeriv_zero_iff]
  simp

/-- *On $`\mathbb{R}`, the symbol of $`d` on functions at $`\xi = 1` sends $`1` to $`i\, dx`.* -/
theorem coefficient_extDeriv_zero_real_one (x : ℝ) :
    (extDeriv ℝ ℝ 0).coefficient (x, 1)
        (WithLp.toLp 2 (Complexification.ofReal ((exteriorPower.zeroEquiv ℝ ℝ).symm 1))) =
      Complex.I • WithLp.toLp 2 (Complexification.ofReal ((exteriorPower.oneEquiv ℝ ℝ).symm 1)) :=
  coefficient_extDeriv_zero_toLp_ofReal_one (x, 1)

/-- On $`\mathbb{R}`, $`d` on functions is elliptic. -/
theorem isElliptic_extDeriv_zero_real : (extDeriv ℝ ℝ 0).IsElliptic := by
  rw [isElliptic_extDeriv_zero_iff]
  simp

/-- On $`\mathbb{R}`, the symbol of $`d` on functions at $`\xi = 1` is invertible. -/
theorem isInvertible_coefficient_extDeriv_zero_real_one (x : ℝ) :
    ((extDeriv ℝ ℝ 0).coefficient (x, 1)).IsInvertible :=
  isElliptic_iff.1 isElliptic_extDeriv_zero_real x 1 one_ne_zero

end DeRham

/-! ### The exponents of the nonlinear bootstrap in dimension four -/

section Bootstrap

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- *The Hölder embedding $`W^{1,6}(\mathbb{R}^4) \subseteq C^{0,1/3}`*: its margin
$`1 - 4 / 6 = 1 / 3` is positive, so every $`W^{1,6}` function on $`\mathbb{R}^4` has a bounded
$`1 / 3`-Hölder continuous representative, depending continuously on it. -/
theorem exists_continuousLinearMap_wkp_one_six_ckHolderSpace_zero_one_third :
    ∃ T : Wkp (volume : Measure (CoordinateSpace 4)) ⊤ 6 1 →L[ℝ]
        CkHolderSpace 0 (1 / 3) (CoordinateSpace 4) ℝ,
      ∀ u, (Wkp.value 1 u : CoordinateSpace 4 → ℝ) =ᵐ[volume] T u := by
  have h : ((0 : ℕ) : ℝ) + ((1 / 3 : ℝ≥0) : ℝ) ≤
      ((1 : ℕ) : ℝ) - finrank ℝ (CoordinateSpace 4) / (6 : ℝ≥0∞).toReal := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  exact ⟨Wkp.toCkHolderSpace (by norm_num) (by norm_num) 1 0 (by norm_num) (by norm_num) h,
    fun u ↦ Wkp.value_ae_eq_toCkHolderSpace _ _ u⟩

/-- For $`W^{1,3}(\mathbb{R}^4)` the Hölder margin $`1 - 4 / 3` is negative: no exponent
$`\alpha \ge 0` satisfies the hypothesis $`\alpha \le 1 - n / p` of the Hölder embedding. -/
theorem not_le_one_sub_finrank_div_three (α : ℝ≥0) :
    ¬((α : ℝ) ≤ 1 - finrank ℝ (CoordinateSpace 4) / (3 : ℝ≥0∞).toReal) := by
  simp only [finrank_euclideanSpace, Fintype.card_fin, not_le]
  have := α.coe_nonneg
  norm_num
  linarith

end Bootstrap

end TauCeti.EllipticExample
