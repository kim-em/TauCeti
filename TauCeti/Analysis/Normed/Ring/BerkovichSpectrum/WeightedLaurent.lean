/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import TauCeti.Analysis.Normed.Ring.WeightedLaurent

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula
import scripts.DocRoles

set_option doc.verso true

/-!
# The Berkovich spectrum of $`A((T))_r`

Let $`A` be a seminormed commutative ring and $`r > 0`. This file studies the Berkovich spectrum of
the ring $`A((T))_r` (that is, {forward_lean}`TauCeti.WeightedLaurentCompletion A r`) of Laurent
series with the weighted sum norm $`\|\sum_n a_n T^n\| = \sum_n \|a_n\| r^n`.

Every point $`y` of $`M(A((T))_r)` takes the value $`y(T^n) = r^n` on the powers of the unit $`T`
({forward}`TauCeti.WeightedLaurentCompletion.spectrum_apply_T_zpow`):
$`y(T^n) \le \|T^n\| = \|1\| r^n` for all $`n : \mathbb{Z}` bounds $`y(T^n)` by $`r^n` after taking
powers, and $`y(T^n) y(T^{-n}) = 1` forces equality. No normalization $`\|1\| = 1` is needed.
Consequently, when $`r \ne 1`, the completed residue field $`\mathcal{H}(y)` of every point contains
an element of norm different from $`0` and $`1`, so its norm is not the trivial one
({forward}`TauCeti.WeightedLaurentCompletion.exists_one_lt_norm_residueField`). For $`r = 1/2` this
is the statement that all completed residue fields of Scholze's ring $`A((T))_{1/2}` are
nondiscrete.

The restriction map $`M(A((T))_r) \to M(A)` along the structure map $`A \to A((T))_r` is surjective
({forward}`TauCeti.WeightedLaurentCompletion.comap_C_surjective`). A point $`x \in M(A)` is the norm
of its completed residue field $`\mathcal{H}(x)` pulled back along the contractive evaluation
$`A \to \mathcal{H}(x)`; this map induces $`A((T))_r \to \mathcal{H}(x)((T))_r`, the ring
$`\mathcal{H}(x)((T))_r` has $`\|1\| = 1` and therefore a point by Berkovich's nonemptiness theorem,
and every point of $`M(\mathcal{H}(x)((T))_r)` restricts to the only point of $`M(\mathcal{H}(x))`,
the norm. Surjectivity on spectra is what makes the single map $`A \to A((T))_r` a cover in
Scholze's arc-topology on Banach rings, in which a family of maps out of $`A` covers when the
spectra of finitely many of its targets jointly surject onto $`M(A)`.

## Main results

* {forward}`TauCeti.WeightedLaurentCompletion.spectrum_apply_T_zpow`,
  {forward}`TauCeti.WeightedLaurentCompletion.spectrum_apply_T`: every point of $`M(A((T))_r)` takes
  the value $`r^n` at $`T^n`.
* {forward}`TauCeti.WeightedLaurentCompletion.exists_one_lt_norm_residueField`: for $`r \ne 1` the
  completed residue field at every point of $`M(A((T))_r)` has an element of norm greater than $`1`.
* {forward}`TauCeti.WeightedLaurentCompletion.comap_C_surjective`: every point of $`M(A)` extends to
  a point of $`M(A((T))_r)`.

## References

* P. Scholze, _Berkovich motives_, preprint, 2024, Definition 3.1 and Example 3.4,
  {url}`https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf`.
* V. G. Berkovich, _Spectral theory and analytic geometry over non-Archimedean fields_,
  Mathematical Surveys and Monographs 33, AMS, 1990, Theorem 1.2.1.
-/

public section

namespace TauCeti

namespace WeightedLaurentCompletion

variable {A : Type*} [SeminormedCommRing A] {r : ℝ} [Fact (0 < r)]

/-- *Values of Berkovich points at the powers of {name}`T`.* Every point {lean}`y` of the Berkovich
spectrum of $`A((T))_r` satisfies $`y(T^n) = r^n` for all $`n : \mathbb{Z}`. -/
@[simp]
theorem spectrum_apply_T_zpow (y : Spectrum (WeightedLaurentCompletion A r)) (n : ℤ) :
    y ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) = r ^ n := by
  have hr : 0 < r := Fact.out
  -- Upper bound: `y(Tᵐ)ᵏ = y(Tᵐᵏ) ≤ ‖1‖ (rᵐ)ᵏ` for `k = 2ʲ`, which forces `y(Tᵐ) ≤ rᵐ`.
  have hle (m : ℤ) :
      y ((T A r ^ m : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) ≤
        r ^ m := by
    refine le_of_forall_pow_two_pow_le (m := ‖(1 : A)‖) (zpow_pos hr m) fun j ↦ ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    refine (y.apply_le_norm _).trans_eq ?_
    rw [norm_T_zpow, zpow_mul, zpow_natCast]
  -- Lower bound: `y(Tⁿ) y(T⁻ⁿ) = y(1) = 1` and `y(T⁻ⁿ) ≤ r⁻ⁿ`.
  have hprod : y ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) *
      y ((T A r ^ (-n) : (WeightedLaurentCompletion A r)ˣ) : WeightedLaurentCompletion A r) =
        1 := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      map_one]
  refine (hle n).antisymm ?_
  have h : 1 ≤ y ((T A r ^ n : (WeightedLaurentCompletion A r)ˣ) :
      WeightedLaurentCompletion A r) * r ^ (-n) :=
    hprod ▸ mul_le_mul_of_nonneg_left (hle (-n)) (apply_nonneg y _)
  rwa [zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos hr n)] at h

/-- Every point {lean}`y` of the Berkovich spectrum of $`A((T))_r` satisfies $`y(T) = r`. -/
@[simp]
theorem spectrum_apply_T (y : Spectrum (WeightedLaurentCompletion A r)) :
    y (T A r : WeightedLaurentCompletion A r) = r := by
  simpa using spectrum_apply_T_zpow y 1

/-- *The completed residue fields of $`A((T))_r` are nondiscrete.* For $`r \ne 1`, the completed
residue field $`\mathcal{H}(y)` at every point {lean}`y` of the Berkovich spectrum of $`A((T))_r`
contains an element of norm greater than $`1`: the image of $`T^{-1}` if $`r < 1`, and of {name}`T`
if $`r > 1`. So its norm is not the trivial norm, and it is a nontrivially normed field. -/
theorem exists_one_lt_norm_residueField (hr : r ≠ 1)
    (y : Spectrum (WeightedLaurentCompletion A r)) :
    ∃ z : y.toMulRingSeminorm.ResidueField, 1 < ‖z‖ := by
  have hr0 : 0 < r := Fact.out
  rcases hr.lt_or_gt with hr1 | hr1
  · refine ⟨y.toMulRingSeminorm.residueMap ((T A r)⁻¹ : (WeightedLaurentCompletion A r)ˣ), ?_⟩
    simpa using (one_lt_inv₀ hr0).2 hr1
  · refine ⟨y.toMulRingSeminorm.residueMap (T A r : WeightedLaurentCompletion A r), ?_⟩
    simpa using hr1

/-- *$`A \to A((T))_r` is surjective on Berkovich spectra.* Every point of $`M(A)` is the
restriction of a point of $`M(A((T))_r)` along the structure map $`A \to A((T))_r`. -/
theorem comap_C_surjective :
    Function.Surjective (Spectrum.comap (C A r) (isBounded_C A r)) := by
  intro x
  set K := x.toMulRingSeminorm.ResidueField
  set g : A →+* K := x.toMulRingSeminorm.residueMap
  have hg : ∀ a, ‖g a‖ ≤ ‖a‖ := x.norm_residueMap_le
  have h1 : ‖(1 : WeightedLaurentCompletion K r)‖ ≠ 0 := by
    rw [← map_one (C K r), norm_C, norm_one]
    exact one_ne_zero
  obtain ⟨z⟩ := Spectrum.nonempty_iff_norm_one_ne_zero.2 h1
  -- The restriction of `z` to `K` is the only point of `M(K)`, the norm of `K`.
  have hz : Spectrum.comap (C K r) (isBounded_C K r) z = Spectrum.normPoint :=
    Spectrum.eq_normPoint _
  refine ⟨Spectrum.comap (map g hg) (isBounded_map g hg) z, Spectrum.ext fun a ↦ ?_⟩
  have hza := congrArg (fun w : Spectrum K ↦ w (g a)) hz
  simp only [Spectrum.comap_apply, Spectrum.normPoint_apply] at hza
  rw [Spectrum.comap_apply, Spectrum.comap_apply, map_C, hza, MulRingSeminorm.norm_residueMap,
    Spectrum.coe_toMulRingSeminorm]

end WeightedLaurentCompletion

end TauCeti
